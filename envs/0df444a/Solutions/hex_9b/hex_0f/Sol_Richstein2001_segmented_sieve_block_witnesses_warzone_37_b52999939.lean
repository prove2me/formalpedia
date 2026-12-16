-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999939
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:16.757468+00:00
-- url     : https://prove2.me/submissions/18fd2399-b05c-4472-aecd-f17875b5ed01

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999939. Every even n in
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
  0x80191500c03c804288d598000c043620005c08ceb8004ecd8d54001603e160000c5b10b800140805c7d01192080060802e010b884480525a819000060802051002d24805a08000e3683eb080841999980098083c0cb000068801201a93c005e08002e7023628806c0800101068a00804801d4900030082161d0007b0801208295f100012c805408006471e4b8480500818e6300236c812c080d9d300034c81aa020a0806ee1a91b40018080033b1696ec80202ce5ac0030080028d03b0cc80400800c5b00d1ac8012080e6630007088044080025f36442080040626b8000608103bb004fa480de08001d304d0d08008c4b2c000340aba68000e081170500124480061f3f1000043325f8003008021dd009d38800808a94f5000028800a0800757003bc4800e02cd28002e197b5c002608002b351ae2080046ca158002454639000140338681638,
  0x80025f0348f4829286ebd8008408103000b00800eb705bc10803c08c1e43000038802a08807d100008c80223cb8200096080913300480c800e03c2380042264ca4005a138aa000a801e5b0004c0579d800200a9768005207fdc400a80801d87123d7480080862d5300003484127d4e700048080023984d98080981c1b30003a07db14001a6a7a880048080016f198958800408008ad00a53080360800dab0030b48018080b6290011dc808c3e44cc000c080817d00893c804cd7ab040036080244d0357c0800e0f5594004c08387fb0000e480180809d3d0025d4806605f370003e47d154002808b8cc00560804e35002ab88108083618d000158831e03b3440022073ff8053c8486b0003c84db580010080025108008e1007c39005a080684b01feb48012080055d00eee080180806415007110801402b198003c0800a39002b10800a,
  0x5b138001808008db05b08880240800eed028a60802e08046810156cc800608006d36b24e880c201e90400184e1c24002a089f007000050801204567c00600639640036310d6000a2b45b54002a03bd98001c080070900393080021b2ddc002403f52400040878f49000024800208000c1060a78803c0812b3b000d4080420803d7900067c809665ac7000484dab000042080016700e284802a061af8003ab195dc005608000e902867881ea08012732688e484040b0f1400a2080368b002158806008010f300110880340800191032c40802408000e91765c88018080163916c008808a08001f701539c80b60800eb9002db8803008001330a430880522a030c0084024c2400a4082c7f500020c80281d04cc003e19ef8800f40800e5d0045c0801208003f50f4df48074080393d05bc04802a0802ec30204e08018aabfd000c421ee6800b4bfbbc001e2,
  0x80011b02015080e4041608001c0800e7d095970803c08008bd002418803c08003c700b22080360804f070154a4803258f13000543cea98004201e6bc00281165bc0068080227308a47c80ac0800a49786cfc80020859d55000308803c09a6bf3000010801608008290094a4801e026a18004e080094d12126c808c0af90c01ce080905300ee28843e080022d1a217482645d998c000a0ba5a000080255d00076080178d11265c80c00801b8300a97480448b5ebc004c080003d6cde54802446ba2c006e080c4550006e08028025530000c0224b80012080013930fc3c8036026058001e08002a10800907006ccd002c080247903883c804689fc28002c03529000420801a89000bfc802408001754800ec800a0800c5b0569d0807e0805a85000294803e0800c61001b38806004f778004c080031300c540824008000c7018240846806d23001ec0804e670016f880720800f5900d35c800e,
  0x80037112a7cc8040080214100081c80300809bf9000a1481220801a4d206a20870008008dd06c5a080b0020180003408001f75eaad880020800d3d00860c801c0805e0d022d1c802c080f45500077c801c077a6c00140810f75000e148070080b140012710d60009e08000ad06b1ac800c03211c0024071c0c002802946c005c08b4649000014801c08002a100e514809c0800f53005c4c80360801163065ee0806e089dbd3000044802a080fc97003890802808000f10720608002084891100004c801e0e0de0003408008f5360e588006080033501181480a808035bf057024830c02c76c000c08314690001a480140809d310024048066cfb79800341bf9f0007406bdc800462acc540072080528100433882fc08009eb0019c082b608017ff111f6c800c21b034006e0278e0004008176d50008a0801a665524001808001c101ddf480365b9750003c089b1fd000038804206899c0042,
  0x800d2b004a38802204017c005a0806aa3017c70803808018c1001360823a1602c401de0800071080008915d3510074080013704f92880180800a7f9970b8802e083ead10001bc80240779ac002a080015b08005ab012d21002a080749b003e4c804a0802c69045de880de4c8484001808201e9000e0c804c08000ad103d94804e080160f003ca8803c08009ad0dc560800e08f013300001c802e080567101db98800c080c59f001590808c310ad80064080015102a0308086648c7c001e08012df0414f886b2080d5970001ec800e086a07f0000f880340802b970060c0804e0804b1f000fcc805608108df003538802a3811fc001c08003fb1ed64480141f4684005209bfa00020081f303001820822603ce6400200822ced000e5480061caf4800580b60e8007e08003b30238448042307c08004a08004ff0163348042080003527e480801608007eb00897c8026080087100354880040801f67017a008090082183900012080480800067080015d2c97f10026,
  0x804705001ea880240800aa903528080421c518c001208006b900f8b88044621bf0001e08001af21c35c800c02210c012c0801a23001b2c80a604348800184260d8000c0811a3d00021080da0cea4401de09e160006808008f900529080244e2ed800a008006cd0066a8806808026c30251a88118080d495001e4880b0080283f019d98803c08038c5019370803c4ba11801d80804e37000d38819a084d7530003dc801608002a108002f5007429005408001b1a7d0c0805076dda00082164db400420803c01032ec88018080015b5c602880240815a51002220801401f7f80024151d500052059d54013834fe6c002c213e540084080136700229c8190268a7c00860802b69006d90801c080018d014598800c08002233ca74080060684fc00320801dd70019f0801c080fb930004088032080013d07831c804608041ab0039488086944bb4006a08023270e8fc88146023044029a,
  0x7ceb04001402a76400242874a4000408040430011dc802608160870006a0804608005c90f168c8008069604003c0801f0100134c80a811640400060800335153d7080060800aa911a56c80700803be1012bf48002054dc0002408034d3002dc88012a01224004808013430045ec8030080beb5000ed4801e08003d70075988046080e0710023ac8048080a3fd00747c8002080875b0016d8803a08505cf00003c80800805f650002fc81380800407080074f003cdd00700800d8b006ccc826c08002e3d7711c81f00800c2502ae94803808033790704bc806c045b74008a080035f0673908054a5221800d80808acd0003e8814a343a8c017a080728f001730800408100f10003d8801e09358a100002480301764fc001e0801cf900be50801844f04000ba080017518171c80206481f400160a0620003c8ed5f800a8449a480042b966ac000ec0caa80120080474d0013d8820a01f5dc01ae,
  0x8664ab0000e480724d64d8002608000530bb7ec8004080d7b10008dc803cd26e4c0006080260f066990805a04086c001206c348005c08359ed000460804808000c16020908010085008f00003080600259500056d7e7a4006c1edc7c001018d16400381f07d4001e400a600070038dc0004e02f81401800487d404ca08000df1cd5908052080031d02d06c80020801105030cf880400813d930001c8805c08000e5019910801e0801e25070ae4819edc24e8006c08073c100b32080a208000ef3835b48028080166d009ffc8012065358000c0704d0003608021dd0921cc80060805123023cb88044d7059000240d4948002204ac34002608005c9004268803a0801d9f0027b48014080296f042db48040080636d00063c809608018c7029670805c1944c800760b844c03ae0521d0007208060650040d482eecfeb5001e00201300006,
  0xb20f4005203a45800180b15e800740808ca70031608046ae8e2c008038b7fc0052080136d0199b0804e03045c00960cb658007a01f3c4016008033eb0190d48006080760f00064880029a22fc0012b0344000160b63dc03a40800f952d598c84bc32e264007608009e30e3868801a0800d211da62c80060801cc90028b880180800fd301eab88084090844f000050800a080010d06e3ac80540808c47007c5c803c080891b003ef48006080002f080010104c771001802da8000260339d400160fad8800b0685c18000c0829bc90000b0801c0806fd30027d8800c13aac0002a080102532cde4800608001f76f6c608030714780001a0c059c0022073428000c71d8100096c5f01c00f03bec8c052a148870014a08021fb04a9a481b0094744b00003480302e5434004814638c0024080232702ec8480160976680006,
  0x2e05400221953a80008080179b003428801c08085fd0002d0807a3d580c0210085b6570000dc828e08014a1029fc08004080b735000138801e08007d360653480ae080775f004260806603369c003010c074000808000290d717c801c7d493c0006080a91b0007208204cf87a800c608038d7006a4480140804dfb005f2c80169ad508008cd00de000f4080f0bb003018818c0803577005fa08072080193100b484802608010f30011f080960802cdb008f6c807e02b208000a09ebf6900000c80180800acf003d44801a0800c951655b08018044260006608003f1036b54803c08018770186a4809408004eb2a714c800208069e5010b5080540801cb500e968800422fe00000cad755800e4080258d06a3e0844c0802a010078f8803c080083300473080480802eb700068080a8027b30004626f6940006d5a308005a08008410035dc805608019db0ec8a880900a39d8000a1107b40014,
  0x80038b055710803c09c6a6b0000188006080035f004c14800e23d85000340802add002e088032080330700fcd4808a01e710006c080f28100011880187aaab8009603fd0c004e0801a6900206080d20807d6300032c803004fe34001808088ed0042ac80c40440ac000c08002774401fc803c03a20c011623d63802e6939774001a202288002ed20abc001e080b8f70001b0804e08003f5007fa4802a08040db00a02080441035f8009c02bb2000d2080147502b97c82f20805fd500aba8812c0a4e8001220800be100502c801008012d1005694801a08001cf0800281062c09001e04d4dc001c102bdc002608059b3000758802235a2340042080f637000d20800e0807c8100476c800a080029508002c503ef71000638ac84009601e61800089fd68800ac0800647080065500285100e0ce18b0021c5c1c0801ae0800b6f2570dc80bc08029e90017b48084080064d0034248060,
  0x1d903000240930945000028801c08000e5080050b0154b1000e08035bf042f748034080d315005b8c80d80807d39001fa4800808001254d9bdc807017a78c003c08002cf080031d01aacd006e05df980052027b94042e080303b083c38807e1a05e4006008059e3004bac8042037d98000c08010c900422080240f6ad8006a14daec006808074e7001f94805e16039800b608003c7005d7c808a080387d051da880d8080b8cd000c888054b523a000ca04c0bc006e0975bb3000010800424d5a8000c08105d9001590801408000610a836880180816d33000188803a0803d79000d1480320808215000d60802a08002b30077cc80040800527006c9c80d40992b4000404c584001208008f938b0b080a240f1040018822f54007e153480003c08111d30000d882700800455029328820c02351004a2450fb40014066d4c000a02bad0001a21d12400103b0a240066,
  0xc0e6e000880800907b296508042080ae6b002e2c807808001cf080062300fce50096081000700069081520a58e403300804643008314812a0e06e8001208130af0001a48018080ad0500294c8042080002f08000711af401000e864b2c006a0806511003b10809832dfa0001008010510024c080060801ee30032f481200802b3101c91480420803e0f009570811c086c8e100003880ac08006f7005ee08014074848005808021a1010488803e080955700302c80066a2200005a08014d530c08c80281da5c4004a9d3408003614502400840800eed00a58c80a0080016102063480260dc46800be0db83401c401d59c032208005ad3fe9a083d20803bb900074480020800b5d2323a8800c0802ea300dd2080402848e000360803be301f1ac800808005171d6b7c80120d33c000240800f0d00d8f8801c0800c617413c0804e0824e11000c6c80080801e6d00160c80040801f1b0029c4809e82aff000663ee24c002a,
  0x80040900d6e080188ff7300006081c71b0000e4802c0800cf1003934803a08009f53a4328819e04728c0254086f1ed0001f483fa0800bfb03c0c0803608e197300002480aa135f80001c080052f2007d88014080017508001b700c6210090037d00000608018ad00466480040ac7640050165f2c001e395f9000300800acf005f908088080078b0a45208024051168011c049360000a080150b1a80a4805a080078d48f1c880500801a511fcd98802e08010e7016d94801208007450193c8805a082aef30000cc806e03785800e458f2a000848c2078037c08023bf00a9e081dc08000a3023438804e08034c901f0e4804608044ab005400802c08179db00141880520800125446e448038085f8cd00008c80340290340030d36044004a082635f0000f8803c6439c0001001e1e0002c080042500aa688064087e66b000180803608037450095f480ce0be7c800a00800df309c7f88024080005908002870608110008,
  0x184368003e01fc4c002a082d1800040804fa502718080b00800493032de0807c17134801143fea00000808018b9010ab0808a3f337400160804a7d004c508014080227f001a38800601a5b4001608203e700087080020801f0f0036a4803c0806c550035cc8024c36dac00a60805227003540800e0bf3c3500000480720a31c0003a0299dc003e0804831015790804808002c52110c080d08afc6001a6912a3c01e012d1fc004c08001d32380d4801e08000fb0b1e40801e05d69c001e0801e6d0191b8802001d9a80084080042d284080824a08111e5002f1c81e209d8e9b00000880480846880006075a1c001608000f10800139010561002408ea7f30000188002080010d080f5c80480807db7000464803c080065b879acc80520726d800069c06e400a20800ad9388ab8804408000610668f0816cc2bba8002c0dfb20001e0805f47000cac80520807b9b0007808030,
  0x801025108fe4807a12593000540fd32800b210940400980a4c9c000608001af0bb7388028a5d1880054520950000e21a7cc000a0fb100002008000b301cfc0802802b2f0006601e09c000c0893a970000fc81b8080766f0049f4802e954840004a02bf9c0378080047f13730c832808936400a429943401b44866240030af6a64002a0bcef8004a4a407c000a0242a00054080063d016ba88014025250000c636028003008013ff0037a8800a01effc000e080b8130001d8808a08064a30002e4800a08004e124b1c0801206b064001e0eda200066042dec009e893ee8009019e59801142297900036047a34004602d64800440800679cf8d7080dc08004a901786881020ded2c011008033cb000d0c807609b9e5d00001884aa0800a6110c5e4800c0c61bc0042,
  0x815659000dd0801c080375d016728805008029bf00aad8806608003770b74f4800a08000d305530880546aeed000020810753000e9c803c0802f830380a4804e08008bf0153b8804c1c8ba00050036800009cc10ef8001697473c0024080f3d1001aac80840a32b40002362eb8004c08019a916b870800c080040f0ef808800e080619d0063d480420804717006a18803403f45000a80800d55024540857201d56c010c0800f0b06681c82308db28400242cb43c001e080085903de2080820800eb95abf1c802a080011b08002d7054ee900320800dd3005e9c8036491918002408000ef01469080280b982000621c421c000a08015cd054738800208092cb00f1cc80be080044f213a68805c052ed0004c08013d9057ee8801e080031d030ce4802a03ec88069e055f7c003a08000ad08001611583e9005608001f3009c1c802a0800ab5023ac8800c0843c870000e08076080037104644c804408071630070348064,
  0x815401000124802e0802e0108ef08800e08f0f8f00001c8022080125f01cc68803e08033b9004eac80760353a0001408064430014f8805a2554b400cc020e24003a0b56f80002203c74000c08000710f9104805a241df800c40aabe000780800bc3002fd0812641c61c004a15005000600800e09002c3081c208001a308001f700b56500ba0800d210138f8800408023d500bcd080180f22e00392080213500228480c4080fcb500015c804a24aa2000ee0801a7d086394800e0802c170025d8800a0800e21003aa480180241a40140118d8c004208007ed0062e08042080c69100024480040809a2500ca748060b3eb9c001448a60c002a080628d001438800c0805b2b01804080105de3a000f8086b9000040b61780080080015b1862f8807c080107b029f10801e08059b300ee4480360425e8009c0d26f0019ab8b73401bc07ff34043e0895a67000038803c,
  0x2fc93800c60800f170321f4804e0801e2f005090802839efa000180800859030f90802a080001314493cc026082cb3300013081de2e44240012080094f3936f0801808009a30183c0806e080067f5951bc81d2082c68f00054080420800f4d00eea48006082396b0000f080780800047843b40807a080006b0408ac826e0813c25002cd080ec086db9d000028804e9ff19c00700800425024144800c080127d291e4c80ce08134290003c880062bf06c007e08024430006e080ee114f0c001e9766f8001a115a5c00420800281011e90808e080008b080013901c6bd0048080001f0800115110cf5003008019c701392c804e26b6c80072081d92300183c80ba027330002c0804ded0190b880300800f7f37cc7881a408f687500001080301283b0064c0808cb1008dd88002c90314002e0800833066af88018080088300367880369be74c000c080397901dc7c80200cb7c4004608620090001f8800208005e709aacc803a0812f17003b40803e,
  0xd7274000c09f98400664397a0000636c9fc003265d9d0009604430c005e0800751041a1880ec0801421016c9080220b2cd400203afc0c0024080de5b003b9c839a6f759000d208016ed1a5974808c062894001001c5cc00380800c7303124c80040801337011484800608002ef085170804a0800b2301405c81ae0801645068ca0808c038cd8000675e5ac0010080d18100030c8030080fd0d00081c8084284f4c00da51fe80000a058c5c0078080017f00b42480fe0803029049580808a086d1a100008c80ac081b2ed000e0481a60b0ea800302fee68000634ea84004c18c69c031a45ceb001960805dfd0003e4808a055cb000060815c8b0009548024283b540030083c6a70002c4802a5d70380032081612700037c801e2a21680028030c1800fe08d7cc004012f3fc00560800f0d0042b080cc,
  0x80006d33e4a8803608008233e5d1c80061973d0004a0803cbf000734802402045c00760800e7103553880620803659004024805203fcc00014565ac801b6232c4c00fc085d74048608009e34627d88184080eb3f00042080240802501000f18802c080267b0029808046019f44009c819f3c007e074f40003008003d100e0a0802c0c29180012a6dd1c008e2c6658000808043570009888028cc4278005a07991400860806d2b001d7880120894ff100001c807008009ad7cc7f4825208002ab03e700800e196844002e256ab8000208008f9007904802208112a9001ec0809c0320280050051ec800ee080be79001b0c81287be624046608003fb027ab080c808000b5a7dfa0805408321f10002d8801e080031d020d2c806a086628002625dedc002a3481b80034c976e00032080150b000b8c803a080015d2957e8804a08014750060ac80b8,
  0x977031000018800608029750308c480d20800c07007638801e0a0d94028e08234b900018081b09b172001c208079af0013ec83ea08000c50286988026140b7c00180807d4d009064800408a206b000084803e08003b90e90488084040f40000a0801b2f07572c8014080616f00eb9c800c029624001c084fe9500008480061d96b8001423d4000048da7230003a0309cc002a1017d8002030e6f8002486f6600006081c9c900014c805a0224e000120805c7d00dd1480661336100096b6b59404fe08029d70042f8838e080051b2d381c80260800e950239608040080034700fea080180800edb06dcb080740a7c480006082b8530008fc800c08db08500002c800a058d70002a080518f003384801801d88c0084d1dd140036080820700199880b4080131900171080242c80080032080036d01b72480763bf0e8004a08010210049b480420802359003a00804c,
  0x99d78800d2081214300024c800608001b7008c2880200806c97005458800a0a7afc00140dcdec01e0a0889c001c080f04300012c801e084d1d1000168803204af74002a2b1f2000242a2e880046020b44004208032b70014e8809008008c321d578801a024ca4007e3c7dc8000a080005348e61c801408139c90004248052083a8e30001088098080025f01c3a8801e656c84002208006a3801378805a1c5fe4008c080b2c70065e4816008086c3001af4868014743c00580800641004e9c80321f2fb8001c080e35f005550804a04bb44002208018350009a8803c059e80007a0e374c001e0814263001130801e082607d00008c809a08002950ab1e0800e08f65c000a8b6ef0003e080005307c984804e163f1800420800b1550a69480400803217019b2480f20807dbd00aeb08030080f709000530800608014d50039f480046bd0840054080f8210005c48006,
  0x800d1303348c80307af22c001e065dc000d8080560f0008108054027b580002080092fa2ae2c80760800b9b0082688024143f10003c080109104b9188038080028d06aa18805408001910439608010aca5800008200000d4c381080060800bfb001a84807e03a228007c1ab47000060802359040f748012058440002008008711d330080d20801d8702c7048028080036d010c5c824208000b50800443037d690228060ce8027a3e8f4400180800c731762ec80c80803c8500362c801808121f70003dc803cdb449c002e13878000540800565bc91a8823cb23160006c045938000a08000c1080051102886d0014082b47500025c801c080006702bd7c8012081683d0010b0803c3e77080020080014b08002b3025419000c084eeb30002e08016080bdbb00710480183000003d4be3481260386e800565f4e7400286be2cc01be08001b703e20080c61b178400f008021f1000cec81aa2ffa4002a4,
  0x8008293429d081fe080031300569c802e62ed28005c703420007602ca9c00303f32040042b3bd100128080150b033f4080185a973000040800161175338803c080785900b43080ae080046909246c80420815ddb00021080540292c80038276748009008170e100141880060805d6d00415c801002bdac00f6080a6250001e081a6080413b00108480960800d6902a33883960801421001e8c81a40ca33c001c1fcf2c006e03f1a0016c069138001e08000c505121c800237b20800041cd9400084156198000e080a5850003f481a808009890081cc80501c718c00280807e29006024801401c9dc002205ad50002a6f20dc0074081d111000cbc800a2800003080004f7202e1000c04e558001202c31c000e080071f1d7028805a118a0c008a1c280005bc0801f390b89988054080010f080017f1b01e1001a99ce74001808952ff00002c8010,
  0x80d7a10015c0800e1e5944002a081cac3000b50802e080033535aad480260a9fe51000008802a0801d7b000e748052074b500044080e1ad001388803c0800b93004d30809a10f10400a4081d5810001fc83c009425c02fa08016390a3ac08018080149900ba508010080006da0f5f0808a5f6274005a08009550400c8805408d600000834715000043de0d800240800b2d083d6080960800c0b021e94800c08021c1000f9c803e080366b0297e0802208185ef0000e480c22e53f800d00800d2b00ba18802c02186000046be09800027f261400a80a8fc4004614515800360852273000324803025c5240050080a69900a74480400800185023e8c805408001d3022644800650263800500802f750016d8809c080154106d4c0805e0d08b40230089131500001c805808079cf0018cc8014080120d040dcc80ca0c4a5800503a15b8014a133694005a08001fd0c33d080f0,
  0x800cc70033d080600801297063df080040468a8006608003f100693c80d208003d70061f882a208031a9000584809a207360001e7f45d400140808fc9000a4c8018080823100023c80ba1be4f800360502f400c40ab6fc01d0c55f0c00060801e0107836880060801a870032ec8076080156b0ab600801208003e505b28480aa0cbbd800be08000c708001df02108501ca03804800240802b6d005630803a34c4c4002621f07000160800a3d002c64805a0802f0b000f90818c120918007e08002870186fc80b40800083068f0480620800e1d5928d0800c026d88002815bbf8002c080c4eb0008908006021f9400361bf66801300235680318b1787800540602a0005c065c98002a01c2f40010341ff4000204c9f00054163fb80148080003d06ade881f208010210167c480c608ff11f000018803c080acf9002310809208558cb0002b480d6,
  0x80046309a098803608016150101c4804e01f3b00102080017500f6b481682c2014002008003a9122884805e082c5210001808030080085f21306081b0080022d0093c0801a089640700008c80460800d2106900081fe083d0010000b4803e06fcf8000c080019908001df072911004c0860781000078808a08014210d56cc803e0801a7d0390f88018080157f002218800a0804f63002c34801a49c370003c0812ea7000118805e0801d75000f84811c080017f00ba44803608140530036c8829a08a22cf00007c80280807dd50040148006080017f054cd8814403cc60008c03e108010008010fd00bb6882c60803623025f9c804c26864400082c6594006a3f48c00008080088301a470804c081122700013880740a3280b0000108054046ec80006798dcc001c08080030012e48002080290502d5c080100dbf6000120a1277700000c80480805047006b1c8012082e9c900010880180f87d8005c08015050485e08036029d3400d2,
  0x8265a800c806e008035e0802b6f00603c8030080411500041480380830cad000094817e080ada500348080120829da30006b4803608012470184508020080162506389080120a325c001e080975b007870800c0eca2800c606859400460800095019260805c450bf800065b4f8c007c080028108005bf00743500680803e57003664807802a1f4009a0800af100297080b644afec00580800a992a6954802a08024f7066600826a6df7ac029008004a96bbef4802e08001c900d590810208000f15560d4815e023e3001e00800407518d10804808006ad07b260807871aa100006080dc930006f4801601f968007a0801ec70013548004080812f0009fc803e080049d06a400801608005cb059b74801208001a306bdf08018084644d000480805408077f3000d688050073a38000a0801f4b02184c800c04329c000c13eaec001a2738c0027c0800bcb003ba880280801fff032d18805a2919240036,
  0x8069830004c080100a632000385872d0003408005a77a2608803c27e490003c63be6800c601a0f4005a080047f008598804a94c9dc015c080037702569c80480803ee70013e48040080070984708c802408069970040d4801e797418001801ed08001e25a4fc0036080010d129d20809e02c7f4000a08001f30278d0804e08001c9080035501bdbd009601d6e80066080034703000c802021fb5c0046080005307cc5082f608001af008ffc809a080af5d00baf0814008df100030225070001c08003c7005d48c02a081d6f3000144800802d8fc00a016dfdc008c0801525006f7c808a0d3b2800101fd98800960800c73001dac80601b9054002c5ec2f4001c01a394001a767eb800040800a4957be50804e08003df008994800e0802b3f00b918815c395020001c08001d308002ef017a49024208cb92f00001c811801cefc0018080079f003c548096,
  0x8009f50283908028536a000012ae804c000208000b503db9880d008001c908001d30800b9000c0800025080055107c8610060042ea000540801c1301228880240825caf0002d0803608035c306aac480420800ffb01068080c008c4000042080492b037c8c80b606cbb000f408010c1002a18817c0800455015070836408168110001f8803c136a1000381d70800034dc44480068b42f18005421db2000364a07ec0088080015d12d13481a601a6a800460801bef000b048026048e00002e546984001a080634301dab080180802d49034fc0806c0805da3000db8813e080f07100152c803a080044301375880480801d99037488805a0800053068cf4808a11c5e000fc08003013132d8802a025a040020afe9f40060080062b0124e481749af57c04ce08002d700f83080dec7b10c001c08c67d9000024801208003590188588050082facd0007588004081b4d9000210805a08002ef00c414800e,
  0x302430001808003053c95a0800205e18c00120800fef0b7cb880641f7370000608049df00ad0480560e0d58009a0800067b40f54805a080051b006ff0803c0250c800966e34fc00260800481004b2080be08001eb00df44801208001cf05be008048c56cd001860801a2f029a6c800608028bb06a6c88714dd7ed000080846b43000220800408011a7002c5880080805c1d001478800a080ded70001a4806c1352ac00900801b250330b4809608009e31fc1d0801408002231cae2880525127e4001e080c77f0002b88024080293f04c68080140805cc9011c38801608106930002348026080017f1604e0800c028a3800061b0fa4014a987008000c080010701789080a208017c902ff24802a0800b930044688030080b2690044388280080715f0019f8803e063dcc01f20ba59800a80819e230002a8812c035ed002bc08000470800049048a090002080f0d300034c801234b070008408196970000e8800c,
  0x80064db715488008080089f003ef8800a08000656f8b14800e89c3180022083306500018c801408000590a992480040810b4002a080026500ffc0801a0805aa3026ee482be08005153bd91083a808003371cf6c0804c083e1a10001c881ca576134002e0804d41004b488054534cf00008036b00000a0801ab102f6ac8012080085d129a68802008001010368f8805208027730d4acc8104080fb8f0001848034085cda900017480140807ef70029848022058068005c08003fb080040f0165d100040802db50016388090043a88008408006fb04f560800c103c98000208a74190000348004bfec5c001803593400120801c990170e8801e226a64000e026450015c10000b30b1158837208176d50000ac82400813d93000e9c816808079ab0002bc801e02e2e8000408032c90533a080081590d00060086ef000160804f81002094800c028044000c0800c310302948018c92e5c005a08000a308004a3018ff10060,
  0x6e066400020bf25800100803085020b98801e0318e4000c080d195000f0c801e0f83580002132f74002808001330a5e04803034749c007e080b7f50006d880840812f790005a08044080405d001d188028080155f001908800c35d9f0005a0800e7502ae7c80360800053080006b325a11009c081f29b0002588048d17e580056026e34037cc6e01c007a0805b1f00053080a0081386b000330801a4745a4002e080025115bbe0817a0805dd301ea7480bc0800a311a1c4c818008367e70000bc80460bd8b8005a0d5a740018082075300009c803e2b77580028080032b005e38804a054914002807a40c00e008024f50039c4814ebb4898003e080e14300013c80600807b350003d4802808ac63300003c80206c714401b6c0b0c0029e080132d004e8480262173d8008e080150b03cec480e4043cd400b4080059901e53481fa080f2f9001b28801c08001a50138c0803c,
  0x8042550022408052082d34100035480260f16700006a9fa5400100809631007ac4803208001b10104c08004081d50f0000d880600804dc90364f8803808001d30096c8804608001610526d480200338a40006080d483000a70800c08033a10004888030067af8005208002770411cc801802d2c401a02734f404fe086bde30000b880ba9ef77c00a808040b70581bc8012408bc00040067a4000240636780018a9036800240800805004b00804802fcd00030038c700168080002b08002f51539c100c20801e4d000a248006080521500bb3080400806c830008d0800e07b86c002808002839168e4801e088d98f0001088036080fdb700036c802a080281f0058c88006080048102079c804a080da1d00404880c41f17600012080546d0014f480061c8750004408105190002d8803008027af0255f8858208140db002c2481680939f5100001481203ee244003609b288004c0326d00072,
  0x8003d10073f080180850075000200806a2768ac0078080057701f02c808c0800283012f5c8046081e1f30012488266c4e5fc0022080238f100d5886120804d9500081c801208003ad080063d005dc10014080079f995318801cccaf200002b0bdb40022132678000808003b900ccf880a608012c100c2dc804808015b5004d1c800208028db000a88806681f964001808000718d3ba4801009104400440801b730085b4801c14742c0048085401300033c807e080189d07d4c0801a0800949046cfc802401e424000a080076d56ef508018080175d17bc80802c62bd18001008008cb009a0881340801ce10196a080fa0801a890f9aa4839808bb41700001c82080800511154af48128080004308000f1374fbd00360336500016080010f01182c80540802353000c84803e0803325002c60803c08010c900fde880040cafe0001e3feff4000867e2cc001c080074f010dc4804e0802fe7010bc0802041bb80003a08040a90004a48266,
  0xbd1f640028034d640002080589700077081e03386b000be0802c7708a32480ba074dc0017414011800320cb264001e2a50a8001c080026b080031303a5010084675d68002c08007610092208006c70f2400760801d8900856880481c0ea80012a4b59c000e0fb458001e0ccb745000004800c08001a5022da480a607e97800fe08032ed00058480600813f2b00053c802a0800d3f4d64c8800c1a8e5003ac080b5870036a8810e080cdd300042c820649687002e00800a850af770802c08009591bb608810c08009771a9fa08084b279b8003208146e900037c801c1407e4002c02543c00040800dc9034bb4803c080058100a854802008004bd7a3b04800a1846b00012080090700735c800608004cf0055e080082f2c300024509b88002a01bbd400540840e1d000224803a080136d01d7d8803e4c6d6c003c080073701c51c805a08027c50049308060,
  0x2ae198004e080c7750091548006080055705e7b0800caf9a38000c08001c906f4c0803c7935b801540902a001920801639008f4c802c08003fd00eb1c800c09ad70d0000148052084bca10000a880141256c0002a0800e570025b48006021f2000160800b47019e0c8020080230b043d2c80900e3eac00360841ff90001e880061715840048080e76100233c810ec652f0028c2a5d4800a20afee40090080023902e0bc804a16f220000a08057a900d92c800c080006d034074801808004a30135fc80c8080457d01c24c802a0805293013f60818a72558c0114080016703690c8170040c64000c08002d700664480484db954003c40fb4400241372dc003c14e9e4002808012972cdaec8024080076d00bebc804a0800d130afa48806401d250006008004ff01ca108146ab58c402e20276e0009a0ecae4007e195510006608107b7000f3c8050,
  0x153000003ea32afc0028080001d1d826c8012137eb000380804625015a608178b8de50008c01d8e8006a6d5c54008408007459edbf4805c14c5ac02b00801f0f00497480801db33400300806e7500457c814208003fb0f0b408030080071f03e16080e05aaae0012c084081d00006880b408038e100a160806a08002e7368214807a0815f530013d882bc58b06000086760d000640379f8001a080037306c004801008013570bf34c804806c024007e3a50780006080349d00a944800e08007cd024ec0801602bc14003e080c3e3000548801c089b2000860800a130039ec80ae0c58d800d605f61c016e25c770038a023454006013a8bc004a5e3e980022051a5c0036055158000c0802ba502d6c0800e08021f50026cc808e0440e802ee080062f00b16c80120800abd097cf8801e0b54ac000e0be310000c,
  0x800049623e208020080312709466080540b23f5100000880ee0804f07000e9481a6199210005a08068e100164c8010059ed4001e66990000360801139000f6c802605d298004808332290000e883580800c0b01f608809018718800080810bb3000718806408008cb01665080300593d000543cd3c8003c34a250002c349e88002e08233770003e4803c080016f01c4ac8044080ae13000194802a08007d3098728823a0803dc100605c824007646c018608027530ef998803a05f8a4003c0800a2100dd34801808018350137ac804208000ad015d088024080018d080023b0385210006035fac003697d95800fe49621c0244abd97400180e1bac0014080191500176c804c0803f59006b7c801e0800305444888802008003b9a8b0d8800a08008ad001be4804a0800e7d06ded08030083a3d3000650800a0819ee50001bc8024080b80f00545480187976940066c72378003c08000bf10bf608030,
  0x1563e8002202f154000e0a9aab50000088028080af9f00ac68802a0b3f1c0062022310000c0800be9015ff8801e05621c00101e0474008c32ddf40180028864011211b74001b23ec554006008004fd00433c808e70b480000c075b28005c0579d00078080010f019ac0804608037f7000c848036051318001e03c0fc008c53fc84000c0800b2313e4e480169fe310006c7320a800a407a0f00064080015d080016105959901b80d2bf8006a1a4a8c007201d820021008024d9002400800c08003d101ecd8801e0a15d40078080886700084c80260802eb10007f0803c08035d50134688012d492fc005e080026b029aa880bc05a6200088080045d006ab0802008011a500aff08018128620012c0804c5700182880760805449006e1c80143d922c00480aa66c01d404d62c001c0e57f40012,
  0xaad8c005e080528100cdb0815e08013af001b14823a080143b00e8a082c408003970afc58801205650c0016081165f00151880782fc9e8000e080254300961c801c082510900006c807e08037c9000b888188080072705e53880940894a3300009080180803edb000ae0802a542b2c00cc2a3894006802476c00c4072f6c000c08001b100af8c8012080c8e70013e0800c0800a6341d318800e08095390007cc8028081c7fb0000fc800e08039a700ce8080820836359000264801a33df48002e0809bbd00f834803c07e93c000e0800cf7056c38806c0835ee500008080580800097086d3080a46f20c8002e910f14001e0d89f000440801f4904c9b880ca083f0c100003c815208002ab00d370800cab1eb800ac6551400020081e29b00008081846dc81801860a54e7f00000c81820305c8000404c2600042080175d06e3c48020080835700404c82f20805053005b38805a08052150005ac80e6,
  0xce158004808013bb119578801208003ad00d3548046342c18003208061c7015a0480220833d450001208012080006b07086c806e6001a0001008047cb040f8080063c7fa4010201af10006e08c163700002c806c03db94000c23026401060803d7b0005e880a4a5ab5002fa25f15c001c081c46f0001d4804829f70c003658c81800421e1b6c004e0de8e800183a4dd8004e91010402a6051ed0018208065ff0186ac800608002e30e25e0802a4fa314003a0800757548c88800e0802bf307807c804002445c00780807439002004810a04bf880028080539f002fb8801e6950ac007e08000c70293108054080045d007f6880360b6b2c0002084629b0000c8803607f55c0094aab61401d60800d7902bc188210080017f0395f880640803cf70004b0803608019a300321c801a08039e5002990805e082d7ab0005c480900804e8b0378e48014,
  0x80036d08008bd005b690030095e67100001880180801d1b002a78802a08003f5cbf18480440800551080065b00322d0010080281f0059dc80200800295011fbc80162e1f70007a080ac61004924827c3ab66400a2080e61100382081020801c991383dc80640801ec5070e54811058d94400a802220400165e63c8002a16b0cc001a082a605000cd080121bc29c002808019ed00ee8c801e08005110c9c00804820319000ea080918500078c80300805e1b001bfc802a083d1e70002e8804a25b334000a080260f00144080ba0fb1240042080002908001f31e29b900da08000d37355e480700232bc005a55d700000e968bac002e0802d1d00b1a880802abd08004c308d90006c080061106505880c60811c7700021c84ec0894b2f0000b4800e068c78001c0bffa00002080a1e300a86480942de64c0006080006703c108803e0800fad00b75c80480800e1d0cd40c802408008e9c2a4dc804208014e338071083e4,
  0x800ac1898f2880ac1ccb00030808019c700c91080220800427050ebc8044080c24d00049c802208067df01926080240a48080014080118100ca30800a0800d850b6454802ca00a740060080676f000b2c80580800509009f54802c4cab9c006c0285dc000a08000c51001d0800808001910211408024084f98004cd8a86000020824827000584802a080ed5b00053880040e0d0000840800053080013321d15900f20800f3102d83c836c0800a3d0035b480b8110b7403c80564640054186e5c00280a113a500000c8074080013d080026500e11500280b7174004807802400060581d00066ab01bc0012080dca9000180803608018f508265c80383a6a6c00100540b4003208014751bdde080060cf65c0022025590005a0802f7505973c8024080160900a17c803037dd2400784c61dc002a08007510629d0802c2f19b80042bfa4dc001ebed6380028,
  0x2d606c002a0800049077cb88050080813b0030988016197b8c007808013870031bc8038080048138e35482980800bcb8ce02c8134080019105d6c4800ac99c30000847a08000b8081a0fb000330801a100003d0904cc8006081bff70010f0800a13848c000805045c001010fb9c00ba0802eb7001818806c77ab400032080686900bf5c80be0c55e003d4b30a0801b449095003620801c330012ec80060b15800012081bec003c080035f107c748036020c98002e2f14d400180800af38441ac80140801079058bac803a08010212adf5080084f1cc00028080013908001b100c811000e0c865c00a609d6c7d00001880320e0dd4000c0801a17059a4c801e9daf30005e080060d01356c801e07e858001e0832e3100006c804e080014b392400801208014d5048e04808608020a107e170802e49839c00841208c4030c1805ac01be080154302414880c0,
  0x8026b3013b24807a0801d7b001c608058087962d00003080240872b1b0000a88050080064900e61880040800683614a00803c06b2f8002a0801aab056094801a08033070041008018100006d068f50800608004432c4fac808a0814615000170800408002ab0c7fc884a4792de0036e1e236c002a080769f0043d08036165b6c000408080db00bc6480baa13d48003208097510056bc8006088120f000028801216f7fc005a0fe000000a08017c91d849480360804a6b021a80801404f7c8001056e5a8002c18022000b408e83db000058811e0804d2700848480425a19f80032091163100001c80825074500072ae3114003c08023030d676480b6c18428002208016cf02453480602a92ac01880d9de4002a855be0003605b3f4005208001af3d9f50801801ef6004b837d3f0002401e9e8000c080006508001399371f1003a080012531e384800e0aa48000e2,
  0x800ae719ee28802407dcd0021e08002bd08005930057a50444171d0400040d7db4003e156e68000a080161903ab9c8062080041b00a270806a080317f0014f480260819d270006d0806c0803347017cc88052080025772b664801e08018c1003558809c01a940002a08006d900396c8050080017b009b8c812c0bc32c000a0800dd50010e0801e08022e5010194802608010250dc2c8806434f41000020800eed0010f4800a080010f1016e8803c08000111d538080300805dc700dfe0805a08008dd347304805a041448015608005cb313b8480da0a3940100000880841d957001ce02fd7c03760809319003a68814c376630006c080227f01590880de0a1c0c000a4a6e38000e136afc001e080c5a10035b0801c08082930062888008c3ab6800220518dc004208011c332f0a080480800c114414b0801e1d78dc005c29ac140064080031d31053c809e206ca8002806de18005a,
  0x870fc00300f16ec00780803f9100402c803208032ed00d5b8801008002a502d5e8802c080a9390002e0811e0486cc004a08004451a2630802e080010108002ab03657d0006080008b2b2318804e0806e3b00363c80322cced800460812521000174802a080044f01c608804a0ff1340004080050b02384480301005cc00120853deb0002e881740800bb900744080780801a7d014370803e080061f00af248120080016701e71c810cb9130c00f614c79000141490480096080550701c36c819e071c8001d2080034705d204809c02b76400260801fff002578802a0ac3dc01985dbef4004660bce80038080501b003b48802215b43c00324c915001a80800709247da0808c09ad48001c100002b1794908054080044501a1788008030ab8005219d34c001208001850b241080b67378e400120802f6f000680804e080005905684cc036594f68004c08042070049208054,
  0x81263b003a14800619b768000602e6bc00080270d4004208003b911075880463d404c00863036b000720810f79000cd4802e081f8590001b0801808013af3eb44080601f5480002c02a95800be711504006e08000ef08001d302d591013e17c3fc01c608008dd002ad882b8080026b9e158880c80807f33000d48800c08891000301290d000120801525000bb480480800191138ddc807c080391d001fd48042039c600086080229100079c8042080312100f73081bc992048004c022380004e20b35c0072137a00000c676ea8000608001b721503480a408a2ef30000bc804c0808a8500855c80181611fc009c01be0400120ccf90002a08008a500b0f4807a080fbe3004aa880c60a48e4018a1fada80176087e56900007c826408127a9002f4480700815eb3000714800277f8f0005403f50800960800b510071ec806a0813613002928801e,
  0x8019fd004b78808a0824f2f000114800e08010a3363ea8801013c1b800020807633003e4480185611dc001c78b99402be19455000181aac000066080079f002274806208020ab0027d082c80801087005fa0806e08014b1054254801e0801ad705fac8804016aad800063576cc002c49b9a4002216e66000fc080747b00d18880a4080b44900092080fa0804bbf00303c803808015410a1c5c803a1eebf800c8080258d00fad880960479cc00e21d75580014c5dc20004c08c5c7d0000788048338508001a080348b01235c80421e6a0000a62e988400800800a8b0228148022080119b028d1080f03bc97001040804c330171e881fc080011b01923080c63fe31c01be080f0f100023880180ba6380042297c9400a88a1244001e0b3bd77000008804c080058f007fb0802a02475c001808006a102133c8080080112701a08482d601a0800046,
  0x29f914004e080a2310034e8800603188c002e0802c0f004830802a080d4830010148006385a700024080026b1c0ff8806008092870007f880200803cf7008dc8802408020270677608010080002b08001a53c540100120803ee100e7e480f008005fb6a611c82d81442a400721c2ce8006a08157d30004ec80b608012710023a880b46ebac0002a08016e1006ba48004180e4c001e08032f907f9c88014080f44b000d00808e0b241c000808057a90004e4802a08001f7011a8080280200d00014252bc802e6055efc02a00800d8b14739c802c3f5e7c002208002a1008e20801a1b92a40004080015d024bf4800c57c6cc00060801c8104bf008048aa2bf0028a080215b0023448042080233300210880480f872800940d3b60001e080011501b444801a0804a81003f108076080d48d00075c80420803bf50321c0804a0841423000044812008000d30a26ac804e1091b00016080f0e3002544801e,
  0x4f41740036025cf004780800071080022d028201001a1cb56c00120806b0500096880280807b3b00aea880200824a5100009880180803bad00c3988070027b2800541eeca0001208011a700215480201c577c007836788c0036bb0de0001e080a00100028480d60808c890004c88002bd82e40046a577e800260800ed100118480421aaf88000408a9aad000090800208005d105a57480785705fc000408001df801cfc807404f8f4002e1d0970000e072fac00180371b4006a0801e2502e050805a08034d300f7ec8042089232100007880e0893918001e0800f25004a84800a080120d008298809621234c000608000f100fa5080180801fd30147c08008b4e630002e08000a702d90c8002b88df0004809e44000420800e950039d482be9df6c002700800175080076d00a8a105440800115018018801e081125d000bdc8006086c39b000030800e080f21d0002a48030,
  0x800bc30022d48014080008b224884817a080078d1b46a882c408001cf00b4208010080002908000df2cdd810030197ca00102086654500012c80300800115080060701e1bd00fe080bcab0004c0800c080018500f8f8801001b558003c085d4d30000f0807808004272b70a081100801edd00d30080520830af300044480ec0800883021dcc807c0c12fc000e340330002e081ead3000ad480060802c87010248802a081a5e700009c800c0c1d4c01260801537007d10802a0b9244000e08001fd015aa0801e08fe5bd00002c806a01df100332080035f08009490042dd0052080076d0034f882940801df503eee0804a6a388c00060800305005000800a080253d037c44800808007c30ac0ac8006a18f7000760a030a700000c808a0801369022470821c6bec9800c6080139f000bac80b080738c005a233b58003c1658800004080141b005088804a080279502eb7c80120803c290687408004166f0800304c651800263c02e40258,
  0x803235005738802e30caa4051e08001cd0875808006084f5bb000064803c080042d014bf4800a0800ae524b9b8801e03cdd40036080b14d001d40802c02372800047eace0006c08010f34af538804e03b8740006080577d000420801e080296904d16c800e080b3f9000268801808145630003088006088fdc002808005d501f854801a0800d2b25f4d8803a483ad4005a1e1e600098a30550001c05ba5801f4080026b02633080460800061080013706201d0186142638038c08003d168b820802a08001c129293c8082073f380066081401700312c8024c127bc003e08000e50800125022a69014808006652cc65880308b6d5800d208001257494cc8050c0f89c000608e7f80060025eb800340802b6d040f50808018d2b001446dfbb8001c045b70006e035344000cd39ccc006406be44003008017b91fd2d481be0802063109cd88036080007f0311e48064,
  0x82cc15000060805605b514005a1c9b8000762c4bdc0026080229d000b688012080680900073c80160802737048be880fc080005306d800804e08e2e8900003c80a438e9f4003c35f2fc004c08008f90044ac80780ab6e40072080a05b00544880444456d006340806839002d78804808181f90004f880629dc3e4001208007b51223f080040e974802ea0801fbb01ca748006081001b000248804e0802c0f0089fc8094080c55100012c801408002090f7364801e08022bd10dec0802233396c00968f6a90001e08035510044c480500816f370001e4800403bebc00360801253012600802008019cf0009408022c4407c000e0871e6900002080160803ba500410480780891dab000024801a080120d0072108048081c44100008080e80802e6f000d50800e01d83c00840808fd5000e748310080063d004ee4803632d60000927fde0c0082166cf8001808003ad01519880b4bfcf400014,
  0x3cacdc00360452d8001008004eb003798802a28b84c006c1da57c0020080413f0127b480400803067003a1480185ccdcc0020d7c86401ae0800d2b2c466080260801d3f005ac4809a0800b5d1e5d6080e628745c0052a70e5000cc08095ad0009a8828a081d8270001fc81d2084351d0002a0807e080052f5ce4dc803e09a82800160800e0906d53c801857591c003c080061f002d9c800608002a5017c88800801dae8001e080bd71009db4804e08024af001ae08040708a200050c1a600003a0801ee30063cc8024080113900237c8002080006b08001510599c1004e080d4c500014c802a08028df006590805a08005813fba4c803c08207550008fc81240800469a2690c85d239c92800a6082987300018c800203464800289bb60800446b27f000420d4c5400044853ac00240f6aec00181799340006021600007e2ab73c00024313000010,
  0x8000d308002ab0454e9017208058a3000ce480a207b33000421f0974008c3e47e400460fce88029a084aed3000054835a080139d001620803008001f300b40080800583000064033258004208004c700ed548008080035b065d2c802a0801d630537d080180a3220003408002b3414a388012083931f00044480380802303006334804226b7e000220800c6d0cb7e480440802cb700e5948010080644300036c80980803ffd00178480e402d77c00ea0859ce100003882280ac6180022046344000c08174f7001194802a080b32700193881500caba8002a057c9c0048089e1400b4047a6c00120811c71000348813403a99000640800a312ae95882cc10ba90003612688c004003fef4003033183c002689b80800240802a6d002e7080180800d81002500805e587cf40056053d98000c08333c1000280801207efec00284f9ecc0014,
  0x803f3b000a10800a08235cf0007ec8020273d54005e08008291aa0c08092080006b080055d04cb05000a0825a470008b8803c11343000181e6de00056080122b0096d4801808020fb00e44c804008657770000cc800262f680000408340ff0001388078080108704eee8810802f29800ec4465a0001e08083ff00023c84780740c40024128304000c0801f9700378c804e20bf68003802a53800240825f8100064080a209b571d00001c809c1424fc008e080055d071a4880140800c0735a70080ea0807aa500381480406a380c01400801c8d003724800c10762400908e3214002e08000ad4e7398c0980dd818001c0800fb500159080800803983002890805e0803b7b0008dc80a8080063d0dc26c81620819c45000c60802c3c76b800360228a400100811f6300081c803c09430bf00000c80020800017226000806666d964001208113570009108012080093581fdc48010080023372147c801a,
  0x2d0cc000eb30368002a1ecbfc000a08009e35f89808018037e3000540f4ea8002008003fd015ec8800c0800a61003cd0805a0805dc101d0cc80b21ab1e802460801e25085bfc8596097480000cb34ab8000408000a308000e902ad210018a53c30003e080127d1c247c8036080392903906880a6080061f00393c801e0800dfd0bab40800e10b2b400181d9b64006c08021b314e754802a01fb2800a038b548000c080e47100057080147a85580024081495d000280803c50697800460866dc003c17f46c002c0803bb70255ac801208033a3004568801c8e28d0001206ce0400d202a348005a082ef5700006c8084080a30900803480aa080a59d0063888108105e08010058b768004e08009230df9a48180081012d0052a482e41ad6d4012a03435002240824d0d0000f8803c317ad000067768cc00120823400078,
  0x800ed102c8f8807a08004ff4d07bc80a20d3480007608002a100c444802a33dbc000361a8cbc002a08008690e80808018080058f0372f0803c01b7f800320800b990018bc804208001f30424f08034100004933e4488164081167d000ac08028080001f0a0350803e51ba940004a0308c0050080804b0014a48012105c0800060800185ae05bc80400800ddb0444cc80bcbc0b4c03960800287454d08806408023c9001dd080de03177c0012051210003e11abfc001c13656c00180801b050025a4821890b92c017e08000350830408048271950000209ac9400b40801543000db48004080003d08000a70c1e0d0048238b24007a08014b7001148804606d3ec001208002a14a8d28807a79be8401ce080f1fd00168881fe0a048c0030087982f00005c801001e93c004a1cf3a8002808033cb0210d8800c0800029080002f1b5101006208162df001b748046080b8d50040508156,
  0x80de830051b8801c065a60006e08022751008448016193ae8001e080556f00657c803c09a344003008238c00b408000590503f480f26f88a80016080078d00e58c80f0080062f005ed484201423ec00180800509002d0c807408c584004c02400c0012080046308004cf004099000201cabc001808015bb0064f480641727dc035408005cb00819c807a21f14000160801cb50026dc80ce046e38003c093d0000180803cb5003170807c09094e100001880240800137854610803c0803275017f58800e0ef504001808a175f00005c801c085643500003c80440800b4702d48480060800139080035500d6010078080c997009730800a085047d0000fc8018261654000e08637e7000110802408079ab0029d883540800b2d17c3c082dad2a62c005c081cebf0004e4802eb8c90800024bca1c002a080b0fb0002e080b2328b9c016a036a18000c080236b000fd080308d8230001c,
  0x8004251c48c8803c08141410000f081ca0833fad00005c80249384bc0088080114501abbc803e0b1278002e0d824c004808004bd4925dcc02a08104b30001c880d836fd98000608021b514009480180800e8f244224803e0801b2f00b0e0821c11d7a8033c08000b502de9080061c5724004627c73800180201a80018031d28003c08012cd0fc480808a08000830b598c80680cacb4002208001d300aa58801e080017b3d7154803e080033b0047e0801c080b2bd0004c8801a08043eb00b3e4807601ca28007e080010700e994800e104530007634137c00660804541000a6880123000005367404803c0228e400e608542f5000050817a08001f30800445017865019668edd0003cdb1698005a08003e56b28fc8012080634302556080300800a315085c0807208004a3104cc481ca727c2800c0894398000408020b1091ec08066bc8cd400020e861000100bf5b0005c,
  0x801b9d0024f080780714c0011a3edc24001a08003014344c880460800eef09441c805007b7b4002808052bb020a6c80327eab08003c08003770f9b00805808000ad2937f080541284d8001a080417b00131c800a080079f107a60802c084c3250002c880340fdc2005d20d522400b20da3e8013e1bebbc008608006a1792730803a080013700c66c806e61eac000a0080028700a680803c087e74f0000a88026080123128021c80340359c40014080051505038c801e080337f0004d0806608001c908002d7011f5d000608004eb07aaf8802a080390104dfb48066081387f000ea8803a0df434001a087bf9b0000708088080099b1ca1c08030080554f004b6080500298c0004e071d7c00040800329080074f0089ad002608005517b6b9080e803d08000f008001cf04b420804e50055c004808066cd000ef4809e5bcbe803d20800ae7013a7480720800e9544a7908096024d9400220800f43276e40800c,
  0x8003a14dec6880ea0aa223f00000c801a3168d0006a1333d4003008031db003bf4805c08686650000f480102549dc006e0275d8000c7948d0001089151000501f8f500090080a53b00629080760810729003b4c82d2080093538a6e080d00804903000b40804e12e1e4009217470000ee25721400620434e00154080055700421881400803cbf01a3d880f0080040994496880d0080a829000cd8800c6a1760000214e424000c0818d5b0018448018080110b0fa12480102513ac00c209845000160ca40400c06a26cc0024080103f00107480020803ff10016a8803a1b650400420800595a6f740803c0802209091f98808a0829e97000dec805c080144501466c824c080dfab000164807608b3e31000078805a08051df0003fc800c088372b000024801201b288002608037c900518c819ebe0880023a080055d008dd481740ab8fc002808032f902e3a48012,
  0x6ce6140034080121d00209480540451d400062faa80005a3372b4002a85e8b8002004d9d80046080230b0516fc8042026fe8006807d5d80040080da7700022885540cff700192732974001ec89e90003a172914000c8f0e5c003c1e561c005a08018b90bb06880ba08023ef0435e48014080016708002ef010f7d001c084520300020480320800d8d00142080100811f0b001740801e080a29100033c80960802273003fa8800e081b205000efc802ea15e60000e0808bfd000be4801004c2b400c2080208903fda0805a951b5c00641a1ec400900806037000f8480206794ec007808024af0020b4840e083989f0000e8800a31782c00240805c090078548024080222502b164801e0801d8900136880240800fef020df08096c8292c015c68fcc4023c0827683000b54800c08006a17aef3c8048080127118a4748010080b609009024804e08079cd015ed0803c,
  0x808e7f001908804208001df065694803608026c30313988032134fcc00120ec920000a83cff400260801337008480807804051003641d9c88034e074fdc00087b3cbc0042080def50001a880160fb1e400260a44e000060830f7d000394802e03b178000c0800a85dc1520800808008a551be908022a6eedc0030086c40f000024805c080392500d4b4806a0556e0001e08001f7032f64809e9e49f800360800f53002dac801208a262b00002880760800ceb14b76482520b89f802a808020e701cc48842a0c58d400380e713400a033a254001a08280d9000140804808056d501b6b0801c08032090125e8800e08004c116d69c803c08f4d410000348012080078b001dc0800c08c0180004080052902ee60800c0499f8006c08080ad003c9080381722400006199ed40028080020b637824803e11e55800a6080f241002fac807a080015115e34880c6,
  0x93240001a080177b0029cc80220800f1700c7f88062dce124017a08005d11b76f0849e21817c023808203810002948018563ff40024080032b2fbd04801e02535000122cbfec0122080023b16caf8806408003f103c480801e08001b160dadc802a0800ec3002c10804e28773c002a08000070800139c5c10100360801f99001c448038737e7c004e0801279016a38802e0871a8f00018c801807c5e40006a7769000560888c400960562e800220800239080058f009a15000e022558001e08531490000a4801e04d2c00024926018001c080a351000540801a0804b3b00992c80460800d85009f0080200607c0019208005db007cf4820401de94021c08d8a1b00002c82c2080036d0936a8801434c090000401c488001a9a0ebc006a0804bdf004ce0800cd42758004e035f3400d408006b9004fdc80d0080006102f5bc80c208005153a4de0801c080050b006df88048,
  0x8290d70000e88006080006504e374801c0726cc000202a010004c080195b003b88804ab328d400a63413b8001e02108400622ac00801bc0800dc702e2a0801c692508000c0801f39023a908008080ef4d0002808028080025908002ab014731000c0c8b08000c081c67f000c0080440800761009e388034080118d01edb080e02426300018022b20003a4efe1c002a61f4e8009808035770173c8803c0800f590052f080be04c3a400b408003f137f70480ae08009f701dbb0816e081187f00018c847c08721ed00004c806a0d90380054080004319e960801e0712d4002a0806db100027080540804d51000798801a01b874005801aeec0116080074b008098804e0800ae7007dcc803c5a916c005a080103d426e5080282f31c000360abcc8100000c80d40807a150004fc80726cbd28001808053830029a8803a2531f4000c2cba1c002a080da29000df8803c,
  0x8008ef00b43c8068080a0d900058480120800313033488801e15790c003a0800d03691428805a03a0d4000211e3a000241e81f8003434f71000542c8038002408183650003c0800e08009c700e0bc802e783d68028e052be40014027e2c001201ac60004e08076c30003d4801e03c9380034af13a0007e08003e500c9fc80fc0800d3f0014dc8576080006720e140801808005997938f0800c21cee8001a01a414001234dc60003608028f70019848010080009508003a1034fa500060f62b8009e0816c6100149c8012080085f33236880180866469000058802448f8f00004080002f1c5eb8801a0800409012bec8012029b70005408005d50173488016097ca4002c49cc7c00060b334ab000008801842c39800280d2d680002080023b007f6c80220800e710046b0807804122001520817585000694815408085d50098dc835c08570d10000d48222,
  0xc1ad400ae08008bf45fe00800a0805da90016148024080029501799480140802e2d017b24804e1ad0e0002e0807219003aec803221a0a0006008001154f40208034080002f0d77d880080803259006ab8803c08009a30027b080581fb9c000480879b7d0000f0813403434801382866a804fe2b28a4001e0800527007ae0802e04eaec00e028b304011a08e1643000050802a083d0eb00004c805217ae88004e8a5f7c004229a528003e087ab400220815c1f0001088060080006508000bf02d16900020bb3b6d000004801609bd780036817944001ea66aa0002c0825bcb00042880d0360c1800624ba034005208000fb010e0080205432c0003408018ad0177188030080205f0876d88042081d2c003806954402380b08a4004e1af4780050081c4bd000ed88058085c0b30000a8824e0801c4b0007dc811801a85c01a602a71001ea,
  0x6e49c00540806c8f01ff74800805b40c0012177230007c0ad028006c080243d0150c0809811baf0003008016b509e9b085a6080f115002ec4821c08007d3359d9480700249b4002c0b8d34300000480421388f000580802fa509b1c0806002028000380801a89084c10800c080015d201038808e080031337ddfc8006080011b024db0800c0800a6300a3f880080800fa705741880160802b330007ec80141e947c00a61dd948002c0ae0d00082080538f03180c800208021e90e4358802428c4e000220202140006138b70001e080095932c9048068080017511d7ac801e154e68007808005a7008848829802aee80524584b6000a80521f0005a08333fd00031c80520800a211f807880240801ea1055d70802a0815583001f1480140812a73000d4c80ee08003df032d48804e0800b2d0037a480a408001f700d1e48034044d9c001e084f435000030801225dcc40008,
  0x8026290066d8804804b8280042395b5c002a080e6c5000270809e1032f40022081dee500009080063ea774000838b304000a08351110000608048080004708000b503f57100320debd4009a08003c73e737881b80800089040bb881f20802db50838fc803a059d30005408004a9009258806080fef800326c6164000a1e6f90006210bca4033a4b9af800360815af1000594800608001bba175a08014024cf800281acb08002c080b31d00097081360801bf70c4d04811c09bc84003a0801b7f09bd48807a2c951c002e07e7f800180805411001398807408001b10a4f90800c259a6800c602a944000409215401aa1169700254061d680030080003d04cf4880120800607006a54801c40478400320832d67000268801e02c3a4006667d2c0001c080a1a5000cd8807e080022d08002ef031885007449726c000a2861d000d2,
  0x8000ad08001cf12354d00146cc67400400801fa510df7c80d2020a18007e02dbdc009e4f981000e80800209bdb9a08036080274d0523d4802003505c00a0031d9400480801a930058ec80666884e800361404b4000201d3f80016caad0c002a080130d00553884a40803ea10284a0815e01bebc0034080150b00372c801403e47400360575480018065dc800ac02ece0008602908c0024080163903663480040864d270001d48096079c08006e08036070083d480849ec26c00341eafd4000608011ef3d68c08002065fa4002208020c302b78880ae08001d3080046901143d02fc9381c404a4026f5c0040081a8ff000114800808045af004cb48006084afb900004080100816949000ae08018080071f0637b0803803e500008a045a34001027dc44006e06d4b0000a080048b003114801e0275a0003c080009708001fd0bc3590018,
  0x8010c1023d84803e5cb2d0000a219a8c002408048b90029ac800e0800653052d6880300695c800de081e20900022c800a0c7608001a080d9ff00052c802a084800000c31fbf8004e08000d3080022d040845001808003f10051ec8088080169f002cc480c871690c00520801f9d181ae883b614cd740010080ca7f0004d4801a696758000a080e1350053dc802408003a90cd97480540827e9500063c80ec0243ec0036080156b04c4908162080ac1b000674824a08004810044b8801e085aa67000054803608083cb0009f080320802303027adc801689b5c00020081148900100080100800a0001a080626500fd7c807eb5da10001c04ba38002a08d039d00003c805c08042e3001ccc801018b54400385e300c06fc080092b0195bc8042081cf370003a0805201f3ec00181ee6c4003c080359b007c8c8008080051b3dc93c803a080002b08002951e7ad100a4527ed800040803cd10005408006,
  0x817153001d6080460800a49053d54800215cdd0002a080463904a314804c7381ec03780c585c043e3310980006080004905d0848026252aa000064d1db4004c0814a950013ec802a08002b30068e880320800c610084dc8048080de6d000fd4803c0814e7b00091c80306c16f4003a08000676919c8801e0255e400962800003af5000806202442400340803e23020f9480861712380082080571301218c800e0381280024307720002808001a508002a5078e71000808001b7080032900a401006c083a58f0005c88046080635f00765c80320803b2102492881da0808c1d00d68481180800283096d44814408616450000fc80c80f7ccc01ba080285d000618831e18e34c001a12d6b8004608441ef0000e4805043aa34000606f2200028080010100f0f0802008011d1027bb0801e37bf4c001c0807ca30003fc800808003370a97ec804c0800115015c9c804a0279a001a8471ff001f2,
  0x39ba64010008005cf010c14805650205802f824ef28000c08062830019b0803014c0d00020080006b02ca70805a5e45c4002e08005ad019260806608010b107fa94802a01fd4000500800e9512056080940800bb9060108803e086a1c01b63de41002100816b3b001070802e0805093002eec801a080bbcf009a6080640800071080028d1bda29000268ddcc000c0805b3d000e8c8058080413b00c56480d80800061080028303227500020fb4c8001608015250011ac800c0802c41094b548014080332f0009a4807608002a10114c082cc8ee0e80016080002908000a30816b50090082fba500033c8024083d1a700021c80bc0800b8d00194c8042082c61b0000f88058081171d0012d883c205851c011e0800e5d0032288014122780003a0800be90d9c2c805cc3c364007608006b90d0de8806808007eb62ab7880340800649658770800e0800b51365bac805208001b70b17b080080804a5701bc2080280859dbb000090802408003e50512888074,
  0x80023b482ac0800608097390046d4803e3fad6800162933040030080002f169824800c080215b002dcc806c081d9ff0004748008080043f006a3480100a652a100000c801a26bd08001208006070127f4807c0aea5c001e0803be100db008080143200005e08002dd066dbc80600800167020184801e08000c784073880260800d79620be480820803d43001548800c080001f1f3920800c97765800b408022ed001f20801e0807d3b000f848030081c44500119480a408057ef0003648046080025910a85080e408010a3018d38821e4c676c037e080037314b7f08078d59b00002e15a3d400500580040058026ae40032276dd0003a080059f003d2c800cac8d74003e3a1c080010022e48002c3e9a100012080fd55000fec804c08023d5001434832c0848ee3000154801e08949630000a080221573ec0080080138701c6cc8034059c4c001a080164f0f8d40807c080f35900010880c2,
  0x8ceb9c001408010a32ee10c8072080e83d00077080062fcb1c00220800047116280801a1c71ec0046080006d08000b503a2c100080801a05027250801008003711363508024080121d3317b8802608224710005a480644a958c01ac09e37b700001484eacad538028e0800b2901487480564196c0003c3a0cd80024396880001e083279d000224802e55d3b800320801139460c94805e08598c3000228803c080002f074670801a0820603000154802a7bcbc8000c4fe6500022080007f1c9c44800e0800d8d020bd0802808025b10015008006035b2c006ea28828002a080358d01ff7c800a231810001814e680002408000b308003370711d900180b89c8006e56285c00400814801001d64817608037df0023c085e29a1374028e080039708004a3003ee100129e848c001220e768001e0809d31002f848028080005308003a104cecd00f00800e2100c6b4801a088e225000038801008045e3044ef8800c,
  0x80001f30041c800a03f6d8019a08057a100178482bc08008bf069b7c803e080024b0f6190810e0816a9f002fb483ca080017b41f1608006081718b000b1c801408a9ccf00002c80b417c714001809709400a80802afb05c6d4800a045330004808021dd001da0801a653ee400543cc854012008024c500e4d4801608006fd19024880240da85000200802d1d0414b0801808096a700446080282452b0003008000e908001fd07ea51001e080016f00f354802694d6f8005e081518d0001bc804e081e92500009080427badc400ce107530010c080019129a5e880c608209750004ec84c227412800b40806dc300dc20802a0ba05400c608090af012b40800e0834e67000284811407361c00160800397244b9081b8080003d0cb3e0800acbea94004a0b3b8800062e804c000c080269f0045048048963c44001e2848780028441c78009e080718300172c805a08284b70002488016,
  0x801e2f00220881280800595002c38800a0802c9f002274801e0800a7f01768880661a1b6401140800f4300ba6c80720350d0017a080283d0103748098080050b00b7448048aaf50c02f41ee3bc02e608003f1903ee88006080157f0019bc800e080007f08000ad09638100060807e01000374806a0800ef95c84a080140800e5d2ecf78800a08024dd020ebc80920800e3b55ba40804e08329990000d480520800065080009d0cf301003c080124104e22880260806037004cdc8034080933b00102c800e08048b900092880240800359012bb08046100734017a037890000c080100f0018d880a20d473c00ba0802209029520822808000672809b0804e05cd0c030c0800f070017c48132d866180210023f8800120679bc00781c3b6c001201cc20005c08065b90011a8801e0252ec00043cac2c000e082e1270002988016080045500cb348002080a7bf0018e8800c22070000540800883082a3880180a5448004e,
  0xcd730c000656ee5800282e9bd8001441d1a0001e4dab4400a20800a1f001ae0800a094f5c01980805f6500cb4c8498a278fc00ce0800b11002990803c080acbd000b68800c08024190ae680804e08cdf7b0000148030080dd9b003be48024075754000a08000970c0f1880080800c73013eb8801e0800cf700284c823838b38c0138080022303f1a48060080681100057c800c0800abd003534800e0800139080029501610900240b6bc000e808017a51c18508032696d6400242af9ec002805ba34003808252af000254801209e56000fa0800aed01bd448048cdcc5c01d0080d829003db4811a202ee800780800557029e7881fe0f698c01f2030fc8000651ac7c003c094ddff000034801c08008150208d481688f3424000630ada0003c08001cf014868800c16afd000260a6cb400880414cc001a0800b93003e80805208006d300c0fc802a,
  0x381a54003608000432976e8800c080094d07177080188497600090080029500c10080240800b1500230880700803bb9065568801208015972480ac805617cc38007e14619400c6046b80004208da97d00001c8036080de590002f0807c0350580020080580f002108804c7ff440003e102634003a080091d003b1080bc03c628069408028df00d77080480800089080039703f121001e0626ac003608b0c800781ed4e8001808013df01acb88080086f017000028800a080062f002f94801403cf640030104054006a080019913f9f880a80801051016a2880c0093e2800383018f8003403e4c0008415f648001e081e64d0001d480080805fbd0022e4801208009efa124a8801c5f3a300002080eab900184c802a080bc770001e880240e405000420801229400f54802408009a30020bc801808006d37aacf480221dea1000243015480042a2f9540020,
  0x84786d000308801203401c00660c9188004e01a1440054080071f00691c80b813be94006e0803f6700fd88800c080c4f10067c080360f3fbc000405424c000208005b300a168800c0bfa70001e06a564003c081611d0028f4800c0817387002c0c80241647d4005a08001a51c1fd8800a080669b00af8c80120802e0100381080e00805aa1015170800ccc7a9800c40804e2b0028508108080095595afc081da02c10c003e2ac5b0000a080009517bb3c80c80e608c0030080240b000a7c801e02b5500048024a4000d0041ee00014080065502378881cc59c6a001da080ee09000e1c80421cdf8800b04eed580030d42378004609793b300000c802a08002410da508803c0843d350003f080560802fc304171c80a21419200006075a340078080aa8d00379c80548fcd440076080329f009510800e03b6bc004e0317980042,
  0xf375c0014080129700214c802e1c7268017610b2cc00940b519401441bf3240062590ca8007801b62800880801c1300b3e8802008035dd000578809608001750178f480304e5c2c0064080a3fd00045c8084081b74b0003fc8048173cf4001e07953001500802db300d350801e0802e0d00bc7c801e080009d9301c880068be66c001208002090126a8800ca3f65000440816c430007b88016841be4005622e2f00210080753b00ae5080b4100002513194883f434224000083c77f000161a267400545b54ec005a08013270068b880146ed88000281d94f0003c0f82080018080dd0f00040880027bb86c00ea080cab5000a10800402f0e800365d7bfc00442fb214002a0820dbf000620803410a9b8023408002abbf5530828e41084401740801b730019a480b0159794000c0801b59056614801e,
  0x57b688006608068d7004df48006096750002c0800481003ad8801c080001f08003770fe4c1011c08178a30001a881f81afe48005e08001df05e85483081094e401d20800e2700193880240f9ba0004e086ae31000024800208fd40000a17a7140096080020909ab0080120800355029afc80420924cf700001880080822b590013e8804c074490004a0801fd3000c8c802a7280380006080c3e300193c8072080005332af38800a1532dc009c08004bd0a8ffc808a080023b1aa46881b2080092f107bcc807e01df480234025690006a04116c003c08000e302a8c48002080005908003d71252a1001c08072fd000228809216543400c485ee0401ee08010510023e081fe108874002835310c0018080467f00285c80360840e77000048808404e6300008081b8cb0008608046081bfe50007d4801a1ca7e00010080046954e04080120b03f4006608080bd00081080360800bfb01a6c48054,
  0x8645770001ec80980a2f787000014809a4e77e8000605d624000e4297f000400fec100014424f4800247ddf400094080075526f0b880e608219f100046c81600ccb9400240204cc001e161a480044080089f04fa00805e1aa63c00f8082043700123481d8081715f0006fc814c669c1c018c092734012a08063e90040e0800c080ce8f0035e8800c0ae450005c080286704676880e40800761003e90800a08003e5014ebc8020741cf4001017fafc003203b4e800b808012d1002c2880240801e07188b20800c093ee8000653dfe4000e0805fd5000520804210559c00223833880128080106931e42882a4080161502dcc0801a05f8fc033c39a28c0036c509380016084189700006c80180502740036080366d03e6a08014080c9eb000b0880640801cc900369080807256f000480a9460000c606db80010,
  0x2bed8001a0cbb461000004800407e474000217dd180046064a7c000801ca3c004c0c1c2c003e0800b2d06bb48804808064670056f88118561df8000808043bd005708800408000c7026400800e38f41c005a080175d000d10801e0807e2f0016cc8048080de4d00553c808addfa500124080d70b0008e882c60800eef0042a483be0252000072027d5c000c08103f9005634804208001250e8f80811c0800c830ca0b88024663a00001208aa3ad0000a480160609f000300802d610005d0801a662a14008a309b38009c08003d100d5108006513b8400a80804d65000d7c804c2fedac002a0800fd9072ee88008080001f195b78807c1e5580000608000c502a2948092144cd000dc080006109dd88845208002810d9f1c81c20dccd000a00800551299cd0808c09d14800520802be70058bc8002080014b00afd0806a0800025068e5c801e0842dc10001e08012,
  0x463c0007208072250070c4803a086463d0000d88002080028700ea448010080480b00119480300805f990004bc801a080700f0130d080820800c73005304804a080380b002078801641517c002c01d324000a558a8000300800f9504f260801e080038f3d2d8c80920800989165ac0802a08030950154dc8148032a8401ec0800971002814802c0e849c0178036eac017a080150b033fd882780800dc7003b388018dd108800121bb984007008ad6b7000024801a2a37d0000a50b11c002a080008908002bd026ad9007a08007bb003374800a07e6000044080035500716880169e91e4001408007f70e0b848046126828015e32791c0060080546d00080c801808001af008bcc804c0e90ac004e08162df000378800202a47c000a080575f001c208050082313d00050080660823d3d000cf480660800c7742ee7884ea1a1714017493f36c00902ff43c011a08003d100c0a88048,
  0x287a0000b40624d802c40800e9b5ba130800e97c9ac001c08023ad0b9364809809f9a4000a4eac98004a0800c911a2d3c802e081903d0000a8815e975f74001e5245d0013c21cbb8002c0803f65001b4080240800ad9002738805408038b7001a30823e112b6c002008002930321a480300207d4000a312a20000c08011c3381468809e082bf6d0009f481aa083a475000158804239ff94014a0800955224660801c0800853001cf8802c1672100048080083f1111c0800408059030101b8802402217000240803c5301d0888096023ba4006208011fb010988801605fba4003c0800f4f05c97c802a12d8c000123e100c00a40f299c004c10988401880804d2f0009d480fa08011d11648f88044080085f008c50800c0219e801f08d1a28050c08077a7006fe0801608138c7000d2c805c083c9890000ac80060db9700076080058101e9548002,
  0x80081586fe3880321dcd14002408042b503c70c801014990400500805c8701277c803a08002ef08003e5017b09004408003d1988a008034098c96d000018804815d2a800960801fbb00c90c8032080010708004930280890018c945e80070081a1970009d880d20838f330001a480260800c89413ac880240fa9f0003008002330800443015191004215bccc002408019510009f48432226760045a02103c000608002236751e0800e08000fb04a42c802e0802eb70412c880420800c310268ec80320800a7b001780800621712c004e2ddd3800e25788bc001a01fd6000227f33a4005608002e70c265080280a28a0001e080032b2760b4806e01ffb800340800943019f20805a080070900ad1c800208032a702fd68800608010210296e4803c080550d0003ac80340818ce3000624815e0801dd70c86c080b2080009d08000e90176c50018080300d0092c48054082761d00033c80aa080015b080017f0eb751003608aacc01fe08049e7000e088064,
  0x80bdd10009a08010080024b06180080d20d18bc0098370f7c01d409c7df100001481da080005908002411da131009c08033fd00183880180973b80064771c600018080040f04d0708006083a8190001148012080ae05008640813e080003d43605c813408004930610dc800a01a808007a3181ac008e127c380044080815f0034d0809a02973c0060080094901901480d4036d5400b47b076c0352080050905bbd8802008066e3004658805e233cf401bc080c91900066c8038122a1c000a0df170007e080027770b75c80740453440028080058101a25c802c2aa9fc0010084330100030c8062db0e600108081b6d3000170808808081af000d80802a080045dae85bc802057904400b4080156700f82c80760800b5184e6588068249388001e04273c0046100000b08001013918010074100001378188882520800e7d00425c82980816fc9000204807803081c014a366fc002ac,
  0x97c19400261af810000cc2fac8000c080052f0041c0806a0c1b9c001ea8ec10008c08a77801020b54440072098ff4300001080580802e33000f008080ba340000460820b4f00011481821a86300094086a3f70000a8827809e8fdb0000088054080015d0879708040080060d16e2108008080022d0b252080400805cd700a1a080bc080115f004288801c08006a10031b08032296f44011808003ad1ec3b480bc06a06400a60803a1f01762880d20226bc010e08b2271000018801809985d7000018802a08002090109148062080fb8f0024d080183d5a60000c0805747000db8807661b48c0024080102500a2fc80e094eacc005a1984a000522bf65c000e0804e3d01ada0803c085f06f000128805a0803bcb0015348022490fb0008a08000bf1e1a04806e0805e85012e8083c01800005531b00819c07a5c8000c0804c070034b080180800067034980806e080186701dd4c8042,
  0x803383007e2c80220800655979e3080300816a2d0021f08020080091d002270801c0820f0b0000d8808402faf0020412f7c8002a1f2bf40014022184000a073818003e0802f41000e6c807c080028d08002bd01d3f50398080cabb0002b480a00803277014c3482a8081def1000cec8006068738000614d3f400040578c40038b2d7d400180800cf1002ec480067229780034088060f0000308008328840005808002cf007110801e3da49c005a080103d006de0807a0800b23109bf4815c8793f400ba08001a5018d00801c08003cb26986881160801981001acc804808071e100166480fa08000d308000ef26c869001208003b300e8bc802a96eee00030200940005a080095938762481da039df8029c02dd60011e0800f25022bfc803c0843e4007a080cf0b0002f8800cc123a000fa0800aab18812481200416f4003208003970221c8808a08001850e4e24807009143cb00003c800c,
  0x80232f002e8c809602a72000f0080116f051600825211e43400c0080080f00fec4843a206678004e0b138c00580802d89065c1c80320800e2f00132880062b0294004c4cd1b40018083f86f0002dc800e067ee8005a8a6e54003607e538000a080016708001cd02193d013e08042190008e8800c080038b0e850080500250a00012115ea401f60800ef90c04b080b008019db00233080e808002e73cc120800c080793f000a388038178118002a08029c302301480582c769c000e0800d4f0f6628800a0472bc006078a92c024806fd84004c0a4eae900000c80026ecc38000c080279d00df6080302521000036102734002e080001f0a9d58820c218ce00180081f5550002e080280800d2b002d90805608018d10059e4826a08004c7026a508030b16890001e10db6400222d74d0001208003fd009a2c805608022030090e0809a0808c3b013a3480bc,
  0x8008e90f6f2080ba082090b0002a48078081bb1d0002148064080130d006744814408000c508003290361bd40f008002a5029f34805a6af098002a33336c002c080049311bb2c809608129d30007c08010258d200014023cf800480800e8f65534880340806f4d00948080800802fe7000e80803a08018a700585c8062080723b000ae880340800397be7ee080d49a70c801182116f803de080f23b0000fc800645a8c00078080f5fb000bd0806008000535e8ff080080800907002480800c08298750001d8805e0800655003b648002080008b080028117dab9001e038f2c00480800335008bfc813e5979a000a802a2f001920804fcf00157c8072068468001c080092518d9b0803e080260506b3e480220800ec3013a70801a2a9e74002e0800065058980806c081888300094880020329740052a5ab0001341d3918002a03ca9c003a08003cbbff8b0801e0d3f2c011c03b99c00060702b00022,
  0x129cf00086080431f02c7bc82b202df2001e00a08e00354080025f04a588802241c22c000e0804df90059988024088d30004c0235c8000e0806ebf002074805813d9ac001e35361001280800c5f007f6080e8061170002a53277c00021584c8002e0805b1901872c802a08d54bb000018803e055e7c000401dcc4000608016eb004a5880923bdf1c002233c2100054100006715bd4880fc01f5900248440fe000b80803299018270802408001af01ce18823401b3c0000c0800955001ab8803e58042c00768d5f4001580809da9001b70806c0803e63023738801008003370e1e58800e08010af016e6480163e7f300176080478700046c80161030380062081b7c1000214802ece9058004e7945d400064eb130000c080006503e41880320824d6300006480780a049c0168085632d00008c8108478d0c0162,
  0x195f900042080463901f23c80141b1fc4009002b8ec000c17af440022d86258001e22127400360800337044dc080baa8525c001e080ac63000210802a080089f003f0c8018080002b0800115b941a5000e03b2f00006080e9330003bc805e086695f0000a880201bbbd8003408002a50800373015a81010e31d55c05060ab90f7000008819008b6f75000018803c080610900ccc0800208001150beb2c805e046200007403e78800b208098870012e480480801327001f2c80020802eb7005ae0800c08007f70a66d8801018ea480054080001f08000895c0341004e0a815c002001c40c01360dc308001e2bcfd400081ee69c00300806251013024801e097310001c0800c73013e7880740a56805000010803c08260b9000ff88030cbd218000c33f800006c080199701947880120801a4d0097f4800a4172100020031cf000340802635010c6880060800265501aa48036,
  0x8004274a329880324fb4ac0010bfcd6c005c08002f500862480302adc3c001608008e974e05080140808f2d0041c8804e08008152b168480460800e7d004620808c01d2a8001845fcc801680816d770000e8802808001c9144f7880f21de39c010208024d90165b080120823a0d0002bc80040b1eac005a08002a100aa70803c0490c80030a8f88800ec080122302b1c0802802bef0011406bad800f097b58801940802cb3015340807815401000520800d8d48132c805c0801147000dc4819c080cfb3000b9481b804c35400580807ba90100ec80140a6c94004c16437c000208276fb000118806cae3280004254113c0022089ee0700004880869a0c64032a03c548000a01cbb40006080109d0784688018080028d142fc880c04e83e800a8080258d038da8811a085e5d9000054809e2ad01800422ac79c005a1e7b100040,
  0x8033a307d700804e08182a500120c8020082634b00088c800a675ab000444cbb98005208002953347c4807401b25400c40801d8901c86c800607cd580012080312100b2ec8138080006d0cc90c808a0dc4400092080aa400b855359c004a08001bb00c7188016080d0a3005d248006087d200026c6afe4002e0819c13000a38825e080020b22c7ac80fc0819b970000fc82a60362b80026082083f00154480a203d1a800040800013080009527972100749af80800decb0704000a5db6b8000c08bcc99000090801e0803ff10092dc8008080c30700137c802a0807a59004af08018080080f01fe8080180809299000670804e0312a4010208008e1014c90804c096468006202fa2c002a080059502ff008022ba2e5c01640803029006014805e08174290010c8807e32bb0c00060801dd7004650824e16cb6403ca03c00002280801a7d0056d080240a9ea80018,
  0x8003df05f3dc80120800b9b0027d8803c638fd0001e8b5f24000c0815e2100072c8048c8be2400080801421030f94825608003a10f843080261946fc006a08b8175000030800808000e3080023303712100960801613002174802e0800445967e78800634845c0012080016100d1288384dab4a000140801e49000da8800643603c000608b1577000020800a21ccfc001808000df0e0964800e2785c000300801a51024fe080482e7ad0024a0498e4000c08007ed04f77c802a080130d0033308006290bd4000c6ed96c0036080092b00b640805408107a1003468806e0803ae10005cc800c080091d25655c80760572b800ec08770b7000020829a86086c028e0e879000061b52240012d95ce0006a08363050006fc808608014bd00170080525d41ac008c08005572a9004822005c04c00262d1288001c081c4b3000780806c3ab5e800200818397001ec88034,
  0x80017b0c54b880180800bdd079cd8802e08026b3000924800c0802033001e54802001c18c00a608007bb00304880e698a88c01c20806c7d0005c880400800d79009708805a0802867000f0c8062080149f008600800606985400420323b0011e081c6c7000294816a080398b0039e080be1ff76401740cfe4c00180800c5f90b81480180800233265c5c803e5b00a0000a080dac9004f148080080327702503480be08007c30080d080c0042c90008a4a7c6c001a0803b5f00d5f88060080008302207880b40a92a000580836ee1000090805008086c5008dd080a24f8e7400060800ae705b90083e808004cd005af0804e0803b39008664816a0800f43365240827ac4572c00420800c9d051978800227de14001e0800e7d00a678800a6b32d4002608006ad00561880400802a4f01d3e880c84a0ba800222f946c004835c1540116d140380180809998004202009c0004,
  0x4724800040918f00030bef71001702741b002260800dbd02286c816808d9ea300003c800c0815ba50002f48012080315d00f34880687bf5c8001e10edf4009a03454800360800cb900bf64805c0daf6c0042080022d7449b080d0b423d0023c08013af004d088064080018d01c2f08002080083fbeed6480480800a3d8c58bc801c061b3c000c525a5c010a0314980022080a4ad00978c801a686f00000a0263f4000e244f90009a0800b89061644806e08006bb078740805a2110ac00cc14fddc049e080134300e8b880b20800053080018d086ebd000c3a8dd400e0080008b111b148070081a9bf00030c8002040378003a2c5f74008a0b607000c8080da29002c00806a080040f0310a4800e09949000bec79c44004208006ad0696308054370788001808001851beb988056262084018a0816a5f0012d880660800d6900afbc801a,
  0x800e1708082c8008080068501a0bc804608028c1000798801827d578001445ef5000280800f7f033b40804203b0ac001e254d00000c08016d900b4788002083038300073c801c0fc6fc005408054c50021e4804e08178cd000378806c044d900026ca4c54000c2e066c00120a83a450000088016025cec0144080017f08001b70275ad002c4e0364023407494404180800dd307d4248032080003d08000950c7601003cb1fb98005223556c00380815aab000fa480040204b4007808bc7b300002481d4080075702009480020802e2d04775080420813d0500091c80460800455254c4080500d60a0000c0800a5707aeb880220f939c0012083b97b000660801a0212e4001030dc2c0078080283100078c806e5efe8001020806ca90004ac801e3026c0008208001e7038b7480480807ead00462c804e0b427000380801c4b0340a080b408005e70055b8814a081dfcb0006648066,
  0x227080046107ab400b608000713cf680814e08000c517f58c8032080033b00cc8081d8299eb000500800047080026b078191000408e11d500004880780800dc90028f881680800f0702b608832aba6b9400540a15ec00ce9fbbd000360804963004064800630b55800b20801ba706a7f480500801fe701ac2c80300812409002fbc803a79ed80001e03eacc001a080e3e10002b080240801ec5110f08800c098110001208031d50026d4803a09ddceb00001882c008012fd01296880060c82fc0016080080f001c2080080a4db0005a0800727004594803c08003cb156e84804c4e31d40036080003524936080b6131ce400640800679ad9814807820b8cc0026082e47700011080600801c550067308040087ea69000030802408012bf0213a880140800fd9029000836a0880dc100006c800220c21804080bbb68016808006a11d30688154c01320001a08006a3367d5c80060834921000220802e,
  0x94ef940022080249b01cce0801a081bc910002e48046032460002608004a93998bc801814bef40012080065b003d40800a08007db0034bc805a444918006c77f760008608141a30001b4800c151dec004c08028610024cc803c080015102a594805a08039ef011148800e021d6400365b3810000c08174a90000c880c00801ead113f98808208cb00f00006c8056080ffa9002ae8804c029df00150023cd0024e0800b6f197c2484ba04e2a0011002458000480811aef000250805a01e72400220801f0f002c5880200810fb50012988066033fac000c08009f7063ae480040803c290529bc80200803533034a44804621cf00003e041344000a0ebbf0001e02ec74000602ab88004a0800557088bc4802e04a4780002024b44000408007eb27daf4800e1b2170000a035fdc00200801b4f0a2c748052b88b2800440806ff10118f0800c,
  0x8f5a2b000048800c1ae020000e0801d71047944808e080016f0524b8801214efbc00787f968c00205ce1e4005e0205c8001e3d51ec001808095570060e48014080085f001db4804608008834d22d8804208000597b162c8012081345d0008d0800c0800a5707111880122ce26c00084bf88400528f72a0001a0859cc063008004c101538c80ca08003fd1d0928801808000f1134118803c0801229001230800208109e70043e4805e0800e090066f08012a94a3c006008047c300b88c800e0d1ff0007621f71400085bc7ec000a1f6b00001e08026350110348036ca2348004217025c00140877dd700002c805205e8a800900827e4100022880140800f25001840801208038e1011f8c802a035a28003c0800e6b006d308054080534b002b5880281e031800ea61743c009c732cfc0596100b200042081a21900023c801c2fc55c0080,
  0x829f710001a4802a01f020009c0c766800fc2a5850000e080038b004a14806a08001b108002a50099c1008408023f9001d28801a0981ec002ea0c1280042080d4e70001a4800c3644c4004808150a300303c805408002090e580c803c030dbc0014223ec4005e04261800121fb1d4002a0812bd5000300804808007db241c508060080004f075f30837204fa34000808016db0448f4807808001c1080029301b2750112080289702452881b204bfa4013c08009a9017cf4815002880c0002153118005808052db0081d8800e4558dc00ae139f000070080cb53003a20806604a3dc001a0804ccd000ee080220800c8900b1b48030080009d03c6cc804a1a6d6800820806e7b0045fc8078080569b003c0c801a046b4000361bb18c006cad422c030c08029690af35482c408100ab0001f48058080300101e15c81940385dc009c04d5cc012604c5800064,
  0x800419021e00801c41d04800a80808f71000e2883360800d8504da6c80ea0800d21062bc8814004a0780240746918009a094518700000c80560801319130678802208008cb030ce480540799bc0024080163d02deac803c3bc304003204e56800063802ac00b40902725000014801208013bb01b8b08034080007f080029309256900c289b84400d0b6142c00480806faf00492c8044080019901abcc803c084b28300011c804608071c9000228814008176f5000968819816307800043e71b00012080d2350042848030083356b00030c8002082f27300027880100335e8002a080062b0d1934800815652c0004080205f04458c8050082663b00032c811402983406120801fbb00883080c013b1700006085d3dd000064803a06039000060a476c003c08126410001bc804a08012b33cabe8802808013452c9a78800c60fdb000180899a000086c203000e48eaaf8000a,
  0x82ec3100006080020800251018154803a423138000c0805cc30287108036238af4001e08019b1019f68802c63f370002408057770007b8802e02e53c001208001df009168801e0804d6b01806c806c08000c70df9bc800e36f5f8000a08007b50a96d4802c1121d4002808063ef00071480ae08015f7003d80805008486370000e081c008003550196e080840c70980114080387d000b70801a080055d0526f480ae0800c6d12c1a0804c2942b805d00815d690006a88008b12998006c0885dfb0000808006080085901e7c48012080d5f5002510805808005bf012a20802623057c00f009e24c000c080363500413c80180803d91001024801c0800a972ca234800608004a3006e588024080017f050220802c08050d500455880422007340054090e75500004c800a03ceb8004aa63d84004209f130005408002ef03aa78807e081246d000ee4800a08000430800061ae28c900c808193e7000098802837cea8002c,
  0x203b400522000003cb54108032080042700cc6480667d114000062977b4000a080029501c3e0804808004817152308006b353d400d80800ffd09dd1c80120803145007ef0804e08000d308001b7276a8d0002028e50005a0d6e04005a08004691bcf0881684ec728028817e238001c0800b473717f0801808009a3003060807a0802263005e3480120808353001cd8809608195830002fc801c08089f5000474800c31659c001e165a50001e084e271000084802a080033705ad808054019f38001803bec800480800c11004ba880cc0801df5001380817c09d108002e02658c02121bb2580028056598001e2bd58c006c080b00500015c802a08e976500003080182e66e0003c08076df0006d88078080138b001f388006219dec001803012c006008046b100060c800e080014b7b5320800c080f35f0068d8800a1129d4000c0800067d222a4800608001d301af708018,
  0x73caa0002408148d50001f8800e082140f00013480100801acf0778d480240806641021e94801408001617531cc8016081cc75001d40803e08021e9001f2480a61c77a802dc1143c00606080403100c78c818cbeda0c0008080b53f004a5c8028084487b0000cc8002080080f02a4b8801808061930030c8801204332400160800515006b88804412481000120800a93002044800c0808e75001e74803c080120d051c448024046124002e1f55580006080015b500c94804a01dde8007823c5e8002460ab8000460800e8f3437948020081c8a700079c80160804091009f48800e2e2d1c001e08007133bbc70800c02b13800180961580012049e140048084ea3f00014c8010080538f00675c803c08015c50071ac807a0880785000038821001f978019e0801a2f004b7482f40452cc005a08002ef0064f0802a080062f0225a4804c123744007201d220001e038db40008,
  0x800373177fa8803808013f30012888088080042d01d53880140dc96001d80801c270468f0806e1f6dbc037ca3adb40524c7144c001e0808ebd000ed880160a22cc700000c80140808ba30003f480163ad148002632c464001c080017b08002bd01665d001e1137a80008c0b828001008016ed00d93880365632d4002a780ac8005a080d565004ca4800808007cf024a4c80360b4cb8000a082db03000414807a0800ddb002e70803c01fc1800820807a27001e0c8024080044573f1f480480812aff000714803039f1d400320800fd900291880828c9de4001e087ac8003e024134013c0803ba50078e480f00800751001e848212100004f84d5e0857001f7c000521d517c005c08007eb00f6c4800a06ac500042238d7c007a080037340c048800c0801f750130c0806c86b88800420802fdd033314803408285df0006cc801208001cd00ec28800209b384003a,
  0x803217081038801e0a55b4008a029b48000a08002690e5b54800e0800a570a45288010080285d09f258807401b5500094080630d00e658800c08001fd9e5230805a0800833011a548008516fd400600f9afc012c027cbc009a036f00009e09c7ac00de030788001008041bd0150d8803c0c09f0001808005650123c0800c20e0f800363c8094031a5dfbf8030008217bb00075881440807c37002c00803001f6a0001c08007c31c4058801e08001cd00fce4806c8d1d7c003c080952100bb7480380630dc00047dac3c000608005774196b8803807532800160800617003c5480129d89d8002a07938c00383d2ca40064080020900c93c80380802f570009dc8082080024b07e2b8803c083d2fb000420800608004fd00adac800c080f91d000f6c8006080352d0030f0806003be50001a08001df1324b4800a5003e8002a44661c0006,
  0x844fbf000240800c0420d800541000059594900800e1228cc051c62758c00460a4a60003001b0c000740800239006b18800409a5f0003c02b848005a08000bf119d3c80960838353000468805c0779c00016080b2f9005d3c80061f3428000208050830065a4805861c19400423c6d50001e13436400120801633002f10801ac3b8fc00041a364c007408007bb045e74807008001fd0ae3e4801201c6c8003c0396f0001801faa0001e31790400780800239007644806608046790094f8803c049dd000501e25f000220a540b900000c8018084c74b0000cc8066080023b023a908006080198107e48c801263b160002007bca000302a560000640804ce100910880ea08000170d85dc8012080227504d1c0815203248c009a080037701a7d8831808039790053888086080049301d73480180801f9700326c80060801979110ff0800c,
  0x8002ab56e000805808005cb02ea1080209f14b000a8080c8390001c0800c080059f0ecd88803ad3770c003e0801ddb0018888034080040faa1d50805c08168df000fe8803c4d9060000a05667c001408531e50000948028182a24003034f854000808009f71995ec800a44df900020080e131002d10800c0801525001118801c34308002c45872f8000e08593c3000034807e08000d30505a0819e08001eb02d11c838e080a54300c58880721a5d940036080d48001408012c103b77080b23bde0400540800f9500132c809c03896400862743c0000605a6f4000c0ade84002e179c4000141b2788001e080021d02bd6c802e02778000ec2b9378002a6b9344006c3562cc007808011ef00538480400805c6f00b0dc801a08009258353d880b4088360500005080b808044530012008056080616f00350c803a98e3e0000208023c9060eb4808e,
  0x7aec802480801d9511ff68804697f704006602f40001b2105eec02b8d0e0c4001c0801cb5005f948026117bc800360803b5f001d84803041f60c007008145f3000174804e02c0a00030080003d07f80080a4cb133800420801b3101e2448064080266f01584c802a080735b000a6880060803367041d54802406ef94006008070190013ec82c608008ef417d78800c6e16a0003c08003ad21cd88803a904fd4008006cf740088083501d0000fc80600801b55001d4c8036080614b0011e880e0080444b01bce8807e0802abb003cac805e1887c0000e08b384004e0807fc30039f88066080aec50018148292080101f1641a880320800167326aa480762d85c8011408042cb0007e080380800ad94111d08018082cf7d0004008022a62e34001891998c000608001fd0a2d80802408000e908001df02d79900447024f0010e0801bbf001b0481d41b897400b258588801c4,
  0x8219eb00011080cc0b6408020e08e77c006008006111fa54480440ce710b0000048330080618702272481240800cb3394fa480a20800745007fc880de080741b016a348006177780001e080485504581c80140806ceb004ccc800c0800f3142579480120254e000d603b37c0074081d06b000fdc803a08002bd025368803608008717863cc80422ab4d8003895e588002408000430528508084cb65e8037c5488b0000801e3e0003c080156700c028803408001e7048840801e1e2eec000e4fc708001e080025103ab8c80780c5394300000480b40801bf700160c802208012311ee430810a0800101150c1c8132080011502aea8811e7c158c0008085a1af00016c805a267d58002a34c4fc0058080d82f0001bc801809e463d00000c80447065ac02c44d7ee400167286e80012080177b1edc74800608002e30051a88024080205f001590803e081f363000614806a080018d026ee0803c,
  0xad658011c03f40000420313b400ba298dc8022c081e75100177080360801a7d01e68480301b1dac004e81a0380018ca4208006c081d50d0000c080263f5804001c08001e7012834801e64c680007e05e11c004a0800833007d3080400800959002cd080bc0912c1f00002880461f6404004404280c002a0800313041f508016082c395000084807e8e5c48003808b28800820395c400369d8df801a4080169712b640800601fefc022e0800eb90024a880ce08050e30016f4803641daf00042bea89c005408f78e900002c81380803cf100043c819011642401280806c550002e480460352c8003207303c00340803fd300df8c80200801a23037a6c8054907c54003c07328c005e0803aeb003db080201536d000f43b2128002008002cf442438800a080039796abcc801e080002bc02ad880b4205ad00080,
  0x63869400020fc9b8003a113ebc000e1842b8003a080294705634c816208009eb00d1d080800833b690008908366081e1ab00036481f6080885100481880c608004c7cdf764801407c65400280800bcf420bdc80260c4888001c08002a14c31108014080cfef0090f8803c203450006a04f41c0068080c4370051dc804c21222c01d60837b6700047880240b37e0003a080f26500077480a20fba1800a808064c9000f18803e08044d702abfc809608000b3016f3080720802a010020fc8072080b6b10001e883d889dfe800a20810345001a848028742a94000e0802ce101d938800a14e19400b4980e8c00245f06940042502f80003ccc3dc8006e05242c001808001c9080042d01067d00041c2324005401df7c00b408002f500f27c80c6080475d00061881161fffdc000c080158f0c4c3480760800a6f009558800230454400221c66e00054,
  0x8001513093d08016080020b04107c80180800f0d06a65c802a080e2af001fe080620318140046080014b034c50803e3612bc01a2bfdb100042056b5c025208000b521079880e05fa00800340395400090080064d544920812259bb9402680ad97c002c0cd3c4004c034f140044080008b0d0004809c08075b9005c3c806003e68c00b4080004704f624801e0806b8900bd68800602c45c0016080026b00c9c08042acfeb4005457d41c004813e54c001e3fd6c8001a194434007031a28c0078080017f00e5a485a208012bf00160080e20ba0cc001e1800005878400801230fe64000c0800e95030d2c8032038ae0001e8665640058cfba6c000208005574db430805e08059ff01ad84801e08002a545a8d8803c080183b00c900800808176450015708064080f34100010880025d622401e45424fc009206d058005e,
  0x99a0f8003233167c009a12e6a0005a155a84004409d512f000014801c40d51401a004af5c005a089c980046173ebc00380c259c005237cab8002a080031d0087e480145696bc00dc0813b490021b4801e080028100c97884a4aad4e00002085a76100021480280806a670005ac803c116acc0044080092500ea2c802e1452f0005a0801f9101a544801e0800059601740802001c480004608000c101854c80200e26cc006601b6c800a0086156500004880aa3d1984010c022b6c004e0800b570041a080502bf7000034080417b00082881be0802c87000c2c8024080189b06d1fc807204217000360df07c01981f50a40102436970019e0801d6300219481a2080049302b4d08072066e340012316e18001a0b6aac0036029af8002808010b10096a880da1722440004080009d08000c516ce6d0026,
  0x80038f01adb4801208000a303c96080780800469003b10816a08008511e5f6c82ec0802f1101791c80bc080042500ad4480e8081a6390007bc812c08007cf0b7f0c82a008b5361000024800209a2f79000020804008008f93b7a20801a080394d00c49c802202f958003c08001f7009450801e080080fb24ebc80a40815c730004e48048cfcadc000a036be800540802b6f0077a080320836a610000ac804203bde800300ed758003408021130008d08038080003d19e1008054023378005484b0b0000a32082c002003a7140120080db6700136c80422ad288004620b59c005a0801a1701c788809008015912683088168024a380156080069d01541483de08009ef0f2d00813a082b265000764801213ba18001208003fd01a6bc8012080011b0311608006888764005a0430a000240985d6d000028808e08016190189cc800c0808c7b0003cc80b008113ad003fd480340800199080033d019735007408096a10038d480be,
  0x84e067000048802a0800119080050b0133bd001214c10000601a1fc000560800199241544800a36ee8000141941c8000a01b7ec00ae263b9800080800fef192d88802402eb5000460a2188700000c8096080139f018f18802a0802b1300693c8008023344004003651c005a0804a57008f4080260a9c7c001203689000be01c92c016a08000c11d6c80861c4535e800c803a018003a0801951003324801a0800ab5001b70800c072e98000a1e5604004ad846f000d608016150177e4803602e908001a0800c61022c9c803402d99c0018072504001408001a30c30bc804c0800a31009b64801426fc3c001208003b900a7208010080ca7f0002408090191fa0000c08000836c0f488008c2381800600a1f02b00000880040331b0000c08a0c0f00007880782885e8004acc39440100080048b4790dc8020084cb4d0000d48028,
  0x81858003c04065000020800ac10149d480820813531001638806208000a32bdd4c805208003df684ba0812e1ae844026a080f0ad000d90801c0cc768001808050e3008118802c0a301000de081401100058c827a08000c10285c0800e19051c004808005c9b9c42c801c08075a7001764801e290ca000480800f0d001ef080120a6fbc005067025c003435ada4008a4ab470003c02a2e800062174f400e412e394002007dedc00b825fa340018025e6c000c586b0c0014635f14001c04fddc00920800dfd001d988072308f74002e080021d26965880500571a8000c080690b006ef0803001be500028080009d01aca0806e0808fd500277c808e49702801d003ed08005a080112707b16c80042ac33c08420800425006238800c1c207000129e79dc00460800b7b117b40801e03ecf40006,
  0x1c5c0002a08000b505ddbc805a261a9800300869821000078807808231cd000078801e118dac001287f22800860cb5f59000004813608023ef12aad0858808005d1386100819203d2fc0078333eac000c080619d000da480020a2790000408f868700001880144a6a20001605706c000805d4240042080004f048e6080b408039e5000bd8803c0804fb701ac00801ede121c006a317130005c77b108001c080028303a200801408162a90006b88076850fbc01040809d3d00059c81080801669000ebc853a08051070362e0808a13dca400040801b3115a6148024087fc7b00005480720297d80038080038f042cf8800a1c9ca4000c0800bcb011f94802a08e4e6300001880504cf4a80060088a3c5000088800a10f8b400728bb9f001f408005cf02e528801608001610240248024080016705535c80125bbe10002a05337c003e08484b5000080801c,
  0xa8d18015612a49c001608093a70006c080863dab840066080166d0101f8801c0831f001aa081b6d3001b54807204537801a605b39c006c648e74001603469800683e7008003c0883ebb0000e0801c080144d00979880a81c987800b60805b1900541c80120804e6701e938800a080060d08006f1003ffd002a080083f004c20801216cfec0002080063d03e27880300801f850036888052076a7c0476080545501a4b8819e080a4c500543480d60836a0f000360804408008c3002878805e09500400080802c41001e44806408008bf02585480e608004930234b88102baf8740016216048000c080009d0aa310802608012df051eec8070080017f1d9fdc804e0800fb500cc1880420800c8900240c805a0806703000b1080020805db90002e4800a026c280002082379b00007c806006642400340804ec1000474800e1ffff000040800ce5015348802c9fae10001c0802b3109ffd8803c,
  0xa2ef24003a0802e01007260805c08011ef0d2068804c080055d480e10802a080157d23c3dc80b654e590001e08244e7000074800c0801e2b006dcc803c0e641c0096080f94f0009088040021468002a080007f049d7c8018080574701bf84800612658800f208012b50037f48454816a8c00b40801ddb08a35480a20800bb94b189082c60c969ff000004806c4f5614006c8b4f9c00063ab7480022080082982a1fc80380800089042cf4807696b5c8009808095e9004868800408001bb05b830800c080263b00f5288090080029510cd5880181295e8001808048b90497b880242897700078032b2000505371000006037774003601f288005402966000b405b258003a2b058401ee0813b0b002a688198089608003008001bb07262880641f4cd001c20801127071f34806e252dd000c608032a70225dc80041d0bec000c1f8c840056,
  0x220f70005a082e759000254800c091c74100001c804c64cecc01e206a1d802c879ca5800385077d80040080a295000288800e080016700d3ac800abfa5e8005a081293b0000cc8354080151f0ad37c81e80de66400280802485000ad4801408032290048ac807802a5cc001e02c548000a0800c8302067c8024080090505226c80184ce6fc0020080184d027f74807808b36c003a080652f0020e88024080080f8645d08008080247f001fc08024082227d000298802a0803ed703820c801c080025f080044f01fc2d00360870f51000180803008005991c1a6080e008df8cb00002081208748e0007012aa40060e6aaf5c00242a87bc012a081ed6d000198807a03695c001e080854b012ea88034080586d002970804e08036cd000924803608006650064f88032190454004e08000b5080024102bd990034045780001808030ef01233080602084d0006c08000651b814880244b5c70000e,
  0x80060728909c806c0805a9502a7e483060802b4f028160801c04a088007a0ee1d4004e0800c7301d7b88016a23e04000252f86800760808c6f003654800c36fec4000e2cedf8008e080020b080074500756d000c84714c005a259920001e0801d3500aac480140837dc000c080058f0050fc80be08001f3007cf881b60815aed0002f4801a0805f95001628800c080037103ef30805e080551b0008f4804a394ca0001808012790a4990825808000e5080061f016841011808004270068d080060808021012a8c80746d59c400ae038bc000783c4630004c311f8800080811333001228801c083a9000180800119020f4080380814cdd001f90818416cde802700801697002fe88260d936b8000444ece00050b380000040080007f08001cf24a081004824b2b0009808000670293c0802a10000494ed08480220808f650007688054533280001a25d504006a03b8c80044,
  0x1e26c00e4083fbb30005a4812c085b495000044802a02136800160bd744001e081462900042080080806f9b000550800c0cc5780088080038b14d55880f00800119080023903cc790296020774004097281c0060082190b0000b48012080227503ee98807252476c00424b327000660833ba100029480de0cdff800a208004c100cce481b80812e6b0003dc813008006cd0c2fdc813801cfd4000e084bef90000b8807e0803cdf0008d480041aac6c00446890e400060800d8d2e74108018025e200006080ae61000464800c8a91fc00a204ba480214dacc7001e8080068308c9808012080f3fb00161c800a02a558000e080b5ab0017ec8036080006b04c3c0802205f79c000c492b340056080002f0f17488094808c5001e00804b0b0044d082be0801f01048f6c80660ecf8801640806e77007cc08028077d90003e21c794004e118b98002a,
  0x8001df080023901fa3d0042133480006a17c724001a09c7e8002a47d584004c01fddc0122080161531005880900814c65000e18819cb55ab003449c19b800460800a751d9b74806253a2a8001e0801e13022c6480100a70b8100000c804259c1a80054bbc5900030b02bf0017c4c5b3801025079f40102081309100161080462fde1c005416985400061bdc500066080303700bff4801805502c001214ec500044354b4800300800fa700f3f880fa09e411500000c80ec0800dc7002354815408013ff01c56c81761b4418002a0800a8b00215c8072374cb000ee0270fc006008772d9000054813a049b4001e60800409122d74802a08000e52283a0807008043e7002340801e063fcc000886eb4c012a08013ed00b3a0800c0802ff90009d8801808004550f49f880120802239000c24800652c8d80054080c8570001808062,
  0x8022bd0a4910800c01b3d8002c08038dd004f008016080907300198c80260a2c6250000088070cb5818003c0800b5d8fee9080ea0801f4b00f684810a084791b00020882c8080010d017d48807e057a14057c0804ce1002844800601e22800140800a133dc850801808018b90059e08016d5f20400081c47dc002808026d5002b7480146692e40048625a14004201e20800340d1f70000802dfa00066080521300efd48010081d61d000aec80380803cdd000fd4801e68b958011808000290c6f7880ec081159d002a80802208004690a481480500818df10004b4803c0800829012b2c8006406438003c08070cf00046080220801a03010854829a08055b10016f8823a02646c0192080bd71000c90800c08042c50007988014080316d06abb08082173fdc00800d5d1c00160801b2f02d2a08032080154101fb5c804e9bdbe00006080114707a69c803403a23c002608012b5061e2080ae,
  0x3269c004de08016cf14c904801808411910000fc802618d0e80012153074000ca9e34400160802e970061e0801a01efdc005a08004430bb328803c0800d690094c08022080ddab00507c804e522a20003c08209030002b8800808006ad006fb88030a0a46800420804bdf01a72c80460800bfb03f1f880e4080006b024f60800c0802221012ac88062088cce70000bc800a6762f0005613589c0028278994000c080026b03c834800e080037301b9808024039b980216080399100e4c486400800c41002fc4800e081907b0003b0805a05123c008e08007cd02f7608014080448301d1288046258dd400206dd444002808001b11d3694801e9b952000260829b630009ec8022080a5a7000810806e08015372bc6e4806008dfe0b000014800c08a986500007c801c0801d9500560480260803b110014388016082767f0001a4801808a7440042035a48003c080002508000c1519001003008021f5002a608018,
  0x3a24c00167570b00030023970002c080562300ad78801e036b5c00120c9928003028eb18004009dbd8002013e2d80010080003b2965088008080f67f000b08803c082b883000610800a0803437010b8480065714700072080557900acec80020886101000028804808006a35c2618806cbacac00084080361100f62880ac01d820016408001c9080059501574900e808005bf2906b885a213c604007608005d507a08880420801ecb007adc802a080071f005640809e0804ac5003ecc8042080059f050e008004080063d19f428803808052810006e880360591ec00d608014a10337b080320368cc0016a36f200042080146f00f2948126372ff0002c15869800404820b80032080416b05aefc8052082a70003204c22c0006084d07d00014080180800161023cb0801c080095f14fe0880e66108ac00707540bc0018058f8c000c080a0b70001a48392,
  0xc54a08001a0820a55000c5c800a08001f30800241013e61003e08419e30003ac805e347aa800d2080049d04e5dc811608051df00524887ce080904f0059ec80220801877126f488030080432500037880080800a7b00183880120713ec000407d2ec00ce0800827002380801e3f940c0036568508003a2434d4007208000670346808024080489703b448802a042624002002a07c00240800509017084800408241390003cc80740801655022664807c080007102daa480d80801541067f5c809e1bc1a8037617426400420800083077f8884e008000c737e078806e080531d02068c8048080597b011d64801808329b70002d48006080413f00d070801c021a680018080022d00c2e880480800c2f0f7ba880180409680020996808003493b46000380803143010a508036635ef4001009dd7c000c0800c7702c0c48032077e48009408000bf06d1408084081a309000ca882701d9838000e,
  0x40e81c00140803cd10091fc805808003c70334d48050080006d020cbc807ebf43b8004808000d307fb98806c1a3200032409bf0802ce0adfac001201a358003c0b6e800042080224f024f9c801e080003b0e88c0800e0512740034426abc0044080d7450003c4801808006fb84a7d4804e08014d50040888070035c580006080061700da7c801a0852a6f000178805a0800425006974809008002f900e284800401c02c000c166af40026080012500e638805a0e9c74031cb6eecc025419c63c01c81189c4003006893c0034080035f985c7481f4585c8c003a153e4000540800c4100d1b8800601c2fc002c081aeab00031c801c080043f095754806e3c7ee0002a08008f9002cd480660814137003800802208174a90024fc80060800d3f00b55080121e9d5c0020080109100140c800a02b128009008020c3068208801401da700004,
  0x800359a8db6c805a18bf2800321a575c00280df1c40302080169f0e0b008066080035b080050900e05501480800265007bfc81ee8cd2480042080006d08007db02392500d20800565015860801c08002f90b77f880060e11ec001208000c101bdf881fa56b2d4015a1a92b0006c080026b00cf18803c0800119080036d069541001a0801003018cd4804888cd54003c11d35c000a135ab0000208914090000ec800c08003d7014e9480040806e95000324805a080399b006828807e05a15c00266dc15000d001e690040e73b78c0032083b70002808018e51ff9e0800eb6ff54008a0a6310001cb6da9804bc05b6800032081452b0008fc804e5bc1800018042cb0000c08d6cb700003880120854e99000034809408183410003fc800e0242b000404bfb700006084e4bb0003cc801e03769800420c6714000e080b88500015880100801db3000f788036,
  0x34ed60004608018df233a8480c2080224b006df08040168630005408052ab01da18803c081a75b00009080e6080130d003454817ad3c9d001bc080343700bc6883d80800097018c08800c0800af315a0908022165bc4001208000a70fc4f88030083a5e90000788018140e6800860801cc900085480ae08002d752e9b080a008064ab001c508008281180001e0800481009e0c800aa00d7000540c0d98001e088af9b000084806808003550109fc80340809ebf0001a4808a0800f5361c50080540801997002748803e027854007c080016f041a0c85780800f5900a0cc8010034d1c00da19f2e000280fd71000324a92ac01f297c2c800120aec5c001e50564800880edc4800180806c5f011c5880420803dc1019ca4803208028d50085008022080026b131b7480b60465500022753b9400ba0805c0f0083b880180f1398001a08071d101afcc803c083b4ef00008c8028,
  0x8000df184b24801808045ef00aa7c80182126ac0092023560022c0800175113d488018050a18002c6ead40004c08004cf37771880540801dc50027008024080db67000978806008471dd000078804a03641c001208036e30004408030080036d0047e0805e882834008a080f925000d50803208004b1004624804c0bc8bc001a43a1e000241c6088000481a53000c8080002f14cc00819624c2dc05160801843000e58805c09d162300001080060800599d68a94806c08002c500b34480360805411000ca0803008004e100d340801e080085f00588480780803ca700143c800c08458e10001e48012d70258003608000e913558c802e0a14f000a8080014b41d6c0801804fa70001e08024df0019bc80080800301080052f0069dd0004081dfe100039c801a02118800300815be10001d8800a0801567204f0c801a08009598409a08054b7e7b800f408001b1009f308026080041b89bcdc805402618c007e,
  0x8009d900bb508032080509300394c802e02d690005c049f780102147cec000c080050300946c805808170ef0013ec80300229ec0002080007f08000e303dc4900540be220001e08003f102e26480283cfb940150089807500003c8068081f2fb000344863a0802309044790800e0802e6f00a4a4803c947ccc0016080035900a1708050080108701ff1080041000049b05c0880184433280050299e58003c0a5100002a0c9d04003c03553c00103af94401081a26bc00a43321bc004687b250000e08005a700fa34802e036198005603b29c001c08038d50257ac80020915207000010801c08020fb06b538805026ec480012080fc290008fc80dc12f9e4000c080708d00036c800808015d700114480360835bed00080880b208001f30088d480420403e000ba0800b57041664801e0800b5109813081701d5cd0037801e3200070080296504f440804e,
  0x28d490001e039c3c000808d274f00001c800c9b1214001017df54000e01beb000180e3b6000420288f40040083765500063c849e080050b0c1f20830c01dad8008602a31c001e08009f7005f80804e08014d501522480428013a00016080011b080017503be5d0068080a74500070c8004080564d0097bc802408025b102634c804408566630000348078028a540096b0fab00028080003b0800097ce12a10026121a7401069a7d4800ba08028d500933c801e0810f1b0036188020080019100e588802a42a8d400420800aa95231008028080035b01ad908068922be0002e1960bc05a00800b5d00d2cc8140101fd4002a080096b02c470803c0803401001ec880181711a8001208000bf08000e501384d006a032c70002a01b60c00140a51cc00be0800a616893b8801e0803ba500c06c804a1522480030082426f000388801c08026dd0d95308012100001db536bc816e,
  0xdc8a2c003008010bb001c44802a0803e5700e748802408004fd0183308020080036d17c9f08094080023bbfaa68804a1a3e6c004608148e7000648801a05e4d4003c32855c01ec01ca540172033420001208001fd54702c801801e45c005a0811ec90002e88056083154100010480a0097be400c6081cfe50007e083680c5ad000301bd4300004080179f27ea78809e03fd7c004808000ef05de8c8094aaf6f400bc08016b5001094802810b20400505c0f5c004c019e5400080890feb0000c4800c080005908001510c665d0024080022d062b2480520808f53000f608024089bc8002a0b511c00b40800c11790284819a25adc8014e08069490003cc80f618e160011008006d9003b008166045aec01566ffd080092080017f0106b4814a0d3870004608a5029000024810e080fd67004068802a0802b27001eb4802c0801cf90c77b48030081173b00014c8016,
  0x849cb500044c802a09654800060e6504008239d33800680800f4d002f6880b42c5540000a0801db300081c80300808639000564803e02f810004e0aabf40028080068507704c82a80801367016d8c839608023dd10d0a8802208003cbad2be4804228b7e00048717690006614f6c400c87d336c02b00bdd440014d4f864003a080068300c5b8800e08008f500de7c802a63c12800360807e5500267480060805b4b00053080240800be9002698800a5044d4003e080064d2eb608804c34cfe000060839ffb000144804e277278001e04479c009e67b4c00030080004703482080820801d3502d0e4801406c9ac025208007db005290831608000df04164c80020801e4d0dd56080280803d79018270820c1b84b801420a017c00c80c3d0c000c0801fb500637c8016080003506f2a08030080940003c0800aa9023e9880d49dcea0000a,
  0x81e5750004b08012843bdc00540804a5d0003b480c846767403e4a491a400100c8acc00cc080e4c70001448002080004308003f504367100840dc9e8002e0801949001adc802008010af16b05c8022021768008c0800c2f0021d080220805ffb021c84800c4a9c64001283f3d0003605748c0006094951b000018801e082709b00006c80200801a2d01f25c80583a998c0014081434b0004ac8016039378003604ec24001a080011b0312b880960803dcf0025e4809408470510002f480180308340012080000d724e30801808026270037e0806c0806e45000378801a1cc28c000605864800783adf98002408015cd01d2908004b3f2f8003c2164b000ae3d89b4001a0864bf700004087721c3dc4002a0871f2900004880021552cc0010ca8a8c0020084abe50000f4803021d0cc0004081be65000084801204564800660804ac3006aec8038,
  0x80229100d920800e42c2fc00060800f950060288022081297d002d6c802008220db000cbc80de056cf801aa08030290486ec81c808006a36017b483420801993017350804808006f124c700803a01ff44001e5de6d00048c30b40007a0465bc002e080116f422b508042a2a644001a0802b55007b98803a98ecbc00c80820257000fac80a208020fb04cf9080841e4be80052080019986fba480180802ddf02c514800c0805cf900210c805a041a780018af8a0800180475f80018080e1f70003188032080065500a42c804c08000c1133c4481be08270430002c083e24813d4010a0809d550050f8812013415800a6086a3c003e1f19e00034852138001402c21000160446ac0030081752700075c8056080018d15908880960825361000704800c6266b4000a6624c0005c0800fd1048518800c2c423000a6036a74004808007cf4e462c8012,
  0x8002e71487dc802c055acc00060800cb9004ee8806ccf7000001007ff2000320807ba100112482680804c0702f4cc80724bcdf8020608003ad0048f48204080adff00b74481900ee2fc00360dc7880062080083f0109b480520800301155c40807e0800a75003fe4800e023af8005834ab98004a08002950306948012080359b0067408010067c20002a08c4240090080238f0048cc8038080062f0dde648012080b68300017880c0080220f005938804e0804c15000d3c802e08008a5002a60806e2567fc002808044bf000594801e0954333000018801a06908c002a0800b5705dd108012084b0d100006483180802717006b2c809408003f51b669c81fe0800eb916d7a8800c237ae001aa080005318d104802a0807993014c588020080010d315118807608000bf95220c802c08acd7100001c8004081ff1b000a5c806e08005e704ced08054080490300060881180bfd7800c00819b3d001a88809c080001d0f61808090,
  0x80007f06480080380b7a9000421212a4006c0801639000e6c800608079af0008d8803006b7e8001c080018d0800397039b71002a167bec0006ba22b0001e08003c70163a480380823e090001ac805e0801e0b026d78807408016d30096e0805e0ff234002c2476b400520577c800420804fa50289ec804a08000b5165af0800402896800aa0806d5d002b7c800a08003050204608024142398007217ae040054080824f001b24808c080017b0133dc834e0e2948004c0810ccd0028808378089eeeb000030809e080224b000adc808428084c00120800fe93a79d8805e0806c65007c448006080005908000a34fb1e1005008078850166c08036c1e494002831c44c00540c639c001e0fca2000560817c630012ec801006f05401380808e7900057c80146b67bc001e079d80003c0a9775700000880169fa734002404db5c00320b527000ca0800d550021b48030,
  0x80184300230c80821bb6a0007a0a70ec004608eab7500006081022447c401e6080d17100501084aa0878f2900002482460a5ab000084626e0001272ffc40016367c5000300924f0002c08000a308000ef01c359001e0800f2912766c80600476e40036082a12b000c70801808003f5015b00803c5543c8006ac8b6ec0032080b3c5000610801e8afff400040801163005a9c809208023e3000d18805808041650092588044080011504a6f080820816f7f0003fc808008011a70ef0a4800c0800133080018d0163b5000403711c00420edbe800a408020e300fac0810225735c007e0800529015640805a150884006a8fea28006808729806c408087c50001e0802a68225400302a042c004e0803dbb0610508018c217e0009801a0f0007649bad40102080132d06f540800e12364c00040805c4700027c80182b358400de0bd7500018,
  0x21f4140008080c8cf006a7c8022080483d0022e0801208b3d7f000024801e337080004e0808dc500038483240cc414006008001a5089544800807f4bc00be08014e30026d0803e095524004608011a7030d6880aa08014b100157c801c080009701d36480140c53cc50000048070080103f002a6c806854a68400a00801459001044806e08007ed00972880540800151ab9ce08034081d6db00043881fe08213f1000e4c805c080c0d900039481900802135026724802a0802a970214b0805a08005db08efd48068080485900038c800408006df1ad714800808184df000fdc803c080062303668c82a601ec50034e0800f430f651480724cb470001e02f804002e08019ed089cb8804e34c67400480800ffd00d7f48018076284000e046c60007e053a1400422b7a2000be065e2c004e2ad7e8009c0800119080028100eeb100ea06a4f4003803310400160800cb50c5ee0800808b4300036,
  0x80166f0069cc8042080417702fdf0803206142c0084a1fb4c0034080059500b88c805619ad70003c083b9e70002f88018080307901ae4880280388c8004e0801273008814821e0ceec000a8953090024c01b7d8000401fd70001235c4fc004808004a325bfb4803c069cfc004a4513d0002e43167c0096080055d0049688122080e46d00511c802408b4c6d0000648046084c03f0002d0803c67ae08001e1645a4002618f6b0002e08aba9700008480560800137572b28817408006a308d70080460800095060f84809c080b82d005cdc807e0993c0024e080048b18106c8024080060d2c5c0480223ae4380012080091d72456c80e40a7bd4005008005e700b57c81083089d400d20b8438022c7ad780004a08013f9018c64806009c96030000148004020c940068dc12b400400883f15000084814c01dc6c016e081c079000e608016,
  0x7169e8000c080031d476280810a08000d302457480960807ea7002140804208000e3080015d12add5000408001c128902c80364fdfb800240f6600015e6ea89c003c0800a93013474803408002bd0066e481760800d3d162e388040080cb9900727880f004eeb8003645b5a400e6080ab71000220813c08130eb0001c88216080809501148481c20805c2f02c56880060801d53000bc4808608070bb00196080300800815635ec0802a080012500fa7c800c0800df3001204807e2df988001e0833dc70000dc805a08001fd014ac880160801b2f00dbb480382574dc000c08122b30019dc8064081d57500021c802608001991d0de0803408005cb012e58800202378c003c02771c004c69177c02480800251008414803002957c000c08133c70001fc80763065100116be2f140142080094d168f0082be8c564400b00c9c96d000004802a08009f7037730801e6ace94000c54260c001c08066f50002948018,
  0x3ec030032808001c908001cf01ffe1001e02c394005c02165c0046b2596000d2080071f7ccdf48048100009d1f4304801e080793f00f81080260800f59115b1c8076080ca070035e8802608014590017ec809c0801cb5005d4c804208bab00180113e9002800800e6b0118b080086e12600012021c8c002a080358f0035688016080783d00041480722880780006053fc400380800599004204804e0812dd3000d00800401f038005a041acc001a0a92d0009603275c00220800df35c1420801208008e9009e34803208000a708000d312fdb9008eb0b0ec007a0802c2f07cd38805a1511bc00ae0869fbf00009880820c04d400e0081036300163480820800bc3102db08272092e08900001c80646b7fb40020162d940084032e34024a08014711bfa98808c08006490112f0811a256afc014e08000470df2c0801260d584003e080010f0dd96080300804ac50085408094,
  0x63b88400ea8a71c000f008002cf005c2080280802c770788d080b402740800304aa9d8000c080010708001154e73b10018080044f82f68080560806b2700385c80040800133080025100bcf5006808003d10a59f4801605b89000380267a0005a080077321208c800c03bb54000a38cb8000960e000400440c888400de08000679b42b0803a080008908003130211ed002a08000bf1672c880060800cb3004d04800e0800c771508e0803008006c50026c0816642eb740158189be401ea081acfb0003f0815e08002dd0063dc803a080008b039e40800282e974011e0e1300007a0805ea50024048022080d177003b28803208009f701765c8172080030502da80802c87b0d800b8117a080024080189d01a850805a0202140056080059302a47080ae94c324002207971000620803a6700970480820326b8000c08007d3d63fb0803008583010000f08080080155f00473080704e09300110,
]

theorem S0 : RSFrame.seg 52999939000000 52999939995854 0x410400000110500114000114100000414410014410104104000000110014410004104414504504004504510010510404510514104100000014410510514504115555104514455514450014550510515555144551044415555504510555555455515551545555551554455545555555155551554555454515551451555455515551555515555555555455515555555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999938991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52999939000000 52999940000000 52999939995854 0x410400000110500114000114100000414410014410104104000000110014410004104414504504004504510010510404510514104100000014410510514504115555104514455514450014550510515555144551044415555504510555555455515551545555551554455545555555155551554555454515551451555455515551555515555555555455515555555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999939 * 1000000 ≤ n → n < 52999940 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999939000000 52999938991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999939 <= b) (hhi : b < 52999940) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999939 52999940 RSData.cov b hb hlo hhi
