-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999698
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:12.084955+00:00
-- url     : https://prove2.me/submissions/21e3c44f-9ede-4d66-b378-c14fa4c44f93

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999698. Every even n in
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
  0x806d6100280480640a085400b60801ecb00185880241265b0000c01c47800462207c4000208001f3080025101a829010091318800501489a80012c553ac0064080187d0aaed480500801f910a103c80160800515003390800208020890007f480300a1414000a481f9800b6168694004808121b7000494803c0800d134df494802e0820d47000618801e08000bf08000d313c7ad011c0814cdd00124c809c0961ce900001480e80800233039654865002bd5c0034139df4000203514000786d54f00082080136d01a3ac800c73746c003608009357def6880900801b73071538809808000d383e958801e4c19fc007608012b33ca0b0800c0802bf9005598800e6bfeac000a080092f0e6628801e08019b500dbfc801a0d8a8800f408003fd045630806e080152b000c2c80060800101055198801e08024df001214804c0800f1701980c80320800bc300a370805202cacc009208031990019a895e8,
  0x8001df0800251057b01006a08026c3003864802608002812e00a0802e08043c700f414802cc5e2ec002a080991f001648800608141b9000794802a043f480010080a4c3009f78800e0215a4005a08116f30003f8811e2acce4000608003b9915840844c14d7e8002e08002590340448098082b26500016c80820bb4e80008080a0c9000898806628363c0078080022d80fec48256081032b0001e0805c8a25180102bf9014002279902000686a94f0000a1771bc0036080139101e330800882ba4000222b50e400680959b4001e080d70b00011080a0076ad00020671ab0002807bde000260827cb5000a0480040be89c002a0801bbf168fa8806008234b900007880c60800b57014c64800c07056c004e08fcc4d00001880ae080ae67000684807e0d986000900ee500029608047c3002bcc832808008bf270aa4813e0800e27252b28800e0804ac5002f848030,
  0x8013d52ed4408004084c48001e080006b0367ec803202a518000a0800b3f00f63c800c084aee100003c802c0800407004784802408001153b9fd48046080010d0227408014080bd8b000898800a2ae52c000c06f36c002a0800d1f01e4f8801a0806f65003e6c8028080259f00c1d480320803509003430800a523e24005a077bc800f808006830033e880cc080114701a02080340800199742d8882720811d650011bc811808b9d4032a0375f0000208006f7157dd4804608002f9080062f004c81004408000658705c8805808009ef036fa8802c080116f0e057080122b163c002a0804717000a88801624861c00cc08000fb08001bb0133d500200270740004080007fb961fc800e0d0c30009a0220d4004e065b80008c0800b8d026138805a0e789c000a835fe0000c7c3e7800506b92b8004c6a4df001ce42cb4c003630db78000e0353b4006408269a10000848032,
  0x8118c70005688070080103d0e5a88801e0807d330003fc801808000d3080011b035b5d005008026f5009e14801c0808fef002b748062139930001c34b6a80024080013d02f91080801321f0002805bda0000808011a7297a70811808000679fdda0810e080078b002bd481b636caf8024808064850134088454022560012008008ad003d20801a0803ae50071ec8022ca3f98001a03664c001c08186d90000fc808c08000e35359348012080167501e500800a082072f0001a4800e080146f004e50800608002235e9fac80301d00e4002a04957000660ae70c00245441cc00540a44a40048080107903df648046089fb8100001880301d5f080008080007108003d10be6b900480805219004018803a0804ce1001194806e0840c1f0001188072092684022e0320d8004c127830081c4c1b08001208012c104166480061f8978000c08000a308000e51001d10044348cb8001e02857c0006,
  0xbc87802c20871d470000248186080e40100064883920999c1f00001c800c16378400060801a3f070b70801837f9000028034470001228af1c00020801e0b0b1da880420802c0900db4c806404284c00720801f39006ca880421813d4002c0800a6f01030c80b8080546d0005c48018171fb4021808053ff001ba483720e0df8000c0650300094080125f00e8088012080009d080048102bddd0038063d340018aa464400060808edb00029880c40801945011df0804808706f300006080060800a1300a0bc802408004930a8b0481040800ab500250c81fc0800f4701b1bc80ba0b6208002408015830bdbd080420803e2300963c805c08007c3d1f4ec80460811aa1000648802a080008b0c9f24800608008db021e58802619744400240800089507cd4800a08003972c7fc0803021522003bc242b4800d2030fa4001608000710365888012080fe6300015c8014bb7cd400480819ab70001048012,
  0x805b3d009218803a0802e0701bbc4800c0e5b3c000c076b84002a0800c6d005a9080123063cc0042c499c8000608086ef01029c800608004430411908012d9ae44001a0804ed100afa88042080d709001054804017fa2400060800de70035e880687bd378000a5380bc001487a024002208141af00238880f608122ab000bdc805a08010e7011dd8805a4801a40038189c6401420800dbd0146108008080230900208087380807fb50022d0809a08030ef0793a48026082fdd3000050800a08019fd00201c803c08028db04914c80a80800805d07a0c8014961454002208005115fdc48800806d0d8001c08002f504a700800e0800355008d7480060823c110002488010081d8910001088032083f0c00300c3434002408392ff00047c8054080087100cf7c801e036428003ab1bcdc0014464fec00720800347080050b008c99003c0800191010ab08072080871d0007cc800a083e0330001f88068,
  0x8012af23fc6c80220800f670026a080c26f2164003c08014bd0022b4804001cc5c000208009fd011ba080600822067000460800a08027a70016bc801802568c00141495b4003ab0d180002a09d7ac003c0a9674005408009e301eb4c800c08003d7616c8c801834b5dc00323894a00078210cd005224b7c94046c263874001e2e03380020080fe4b000598802e0801cf3002b4480060e7a50004a0bbf22d000004800a09ff8ef00001880480ffbb80014045d30008206642c000801b9bc006008026530021ec80041425fc000c08002510086c4800208001f7080032b00e6d9008808000b54732c880320c181c004c039d5c0026080049d3976c0804804b010000608019db0cb8f48016830598004408013eb0252108124080d4e700850880261c22bc05528bc9d802e208035e702fa1c804e0800bc30150388018137ff80030,
  0x100000d3f2dd480341cedbc0026272d8800121219c400040801cb70075cc803008001fd024f54802a08004630e8bd8805c08005571d70d0801c0ed1c8000c0800d8107f1a080b408024cb00c8e8803814084800040381c000447784d80246080033d0434e48226080004305ca6080f801cb5000765f24f400660afc6800aa938a74008808004c702aec48020dc201c00b80817d7300020480366c7728003e068efc00040cebd4001a057080005808038990023d08090080438d0008d080380578c0000608026c00826f0a5000600809d97002df081e808015c5009f20803c0800ed517e1a8861c0801d8713c170800208b3aeb00001c803a02b968001a02864c000c082d6830008d4802808003051cdf7c80080b216c002208012bf01d8388038080629b0008088004679c50003e08052150102bc800408ae21100002480aa14dc88002a,
  0x80281b0021fc800e080e053000340804008008530348c0801a08637570000ac80121183b8001e0827eef0000a4802801f8fc00c65f54100008c7acc000060814add000ed480120892700028080147502fac08246081f4ef00015c8686614a980024373660006c080170f006a58803c0808951005e9080427de8c4001c09d4dc0008080015b1c5cdc800a08000950285f08014080013d080033d03d479009402d120003e08013490015f480480800829001cdc800618ae58000a080a69100a674801802af5400020800527007f0080280806b23000cf0803808002d7005b40805208000fb08002b30409ed003008006c503852c80a2092b6800500265b8016e08002ef01dc9c80163fc4b000360f6bdc008c191b04051c0223b401f0249e04005021673400ac03cd5c002a05a588005cdded90001008003fd1cfa70801213cee40078c253740020,
  0x9dd94002608018d100c9b880120bf62c004c221c3400182bca3406440800a6f3cc164800a14829000421c170c00a405d25c0046c48dc8004802e4e8002c081e3ef000c50800a0826b2b0001bc800c08002b3080071300729d0012080003d080006108acc10098081707100037081ec044cf8000608215470000d4800a09059ad0000188066802a64000e080042d008b70804c0800943416928801e082b4410004ec80123facf8001e080028703a3d4802008005cb007544805848a86c003828e314002809576c013a0805921000c98802208000950826bc801e080f1e7000378811002fbb801900806a2b001128867a083cdfd0000bc803a080142103d950809e08094130022cc80160800977492348800222cc3c00160ba408001a080c9af000244803a08002c501a2b080500800223022df08070080204700ab90802609370c001608001d300dbd88096080045d004a4c8002080614b0007288076,
  0x8012b302438c801804f9b4002808323590000fc8050084ccc9000254802e0800cfb0ad2088038088d9fd000118807c0800ffb018c008036080220f042d2c80d408167810019dc800408001e7008b14803c0384cc00360800e6b1203008014a7d458003408007cd054c908014065108005a6e2f1c00a808084af007d5c801e2ec828004c080715d00351080bc1c971800d208025810304348430080e2f300438c809e083d84300006880480801c3d00491880b40802443000f408018800bf000d6035904004808014590e86748008081993900031481320844b09000160804cc4d8680036080040f02b20c8006024150003808016c3000e60803408006ad029ef880240b8ef0002053d130007c0801b6b016cc88024092130000c08003b300ea18802608071150027ec801e080d4930007d0803c080b2a900363880580802d430013c880780995a27000018803e080003b0b2ad4803a08082850013f8801e6b172c0054,
  0x800cf1002b1080a20c672400040800755235b9c802a392d30004e10992c00d80822d770001bc8032080283f0ccfe08148080004f03cbd0802a08009430479f480540371340014549b5400100bada40008ce33cc003a4e0b88005a02621401b2b2a0b0056208001990a2dec815e082dc010000b080100802a13067ef0806e08004cf015404801e450c88004602cba4000c08468df00003c804405ed8c0018080dc850011b4801608a0f0001a08000b50525bc801c0c576c0066084800b000258800c0800737004c20800602415c007e0806e45001278801a0816a7700026c8030258434007e1dc8e800ba082674f00008c80700802afb007a6481dc0ff07400fc08006cd008da48532080004f15ca2080ea08055b1000954801292c2f8003e79a2240054162ebc000a117810002a080166d0dd694806208013d9034ee880340716100086,
  0x8002b3263568863808030df00275881000800377548298801a080bf0b00523c802208015650012f080026bd1040028b0672400a208012230017b880080807603001838800c08119ed000d3080780801613000a40801008002870070e080140951f8005a080a5df003344800c7690e40046bdff60003008000c70561c0803c2691d8005c080141b009fb080040339d800720805897001b0c800e02e808004e08002dd03370c801217817800be080018501311c800c0a7d3c002c098084009a0802dd3001b488060082accd00013880180804c93010ea880de0800ec3064104806e0800e27004ba0810c08063d9000af885ae0bfc5a7000004805202d91800e0bfe6a80006080561500167c80120828d050000b8803005ec1800040803745003e70804a16ae1c001e080084100d6a0802e0807d63004fa48072080f4450016e0805a04236c003208001a300900880280809539003af8803602accc006e,
  0x8425a800d84da00800643b7f90002a0800095091fec8006068f700024046ab8005a49aa240030080cb17002bbc8048084a36f0000fc802c13b5fc002e0800977122490801208001fd080033b04791d00140806f5300034c802408003d701c51c800608ac6a50000d0801e081c0fd0001c4803a08049030011a08044080fd31000208801c0863d5100006080840802581013f3880ae022e54043e1e52800122ca71140370044124001407df1400160807a11000918800c08000c564fd1080800800af10423d0805a2c609c002a048c08000408099850002a0803e0834a6b0000648016089b4230000a880500800869002d5880640804b770068d080200800347058330800408000e95bd988801408029ed023360800c080181d0183088004079bc0000e0804bf100ae048064dc8a74000e0803cb500af40803c18b278008a082f32f00006480944b5004003e080074f0daed080c0040ff0001c,
  0x80257301bcb880b408003c7071560807e08025430763f480280800b7b04293c80320801e17022ab08030080946d005b3081000eab10002c02b738000411c37000d2415c8c007805073c00c6080025108004a301ac71004e0805c4d001104803e09369b70000288004080084107fbf080860800a7f0072bc800408101810059f4812006ce9403fe0dca600084198b480006681c94003c08032b300166c8018028e7c0004456f84010a0800af3001688803602a85c009a080011b140a48804408003fdad1ce080a808003a108005a700b5f1006a2951ac01fa08007f7010ce88090081c5a3000098800403846000060acda9d00000c803608004b1b17548801e0864ce7000084805c080524300b734800a7971600020080010f229d2080100db780002444fce8002408178190000f08014080cad9002af880460f4efc004e57f9600092455824010290041800c00833acf0001288708,
  0x80279b00eb4c800a3a29f0001a04dd74000ab58a9800300801a230010f88096cd49f4001e1baa40000c0800251085de880240655e000684b8810001c080015d0764e8800c08049df0011408006080001f6fa4dc804808029f3001aac80321f924000a005b500005c89385801720d0fa40144080019101ac7c81b253a98803960823c5700008c800c9e8abc00c408000c701437c804a14e7f8002808000ef012948803e0809467005e1c80c4080be8b0013ec803208002830800313006d61003a2b7a24000208003df051608801864a2d8009a08068ed01e5f480185f4174001e0804253000858800c088b00002c9632f800cc0776b000be081356100063c801a08731ed000160808e080235900b9648012087577500006081b008000590461408026080116302d99480060b765d300000881c8647eb800a0671bc8017a0804ac3001d7c80b0081718b00011c801e,
  0x8038c90126e4801408065110031b4803a08021f101e078800c080d1810082808006080614b01ab2c80d82a0aec004e1bb628005c054ad0000a080033b4343048068080040f080078d0037c501542f86bc017408010c10116ac8072080365307207880603c3c7800082ca0f80048497938002a1c680400f0084ac470002b4803a089b6750000f0805a0800acf9c965480120990780002080321d02f3b480460800199013a88802c0803e6500079080880801169001a408020074800000c08385d900044880240801981003b60804e080044302d9ac80e836c1bc00ae08012c102b6688042080009713f68c80c21925f0003608016f9000cc480ae089896500005880820800139080094300bbed03620800d0f02bb408228024a90004801b9a0010008183b9000ba080b01250000010699f600080043360002a080026900943480b2152b0800181ca7a8002a034c2c0038080371b0440fc80a8,
  0x8039bb01c11c80361019a000320804f070251bc8006055e50009a0803139018444801208005f31c540880860800b111d992c802e0da7f0008ab03c6400c008015cd01854c81ec17cafc007a59539000180f9220000a0877d7d000114804208bfecf000048804e08010913bd7bc80e60803085003fa080300cecc00078080be070009b0801e083807b0003d480d608011c50016c8813e0801efd153234807e0835bf300015081ce08009a90d113c819808acd470000248020b35394003c0805d0b0003ac802a0807c1b0014f880240809e2d007c308006080455500d7d480a01ab2e4005023a044003008018df17235481fe08004b1012388801c105db000c0080c109000d5080bc1933b8019c0801ae304f4a0800c778c68002408002c50b9dc08012089e869000054803c9646740002080a1c5004f6080540803be1002d3880d8080033b08a0e88258084251500039881440802627000b3080c657c3ec0028,
  0x825bfb00013c823235b020001e8ea37c003004e11400661a04d8006c08032b3004fe08008080014b02189080540f8f7800220800223080035b02325d001e08001f303eb6880360800a8500c21c80d80805b79000354800c0814dcd00012c803208023950023f0803a02310c00320802185091a488028024fd8001801d1480012080595701ad24805c034b94003c06b53c03b4080048108b4d4801e081b4190008c080b2082aee300017480d402d80c000c2a754400940809b350015cc802a0a5420002408086990004688006080033d08d774805a0800f4d016c08803008002f5017f28801206840c001809e9f4007e08011a7007f08809e0617140004821a3c0096080c979000318800808000970800191046e39003c037cd0002a0800ed503afc4804608002a502e290803002d6900048bd01e0000c1b7e18003c1a4bd0006201dd3400e40800665005564801c,
  0x802077000ff08068076c60001c0863875000048804e0803979000a14801801fc8c00b402430c00c608003371b2fe880da0ad7640250227f9401aa08018df06fd808048080118d249c30801e0666fc001e08011ef025a5880260800fad000f94801e08007ed2ba9b0802208000ad055a4c803e08030d100c79080720800337009afc80460800053533dc0801a080090700d14480121b7fa80012083c79f00058c8004080012511cfac80320820d8002201af3400740804b7701253c8216682880023a0865299000164818cd66cfc014a08000970800233018861024c14cdb8001c0802203009e70801820c0a0001808001610879f0800e08bcfc002e0802c1701eaf8800e1db88c002e0800d2b163ec0804203c4a4000802d3f4001e1ec9b000520803e2900078c809c0800337018bdc802a04104000200800b57001700800a677cac0024838b3c002a0802f1102475080e6,
  0x151da4007c4700340038080387d0033ac80300626bc00a2469e38007808006472e1518804c9f42f0000c080e5070060d880505b0ac8000c0922400060d46c00006c28544803e208025cf00315c8084142f2c002c4412740070067944007808035d5036dbc805a138a80000c06cfd8027e080033d01acd4807653bf8000501eb7a00072a805ec002a9cac8800040800db71722608086098d4c007e08083e90008f880040852cb70000308050036fd00010081d7f70005d0801a07687400a604317000a2080006105bca480200809d9700043c806a08053db004d588050033bf8026408002e3015a30821488db9800c60802ea500bae480a20de2b80026080a5fb00d7e4806608004fd199180802409422800664dae6c0028080904f00554482e408eb26500001c8084080772101bbcc8018080359b010bd48016,
  0x8b8bcb000044801c3e318400320afb98000a990f5400240803b2d008454804808002dd04cdc4806c067dc4000c08009c7003cb4806c2d401400200fa3ac000a080010100e3d08122091a4870000148040080c27d0010148050080004306f6dc8136080354100e760857e50c56c0072101d4000240bc318013e0801ea114c00c8016080835d00f690803008001e70085b0802a0c1fd400840a407c0078080187f000aec80320821acd000940801c08005cb002b98802c0822b71000110800a080d12f007a7c8074154b7c00ee0411a8000c080024b04efc0807a5df614039a970e48009c080590301b120803e080123700176c8042080011b00d96080180c37f0001c0813a2d0025f880f00826f8d000348806e08012df00ef9c804601ce30022e1f7a9c014a206040003208321c004c13a4b4000806352c001e08000f100f068800c627da0001e,
  0x81daf70000e4802401d094001e08143470000d8802c080006d06dde08054080b1f10006c8805804d418008408009770108c0805008001cd00c520800a1242b4001e0493b001160800449004484818a08003b303aef0806e08007b5407bc483a808036d100071c8018080f4af0001ac8088080570b001c5c80302036ac003208001bb0295a0827c034c4800220800a3901bad480321966c00010080cdf700126080140803fad01f828801c08003d115294080080801cf9190730800c140ff8003a080eb610008348066080ac09000fd8801e080008b15b16c803008045f504de2c80080b9aec0052950ad8003031b5880476066364000a020328001e0800049116d548008039524005e08949f70000608008080029506c6b083d208698e700007c8268129d2c00140bcf24000689bef80016080017504a364801e08006b9005100803208036cd05f264800608007450031d0802e3e45340050,
  0x10dc50029a065d7c000407863c003c8c6c64000e0803d1b024b20801c08005290e36e8805408009058e0ec0800e08003f50db8248084085034001cae56f400181257e4002a23f2e000124e9bc4001a166b98030c0802da900f8f0800a082174500062480180809bbd0067a480265ee020000c180001d0ac2b8802a0815b57000524804208085510009b080400a82100018080004f0800199034d410072081047b0020c4804872d6140024040074003608002b308296880ba020184000c080033707ae5c801417f4dc00ee0800b4741944880b4169fe001c20afadc024e08002330066808052080038f03e94c8024080e893000114800e0800ae5002428803008091f10003e8801808005b30038a880f40800ac154f000839c080051503499880ba08005ad015804800208002dd0412d0801e02e61c006608002c508002f500d479002408029bf002e00804c08000d359d52880320807f3100259c8004,
  0x95a30c03560803c4f0003d0813808043e70036a0804e08004810272d48192047620018c08001a3813f0880220803341004044801a250c100028080743f00a14080180800e6b003e70803607e45c00065dce580024080ac630017708068080017b033e80805ed433c4005408c82c003203dfe8006a0293dc003e0ff20800ae251dac00106a0eb40050080246b0dcd8480d61b68a00014053d38003c080373f04540080dc06a6c8028408002f512014080d8414af000060b0fa40016080008b080011508f47900780547c8003e0803c1f0004ac81780381e4015e03c14003400800ed5015e40800c080358d037e78807408002a5a148c0800a080041b02880c8012108558002403d440001e40929c000e04dab8006608303c50009c480360812fcd00193080120514ac00a80cc31c007608052db0004508086080a5d300063481aa,
  0x8380ad000380807c06b71800065210f4009608004ff00459080683d11800088080de770079b080200805e2701ff908058080bd1700018080f202092c00463a1d30000c98722800240800fad0030308024080098f0069a880aa0810a2d0009ac807c05b71c000c0db36c0020148f9c000c0814e9d000bb4807608a84a50000c0804403932803e8081b875001338820a080005388e36c8092080580300049080420801115032cb4803a0804f75003348806208016eb11ed9c80181235e4000a0a05900092799a14004825d77c002408000bf07498480549ba23c000c0839d4000a0b60a000360da814007208d3f0000ccf8b38001e08019b503fc0c801a05a7a8004e09949c0064080130d2e608c804a0973a4d000010800605d4f4004805e6dc008443d3bc00a20801c5501ccb8801c034b9000981099c00022,
  0x835d3500005080a2080115913219c800cdd0df40130080123709543c83120800305280bf083080da020008a0802b27018eb4807e0800cb34942d0804e08e754008208012af0358b080381b1600008e08005c90042cc800206d5e00070080001d08004091e4801002408031910010688072080f70f000234805008008270036bc803a0800ddb0024c0806e626bcc00d20800e9b00cc40800609fbe4008e0801b59003d68803c0758a0005c080337f002de88010080e1bb00523880860801169088d5c815c08019fd00579480408585dc00ba0800ffb001d1081e00801837012750800224c61c008a0814480072080d4270061b4803a3f86a0003e66e254003c080636d00b114803a08064c7025398805c08000a701c6c08046080a9d9000cb4847008010b12cb49c80f4484e0c0054080122306933c80380598ac00220448b00020072b50003a080385f00b904805608010fd029170800a086aca50000fc800e,
  0x4f87e00026192f44007608006fd0f37f8807208f7cc0408080222507589484b00802659005f1c800e0801a1701a678801e080576d002204802e080013308001b101d3a10024079ab800020ec224003008001a500ccec80280596640062080004304de60800a90d3d4000e08005656df610801c0800779057fa880681280780058080094337dd78801408001bb0ab830801c0802a4f07a328805c0d23a000240666880016035e440008aa2d9c00660800a6f0127f0805ad91b9c000408000c1164124870429a34c013066c264008c080158f0e8b7c80120801c33002950801c080007f0800727036949001e080015b0300fc80020802b4b08247880b20393b400960800335004a88800c0801d8909e550801e080a7ab00188480380803acd008d4480248afcac003c080a7d7003fbc801c08012df0081b480a8033144001439cd6c00160b6c2800a208004ff00b3048008094b5c0012,
  0x800ce302135c83de08016af001d5082dc080480101853880467dbdc400367d25c0003c6baee80044b243c0000a3a5e7c0038080f805002894803408e2f2d00003c8062080732b0028d08004518d48000208013df000b84801008009eb00cfe4806e3406e8001601ccec0008171b3c01066ab3c0006608000e50800191038ab500060419880014b31dc0001c0800af30dde08800c1000035560e5080264ba63c006a086b27300009082129a4a1c0046083dfaf0006608668080e585003650804c0801877025788805c3287800030082dbd50000a0805e08003fb15528c8008080bf5d004654801e15ed38001602ccc4005469c5ac0050029584000a080065506a5308032480ed4002e08040df01ccb0807e080046309abb480140239240016080030139df808060081debd0000c0800c08000c71869d8801e0823bb70007bc801e333e70003c0801a03054d08800c,
  0x418400003408003ad00cf48801e043c8c005a0802ec1037cc8800e080013d2f4d34806a180f7800328e8bbc00300805d95006c04802e080ce930049c8800c144d80005a084f29b0000b480180ca4dc0036da79900018128100003c1fb528001a3d98bc064e080085f00900882d608000ad08000df08f8c5007208004554aa0b880120802b6d004c7c802808009d9002544801408512b30001048034041784003008dc0c00980866cc008208006410f8a30800c080144518a278801e080d6a500039c8012080519700f0188014549f50005808063c1001a4080140834c80028080038f00fbb880300937b91000018802408012b50064e0805608003cb080048100f4c5004e48a34800040802a9700201080b410e8b80002080184d001934808a08006fd002b308010125370001808000c1c3270080300800a7f341ca08096027c540012369510001801a2e0000c080f40d0001f881ee,
  0x80244302c454803c09c96c000608068ef000330800222b1cc003626aa60002407c948004e5192a401c601bc30052e080036d0a46f4809608036f7024bb8800c2854b0005a08080e700021c802a080006508004a30733f900020208fc0018080229f0c91b48084081177f00035c800403237c004a0800125709610803c5cfc18004608044450015b48006084e067000120805a23718c000e0808c7b00ecf0802a81a1140012080110b345e388024083345b0005b08036080752500115480fa08002e70e2dd0805a08043e70005c480027811f800368e648c002e08007dbd4d4b0807a08000532cedd4800c03331c001c3b4eac0002026518009608009eb005c7480608bfb8c013e084a0a7000200821c0800ceb02246881ec03151002ca2095fc002805a2c400c601d28000120800d790035ac806c20721c005494bc0c000808091850028648066,
  0x801349356b0083d80340700094757668006655731c007401e58c022e080040f019228805201cd040084612b9400bc0800c252a3244803012eec40046577ba8001a0812fa3002624801c0d0464001e080006504332080420803841003abc80065afab000080800ffb081640803a08007b59cb724806e08321fb000230802808006fd0079e0801e0809c010001a4801209ce40003202f504001008016d90406a48056080006b04187081860802f810010f4800a0800107041eb08048080004f159720807e0b0994002a080051703f570812e0aacb404660e10180024026a60003c08069f700055880500800905008198807c052650001808007f77834e08074080033707fda880420818d75000134805a21ab4000600e9200002208019810288248012081d1e30001f8800602afb4006608001b109b64080a2086c4d9000024802a08000a3ce55a88086080050b02e5348004,
  0x800119285e108518080582d0134e080a60801d75036f9c80020656b0002a18a124001c0803a6700771c801202e0e0005a0800067835824804a082a0a70004288004137670003e080153704b2bc805808002c50099e4804208031c3001aa08026035194005801d2a4000e0800185080059f019d7900880828b97000618803e019e4400a64556700056af1a1400045a8904023c08005db005924826a01e85004843275e8003c0802d43045a508030080fef30003908030080022d5c0c10801e0802fd104671c800e08015671635f88030112318000c124de00024081a34b0004d880400974cd700001880360815ddf00233480060800071825f6080aa06d60400060278800028080085d05d570813e11b2fc001a19388000100800cc7337020802a1afb74003c605b8c000808003ad004204803a081aaf70005d08038082388d000220802208183bb0020ac806806920c00c6,
  0x80169f02d72c8012045078005a100002b257afc803c080068301151480a808bd94001208700e50000a880180805705003eb880120298740018080022d044f1c803c084dec00066dfec000de44166c009610000530d8078806c080002908005c906cc010002097e2c0012080e4d30073288012080169700a79c80220800c0735a6f0802a24eb8c00800803497000d0480a8b0226400640840d8d00021c801e0800a1f168258800808343430005d8801e4d49d4004c080fd670022bc810e167f2806a408016db0014808024567458005e023664001808081a70019bc8060096b64000608000535f118080da08000e5040f648010042a740008228cdc004207a7b8001803c778001205ef240004080010705b17c805408078ad000b64800608004ff307068801808101ab000378807808e593f00001880140d16c0001e0800af30214fc807e880b6801620801c4f00121c81ba,
  0x6bd84003eb3dc380018db890800120800d031c142c801009a014007a08000a308001df04eb610016d091dc00420802bfd00213080b45b3248025a080007f10ff04846c0800089023274801a14fbd800543bae6000482ef690000408009fd00f798808408000b30205808020087ca590000408012047d4c006c06ccd40040058e9c00020550c0001c0445c8000602390400e00800283080049d008b35008e08000ad029760806208b47c9000034800a0814275003588801a080277300d21c804c0652ec000e2dce600066022eac00640802947010dc4801e152610005408116db000888803001b228007e0e4f54014c080549100058c80cc04c64c002e080094903e58080aa08d37050000148480251d1c000a08037010019388008125f48011a0209740052080a153001d70803839d640007808003fd062750801c3520380006,
  0x6dccc00e47efecc02140800c5f0214bc8104097edc0144080f38b0027648342080163d023210802e080006514f5d480120800761030450807e080146b00177c80ae0edca800300800f0d00d368806608877af00002480661447800012080c25d002afc8012c78be8008610450c0094080f1d500144c8030080035500a3d480200803e05014c5c801e0c1bb800fc024dd0003a0800f29006354800808018f50017848004c9ddf4005615f6580070404aa8004e35dd740098080035f01054480a80803f91000d84808e1a96a000ce2b8a2400dc0750b4010835673c0014089bb8700009480164cda4801ca080055700d9c480ee08016d3058cc8823c08052ab0007c0818c3d2398002e170334008c061f0c002867c704000e2225c800460a3b28500000c81080ac549500000c80443cbe6400ae0803419000778800a3992040018,
  0x80e8bd000348806c080350900a2f0805c5c11d80040080183b032838801a080141b12909481e4224cac023a59aaf804e265866c001c0886f0500009c8002172bc8004e0807c6700541c80060831e8b000100803c0f4b58002208001e703cfe480320800a3d0c60e0803a080028700e93480140800233006a7c80a2080241700260080a0080c6cd001740800608006fd180384809008002572e4e2c80304cc2b400180ca074004a0813c91001b50802808070750034e0829008000df015500808a0836a5d0000c4805203e5380030080933b00019882821e2d84003c08029f3002c64825808430930001bc800e08007eb0a82e0800a08072170010bc802a12b35800480800a5700361880aa081018900010c802a2c0e00001801db9000100ce5b000d20814473000d1480260208c0000c03ec7800100800cfb0d58b88062099ea4002a08005d10800745003a7100040800c6d100fc8803811e3d800d2,
  0xf810c001e08baee900004880560a893400402062bc00142d65b4000c4fd9ec00241eed4400480803a1f042f1c80520801f0d00d950808c0800aab025c1880780953180078080011503b7c88012051fdc000a040500001208000e908004c7014605004e0800f47071f408020080655f001400805203c5ac006208026cb00e03880127c3ce400240cc19c3000004801e08024cb008ff0804c75eb08004a0204dc000402b0bc000e0444e0000c08023d500503880240804b7703584080280800851012930808c1f74080516080202d0007dc849e15cf100022080a05b00069c800c09252c00304ecd2c00188e5f8400020802419000980806a0800b4700cfe480080800af10085e48016080005919a91080020835f050000448066027b60000602795c00583503c4000208001d30258a0802208045d90207cc801201fb48007a2f555c002e,
  0x800bb7100b08806c0803c1f036ca080d60804c0f014b14800c08000fb03524480545e02b4004839150c00d208035dd06aa4080d208483df0001a4808a080491f01ff98809008018d9180348807e09330c02be01a8b0002c080863f001088800601dfec000c02471c007ec97298011805182800385b140802f40644b001387d20000030042d6000300800f530077c080400573c000260818cb90000dc8004080110500150c80420801c13004c68800e29ae0c002e0800e8706117080200802acd07ff708070034e30000608006a1d8c354806e08005c907d708800a08115630033cc802006f484000a08003710051008042175e8400060501f0007e080434f01cc8c80bc05d75401d808002e723de94821608003b9082f208384080c7670001c88030080490d0037f8800817f8b8001813ec8800fa099c9c001a01a77000480393400136,
  0x225e8400ca080065b0958988008080033d01ad38803a080629f00093c800c04c4dc002a01d9880012080064100747c8018089c3d7000024800602eba800b607b93401a2080063d1a3628860e02fe0400220954a09000018803c08008334576e0803608001f700caec809608033d3006d98800203050c0054350e64001c08005ad021ccc806059c04c001a08096cb0053308004052cc800205a615800fa233cdc008aa64220003c0e5008004a919504006c486aac00120a9fd41000008800689faf4000a998f8800300801c09121758805608d57403720800ffb4ae4a88126063f1c01ea0805281002d18816208005fb0ed03c8068085fc9f00005c802a08004eb007b40802808008690129f080120802fdd0a1ae4801404a0cc006c0803eef00053c800c0871e4001c119f7c003e080d117000200805803c4b000680830d190000808024,
  0x80569b0027a8801e02ff34010e0800277021d80808c1cc178037e048afc01d81ca994026a08001cd18b95880d20802239016d4c800c39eacc00020805a5b002ac8800c0801849000df0803cb10cc800120b84089000004801008000ef042e4c8020039724001e0800683003688801c080191b008820801a0861c49000094801837d3bc0018de0944001008005270619ec805608008830023c0801c0917487000018802a08da8c000e94254800340c14d000020802b990a4f2c80a80806b3901389480283d5dec00480800259080037700caa5018e2d2da000e899aef000b40805f770008b883bc0800c7300319080e80800d3f3386a08018080009502ca90809e262ef4011e03f168008c08009490ec26080040806d39000798809c0d266000140800bf50584c88060080042d4a0e28800aa12efc001e0801085034608808c0809d5b000770800a080067f07f2cc80260cc4300012,
  0x989ddc03528131e00060085d6b30001e0802c0410f8004e080e59300181c802402d0ac007c091ee8500002480120800e170c2808804826a85800304bbfb800fc0800373080079d0074a1007892415000302179b0003e080011b1933fc800a080002b100004318dd410092080317f000824802808005e70c5b4480b036b164004e05a130002a030f6400101a1fe400320801e6d00264880d608132d90003e484a00cce2401ba0411180008080ef630002d8800a0805c0b0042b480180888ca500006c801a08010a3029e1080420800d2d00171481b60815dbd000220815c5e99a8001802079800220800737057294804207f11000c60806dc30005048012037140000c0805f47003a088002488d04000a082770001a0800067024be480360b7fd000540811d3b000178804608087c50024fc801a08003b9007e2880040803857035d00800e08003592085bc80760805a950099488090,
  0x8100fd000dec80360800061164b20800c039af800180810751005148810e4608240054081f493000a74800c0800b7b0f1af4801e052440001840791000300813c25002130809808046e501e80080420800779003fd480e4080800f0006d4808ed9fa58002a08000530800071056b8d006c0802ee700dd7c800c0806f1f0020f480a844d66c014a080033d00e1f0800e032954006c0815aed0000bc803a4fa7180018c541c8000601d4fc008608019a903a4c0803c08000892c57f8801c08001c98b7cd080060c5f7c000208fc0000720802029069e5481de057ea000f282ccdc01a2d6f068010208001eb07245c80720803469024e10800608001d30d4cc4805c083df430005a4801e039650007e0801c4b12a114800c0800fa3107e1c80c60e6b300046080210d01230c803c0813ecb0001d4801a080006d05ee28802419cdf0000a0800a9f33fc0c80ea08b40c7000048808608011c538c554827c,
  0x80015b95f7d882b8080061f004428804edab62c01b604b0f0022808009550fd2c0815c080137b232c38804408001c100da00800c080001d08002b30c4889000c116ff0005284c12c000e0811eff00133080180800595008320802a1445a401546ebc74000e080010f71981880241e4a8000f4080add500310880f002a258000208121af0002bc8036081c0550000b8802804867800080ef6a800342bd880001439d388000608001079cc4e4800c080425500061c809c023b240016080103d196b30801408146c50002f8801e0227cc003c080017500bfa4810208006d3005b1080b8080015b09af8080ec085768043e080751f007874804e08008f5001e10801c031f38000e08064a300466c80040840d590000cc80025686f0000a624d8c021e0800c4108a9e081c809c70b100001080240806ae101a3a880109069d800480802f0500fc188024472a10003c08005030120188006,
  0x810cd3000564801202a9d80018081888d0001988020089f6710000388042080491f034e2c8078021fac0018080017f080024101181d008208003d100702080800800bb723cf208028086b7430000308030080018508005090101d100320800b3f0014b4800a080098913c068806811f8d80040040d8800060800a6110668c806008001df0239c480540801aff0095ac80c603b298003836bf3800d808002c5080050300a9a9036c08042d3002cb084326c2b640004045e64003208001d308005570084210060403d20003a01fd94009e08014cb0133d080282ae5e0000c08085cd00391880300800f0b04210880260833335000724802e08001b100e940802408009fd298a88806c08005510226e080c00f94200008a39a50000a08045130437048006078db000440801d3f18723880345dd080003c080458f037a88802c08044a1004b70801808004cd801b80803c09cafdb000008804808001b703f1b88094084dd59000030800c08000f102fce88018,
  0x84d6c30000dc80180bdc13500000480280a6a34003208001df6d2580804e14fef40006085c2d5000058801608033a10007bc80201665bc004606d02000de08001370102e4806c0800833741a14800208194db000218803c0801a23007090802808009f700f18081e8020dd0014208000a70d78bc81320800853161868802a080079f05b80c802608005b30d35b88004077fa0000e0b90e3f000004803c08014a12f7dcc8018080259f000944808e02f3400056051ff400180d8e84001e08021fb01ead8800408000c1065ca080a408000e908001cf017ac9002e2e1c64037e080009d08000b502958103f205452c00241d6b0c002a0800fb500140080120800ffd12ed34800a0803d9701fc38802c08ff5dd00001080120811a950000dc8028080382100468c8054080aa57000c24800e08092b900d468800c021520009a08133c016408001cf1a49c481d808006df9ec874801a155fc0000c3c7b98001608005db0215c48030,
  0x533d60011c0842389000038800408011fb003120801857273000f257f5d400540f7edc004c09311400080801849043294807064859400e00809ef5002ec480281ac454003601bba0005a085d2810002348008a31ca40018073e94003c080dd8900016c80101fbef4000813b5bc001608013df0560b880360800abd00435c800e080f1a50013d0801008015bb002e5080361de71c001e080051b00532880c208010932c476c80ee08001e700aed881a6080422901b55c8048080380b0019ac8030069cec021a08004b1151e188018080065b20887880740d0ca0000a08167390001a480f0403a9402a0080e92d00087c823072ef3c002808e632900005480380802c39036224801e02dcb0000408009770479b8800801a978001205e724000a08147910024c0800218298c005e08000c70bcb8080e60807d9f00109c82b008004cf002e8c80ba0800dbd030ea0803e,
  0x366e400060800dd5048d20802c1353280024080023b04b80080104dc6a0000e8dac6c002e08003551d3508801806598800502d5968005e25c80c000e0801ab90842c0800608026350eab448046081a5ed000288800670e4a4001e4a9d60005a6299c4015e5056300010080001f0854d080120805209000bc4802c45466c000a056dc0007e08003d103828c80e00f5af40058080417b012354804a2d184000d6b3d2f4049408022ed014e9c80400340d4001408189cb0005e480ee0800a61003ee8809c08072cb00a11080c20ce09d1000004801e0800cb9009f5080100625b0001a08026cb000f1c803c1db37c000a080cad90025b0801e08351430000548102080048b24b910801a0800773014b3c80481d338c002230c1f8000608030bf000c6c805a0802b6d03dab88030080177b21d78880500a2cb5f00000882ca08031f700bec483540f557c0196,
  0x800bf550701c809a08000c5058488801213b24c0050081831f0016b4803408069bb000ef480c21df27800dc2cd3300006c8313c000629dc1800aa08b637100008c802a08000c76b65d082bc0801d3900d698808cc6514002f8080b8550001b081dc6029d8001608001150139d480a80815c1f00018c809208001f31600d8809408a87f3000030800c08001b108009550098b9001808151bd0017b8801a0804fbb00068c805e0800067039b58800e01ee0c00600800ae7006b74800408011a7006f9c800209471fd0000108010080035f020fd0802608545400700802f410008ac80120802a4f0015c0802a0800b23018a74800e3844900030080467b005b308012a0012c003c080890b00107c823401f24400960803379000d4087b008000a7080015b027fa1003a080085104a4fc80361b70800036dcaed40006094668000e08080ff0052b4801601dc40004e0800d693e2e24800e080010f080035b044949000a07f1dc0024,
  0x80006d08001b70fd131000c0a3a9800161d2b840024659e44007e08002f51b07f881026de2c407820800049093e0080185973d0001608004630bebcc80260801cb5039848802a08008050b296c809608010a31943f880040802f8302c370803c10e4f8006808021730471c88004059e8000200345400042081489900071c80040a0c8c001808025d90430a4803e07af0800cc0505d0005e85029c000ec92938000a080127d0131948024cbfa24000c08004c708e47c801e369d680018080a81d00157881b2020a3400be0800293007e78836001c42800140d0030000608002a1061b74800c3d6f1c001808111470006ec801c091efc025e08325c70000d881d00802dc5070048803a080006b1a520c802a080111520dfc0802a1c84740038080028105efc48030080374901691c801808007db061424801205d3b8000a08000b308002bd023dfd00c80801517028eec803c,
  0x801565017f988040caf9f800e4080058f01b96083bc080118d04cee880ca0803b2d011a6c8482083703f000590800408137d50004c8800c673b30001408002510a9fd8803c080e1770001908040029f70002604361c0012954f2000360851dc3000034801202db50006a08009a902f25c802008011272bbb3c80220800c9100b8988014249a300018139ee0002e0a3315500000c80181b30fc00540801951001f74807e14f2b001107530500430080712101d6d081320802291001adc801805b1c4009e080014b01f5e080302e37000078589970004226512c00300807159006b3c80580801f7b003f0c80a80800bcb0085bc800e085cb4900013080122f9fa4000c08001670310e48030080959f0001f4805409b8cc00040801c27107814803ecd51b80036081eadb000c7480ae080038b007b80802201dcdc00440800a4986aed480040814aa9000414800808029f30122a48006,
  0x800815004a648104dcec7400160802f510007208054436758003e083c5c004e08001b101282080340800e8f079068805430b55001761458640090080bc6f0007dc835208042730190e08084080cbb90037f8801408023dd01e470807603f7ec001a0d1270003408000df1216c880900800e5702b30880360daa9c00600801aa700438c8146080006708006f7045dd10030207f70005207ac4c003201dc180004032ee0009001c2c0001a02c4c4005a085abcf00005880b80b41080092088e00700002c81e4080c59f006ccc803c080035b00780c81c248540000b0080020902086081188874f000683668e000d80370d0011204f71c00ae12bbb000080800d2d006c20801c058338001a5cb2ac00580801eef045294800c0804e170189b480e60806a91000260805808050ed0067b0801a10c9dc0006080019104efd080186565c0000c,
  0x994e68002a1c9b1400460926e7d0000188062080157d2bdd4c807c080357d00612c80aa080146f001b2880540800a7f0018d080820939fc00c8080a0790023fc8196080193301ad3080300286b00060330ff000980eea2000349a46b800f2466204002e08000e54a008880c0080004908001330464b900f2081c4db000c04820477007401c6080001708005990d7881000608021dd035124808c08072250009c4800a0801aab070698800cb9e7d0003ca90f08004480e99000ae0bd1ac01026351b0001c0235c800900800b1b004248811c01d840011e080440b004554802c0c331400ba080028d00f4b8822e1936fc00880811a1f0000e4801e056bb0005a245e5c0036b64510006c081386b00043880cc0800a8b12e400814008001a506508080cc08010c9036f0880641065600068080813b0008f080520800d850e09dc80ec095dc690000148072080242901985080ee,
  0x80059f0105e480242a2fac005408115c00e005cb9400a0080383303ec9480080d94cc002286ccb8002c08087bb0004d0803408046b10052f8804a08018ad0059cc80a8080238301c39c815008060110007c480040802185060aec804e08001fd686be0800e2cb91c004c0855d0900003c80c20800665309b7880940814879000840827e080babf00044c802808000c73e7f24806cd3c6a400360802011095af0803e0800b65002e94802e047b0800e00823987000068823e02228400fcd329e400080a9ebc003c0812f2b0004e4800a1367280098080642700b888802a080033d019754801008000f1080086901356d001e080310305adf88060080139f0afea8805a020e8c00320800e590034f0800a18c024001e080074f01800080441a4218024655b184000608059990055a0809a0ad0f4003c2f3b14001801f584004a0802bcd004f308160d08150006e0803085009d648006,
  0x3a0d40050cc4e44008208000499206d080501b107000e406f1880042052d540040080007f31c3a4802016f88c0378080ce150003c480460826617000a6880205e69d8001208074410094dc8022080006b9adb808030080b633001fe0805a080005308001514c6315008607d92000400801459180ea08050086440002408009230037b8801008004630ff8e8818e02699c00c004c75c03ca08021e90106088002080092f00ae1c800a1225b0007831dbe00002080063d004f948004081e9250002ac800e12f4d800280800511003d08806208008150743ec801e096f375000028822608034bb00c06c800c2eea740032046ae0000c08955f900008880824ed0bc005a0b9070003208a9de100001c8046080010719f920807208097b100720c801e0821d0f000180809674039400f21243f000d008003f500d410804a5b425403c6080004f08003730584f10168096f04f000020800a,
  0x23e4ac01a6083b711000478808208000430f0f84803c080f755000114800c02589c000608002e301f9c8804e0800125080041b00c265001808026530045e481f407f4d402bc02bd1c00320892783000068808458b770001808001a3011e008052054d44002c0be5ec00b20801f01019f2080202722a0001810eb30002e73efb400060800b15030c788014080078b05456080220e5f2c0006ab0810021ea561f400caafdb80001a1c00ac00120800f4330ed98803408000c140d1c08018084c5670000308180080349d006e70805c06551804e409384d9000030801e08003fb02b1348026080067f623b58802a03bc74003a2ebe4000020b929c00de080fcc5001f00802405ecb8001c0801d35026280802a08001bb00e484801408001df166f0c80781057ac00a80805d4701033c805a11c110000a0808939001b3c80140d790c0052a34850001e,
  0x80511703945880420489a400f40aa5a4004a03848800240801381024490803c261698005408098cf0022f08022c57e94003e02bb700036080716901743480fc06c50c00d608004636560a081b203037400c00824faf00008c835a080010d011e78809a08eccb700002480060b1318002c080050b54fd90801c045a3800200802c39056908800c0803d370010a080762431d4001208000c501e2d0801e02a0e4000208006d3059630802896c5400098080097110dd70810e0800a7513ef8c81b60800083080028704b42900c4080085d8c14808018080025705b230800208cde4300003481da80fe4800180d96a8003a031e8400020800b650b8c30808821f4e0002408015f7004f988024080146f018c90803e1e0ebc00060800c31012ab88024225680005e08004c15f90ac80360800b230823c88056080040f75c35c808208004cf05bbd8807239863400740813b0b00014c8214,
  0x46868c007229d68000e208002dd01b6b480180248dc003e080085f001db082da040344002a0800805009978805a080071300c21c805a0802db3003d20806e2426fc001ccb9f94006696dbc0018e08049df044e6c8004020ab4001e080005308000590448210024896b3800140800ed50b4410803a082d74b0001d4800c084fd9300012c80c009346f300000c80b6044b78002e5dc99c000e08001070f710080361603fc00488fd78400940801d71001df4829a08d28d700004880080ae6e8004801f5280036080e417000254819602aff003f0369990005a081246d000264805a08e75cb0000488026080366b0028dc800a0801b83000bb880783a85b8002c08143fb000b80803a080035f007d0480141b0b14002804476c00d4022b44001208120f5001168800a0429fc001a07f480001008007610088208012080f2bd0010748038117dfc00ba,
  0x86a99c01b80212540046080138b400158817c08195010000e08126080cbff006e24818476848c002608016e100128080043f5d780078ccf0a8005a080032b4836fc80481179b400089fa444001cb14734007a8ac818013c080224f001d7080d408064c70032c8807c0801ebb0ae0f080bc0800095080024b044fc900340806377000270804a021adc0082027dc8001a01de7c00060800a995ffca8801c2ea70001e60eeca4008c08005ab1e4c4c807c08007eb01b27c82c67e225801440802fdd018fd0801c1a5608000c01d34000304c5ae000080820e190000708048080062f18c0408016080289f0005f480da08001b16aa4a08136080004308000c13b4085000c08025e10210cc800c080028300a8b4800e081e7eb000788802401b560001215db4c000a22ab9800c00800347028818805008159c1000a188004031c80006e080061f820bdc823a0800b47059e1081e6,
  0x267aa400980800bc30531f4806a08004a93628b0804e0801537052aac80060329b8006e575a2c0046084067b000360804470086800a608001fd905a6c816418bcd4000a08013f302511083d208002a506ae84813e022bf000720a07340056671ec000182460b000300825dcb0002f0801c08010b1009ee8801856d078006204f87c00240c97489000004805a3f87c8007208005a70078a481242aee2c010a08acd8d000028804e1763fc00160800119080022302aa81002a081140b003c0c80140886f5700005c81c006561c0338080358f004ebc8046086245500013880b40816fc90011a0806e1c270c001e09d141b000008801e08c1c4001e0800e35003770802e0213cc0026080858700b438802a0471bc00222887b000080643400024118b980046471ffc001422808c000c5348b400c6080010d03bd2080041a9ef80042,
  0x808b910015fc808a74b530003208001b703875c80460803cc70079e08008080003d1225d0804c0803df302ab88803208090250061ac800408592c000c08000ad0468848008080efc30054bc803c0dcfc4007008002ab04499480122011f800180817aa30000a8801a57b2ac008e443a18007a08227dd0000ac80069bba9800101bc8b80030080045d0ea258800610d3dc0078b5989c002408508d50000e483f20855b4100004081669d584c009c0800be904fddc803208000498babd88018031af8000678fb8400247c7b8400420999d0000a17190c007255bd98018e0dd80c007008016b500b094821008006550035648032088e9e70000e8803004f1c8003408046df00225080746351b8008e080df130003fc8050080094908578c80dc18333c009e0868b8004808125e7003458804e080017b0119b48298082012300014480380805b2500ef3c807c,
  0x80771d004d208070332b80021ca2fb2804700800593008cc882ec0c3d50000e02cb2400340800a930019ec80120900951000018801408056ff0046c0803c0b6498004c08016c3215fd0804258a7cc003608000bf0338408014cd607800360b0174004e085ec43000190803608038e101867c802202d7e0004a0807a05000274800c09054a300004c804202e1300022658374010a0806629013d0880dc0800b23004560809808009eb0b8450800c080a9b10020d8805a03a394003a08158b10009f080da080011b06485c80d60801c7305061085000b05f0000401da7802cc0801d1b003650805808014d50e5f808042a6fadc000278a708006c0800abd007d2080040805b67002e3880320a01bc001e080c659006f58800a125d6c00201a1a7c0076083f283000558800808009710abc988076399c9c0036082674f00009080144fed78001013c2d80072,
  0x80060d003954862a055440000232a45400220801625025188800c253e6000140801da710821880400813f55000648800e043564000696eb90003a02de7c005c02e9940028040b9c001ab49e2000b408008dd009e988004082b325000090801808002dd00d740800e0e3eac000a0802c41018c308006393cb4002014a1cc0004080026b00876c801203b2f8001231563c0008080061700bcb4800604b26800c636cefc00280918fed00002480420803ca7001ed886ae1af094023407dde4002a15f4e0008a081813d0004a4801a08001a5080037304385900109e245800421ef924003e1086b8000c0808015000260800a1bdd1c004205cf58005001cfe8003c08314a10007d0809008000fb2524308022080684b00aa94801402c8ac002a0800a49db2770804808272390001c0807e08000430800139082c3d002a024c700048,
  0x900f980016048f84000e080151719c0a080224b507c00500800443006ecc804c0802135056994800e02088800280808bf700c528802608012b503198480d003cad4000e080352d00fc50804808195e90000e0806008008bf006c20804e4de3e4004c03cc54011608045bb0004c0807e08d9d4010e0805e2b0081b881440815719000f20858e366e5c0004676cbc00360800bb7001dd08078244860000808085db001c7080660800f0d319d2480a801e71c001c0800fd1105864801a080fe9f0014a8801e080013d08001cd0209b500100800ddb0016448018080008b08000df027bc5001e16f8c0003808029bf0c4810801615ef9400442286ac00760800679005430803c080c197000228805c080006d08000df160301001e08033b9020404805e0b3f58003007a6b80060054198004818526800840800265042c308048ddafc000b008000ef0f032080360a9ce4036c0f710c0004,
  0xa947f800520802263000744808608003fb004a08807604682400a2080568300562880189123a80018cac548006008000c50880c8802a0803acd003ffc807a0809527000e90801e0437e400244e193c009a04d538001208002f9010be4801e0800ffb29f748801408849a7000050809a21839401f208035dd0365e883200d790801ae08e70400d4082572300040480b82914bc00aa0810aff00205080f0080153d023d10801080e3b0000e2bbafc0016522c18003651e5a400063e6610006808008f911fe608030264c80001032ade000180800e1d001b908002169ebc00a6080f341000d2080120800de50018fc80020800e1701df3880840835cef00059081560804969000a94804608020c50134588128028c5800ae08002ab01d854855005da8c00d80800f433aa99480122338c80006080f38f000114803c0865aeb000024810801b354000e,
  0x80a8a9000640801c27262800320800ffb11bef4801608030670072d880120802ec3000e64809c064df4009608c4175000030804a08053830031ac805a09dcb8006a18bd3c009e54e2480142080094d001974801e180918007e01e294005c08008411833ec80be612dc802580800751008c88805608340ff0002848126080a397005b00801c092388002c08000df080010101399101c80801e491956e08058080016f022b3080aa08178df001b7c80f0104d8c01740805e7500062c812008015bb000aac80040803ba7052884802634378000463841a4000801b1e4006608018f5013f888016080074f009534800c0802195007dc4805408000a76287948066769620004a08028bd0d0c0480ea0802e1f013208802e6a0c2c0060072a7401ac745ea4038a03829000be0565bc0036095380f000018811c3099b0001008017e1012450802c0813b950005f880466b2a04001a,
  0x800067158348836408000e331e48080021bc51401200804e0b0003d481181a8d1c009888c634020e0759c00020080075105ed80800a298d94005089e3c4000a17707800482e2a6800bc080c3ad0037f0801808169a5000680801e0804d270005bc801c080266f00933c804e0800665012b10802a0801f97006774802a08a22230000d880300c54a8013211ad44009008064150002dc80b008080210011d483540e6fb40004080d0e700045c800e0800c83002fc880040815ddb0007508030185970000e10b7dc00c60213c800a008061b5000588800c080052726f130800e08027770016ac82a00812bed000b2c817402b45c001c0801b37044fac800e074ea8008a083329f0000ac803408afbaf0000cc8042c453d8003cc66240008a08002d70800493012c0d003608187c3001ec08042080b9f90055ec805a08004a30059b8814a08027c501fadc8228274a3400021d4ce00030,
  0x295200007e25a8140014080276b00413c8016857d30005a01e5c400c605cc100032080470f02281c80520cd428029c080001f081d30805a04ce1400ae0278e003a80800923216010813e0558dc0064081c0c002a0803aa9005f28802a08207e900078c8012040ec000ae0800f25032214805404014c00663dce30000207c954002e054f30003c08005bf60238880742167d0001c7cb1f8000c0800b7b120ba0800e1000025a4638c8016d99d8800201aa178002e081e05300039c800208001e7080020904e09900460b9a3c00b4080035501d04c804808012411e1efcc06008000ef0b433c803c080134900390c800e5e136000e8080735b0012908030080033d152910802409b38800240d2f600014080160f007a688028081a5c30003a880320c6c663000004806401c74c007804aff40026bbb2800066035ce401b6,
  0xe020400300802d1f067edc8004082189300096c8078083029500017480480802755000dbc801e0801591050a30803c0800bb7003af8801e45b36400305609f4001a080326300eae8801808035bf0089c8815cddcc0000ee43a67c0002080404300c7608052075c3c010a08025cd00d32880b80e464800260805afd0009c481b6080247d005fc0827c21e9d800220802db306f7a4801e08004072931a8805c055ff000360800b890013ac8010630bdc0012080406d04a3a0809c0800a63006cd8801201e1ec002408880c0002205be8000a0801ca3030714806c080120d02322c8002301628009a08002a50058448006080440b000618803604260c031a080872f0003b88180029f98000c321dd0009a05828400e001c84c001c3a50fc004808000c104401c80060800f2900d5a8802a08000e30265d4802c08003e50e047c802808009a300276c809e1b1a3000e8,
  0xa69ce4005402d9bc0022b3a9a80018c5617800140316300024672ab8005a46ef1c001e064178003608e3f400c619dfc000ca08024d900816c805c0899e7700001c8010080064102e374810408483c500015480c00817735000844800a08246b50003a883360aca9a300000c82ba08054df00186880ba111754000623760800580801051050508802a0812f350005048006058728003c08002230cf3f0803c080049300ccd8802a0486cc0066089ee4b0000a881448298f0002c08061f10009e880300914bef000028801c08016130e51408032033b14000a0791e800742c37a000302af98000ca080f83500188480120d68480044097540004e0803b2d0003dc800c0808261000dfc807230a2b8026a7abf1c05a008d5b630000348010087c38b0000fc804805dffc00120800b51511d4080541f8468003e0802a13001ea48024,
  0x800257054394806408000174f6c4480500ab98c001e8fbf10001c0803f91001c08802008035e7037f28801c080079d055fe0801e086daed00008480180855f490000fc807a04ea0000240801b0510b4b8801802cb88003a0800dc71e0da48056da8858000c0800a930405b080e80800f31647b80803e0800925d93304807c200000722e33c80fc0802b55009894823a080d70b0001e0820c084678900021880121cb5b40034081b2e9000504801a0800133924d48804803980800420c20f4d00000481360801b91002d4880380d4b88001e521b540004080037177c01c805c090d1c001e0ef560001e08047c30066bc809a326bb00008126e60012a0804c73026fac811a050d18002a084c54300018c801e0800335a28f58805a080c9530003e480a808018c10063fc800c04cb2400320b636803d038ec08004408000c7011e6080105c2440000608006a1035afc8036145458010a,
  0x80049d2eb074812407a9f4002c0888b6500002c801c99231c0008020fbc0036adc0e000b8080031d01a550869e091953900001c801c09ed54001e080049d143e80800e082db050003a4803a081825d000b70802a089d9c006eaf15c0005407d9180010080004f1713d8803008005cb08007ed003ac9004858771800903e8128000e0803c4301d5cc800c080044555fffc8042727f9000d60282cc0006035d18000e28804c0024081e049000c94800a080011b1f0e00808c054da800720808c1d00e8fc809408013d500abb480140800e8f2a4d44800c35048c00120801fbb0032f880d00304f800d4080701f000cb083700809a8b002d9083d2142b84000208406fd0004e880121e9164001c4efb34003c08085e100054c802008000e30a2724803c53668c005204c0f8001a4f01a4001808cf943000034800c08147b3000e14800a084f9fd0001f8801a,
  0xd97880020080a2d1003d7880760821f7300021c803208016a9128338800c080312d002b4080120243c400520800175874458801208009a3532b54800e1a79e800421a0af40012149db00156083cba10001f480cc25668400a808072170008ec80e2080da1d000108802a891cb4002a08042290006f080a80801f49016440803208033c100132480520c09a8003c081ed630000c0805608006f10691ac802208005c990ab90803c08037a301a4a8808a08001a507112480360807a930003a880cc0800ffb0113408042080046301f704800e0804c330009a080061fe824004265aef00046080d09f00353485e4081bfe30003f480be4ab2c0007a0946f11000014800a0800e7d14ad98805c081387f000b80804e080006b13eee4802a034870001e1fc2bc003c0ea91c000608057a100581080520b09dc0012080df3d0005e8800c035610005a0800cbb002e2c80ea08046cf010c6880960808ab5005fc480a4,
  0x1316e0003a13db8c00500c142a700000480f605c7e000ea06aabc001008008f58fdda4805a0800823077f5880247c2090005a0801a2f0bda74802a08682870002288020218e88005808039a7017b0880961a87dc0044080023b02885c814e93b02801521e59cc00160863cc100004880ae0800257024b7c80cc0801d5300110483f80800a9300aabc800c0800a21001e8c803c081d03b000eec800c022d0c001e08004490053f08052080023bbd3b64800e08063b300da5080340806493000ca8802a0554dc001408155e30000bc80460800e9b004320800c1d6e6800926272440028080185528c83c80441704c4013608001b1026b20801e08000fb0e864481b091d034000e0801feb003bc8805a610264008208025f70052b081980808285000300807415c238007e080402104e77c8012080aa39000338803a080002f08000f124f6e500a208088cf006240802608005c90f97cc83ae080058f05f2288058,
  0x80015d080033d00c3dd008e0802359122d78807e03522c0066022fb0000e02278400601741fc001e080446f001568805408007c9200cf080be08005650bf73c81943bc35404da08045ad00b9c8809408ab700084308298000e08009595e8494801c0431dc0032082ce490004d0809608b3cd500007480160800b510a0f38802408003c705a0f08008088b7c300010080340317b800547f0770007205207400ae080077900c090802a080029308002e702b37500120800dc9069b28803053f868003c06d5600072080df1f001e0c804433fc1c002a08f84c7000020801808020ff01d9b080660800bcb006ff480180aea7c0006066968007622899c008c0800f07015d94862208058d3000660801a5ce09400100a9ac40036080008329472080502d8540001085b060004e080903100036c802a080022d0845d080180800c95063a8080620f3a1c00120801cf3022da8803c,
  0x80009508000e903e85100542ca108000608001e700846c801808e126900006c800608009350030c080202ed300000a01dc3401740632c402a814ef7c00120d0df000c655b4b4003c08001512254ac80ca10eb2802820802fa501c2848038080110b000dac800a169ef0000e080254b00407c80884b470400c8080033b07d17c809602c3f80036080052f002ce480d809782b3000014805808003d700f5c4800208130b70002a8800a08002590d5ad48002028160002e0800377195bac802a08018ad001590802c1c8898004c0801ead13dd0080c2030fec00f424684c009808000e3080025103d48d0036025a78042c0802a4f0171e0813e0675d400640800aed007e54801e08001c90956a0800ca024980012738f84001408003050102348034080930b0008c4803028edbc002c36d20400dc080081513edbc802632d968007008002dd054a0880740801b9100d9d0801e,
  0x8104f900278480b6933f28000a58e86400260802afb000f6880161e2bd4006e0806e030027b080a25540e4003c080026b1626c4801008000c5917dfc804875addc00328ca0a001080806037000c1081180802fe7003f6080d20803b590003cc80bc0246f4038e455b98001e0a683c0008080244d009074800c44d484001205f6e0008201c14c000c08016f700e3c4816a01c690002e08020110a9a4c802c080b6390001c480c4a9b0b40126911aa8012606c1140014082bfc1000b8c8028a89474000e246fc8004e08051170009ec801e080f2bd000190810e22b24400182408b4004c08004a3011f948048086b71d0000fc802607909001265057840216080024b01faa880b48082d000040802b7b0c2b3880ba11dd74002a0800b3f1c6ec0805cc63c28026aba52fc00700d538400060c7fc8000c,
  0x90b863000044803a08006a1005550808c080028701eb18805e057f0c00566da8d0010c08001912f7528805a0ab654001a9d5310009402fa180024100002916860080540801ea1028008802430ea90005a556314001408006533afc1c80045039640096080037700cf0080b4102df8023a0801c8104839c83c2084860001008000b508003ad090d81005c08014d5001e58801205d55c00a20801ad70683e080820801733050dcc80aa08003970063e880100a7ce800500230a800100802353004de880248c56e000322d391c013e0803ab700070080e2080392302d1d4805402e1ac0018352e54003e082de1b0000f8806016dcf800dc08000d3080016101383100e001e0b001b4080366100d548800c08001192bfb30807e089d84014408002e700545481a6080022305b4e081a80801391001bf080381a4ce0002408010850d2e3880589849a8001408113bd00478080be,
  0x387c1000300497f0000c8ac958005808000bf0dc0c88068326e58003c08001671e21e0801203160400527061e8001e0805c0500044481f8a2218404080801069181b5482340800bc30071dc81080981f31000024806811d07c003008282e5000064808e6bd1c8002a0800c110028bc8006183dc8000208010c10032cc80420802b4f02b270801820f60000120802ec1002cec802a0800d21013988800c255d100006080004305eb14808a080071300545080700800d790c43b0805408001390c49388042080048b18e91c802a0807ea7004ad0801a1e2474001e201680000c08005151aad8880360bbb14002e0800a49005be080d2080080f00c9cc801402899c003c080cbd50002e48034080108700597c80e6080501d002618822808070c3013a188216219254021c080a00100775480060800b93008c4880220806ffd006b7c800626740800aa0839e0f0004f48024b45b04000c,
  0x8000f1080016f01fde90210081a07d00040880e4026250003c1d044802f00802065033c68801208008a503e314807608005d10037088014086e97d0000408018080007f08003fd089ed10024036778004208132cb0009d480600807c93011cec801e494cd80054080025900bc60803a0818b3f00054c803008016150378fc805408470b700006c80120806ee9003f0080300800e3b006ea0803681d59c001a3bb000004e0809cbf00133480661cbb78002201ce84003208080f500f9d0803601c0b400066e9798001e0805cf9000c74802e080065b86e7a0804e08284c30009cc825a0cbcf006ca0801e95008db4800e080c3070001608042a5509c002408062d5001d44801e2192c80040d04f28000c080032b7d6040804805b5f0002608006c50035fc80526347400056a1d854004808011e7000d848028080144d16aea480540800d2b00183c8036080001f0800139268621002a18df44000e06a2d00030,
  0x8002810bd00081260800ceb02fb8c807a0800fb30018408018c030b000520a8f840008246374004808358af0003d48030365c3c004c098176500000c8014080170f0363148018083d5d3000284800c080906d000424801665e9f8002604f22c0054086104300002c8042080002b1122408028041af000a2080017f01ee1c85ba08011a7129598817214d27c005c0800043080032b0512d500280800dfd007bfc801e04cb30001e0816ba9000384804478b10400360800593002c20800c0805ddd0069f8824c04f55000820809ac000208001e708002390076790004089153500006080420332c4006008010031e1d4c801e08008f56eece0802607504c0004030c2400084931e4003a080043faa1ca8801a08042910029bc800408006c50080f480d40801a0300ec54803a080005308000a3123e7100780a728000b6080189b0511e4801c0f1bcc003c05d294006e08015970316588070080156704f5d881f8,
  0x77ab0401a41e30cc002c055034001202a418009a01f32c000e02729800ea407e240016080051508005ad0089290054080010708001a300e461002a0803f79006414801ebdf150004408008f508d14881d895b75803ae8cca3c000608000c508000fb027cf100200833e71000050801808001df881b408024080028d0267c8801808001a3011408800a033e04000e082552f0002c8805e082bec500027c8038080221b00712480601454d400220800295080033b032f59001408002cf005d4080a20443cc000c081937b000734800692a5d8004893d9d8001219e8240018080bcb9000a4c803a08010c927c900812c080010d03b8f883d204f314000e16ed18000c0800cf700155080182591600006080038b070f64802408003f13cb414801e08108c7000230803408ba580020080044f1a8a98801208013370103048010080065b9e5fbc81ce094db8001430e12000a2084ad83000344820e,
  0x802acd000b7c802001b1dc000608151130011d881b4080c803000360803c083222d00022880240828ced0001e0803207c75400182686ac006c084090f0000a4818403d644014c08000470468bc806408044f90005c4803008043ed00111c80500922533000014801c080d5c10001bc802a08005d10a050080680801d23009430800603eb34008e08067cd00163880240800049059940803808031a900ca9080b81d54a0008c038de80052025a1c02c609fbc80118080103d3091988350887828002408018fd00248080220806703003dec807ea41cc0002409ca680048224568005a0c70d4007e080067f0070988038080f9cd000148808a0cb0ec001eceda280006080183500106c807c08030fb019bfc8006080025707ca2880a4220220003c081e2c9001058800a05be9c00620800259023ff08052a2525c0042080a2310012a8803211075c0036071398011e,
  0x801d3f00165c8014080085900419c805808003fb161d2480060779400038034bb00018080038b005660801008000c5080010704e601005003616000903ac9c0005a081e3b90016fc8072b7e758000608023c5009004802402705c00be070db800ec03e30000cc06eb58001208041f3009a3c8060080083301348c800c01a4dc002a08165050018088064023d90017a080018d4c2444802c080056501f264809c7c3594001e0802f4d0005f08012315d040072080f38f0008c8802e0801aff001e2482720801d71000d88801c0800871560a30804808000470800191085381000608005993edb048026080305b002218800c0800223082910819c0800269040c0881140598b00020080ed59002350801201bdac000617a9400004b27e98004a0803c110004e481360a8258041c080013701b20080360baf5c0016080009509cd38803020000030800089a570c94074bcb0a0001008000432670008096,
  0x3d6a000540803ec9008df8802eb9040c00b0080985100fdfc805836c8dc0054082988b000234806208006f70b7020803408009ad00790880062f98bc0042080002b38a678801e08000c527fce4803276f3d800181dcf08007802b14801e0219c6800240801f97000c2086be08dfb5f00003c802c7dd67c00300cd6b400160803ff10060c08060145c80004a0800f3101a90c805a415748001008000a308000c78ee019000c080003d08005150b2e01002008157450004c08018080010d701bd0801e078acc00460232680006080059500a4f480360817387000510802c2e7438003008000590387e8801601b81c003c08016eb0dbda4803c08015d70012b48116080013713df308016086e53d00009c800608003a9028218802a08066b50067d4801e477b8800c608001df4a8ee4805c080518f00049c8040ab9624007ed46958046e0550a400360802a55009a808096034c2c00d8,
  0x67af64000e08000b5080085f014a990028c49f0800de08000ef0800101121f75000e08a4400004097458004208013d9001104811601e9b803ac08017f511b710803e0800bcb00133c80100873b5f0000b48044080363100d6ac8118080187128155c81ec01ffa40008080b5af005fec80280802a6d00519c804a08014e3004df08024511d6800d8080c8dd00399882160811a2500098c80340800f472fbd048002703a80002e08005930a3314804a0808365005030806606d84c00120801d53162b208016080266f08165480e608007e10099f8804c03dd100012023e8c00604120a400d80c312c0008032b6c00cc53a52c000acd2840050a0802fb3005f34800676b1e00024081352b0021d880bc0deb60001207628c00a0080038f03b40c8008024394000c080080f007454803a028da0020c3db33800ac08058a30003908038080153d009b00804604ebc4004a,
  0x80048100e22c806c04917c00d20800281005a1880480807381002418804a0801b3b0f67cc829e080180705f8f882e208045f702f40c80c6258ac8000e0829dcd000134801803c0040016080119b03f1b080260800175080022d012f4d007209b4a00048d820b000640e3b0800b0bdb398000a0d0494006808007c30372ec805e080322901e22880ae080aa9500293480bc0803fdd03b984800a0804801005fa0806208057ef00377c80060351d0012a4484f4011a08001e704ab98801408005950b186080180800599004610800a08024d7000f9c800208005cb233548805a080850900d55c80ee08110803240802c09013d408282080010d1a217c803c11da2c000e0c39f800240962e0013c08062fb000bb88030080121f004728802008129070006b8806631a584006c04bc94002802fe2c00985920e400164d9cb80122089cd4008a086ea0006c08003f10054888022,
  0x493a08001c080008301f320801a08001c10084f4800c08008595f5bf4802a08021f1003b808046080227501d0f4805a072cc000420802be70007ec801a08047c3024148803c08071cb017cb0805a08011a14d0e94805e2e51e0001808190a3001530807e08002f900606c805c08069c500cfbc803c08cdac001256c4a0004208066890006ac80c408001f388584c806801e04c004c2ac90c008420bbb4009c029dfc02d608a3c0000807763003f0080993b000cd080402cfaf000127f005c0002153248001008014b705a708804403fb80000408026350198a88044061c1000120800a7b4ed024809a023718001e0805fe30030cc800608075a700027080140802573007b08809a90914400142082c4001e17ae50001208026290006a4800c0800593039d3480c081d564005a0495a000723200bc008e0806c8300d7a0806c0336d8002a,
  0x33e84001e0808f99007ab080245f3f780028578358007289ed1c001e0802231008a788006080e1bf00077480145e3dec00060816cbb00023880180801741005d6880540800e3b3218008010088d87b000060804a080074f024f8c82504380e40018080011500dbfc807a0647a800dc01bd500282080019993c8f484d60e5ba0003c0802e85003f9880340645c00008080005922c27080160806c590019748002080033501a000801221e5840042269b7800342a56700036080592101a79c801a7fc1f000121bd774005208004450037c8807a080392900056c80480fb7140004bc0b1401c873011c00ae0de45000380255200018044f9000041c8048000c083995f0003f0801408016db01df98806c117af0001608003f100afd481ac08002a101ad448328100008908bf7481220800f31038f6881e4066e70008a02550c0002,
  0x80011910a91080f80800f5b008f8080a60897147000114803e0a2d280018084bf85000038800a08013450046d4800e08074fb002768803c7255a0001008001850d56c08008080ac7f003d108010085fc9b00009080241e442800060800f0d0013ec800ecf2e600012080719501338480d0080023902bc8c801203bb9800fe0802acd01d354836cd7750c022808063f5007abc809a05b1a0001403fba8009c08011f5021e80800a080048b67eef480080cfc3401a401cbbc004601a3b80002080325907ab84800c63d5dc000c194cb400420896de70000508016080061f01527c805a0874647000090801e0801d7516d6dc800c082a21d00068480900222240018080d261003c6c800c080041b0056ac80aa18e6200040080181322566080b00802267004d0081d20800b0300cb348018080706300c09c803008c66bb00006c808a191b0803540805315015b1082d26fd43c001ed157300012,
  0x8139eb000174800cc78abc00988ef87c0060024544006ad95b28004408077e9019ac080e20f659400960a9f500036080445900101481221092a003d6081ab370020c481fa759400001208003c70b657c800a080094d031c088060080009706769880307a5ed8009608011a7026154803808003f5080052900d41500100803cf1052d1c800e080028305b0d081320801b05021a04804208000df01ba5880ca08001df00b4e4803c080011b2c223c806e08000b5080013d040d010016028c8c0012080017508103080602d0f90001408025cf004438800c0329b0001c08009e3012798800208057c5008d0480360801ab1002fd8802408f0c0004006e040006247e7d4002e08aa317000060800208070e5014f8c800408000f13a9fec804e12e8f80030080096b0052f88098828bf8001208007db007a44814e1fc84801160801d5d02324c8322080759d001008815c070500002408081af000e288024,
  0x8003a102acd8801222eb1c00360800eed001008800608003cb00761481a008070390007c485d61c0e10000a081354003808086390055548088081f57900029480266220300016080139d33c804801801f95c0038080023900d64c80120805a110003e080be668664005406c4d4002608840b300005081a442b648005e08017f50009e4804e0486f000b40810e53003df88006080109300411c800c92d36c000e01be980010080202906bb9880aa080020b298f4c804e587998011a022a7400820745e00068078ef000060927f5b000014802208002832b2300809c0803ae10062e8806832c9a803d0080011509ad58800e0800d03591c74800a0c80e8000e31b0c400221a6f88001e0772440006080026b141480803cb5f698007e01d97c015e080041b007d90801e38c27c00580c7d64001a23f4d0000a08038c50016a4803c,
  0x11b24800320c33ea30000048054023c9c00960807f7900d760801e0802fdd0223fc804c5e20fc000e06bc50000a03f6840024353034006e08141c50000e8803601e764008e0800409915e10800c3debe8002a08004c146e294802c0801ead00133c801e0890deb000070800a08103db0006248018080568f005f04806e0801d990014308030167a100112080f0c5000b4c80d208005f3005e688038086254900020880ee072edc0042080906d00f4c8800e7369cc009c0800d1f7ca62484ec0803481000cd481daa61fd8000408ffd000140575c800100800c9501f668800e04443400820800d0338b488803c0800053248eb0803e180554003c0800b9368cb54803a081f8b90003d8801a080035508dc14806a080359901bea0808c3031780040081bc770011e88002023f3c01560cd5e800100803b89000888803c401e800024080017f33aa88801a08072fd00026c8046,
  0x8590d100002c82c408047fb00074c804e08000fb06ebb8800a1ed23c000c080055d0276fc8038025afc00460801d9f037200813a083f0c100004c807e08037f10044308174361168009a4a80ec009c20e02c000c08005c91da684804210bde0005a547ca4001808000df04f56c804808002cf00c3e480900800047314094802a5dbe980048125208000c08009f7002eb0800608025cf000ce48068554d74002e0800b6f0d48c8800c080002f080007f3e1b41009c08c3251000048803e08011c51456548082080f781000d9880269d2fdc0132083a321000518804c080257304ca40802a01e3cc001a0800515657a88802208001a3010bcc80bc080013908006cd00c1fd008e08345b90007e08026032834003a0823471000ba0805c08af3810000c880d208006f702aea4805a019e100082085d4d30002948086080291101558083660800185034ad482860800013325578803605a8dc007e0801951254f40802c057c980028,
  0x24ec280012080004f080018d093955002c084922f00049480126f1988001c08001f300a9b0800808211e10002608042081120d0034dc8024080384100f35c800a08001337c0b0080200800853002840809608001b7a6c7a480120805e850145f081e00804e17005870806408003fd00cfa880bc080a6250001f0803c085537b000098800a08006d9189d8c8068083267d0003dc800c0801525208bbc813e081e31d001580812c0800067128c78853247c1e4003203b62000160cc384001208018b9032e50802a0833f4004e458be00030080363b0021c080140858ebf00002880b208000e507761c805408050770025ec80080801073006c5c8018100006b32a73c810c0802beb0b6004803e24ed280010278238002c495ec0008808010bb004dd08144080008b08003370845e9013401d540006601f4540028080db73001d34803608030fb001d58805c080028144cf0081480292b00036082dfc70009fc8008080509f001d74802a08006830dd320802a,
  0x80007f072e34807808000a7078b7c818008006177a0a9c81f408023950006ac80a008c040d000024801a0804d1b0003e8801c0803d37047940800e08002810235fc80062b73780042084773b000034819e0491a800b40800469006370804002c7f0005a0e8b2400080933997000014807003d5240008080098f4656f4807601cef000420258fc000e29b5b006280800655013c2080501d9140002e080095504a4fc802a080008303111080060801f490007d480d408002651dc0cc801608004fd3502b08044366e380048032188004e7b037c003c08023510069dc800a5cc010005008001c900faf080b40801a7b003368803a080137b017844806008027ef08c40c8062080d84d000310801c05728800266e138c00040fc4ec001a080050300de10801008002b35420d080c808000c1087200802209dd1c027008000a708001df170e2d008a08000e376171883f017818800240816c610008a0806c,
  0x80443b00402080b406d908000c080151100fea080060859cfb0000b4803c025b0c00960806631023cd0805a07c344000c0a45a8900000c802401cb540024028c2c0056080055d009c68801c082b765000150808408026270077888008811658007231b91c02dc050c140024080266900215c800a0800ab502f760802a080127900144c80060800f7f003d80802008000490abf408076080edd900134480360806dcd004338807a0be5f40402022150002a77c63c002408033070148b4800a08000b30621c0802a0800db7140d848014470d74001c08054f700cbf4802a08001df04fe4880180868b2100013880b4091da0006c038c88012e086d9190000948060054c04004808165410000d4801c08000710d9224806e080062bb512d8802808007c9002aa880e4080006b08002e30655b100c22cf97401de08125470000f0818803d66000a008008e905ce2080060800a81018ec480380801d89051db48010,
  0x80092300522c800809586dd000014802808ab0070000b480bc7d6c2c000c080299b00060480dc08002dd021ad4802608027530012688016430404000e08002236fc10080280800d1f00d230802408186d9000ac8804e08001510b7864805008000fb020b04802a0804e9b0009388016038c4c00a208005c90464b880e0021d780108084ff690000888678481dd800060dd41c001c037f5c000c0827fcd0004bc8014080033b04c19c8004080028d06d14c8090080233303bea4800c7677840036051e88001e20f37c000e080003d08003e504e8610048080044508005990038f1005e0333540036035e68004e0a19dc0018080006108000e91c97650038033cd4008ac7023800340800af300753080180800bb72f5680801408030670004b8807e0228940282ac781803cc0876f5d0000408144080bc6f00059880340801a931c6dd08048080a44d003e40803c2a331800420800f25001b9c804a080a6bb0026908028,
  0x81a0290000f0802022e6d000ba080467b01244c82d40800ae7002f7c802467a724002c025934008e08008330048488036092403700002480a40800295010abc801e08045d9004e8882880800fa300f02881083040d800e41a38000078080091d469ed0800c08079d50011988022080323503a5cc802a0802e1902ce2080f00eda80004e080337303d0d48006382cf800180aafb8002a487e0c000c0800df3001c8c801a0800d850016d880661b1b7400040b334c001405c5b4003a0ad898002a08001d30147cc8054085c68700005480987fa1ac0052167e380006088b423000144814609ef367000010804608007730262bc80ae89b8d80174d90260003607247406c00247ec0014091d3c700004c801e080982f00035080062cd8840022080a35100aa40804421d568005408000b3247df0807e0800a21001cfc800a080062f4f3f80803e080195b001a848064,
  0x1efb000066b95240042081ea57001360804008004fd028020802692194c0052039db0002408000fb0c8f2881ac0800623004c108784b68a5800da19c79c004008000290800257287a85004a0725c000100365a000081255f0003c4a7a58000c080057701010080600809f2300c9408028081bb590002d0803018fdb000060a3bb4001e0d3ff80036080ff710000e4800223ca08000c0884787000040807608069bb00486c801208047fb02d3f0803eaa675c0016080146b01db3880060802629002424800c0800a61078384812008005110819b480389e5a54017264f8f000f00803dc900dcb0815e0800c9504213c801008061090004ec851c0ad40c0122297f3800340805135006090805a080016147e35c804e956220000208004c701142c801c08000ef033d2c801e77b188004a0780340024100003d51f7b4800675fb0000120c29140076,
  0x22ad001be080016708002c50153d5002209a710000c02e338003e4c9d6c003c01ad1400de247738005404b1000004080176300f6788012080353b00ae24801208008cb017af0803e0804505002fe4804008001fd024564813e9e50c8010a0802a5500b72c847a08000538ec2d080060803bff00274c804608004c105746880500800c2f1426e8803c903580001608000c589a36c800208008e10099d0802202c0640066080015b0288c08072080037300ce94801a08023bf12cc088016080074f05301c80f0084e9c70003cc80f2080013d017578807e4b9f4c00281a4ec400300210cc022a25ac0802d008000fb0d06b8803008018d70060688340080457d007278808099efa800280800257aa11f880261884ec000a12ceb8002408006a30717c0801408030fd057568802e4befc4006825b93400240800161080023300bdc500580281c4004802180400ae458028002c,
  0x35d9d002c208012bf324bc4807489138c010810000d30c1b14c07e05352800d60801ec1008f0480545e50b4002608005ad0031d88016024a440024080016f01731c800c080077302358c800c086151d00011480240803dbb00200480c0080002f08001910e219500900803dab01221c801a0800db7008f98806c2a9320000c238778017a0800acf0d8e9c84f2042370001008000b5080016f01c6b1008c081077d0006b8801808005db0030588022070b54005c08044ab00143c805e08112550005d0803808029ab0132e0808e0800061080006b51762d001208000f16ac020808c08006cd003818c07808019c70023c88012080599f001f9c805408a1b0f00001c807623136000ae08946c002c08010a301777c80100ab8f4006008015250025bc801202bf0800c01529580014052a80003408a07800c05e20a8005408003b30061b0801a7f654c003c17cf5c005ecfa7b800740800139141f2080b8,
  0x80013d13a100801208006410171cc801e08005031ccf20804a080683f002a14803008001670c6674819809a70bf00001c83040802b27013b3c81f8082cc5d0000e480e45676b4000862df040018ae514c001c08052130007d48026bba5a80012080f04f0004fc800408012970fcad4802008007bb32a27480640650640032080146b005a20801c0800aab1158d8802a11b3140038057bd4005449d3e4005e229800003808010790208108360035e9002b2075b6c01ce08003a9003e3081741b54c800840800abd019a2080b20800e4b002a9c800c0ecd54000608001a508002a100f349002c12ce00006a0d07dc002a01c4b8002408051a301f1708036a0ee4c00064de3c8002a0806e81003174800808087c70008cc80060801003061748801008003470a98a8800c08162df001c50805a02586c001e08007eb002280800208000c702681c809a563b98004831012800d4,
  0x19513c001c774f8400543de62400e00ceb9c000a09efb800180a29a8005c152ae000040f2358005a0800a6f18149480500800bb7017cfc806aa80bd00018080f8210001808002080074b2b6d44800c0802fe700815c801c5976e40066080083fa9ffe0802a08000170c7e3c802c080c6b900069480400803b1b000d148006064f9800ec080235100103080181f79600016300000545851480de08008290aac2886c21e3b5c014a081eeff00016080ee0802d65036f9c800c7548e4008a0800be112fb88800c08000ad08000efa25101003808258d90000d080061cf99c002408002510c0094804e88cb2000700801ca5000b40800808005d100fe30800a05c07c00027be4b80004080124700e55080423a7e74002a5cf8f80002080010108001071fdd15002e08327dd00070880320218540004094ee3700002480326d1588003a0800e0900600c808408022670808bc8006,
  0x4f81e80034080398b000930811410d478001869bd18003e112e44023402511403c6258268007839a3d8002e0805e8b0249b4801e081dd250001e0805c1d538800a2134204007e0800755db51c881c209473c0034080a3e50005048026846c500004217188001e0803f7d042bdc803008003a904878c8024080112d012c54801e080065506e8c880b6080083f00a12c80cc0805fbd000754800a2e22d0000603ca8c000863859c00044db3440062165ff800644b6900008a080010103acbc800c080100f012ffc80860808ce30084b88082081019f0002ac8012080017f04b4e0845808029d7001190835a08007510992e4802a055568001c0260d0000808014b70aece08048765290001c080008b080026b09382900180801db300196880900297d800329bfe3c002808018d1005c4c800e0877e4b0001288010053f58000c0778800002,
  0x1af3bc007208017770017b0841204afac001a91dd680012037e5c000406c09c000606198000320633dc002278a4280020080594d00c74880720803a6300361c80405ddb840008019f640018bbc51c00a030d7640108080023301035c82ee025608022808036cd0269588048722c58005c0801da7020d7080040801b5900181880362c92ec013208001eb0fd6f88020080363501d3a880160803d75004764803208026b3003238800c08096c100655080c608007db01879c80e8080bf5f00039c8152080153d080e9080780800a61018080803008004eb17fb6080120802db300160480fc247b4c043208028ed02b1e0805e061e840006aff278015c066ae0006e080160700eb0c800c03bbcc00720806439000d5880100d52e8001a1efa3c001c03219c0006050490004e0800043035964800c0801db7000bc4803c08049df0026f48056,
  0x4e24cc002c080e17f00130c807e033eb0005408028df00b7688070080425b02afd881d602bc24004208000830320c8805a0e3d8c003686d808001c0801ec51256a0804ebeba2c01160802d65000698825808092d5001688810e2ea23c0034081d27b00189c803c080a793000294802c02cef4009a082b297000420802403181800fe077e7c000a530da8000c083a9af0000f08032081e61f000d34815c05a92c00241639fc004c4f383c004e07ea3800ce08002810258748058080374f038dcc809c0812fc1001ca480fc08eb02b00003c808c083621700076c8090081d07b0000d4809c0801ac900a60480cc08085b700859c802208000c7126a50801a029b04008808003c701f6bc80725d39d802ca08006d328cd348192b6c5b00120246450000202c09c00664039a000060800f4f001afc802408b0e43000034803015b7140064080a43b0011f48038,
  0x293500486080229d010d8c81ce080232f037048800408000a3080013d0246c100480800aab38c9d0800e0802a9702995c80361a610800040a9f20000c8a2e08002c085b79b000110800c08003c746ee488064059970002c080fc6d003338805e7407cc00180801b0501d454801408120170005ec8064080047f08005ad0032c5000601a5b0002403544800240800b2905f280802c0809881004c8880a608000e94331f480de080011b020be081640800425038bb880f408014750295b0809c027ca8001e0778a4005a08028d90c106880203b3af8003c08000530800137958b7100b808907d3000060839c1646b800780938e80002092b6c00480d606c004208067910043a0801075804000bc0800a130980d8801c0800f4f179670803205dd54008404ac6c0006053068002a0807063002fbc807209113f50000208028072bd00068080008309914081061444d4005a08221ef000780813e,
  0x80bb8000a0800fe9003fcc802a06783000861f090c020a0812785000230822e314314022240bd9000e20819fd5000ec48068084a7c00460805815001f50801208008dbdaebcc801e115650003e43a294001c04c3bc00420800c07017418803c080063d003d80824e08037f70004fc8034080033d0099fc801e01af40000e080cc190033c4801808008150a886c800a086c4a90000608002049da4003c02542c00589a4e2c0036474798000c080d177000d50808c0b755e7000008839c08002dd0059e082e808024cb00ffb080d801b6e000160800dbd013bb48036084952b000048803608106390000fc801a0d72b800041561e000420800c6101cc74802408028ed0b19cc803608152f30014e88024080f8ff001fe0804e237cfc00380808a23012ecc8022080099b1007108068080007108006b9038d8100100c9c6002b40800565009448803c080001f1b2d80807c080100f3e3928808c,
  0x644e000ca0947dc01520803dcf000dd8800a589fd4000208305cb000050801c0d8678002c080ac39000e8080be2a8a24000c61e5ac0092659de800340851a9d0002a0801e08363370005ac8042080018d069f6080548b4dd800140801e250fb7108042036c34001e08037d50029b0802a0647e400480e09a4011e713f70002008043ed050870839008015b510a5f0824c039b9800580809a570104588194031d60001e08004a9074d14804c8140bc00600802e19000a448030080059301c55480966fde0000380800ac1005330806ad52bec000e0803f7d0005e0805208008290bc55c805401e42c00ce0a070800d0085d87d000048805c0802e7f029ae0801c080031dc43578800c0800043623c70800208285a70000a4800a08021dd01e1c88024080748d000630805494f968004e0803fad000bf481b20800c5b007e5880cc0800dcd002390805a0802c5904bd548072,
  0x84eb170001c8800208004eb00337c80220d58d0003208001992180bc80100ae984005c5f77f400300804a41003e4480960800eed337d6885160943c4022e01ee60001c080001308002dd18b1a9007a05639c000a08007730acda08050085901b00014080521412c40074039ba40016309648004e42414c001408e13c00f4080039701eedc802a047f88003001ae0800060a7c0400540800eb13eb794803c08043eb0007ec80b60814905002b1080125e0f7c004c0a498e900000c801e080064dc21108801808168e3001ae880140808cdd000ac0802a082fa1100004c80040631bc0006045e28002408002c5006090804e08000b30621cc805409addc007a08003556603e883d0080015b1c6b78830208002e701061c803408023c900147c802408013f902c70c805a2a8e50008c080615b000a18800c01f5e0003408568a50000a8802a08005a700c5dc808008007cf0e981c8042,
  0x12013800b4080552b0003c0802a0802a1d00057c8014080022d01b394805803fad40012231e70003604b15c000808007b50969ec801206d91000040800607003c488006082eb0500072c802a08000a3080016f17f2c90048226278001e08049d30045e4801e08003fd412560808a08019790f873c80aa6d4138000a084486100003c803208049e700fc808070069ea0003018000057aafc0801408018e500246880520806e33011ff48066081c4bf000768800e0801459007514802a080010f0823488040080290502d678800e02e8f4001e12182000880895b000320236b4020e7f1f7000e4080023b594ac880ea080016f16988481861bbf2802a00285d800080ac258001c08002f97108e080260ccc891000004803c01d14c0078080033b26680c800470c98c00de65ce68003635cdb40074389e84010208004fd0141d0801005a09000202dd930001c,
  0x7f4a900140080013d09619080e843758000da0801087068204805e08000950800209072991007404ecc8004e08007cd04aa8c80220d780800060bbdac005a6ee578002c08529150000d0800c0a0984f000008802e10000ef01926c800e0da060004cd9492800800817d8900018881440800107080015b023681011808002e301803081c814f940023a03588c00ba031008012c071580019e080fa6d001ecc809065add4008a080009701d97080021350f400060802ec1003d008024024308000601f2d400121206680006080a247005404807c05ab4c0002080006d04268080484d1170006417c77800200802bfd07c148801e2d2c0c01aa080d721000398809a194a84000e0804cfd0006f880a0080025f110bc880481def9801021d916c040a080cad90034a081980824f2b0009108034b3eed8001a038cbc00060314180010,
  0x91327f0000488044192ee000640818905000258800c080e129001b00802a0801e1702a02480241703f400440800fd104714c806608000b30333b080e8172740058a01f43c000c080723b00400c800a080c9050030008080080076d0023008048083050001c080161b0605b8800231cd540034080158f01baa4801201f78800d431040000a608080c90014dc80260800fa3002108800a4ae19400180804aef0062f481681f44fc0066bc0718001805dd38002c08001fd08006df009e01005a0fe74c0064080167505268c800826ef1c00340204fc004208000d308003fb013e79004801dbc800e01f1d5800306480c8002408030d1000a10807208002a100a0248078083a42f000224800606f17000dc1ea698005608008bd0023fc80ba069758039c2a1a600120080017b00f220801c0854d7f0001688030098c82f0000188054036ae00060080101f0010208048,
  0x1447ec006c3bbe9c00180800f95357894803054ffcc00020bfdb8001202612c0030080048b7fb21481d40800257631444802e10a2b000c201efa4006a9d9ff8002c23e1c0003408001af5601a8804861db380242080026906cf34801c6b585400240800fd309279c802608000df080026b011409008a08084110047cc803a02055000860809f7d0046fc801208224b9000140810c08001eb0d105880ce140e0c0094080e135001b848008080dc990009c4809408420fb00017480f2053138005808b136b00001880060804ce10101c48008129c1c001608023ef00165080800c1a5003306e309001da1795fc001008027ef04659c802a0caa58003c080d82b007e90812008002e7071df081b80800e1d01de6080a008009e30f7c2080326af844000408cc3dd000054808c1d4adc000c08070f900025480241bdf640070080710500057c802a69e4780030,
  0x80103900900880e4089777d0000a081a40800ffb00156880220abdd4000e0900680046034eb40056080036d00f400807c0819b910004f8800cbab2b0006827d360004c081cab7000258802a21606c025a5f8280039c080580d010e388036080075746405480460ee1700042080003d080048b104bed00420833f8500010880263ae6040052083d0c30002e8801e0858a8d00006c804a01a1c8002e0cea6c0018080007f24f87c807e01b00001a00809da5000dc080ee080260f009edc800c29d27c0020080013900dbbc802e080eed50009f0801808001c195ca0080ce0df7d4002a28cb70002201bb04000808001b100d7a4804e0443e0000c8e3ad8006a080bfd500015c810a1ad4a0008837f9b0003e08051170023cc8166808f6800200807ba9016c58807870d6a80028080138b00388880aa0e375c006408004810379bc8236b27bc0032e,
  0x808207009d2480d61386a800980810ed90004b8800608011830be6f480400801529000ffc807e0800257080059900f3c1006e34ad1400040801b9102f06480145a1c9400121681d0003ad521cc00c6080082302529080840801bd700a2a880de0800115020c7c803210a7280078080738d000728802e022854003c0800463140994825e36db780026491444000c02d92c001e08073bd00b4e880121f4b0c000a08001fd0074d080f008001e7080025908ed7100b00a0b10003c0801aad0cae0881ecb44d8000dc0880ee1000078806e0cd654002a5f4728013e06c5d402823cd7d8000a060294000c08021a1076c5c80129702d800b00226d8000408044fb007b60806c2dc28800180802755014e688042026afc001e08003770ef358802a0859c9b0000cc800203094000900800e3b0067a08034036fd800260853d29000164809a03124800c8,
  0x7f72f4003a081ab4b000228800205530c000a0800dcd00519080208fd5f0004e08009ad0030ac808e032ec800085f09d800700802ecd02eff880246f7aa0002a080380b001b6c803608003d12fbce08018080689f00027080d808911410000c0803008015170272a0809e0441ec00481f86c4015a08016f911e3e082c008005271f2560808a080071304a68c802a080554f012b788034080279d021c9080a8080015d04eb4081aa051e7c00de08034bb010d10812c080004308000e966af0900140806557000410802a080b053004c0c80300800e1d18761c806410278c004ea65618001a365464004e08046cf000f98808a0800d8122ec64800a08002a54dfb20808034c5e000240387280094080024103e4f0808c03b278002a20f59c00240806a3d002864803608001cf074f50810c080024b05ca488030080059f006f1881168cfbc400fa0800761004a2880ce01e214023808004b13b55cc8164,
  0x308b0000100802f81000f608096080017f177bac80260d1be8001008027350069a8807a02eacc001c5c5a4c003e464060003a0803d97012cfc802a080655f0263b88080081393f000a5881b005b9280256082d5dd00024c802c08008050273ac800c05b1a400040804a57000ef4801834f5cc001408003cb003a9c802a9e76c801963e7ccc000e08311a1000160805a080024b02f98c8024080032b00cea4801c08c1dd70000848018080335b0080dc8098080c367000134800a0d8fa80012080079f00377480620800233292d90800a08000535d80f480780800371022074801e0721500086475214005e080137b003618801ecf22d401d60808c6f0102a0820a08005ab02d01483aeb03b70000c02e768006a718c5c00506a9514001602bd280002080077903c214803a080dc490044408014312638000a080521f01071c80d2cc6ae00050089f6670000408012,
  0x2d9900032081918d001154804208123470021e8800a5b8bdc002a0800d8d0190208048080038fa4685080720800fad03c45c80a43c946c00340bfcc4003c080015d02979c8236081bfb50000c88258080002f08002f52fb3b9025608983e7000024804808010b1130efc800e0800a67005ab0801c70a088004e14c9040012080060d008da882780801a350980f88030080095f0c8e288024080028d1294c08028080c301000270811c4ecb98002e09224f5000024802435b434002a08008db474840800c450078003808065390004d8801c080019160f00080143d464800340a25d0004e09538b30000248018080016700dcbc835a5a78f000e6080016f00b5f48084081fc490008bc806004645c00040f3b7c008c0810bd7002a4c8016157f50008c2a0578000a06909c000808101ff0001b482d0bf5dcc0196085a2110000488042080076108ec8c801a080169f0dba1080700f47700038,
  0x1221a4029e08002cf017700808601e8440112080adf90006f0836c080795d0095e880440e7430003c0805ca70006c88028080b08700085880140d1180009c0808dc5000308802a41b5f4000a0800b6f5276a0805408015c10f1f088126272754000c08141830001a4802008414230003bc80280a5b6400b008082df00ce0c81a4086e2150000f4800608035c30067f080040800fe90bde28805c7f2830008e038a6c016a0800829012fa080c60802e7f014e34821c0813e7d00061c800a084b0a70003a880300ce298000835bd78001608010732992bc802603112000482297500028080036d043bc0801836c690006c546b88001a080068309d93480fa17fe50012c0800b23073db8815e0800b3f00618480540811f510003f482560800c2f4fe40880140802b2700de808018bf2730009c0802239002a08800a08001cf080026501ac350036095658004406da9000100800a7f0016b08060,
  0x23865000380804eb5000380801208024f706b714800c08084e3001984804e08058b5004e28801e080061100a5048010205254008401ad24002a08072d90080d080120888f2b0000b4803e8df47000280fab00001a084a9590000f4800608045c7023cc080240809c67003ef880520805da30009fc8038081f8c70010c48096080107351270884060803ec5001fd481440800dbd0dca7c829606d0480046034dc400080968c9b00001c800c9be994000409093c00240aa61c002608012fd000db88124080006b08d8a080261ddc8c0006100000d08001256a65b9000a080059f038b7480500bda5400060227c8004c02de10008602a59c00640941d730000248006024450002a080009708004bd06cef5003220ccf800160818afd00024c802c082af4d00005c802e08001f70a1958802603c32c001e08038d7002ab080d20804c5702300c803a08030d10007f880140800871001f9080580bc6400002,
  0x804cf3003478801c01c02000120800175069fe4804a080ebfd000328804c9210900086139f9c015619e9b801f205eb4403c01ccc0c007608002570bc958803c080006b08000e32afd5100a8021cc0004208002812e7eec800608444590000f0801808002a5602d0080120a113db00000c801e02b920003008000a3030840805a0800b9916989c80965b0c20002cc33bc8001c08006d9550fb080060800f07002484803e287c38001e0895e40126086316d0001c0804608001bb021e6480261aa598001001cb48001e080d77b0010148006080051b2fd480806cd898b8003806eea8002a02c1dc001208002231abac0802208004c10435fc8056086540b000070805e022b6c00960801fbb003858832659715404e4080002b08000d31ac55d0018080193101a1fc800e0841280004080411500be8080920802e850317148064074b5c006001dcac001a1634600058,
  0x75ebc00f40800bc304299c811402b6d401d0029e94007c08003df03d23c807e0e34780086085bdad0001ac82220801499007ca882f2080051ba8ce048056942458000408004e100351080380806e7b01d020800608077d5000afc80400c53ac001e08004492cae28801a01c144000608006d947f6f8802806f5b800120824439000d14802c1c0c84002e0800199019b3080504897d0013060ca50019202142c00080800cb901e34480760865b000bc08009eb474fe8824a081bc550000848272080098511f8a080040800c6110a718801e08005d10c90fc80420800071441948802c08009350199c0806c080015d08004fd029819001008000c10800281092629004266fbf401ac20a694002a3f1b38003a474a44005c4fa1a4006008065fb001dec803a16e8e8000208001cf01462c809608020ab003458803023c7f8001008152650000d880540801d53002460805435df480050,
  0x20c1c01fa10068803580800577703c0882dc0801d750f3ae080120800989129e04806208000fb015578802a2b9a4400301304bc009a080010f49977080320800239015de480060800c91430ba080180800a9900e530802408085e100db58803408003e525e900800eac2ff400181b285400180597ec0010080006b08961c802a0803bff0096f0812608011c5000f6c80e0c3ca8400042b85ac008a0801655082de8800c1fd7f0001a9f27ec00cc0cc2bc060c0829e9f00008c8180084bba500016480040800eed002dfc802c080201b001f6c801c56160c008a0800425080c4080502c36e000cc080009d05e3d880c0080222b00c6b8801093f828000c0801df518e8b0802408013910cb1788068570d4800340212d00018080fde50004e0802a1b54cc003c085822b00012c800e058d980028bd60a8001808079f70166f8803e080021d00a7bc8070096cd8300000c8020,
  0x522e380174080006b08000ef5d6c4100e403ed38004c080177b081960806c0806949012798800608000c109fec4800c08000293866ac80720432000030088e600048080206901c05080380800907002c60802880a750009008065b90192f08036080ac9d005b1480e608058df00029880ca1240bc00fc080220f0056dc80f2092e353000038834808000970800283018c99003c08000c71d6080803632041c007008011f5004ca480fc01c4f40012dbfee800360842fb9000264800876f1bc00289c5e5c01a007760c002e0800397035970800808035650005208064080074b5e12c880c82ba938004e0800d8700107c804608000b50800107050be10008d8bbf0001608010390010a480200800ed50edd54802e1e970800684ee94800b408044d700b1b0807003bc70006008000b335ccd08002080328d001754800c1180cc00c42a957c000c9852b400061523e80036080080503cf248060,
  0x29efec0012080143b263d60802c0b0be80012080c41f0001ac801c08bc7b300003c800e080037300fdf08018080031d00862080040800bc302cb388006080d021001254801e58a73000180d1d600066939fb4006e080103f1e7c2880240c6d90003a08005e7719f3480920800aed039fe8804e3bb7b4019008004490185f482300800061029ce480520800d8d0979f8804e080686300114c8008083c1bb00017c80180803c4f003424805808010030039b4803e08001df1e0ef0801e0816fd9000134802e08006171e520880aa6bb8f404ce0af2f80036080704f0002a480181e35740064083ac5d0002f480b4a44d14000608009850051f080540804e91033d6880183446e8008a07928400c608001b105e608802c0801f9d000b208024b9c608009608011c3112b1c82280846f3f0000dc803601aa70004c0804be5000bb88018080007f8cec3880240819e670005a0801208019b10019bc8054080018d2a3a5c8056,
  0x8003a1032968800c08008bd031e7080725753bc001202dd8800780864aad00003881ec08018b30021808078048ef0001808001c100e5a08042023f9c00603958dc003408076c0030080159b05c10c8078b3220c001e0801a6b040e488014080b6db005000800a08001330f666c801e0800de50163508012082f09b0009548096082650f00012080421548e402580819a1b00057c8284b40c4c01900642fc0122046fc0000a4ea9d4005c0800e8f14b4b48046b9e5d800500800515555e38804608005ab305a848090080033d0e825480360800ab500b5b080020cca9c00640810d350013ec80360802dc700b7d8801a24782c00184e5f24000628f2f8005409aa9e9000020801e0b9818f000004804c08011ef086664803006c4140014080370700d39482860801a1101ad7880740800bdd00bbd0817a08041ab007b2c81dadb6218050808000b3080010d242869001808009a97e0ac88012,
  0x813a17000b64807e0253f80074080051b2de740805e08000c7080014b0907ed00060800b03004218800271df8c000642bba8003408011c50c5d00800804de7000547d8468002808070790022f8801a083364300030480464ac508002c0825367000160804c7ab7b8000c081012d000a508054040e18002408013d9000b4080200395000048082f90003a080048b011fdc803e080164f00fe80801211266c01ae02d60000243dedf80126081825100162c861a027ae800c40800cf145e9d0801e0804255057abc80020800c9d009a908048082dbcb0003e08006091b91b00001480220807b17010410806c08009e31e673880327a6f14003c08016252edb4c804251573800360805aef00037c80880b2e3c000602c67000122e7ea400080800e573ccbfc800c0819495000554802a525250002e080015b00e04c803e35168803700804faf0038e882fa38bf74000e,
  0x805cc300a7b0804edddb3c000a08001fd755b20802008006fd0036a0800c0800815002a8880a808003fb04d908806c15c7a000660800fb3000f9480a6080092b00bc5880903634f800020412f40004c9d32c007208d3c3d000018800c08051710022e082840380d801c60800de77323fc800c63ff5400d202ed700044080049304d608801e080057701d2b4811e080121f029fd08050080013d08001f30131b1000c08016130cf788803a080178d003c5480a41339e400820800d550039d8831408004690054b08028027f600068d57c700004080022d014388803e08081430029cc800c080d34b0026e4801e052258002e07782c002c0800ffd018cd4801608018f500289880da084ccdf00016c80100802c9302154c80382f70d4001808009430023ec803c0a2284003408005290076d4803e0801e6d00c548801008003b908c62885f008016cf123b78800a028a4c02ee08003350507d880420802aeb001d348018,
  0x177bcc001c05cb74002c3e43dc001c08073c9001b6c806e0800133080020909bb91000cc86708003a080413b0004ec80662f3b98001a082d725000964804032388c05fc39856c00360800d850023e080c0080013d0505a0804608060370086c4804802712c0008080279503f94480183ba82c0046080008908005cf03d939006008000f120e6f8809008042430104e880603ab948014c02be40010c08000e908001cd0309a9000e14f9fc0036985060000405d4980032081666900019c8010ca40340020080323500d6c4805208098f9001b90801e922adc0042084c18700003080b609685f90000148070093da1300000c8056080008309f74880041495500354080025f2942e8832666da140058080032b17e88480544b63fc009208061e1000b80800a3f795c00500800241080025f05066d00280dd9ac0032080f3730001788214332f70000c0801069007e7880ce0806d0d001d0c8036,
  0x8008e902d03c805a08008db016e18801808001a50800511022ab9005408015290e32808018076770003c080028d3d28e88066855c5400ea03634803c0257658007e36579c0026548bf0003ca6cee800820849693000054809c24c8c4030e504e2000120860fa700004480360801f1b000d30804e0800b990088f4804e04818800420800d870056bc803a13a0a00032206eb4001061af7c0006080b15b00027080060800101358af48012080016100afe080aa848ef400600d3a5c00060807f6d00eb0081e4055d88003c08011ef0e12408662292364000c08001eb00d73c80223a93e000240800a6700b1a8801e080006708001370eb53d005a065dd8008c080486b008750802219731c0054080063db1a6a4803c08049630089dc80506e44dc00540c5740b000004802408009710178dc80040801565115c2c80020814bff00185080c40801f9d05fb6880140800f95003ca08096,
  0xb821400580801381001f2c8068080017b01c66c805a080872f00ae50806a08002a5009d44803002c25c002401e4bc0062043b50000c08005ab016f88825c0a644005403624c0007833d95001b0085d515000090804a0299bc000a08479350001c880026aaa040082080004f2f814080a802895000140800833226df8800633ed7c0064080632f001e9c808a1f95600080080028708002930154a10018080094f2d76d0800408519fd000108800eb48e9c0010125574000e0800c8325f9f0802a08016a9000d6480060801087002ad0805808418db0000c080380816d3f0006b0807e080567500e114848608092a100035880640801eef00f180803c3601680002080974300033480d0060594015e144d880264080a3f1005320809a080460100a314800e01a0f0001e0b056400104de164008a080007119932080020838a0b000074803a0803551000828803e0801885009cac8010,
  0xdb1f0c0046080006d08000bf2de389000c080007f02952081260808dad00d4c4802a080b7a9000f00803c0720d8000c08016bd02c370804485cd980012081d377000094800c97cb4c02f275a4e80330142a58005c080006d0800409030af1001e08146c0058203514002694352800280800af3003d98801403a90000281be550003e16637c005801afac00f20800c0b0aae60802a2e9934004c0239dc003849d5e4008a5354b000100800727b7fe70804a08001a30ac4ec8010034824002010f694001c0801e07063c0c800e080720700411880a208018c1000af480820810811000a8080d20800097021dbc8258080067f0023348056040880025c080368b00190881fa08026dd000cbc805242927000500805e49001ed08016080118d127a1c8026071d08002e28c674007a2cec280048026ff800100801a2d006828803c08000fb00e8e0800e,
  0x134da000a0080068308006df0022e101821f7b64020a080006708001b10312b902fa0802c2f0b38b4804808026c9001d2c80760801183079e188008081040900020880dc080c99d003b10802008013d91091f0801c1bbe08001e080e893000bf4800e08726bb0000408040068ac0009608020c50006fc8006176928003c0820e1b0007b080140800a630065f8809a030e4c00025488f000460800ab508abc48018375ef4006c080030577c39480b60807385008dd083485f0720049208144e90005cc804ca25454004a1c0270003c080477d02c1e8806431ce900018080080f3b8fe0800e08002e300d61c803a0801763002df080182f8fe000120801ba700207c80aa0807771002518800a080a6ff00849c8066170d480062080935500cd94801e08148010000b880a608020e700663c809602f4f000360b595c0008626ccc00460807b1d0005288002713894003075a63401600727ec0230,
  0x2ae8a8006a080352d00378c8008080293f00068c8046096888009808006c514985880485a4c48002830cc48003c0800133080023b0627c1002431a2f8000c080058f006ae0800e042ea4003a29aab0000c0818ffd0001088060080009508001bb04ed69002605f95c00160a4100007201edec000e0801931054a00802a07bdf4003408014d5017ae48024079f8c002a02c628007808010e70016f8800c635820001a080068302c89c802e08000d30800191021631003602eb3c003c0811ca5000234839e81a9f0002808fd60002c9104c80006d61cb4004c319d7c004e0800bf503bdd881a40801433065ac0818803a7f000640801e170c6c7880cc08007090e1ed080140801d7b000aa8803a08046c7000ccc801a08091f3005480800614336c00062c03a800e80800e8f2e10888056081bf370007dc80ea4411e800280800a5718c1688012089a0730000b48002,
  0x80063d00dee480320809575007670801c06fca8003c08006c5c2e2c080026502ac00180b4e540022719748003217c494000408003d1015e4c807808016e500252c8050080690100236c807608eda000021a4d0400d233f20800a602645400a2080169f02d618815e403ea4044abd87b80024080f47f0001708060080032903f250800c0806d250004a8801608003e501f974807829273400240805341000a8c805c0ac0f401481209e40152080fa7b0001888010264798001a080051110084c80908fb8ec006028f1cc00161a302800240cedc000060abf24002c2a8a7c0022080edf700064882300a9e8f100000880a20241fc003a6f3c0000d865a5d000ce63fc1c001008000fb097fa48030080043f0048b48072080009d08000a70fb37100020845bbd00040c80640801d630028a482d808088210043c4818c0d78e40042,
  0x8034550551b8800c08000d305ff40800630b6040024080110b05c2148024080265900792c809e066038009a080a24700234c803e08001bb009b08813c08000430e31c0800e0820ec90003f480400686f400422fe56000061463c4010208184f30003308194289c4800fc0802db506f6708498080152b17df408064080023301d178801e8ac7bc0030081716100054c80540807a65000a4480080800269024acc80461b8b68000251023c000a08008dd12af808074080919d011bd880040475b0004201e45c00a2131d48001208045d900804c800e0800185011218800608040b7000584802a0801aab009b788022080222b00a6bc808a08020290b1750802a08018b306432c80860805b3d0021d080341243c80066080efad0002c4813e0808c89001a4083b00467200154020d4802fc084149b0002c0806008000d3031f00807c0800d2d00328880200804b6d000fc8801c091b2d1000030805c08000a3071a988082,
  0x800abd53bac480e608005fb1b95908018180e600004080050300baa88014036950000404dbc8002671a32c002a7dee080246126854004e2f702000a80811b21000230800a0b3cf4001208b620f0000a880540803509012c908006400e9c008606db0805ca080ecc3000184803a070a10000c31f0f80120080292301258880060800b110f6e7c803801b46c002408020a1062f5c8034080121d003ec4801e08047ed01abb0801a1f07b40016080de41002490801808003a93f6fc080687feb90001608046b10014dc80320800757001ea0824c172468003c0817c57000130800c080aba700a618801604c2cc002008003550a9634806408002650800313015f9d003c3daf1c001208002c50ea618801e01eb9400120801871114b5880324b85fc000a08001190b08b08032081b2f300008c800a100001dac2948810e080004f080008b092bbd0026080ab730018708082082e39900039c802a,
  0x8003b3033ea0803c8a469800680800dbd00afe88054028d9000f0080025700881080ea0800e3b00304c80580801ae3078b0481620800869007b7885c6d24fe4000c0800aed0023e4803aa2e730000607b9b40002d0b6a00004080002f080004f1bdf39001822cff8007a3be624003620c00800040808c0b0072c0800201e5b40028080e6e30041dc803208001330800223019a790058080814300082880740802beb028ab080941069f8002a45221400ba080042d6bfd00801e1d6424005a08488d10002d08012081b34001a08002f501bfc880040805fe7015ab080fe1c77ac0012080002f080010f05c171004e07429400100902ac00060801c4f090498800e08d28b300002c80be08649570000308182080060d00d5d480ee0800053080007112375104ee13b794001e08041f9003278801e08020ed004394805204060800380800337008758801e08017950f69a4802e0801d350024f0808608001af1957348034,
  0x8003050a549080100e2170001e20f9ac006e5a12c800fa1c9cd401885b0d2400160804ee90107b8808c26ca700016b33604001e080074f007578807408002090800355029541003a6396e40014080116f29675c805208002ab0429008026080037308004a900598500240eae7400580829065000e04808a13aad8008a08010390016a484da080006b361320803e75e29c00280800c2f11df0c8014024274007e080014b0538d0802807c62000a40807121001d18801208d734013e6add880042a1e7a4002e08000a7107ef881800817e43000a08800603de3c0008027d0c00181355e40012080380b000898803c641090001808000c7064040804009fcc000b608003050ae13c801c0809f77008e14801808049df01af348002b820380090d7c58800180805bc90002c880d8080068518264880880800ed1021c18805639e91400364640c00010,
  0x8016b501b720808c265918001008007f7004218801e0ce7840078080020b03c6548516080059530cb1081e8078140005404cfe8001e083db3b0000c480a0080010712fa2c80120801a2313e0a880080801a2d0429c880280847231000258800808028f7000f68804c0800683d56270807e0800269007a1c802c1f550c004c0803bc30038f4801808020ef01d4cc80240804c1500b96480c81034fc000a08036e90093a8802008e2e8003408017b901b3c0806e03504400780893a1b000094804c173c340090068ae400ba22b6180032080422900931c802a08b1875000070803cc53e7800940800347005af0805c252b9804060814f810000fc834408003e505cc0c802a4fe7f00064196f6800020800ae51300e4803037f1cc005e09bad8007408006239cba8080125c774c0034080007f0c3ec4800c122b8c000808255a100026c80040803dc00380e842c00a2,
  0x805f99004a10840a0dd03c004008009a9012e0480cc0800ceb5529b4809603ee0800140e1fb000240845c43000038802a02f224005e08008152f2fc8809208032cb00d214803c0801db7000b2c805a088c1cb00002880be027a740098667444004e3eb340002802607000680802c57035ce0811201f134005c0801145069a3c804093c474008604eb18003c022b40006408024850849d8803e4b580c005e0843c0019a08006f10ed71c8018080007f06fadc833608024d700613080d208e1ecb000014806408181f1000564801237392000420800d2b008e7480240805c390003848066020298006c0800a212da2308134080103f006e68813002aee800600e8ae800aa084dd670003bc804208009d9276d1080243711f80004080015b020f408054080038fbd56e8820c08004694fac80800c54bf6800300285e80006084da0b0000ac802208004c704e888800c,
  0x3bec20002408005a708797880180268c800420588e40038a9557400309753040048098ef4003608604090001e881980c70b800960801aff06c10c801e0803c43023980800606bdbc00045d6e040026088f0950000a0800a4a5704005a0802345001428807808000b501d718814a080215f07a5448044022144001008001150245c4801e08006fb01cbf080ea9bc39403ce10000d3544a8081cc840d08000c024f3000803ce23000102a4170001a0803cc7000724802408007739a2004801c08017c908649c80020c186800480818a75001e0880b208002ef00594c81c40ac4b400120750f8007c0800a637995608024043698004e080d82500168c822822c374002a380d48001e0809031008cc4801a080085d00b3f8803c01df5000160812121003bc4800808b0b7500009480100cafec003208007b50249d0807e0812eef001e148082,
  0x800bdd07224c8006080360500582080180818e87001e308026a0f78c000a0800b5105c7908032080a67300812c804808024a1000c34805808004c13b5af4806608030cb0004e080067eaa04004a08252e5000100801808001a504a990813058353002600d3bd000463ac35c01a4093e68f00003c801808b254f000054813e75efd0003e0800fe91fab7c80104a72ac01e2080b3a5000a70802408032f30007b881ea086ff4000216eb300054080f7790002c8801808007f7329e58800a080307900051c802408002090814ec80c204ded80130080007f044c8880020834e7f0000448046080059502110880f00800bcf014a48806808a4b5700006880240458b00046080142f01b18c8032d74b2000460800257389b5c801e080fa9900049881280809d15007e68804656e01401ce0868405000060817c190fa8006a04c584029002008c00d20800e7d0b0750802e080241902fae4800e25ab28007c,
  0x80143b00a6b0803602f874002009f4340016062b08001e0804a5d0022bc803c211794000c01a064003808000611fc6c48036080058100e45080b808004eb01650080ae065fac054c1abac4002c0833c7100025480de0813b250001a88094376290018808001d3028340802208001fd08002c501de4500980800b11af9d44801e038db000343ad6e8001e080058100471c801a087f20d00003880340800e1d0b7b10804808010030e00408092081b36b000094804608006fd374250801a08008db0b32e480547def6c00423fc3d000600804f630007308012080007108372c80047a37fc00060800175080052f024a39000608009438027ac800e31e130004208612e50000d4806009e804003a081d3410000d885de080033b028d0c81a22eb6d800ba0844bbb00006c80384c53ec005408039ef0010fc80423229b8006c0807bef000470802408007ed00d0d8805a080e94b003014804c0813d8d00012c8018,
  0x80c205000434802a08149270000e880240800eb1461ef0800c08006cdbe05b880ac0814dcb0000c0801a0d528c002a080288002a87b05c004c08000e902268c8014080015d01393480360793a80028231cd803da1618cc001e081dda1000a788018987ed800360d90c40010080e6810005c4802408004270bfe8c801e0800c919a5df8804824aa58008c0804e1d005b70801242b864000a08016d912b9e8800e08091bd008c54801e080074f04ce80803616555c000c0803a51001bbc802808074e100279c808097717c000416e06c003208001616aa74080a21d70ac006c020edc06663d943800220805e0d00123c80500802e190014448018451ad4001e0615b80052083956f00030c815e080a6c1001748815c080364f000f10800608003a107175c80460803dbb04498880129f16ec000c0817d4d00018c800608105f10000f0805408013490022988014080015108002cf0202410028,
  0x41264001c63584400d20801fd300c378802a136fec005608017ff22af6882ee080568f00050c802466a87c005e08003010100c88048080b3e3000168803008016330eb8a8801e0847c6f0003548024082b0ab00009c800644e1e8003208015051eebb4807808032b7031de48058080013d01a6dc80ea0805293000bd0804802f9a002a2080c2530011b482d40801db7032b748006080155f04e3d88038080058f4d033880060802bcd03e7748046080007f080047f0785a100c808002390690508018052d6000281bc0f000620801f9907c24480a808000b508004a902c2cd00900800a63004d8c804c08120e900297c8036034308003008011ab0032b8803808079c90007488006026ecc012008003b911c53481ae0809715000360814a08018f502d81c803e0b2a5000060582dc001e080045d010bf880b49255e0001c0804409000408841a09b4cc0108080006d08000a333ee5d00082332640036042188004201b134000c,
  0x801ecb007bc88148080135d005bc8803e79dc1400040236ac005a021960003202fa04000c0934203000014802208008f5191820804208002232ef4dc803e080016700ff20831c0843bf5000048808c08027af004ed080220ac609f00000c804208000713b9178804208009556e642480600810f690001a48050080011b080013901c00d00a2b71ee0008436d2e8007808016af118288825608001df2c259c81ec080aac500b28c80ba0458d000140c12c8003c08d291100005080a808057d300040080460a52ac00c0080069d0dcd34802a080094d0040e0803c545b680012080037308003a10052bd00a801c194005022a3ec0060022a6c0090155ad4026e4642680014080064965d65080281ba2600014845788009408002f9185130803c080017b06ee08802c0448c0002801dfd00014030058004e01c96c0048080156501574c81e0080114701e31480fc0c9e0dd0000048030,
  0x80fb4d0001bc814c080052f005774843e080019102e13080460800551178d4c803608000b508001c102d1f900440e85b0002e2165f4001808021dd013b0c80480800265048c54802c08b125d00001c80040812adb0001ec806e080103d073dc88016080399b00048c808c080082917a464800a0800989072d2080240802c5700589880f25867e4004c3a76640018de09e4009608006f1036180809c080047fa9f098801808006bb043248802012858800462f469c00420800dff170ef880020805a130015648010abc72c0078215f9400920800287072af0825c2a8388002a106b84003c08077f9000744801408008e12b28fc800408000e9015e0480ba08012df001c988026080049d016bc480362ac9d0001c08001a508001d300df990030089a18004a0918f1500001c8046082a8b30000a880f8989798016c222ab00050080049301cfd08030080229d009410810e0801675000fd4819608015972b489880900809e230001988110,
  0x80035f04838880280e3dd804c408004d5013e40800c081ad170010b880165b413c0050080061108d844802808047c300282c800208006f11817688046b44ecc00180800b1b193d34800c439af4002c0818a5d001dbc808a08047cb00765880120800b0300a56480529bf40000124ddfb4004e0800c77461dc0801408044ab011b18806a08000b508000e310497d003008ef1ef000024802402205c0066080045d17c190802cac7a28002e080070905715c8012032688003829a3e800a60805b1900bd2480fc021834044a085b80d0002d0808a02a1ec02d201cf4800480234e8004e0800779ad5cdc800c34a7140030081c3af0003ac80c65dd508001035f418005a080391d00a554803c08023830186fc80420ecec8006c0803001000f60801a080090500388c80120fa1c800642e020000500b0f200082878de40008080187d0059248012081e8b90000b88022,
  0x80009708002331fa81501fa08055f3000370839a0d97ac0026080038f232f30805808053ab000660802008008290028a0800c13c58800be0801163033f9c80601083cc005a8a67f800320c497c0006033c38004e2ba32400581c794c00900800bcb76731c804e0800685009720801e08008ad008acc8056083212f0003088090b6d958004c080043f0d9680802008009d90772408096022bdc008e080a6e70001f88012080235100d50c802a0802f27001c80800608003b90bd08480061a03b8008a080038f31a88c81b608007eb007d2880da10b30403f40fbe8c008608005bf00e14080245a147800180c6568007c080348b01d130801a08131b3002884800418000074d622c80560800745085e988042080002f0800115259145001e5541c8002208000c7080033501599d00180808f830011048072080062f0ad8b0800ca95438003c08002f95a35408012098748f00000c800808081bb00826480700ceba4010a,
  0x13a668001e1a2d9c00580f27b4002016d5540088080eb31005fdc8014032b7c005861889401460b25880046080dc850001ec81d00801d9f0d2494808e08028db03b100813a1a947c0022b864e8001a3ac1d4001822eaf40004080155f00267c80740de4c40022056d900030080bf71000c3080f0221eb000120808189005a84803801bebc000a080552b0069a880440547c00006080230b0016fc85220a27d2b00001080b408007db1ceea880ee08004c708008bd002f950062080181d0fb708802808013d500dab8800208050d500652c80841f0d840016080004f080016f7f13a1003867a890000a5744dc006c08257b10000e480ba01b09000380906a0005e154b6c006c08031db004d64807a08011e7148298802e0801ab1012354808c08013ed003d7c803c080009d2652dc801c0801d410019a480680333640142080193102e7a0801e0be94400f0,
  0x8081590002b4809c753014007605d2b8002a083eb030000b4808609914800060802a6500dafc800408006413ad94c804208002f90150908030093750074698973400ea080012574dcb080100803e6301c2f08078081da610001e0800208a0fab00002c801208055b7003638805823acd800180ad9b8003c081dbf3000ea080505800002ccf8d4c02a0803707022d2480280fc6e40042688e18003cc869a00014064b68002808006d304e5e8803004ccc8005a08080e1005124801a03c52000720df1d4002a08014b70ef3a8803a0cf7d4002c081f633001034802e08858410000c0802a0b26ec0030d23a8c01b04cb4a403200809bb700242c80de08003e5080050b009a71001c080035f7b8568800c0805aa3008be0807e31746c001a0980f8b0000108046080ce470055bc8090056f9400840821149000a8c80981cea840028082fe5100048c8344080226306e2848006,
  0x80022302a1c08036080006d0352e4803a82aa60001e080079f0a9e2480b4065154008c080260b03cfbc81720800bc30345c08260080641500028081dec7f32c006609ec28000e06194c00220585d800480801db700502880020800821004cac801c0800a13025a1c801808002f91ad714800e08c180002a07b9940090400ba400b216c72800082a5fa800407c81c8002cae1e4000280800c5b00b79080661877ac001208000df07fc80803c1bc73800740800a3d01f3a0830c0b78f8000a031c1405300803ec305cd44808a06fb8000120806d990187fc800a080023b20d6d8804a1b9b74001c0e8224000c029214005608112eb000148800c0456a00028080025f31e39080500800301013510801e07dbf4001c080504700039c802a2ea478004808000c1053e68806c0800061071e80805c120e780046080c6350033e48098,
  0xa4795000461ae3d4004419077400280801e010071dc806008a1c09000024802c08007b500365c800a080010f2dc180800e0815aab00185c80f601a07801780800517005178810808000f1075c18861e08000890b9cf4801208008cb024ee8800208119e10020748030a74a6400100800d8d010a9480020811f0b0002308048084e349000100802a08172810000a4806a099048008c08000530bcfc08082601c74000c08021f1044424802a08016d300291080120800883d67814801e03c3300092091b640006081e167000340804e080148d01ec2c8138145e04015a0800a9398ee0080f81bee7004ec6a27b800de08635c50000dc80540d9a84002208023c501005080206185f0000c2878d8001608001d3080024b08ed1d005408025f7024774807e080eb6f004578807e0800a39003bc4805a0fd3680002080af27005614802e1e0678000c08047390012c0809e080098f04b5ec809a08011e70072f08008,
  0x6a33801b208e9dc001035244c015c05091c0018081aebd00078c800208011d7209d2880103c3f4800080680a800045725500044080007f0369e880820e0574006e1209580016021114009670f7700500506cf0000c1a7418004208003b308f58480220800dff03e79080721af814003e0801f9d002d50839c080015b01d07880cc08000d313b380801008c21c70000608032080006b080030505bd5d001008010e7006fcc803c0800eb900774c8062211be0001e08005db00d1d48022080046908c1608008,
]

theorem S0 : RSFrame.seg 52999698000000 52999698997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100104110410544144455014545144514115114515504551455104500144415404105541504141015104501544514510511114554415555515115555555555515555555555555555555555555545554555554155555155555555554155514555555555555554555555555515555555555555555555555555555555555555555545555555555555555555554555555515555515555545555515555555555555555555555555555555555555555515554515555555555554515555554555555515555555555555555555555555554555555555555555555555555555555554555555555555555555555555515555555555555555555555555555555544555515555555555155555515555515555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999697991808 0x0 D0 7674 = true := by decide +kernel

theorem F : RSFrame.finOK 52999698000000 52999699000000 52999698997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100104110410544144455014545144514115114515504551455104500144415404105541504141015104501544514510511114554415555515115555555555515555555555555555555555555545554555554155555155555555554155514555555555555554555555555515555555555555555555555555555555555555555545555555555555555555554555555515555515555545555515555555555555555555555555555555555555555515554515555555555554515555554555555515555555555555555555555555554555555555555555555555555555555554555555555555555555555555515555555555555555555555555555555544555515555555555155555515555515555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999698 * 1000000 ≤ n → n < 52999699 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999698000000 52999697991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999698 <= b) (hhi : b < 52999699) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999698 52999699 RSData.cov b hb hlo hhi
