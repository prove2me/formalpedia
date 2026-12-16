-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999797
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:21.663074+00:00
-- url     : https://prove2.me/submissions/9a2c4835-b857-4ad1-ab96-920b6215c482

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999797. Every even n in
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
  0x8013f30018b0803c08040b10503488012ae316400b80801a4d0012e480620fc440000c1c6318001208002d719a2e48018080028d06a51c802e080107b06d038805490f3900092080019927d15c8046162ba00078080452b0231908044100000bbba768c0240800a8b0065608006925f7c010c0801c8d10a46c801e0800aed028680800c080835d0125e8803213d404007c080147500b40c80385e59ac03d802d0040450080092f05a9a480360806a6700a6a0804608015b50015248006083c53b0000d88018330ca800145224d0001e081636d000bd4800a08034810028e0801208100b100030c80e60216b000160808d710002048038080033d00972480221cffb0001a0423a4001e3d7ba000480a8070007c080bd67000eb8800819b5d8004e0801319273fbc80340a4184001208000ad431ca0807209dac400445b2824005a080135d00a18080520449dc1632,
  0xb4d650006c083786700016880540801afb037bf08012082477b00036c803c08000ad08000fb22445501e608df495000048819208003d700c06c8032080165503bd8080a80c031004a243011c000e1dfa70001802c7a0002808b750f00003080621e481c002a08082b5008558800690151c003408002830726b4803008016db0246b48048080433300099c803008004070054cc803e0801073040c18802801f428003c080d685004bf08008d2e0e00054087182b000188803c9eff00008a080217300cd3c81440246ec004e100004922faa882140813d47000120807806fff000320807a7d008c5480120800b5d001628804608006cd00903c8026218590000c04f59800c42b431000020832a2900008c800a5e12f8003e8a8e84003a08002a503577880b402e2c0022e6a1b2c01d01f77ac00b20800071080011b022ce101381f6050010a0801e0100b83c801e0227200048,
  0x352500008080468d00218080900800035060da08178080035f014a3080060801bd10010ec80260800b5100fd88802e0806265000b648018080d4f500024c802a0807d9f00b8688030080c12b003df880200801613078a18806a09fd44003008028070010d4804a061970002a080402500a62480187affec00a0225594000c080009d08001eb017afd00840801ae30b7eac80240804d590097448092080049d03fc80800a098d540050080279b0010fc8082ca4f880018059d78000c080015d00d980809008017f5086b20806202ec3c0076083d2490000f0813e41010c034a0801df5021f208612080896300c6ec80180801087003a4c801808033ad092f0c80160801499002070808c08053f5002f388018c0077800600cf0e8003a028ca4001a08012230f11c0802208051a7016a7c801e0749400012aedb0c0014191644004602500800780801a6b000ac8801e0650f4005403a59c0012,
  0x80010da4d3c88052080ce7d00027c80300811fc90007bc800e0804645018a58801c080c1db001c808008080de0b007d5080400afdd0000636bd0c000c08008332630c4804208011c531dfe880ec08004ff01e1d0801008000bf08001c902eef1007a0693dc0034080599f000bc480ba17d18000cc5c6e980072784bcc049e080061702c26880ea08104e70015fc8012066ed001c2080175d0095ac806c08016a9018c5480443c2c4400180804a410004fc8006135670001e080082900400480100808e8d00c7bc8008a0550c00660e2f8800245d4f30003a082791f000e1c803ec2d9400012624d04001082e2dc00e6081f657000e908078091fa1300004080060805c33000884805266b310017008036e9000550805e0801319218e5c80ec080020b0557bc8642080dd530009b880d806659800100802c2f06aed88006035b740030279b34002a22738800140809401001ae08028,
  0x1b935c000a08000fb5b49b88060080438d00e628800808454a5000358800c6c99e000361c57f4003a0800593ad9a00801e081b38500015c800873760c00dc02c04c000e0811cbd0002e080820800a493857648056080034705f5f082c4080035500d80883361fff54016208048130005a8823a080026b5a097c804e0801f0d0084c8800a082df5900009c802a0800053087600804a09304f300001c800608094e70021e0802e14303400120802a65003c6080062a5ff40008c057a400120239600034053628002a080030508005e700aee500121e024000480849e7700033080060804f25001e3c8036dd60b8004e080015108002f900ed55001e219d2000260308a4002808020b90bed3480a8080277702d4d48002087b85d00005080ee0802c41077b748086080170900e01887a408057af00bfc0802a436cb400466ab4e0004439a26800600d61480010187ab8000c055da00044,
  0x80158f002be08068080189b009cd0804e289cf4000a08007cd00582080081bb6f0003c080085f013528800c080195b0233c080160801bf7000ffc8080080075114de44800453f6dc009c04c20c000e09f19f300000880181a81d8006609a05c1000014803a08043af0014b880660b40b400182862b403d212664804f40813f8700064080160f429c00440800095cb9314806c0c2bc40010454464000e08d5a79000068807e62bc1c006c0800e3b1edc24800c8b56ac0024a483b4003a05757000ae08031c308888480020804d65001f1080101459b00012080251900b9f4800c0ba05400b614c33800340802bbd080f408056080007f1e350c803c07f3b402aa020778018608005a7a3034480480808d0100456c809e080dde90040f080586ee740021c080163d00e358831a13669c0004080327500294c800208000c10656a8801208000b30e2a0c8024,
  0x6bf6e8003008c23570000188066080029510d13c80080800dd50117ac8022081e8dd000228802a036abc00120806e9501a8508002081a0c5000d9c804016fb2400c80800139080020900d6cd03ca080e417001308803c916a10006004f5900056198fd40016534ca8002008006410c82d8803a060abc008a07e27000a20b724c002417a75c006e065c0802a40800a610fc9c0800608029bf028cbc80320805777009790801808000e514a160801008000ad050a0080620e435c0046080001f0800151651ff10056080089f0176fc8054253e5c008401e67c0058080276b0005f483065ba8c80008080013708004a9021f99000c081c1000a0080006d5257508006020eec00b00801f01002be48166933f48025a0ce35c00c6081d951001618812a0d3374002a0805f9500051080081513000022095148d00000c800e3cdc60002a033e3c000c080233500082c806a,
  0x802ae306346c801e9a49000006029d74005e03be68001203e004002410000a712015c80500800821007a9c80ea08004c15a4e388024d792f00088080004f03c600811408000492e1d78804e0820e2b0000e4810a08000b508000ef511ad9024408009fd161d60800e083b24300065c80420b0000003c0a7c18004c0801aab0e9070803201d70401740d31a4023a08005b300379080b201bef40032080803f003ea8803a08008dd001d7c804207a190001a3cd78c00120a3c0ab0000088036080ecf5002f2c803402f87400123f9d20001208000e9013f74806835840c00b8dcb6cc00480a01f4046a08252130010b880120ab23c0010080408702031c801a0801f3900c9e0802a080a0610099c4800c96f7c4005a0801a2302b3c0825e080f79f002a4482640bb49c003c08020c5000acc8006083257b0000888064081b0250006f0804208000b3016b3c8026742fa0001c,
  0x2a7a340008083923b000094803005edbc009002a9940006080480700ae888036020adc000601a2700058081f55b000360801401e0f800062b9de4005a0822e170007288010032d48002a08042d30089c480080802d9d06bef4800a91afa000180800ac100a710802c080004908005290364a9005e0843eaf00009c80b01066dc000c080038f007c4c800c027cac0006080015108003fb00da01000604f2bc0010080467f00083480440800a930022b480648871e4004a68177000ee02100c003013f5b4007a08001cf077240806c105638010608018072a06848594081012f001efc802c080c9cb001864801e08003c709fca0802a0840a350002b48054080247f0befc48024087c5610000348006406cd000520800f950252e480800800e6b00678480040360840024c123840002080af8b0008088132031ec4004c8bc674001417471c0030080ebdf00188c800c,
  0x40ca40048081a17d0004bc8044297dcc009a082be6d0009c0801e0536dc003c1590fc01f80803c43008c0481bc0800b29001b8480a261032000683a78f00040080009d05c7308002081076300212c805e0800083073350801a03517c0012080035901fd0880820800089080022305bac5006208013ed0023f0807808002ef00eec080902dd0a0001c080044f1f918881e801f838024c2a5b00000a62ecd4008607b460022822c750003a08003a101040480a80310ec00e408ef89f00006c810403455c005a080058f099c38805408000df0161e0801c14d138004e0826423000144805a0800f31001098805c0800eed19172080340803af3000b88801408275f3000170807042c8d0001e08019310143dc800e05e9180052064b54000e04040800640801163046cb08054080048109ac08811a47f52c00deb33c5800c819f50801d802b5a8050a,
  0x32c99c0100618d44030c08006f73ea6e4806c0815c730001bc804e0b9cd00030085de6f0000308032096d57500001c804230dfa80022098d651000024803c0806c8f01313480500802e1905467c80460adfa000380800ffb0496f0800421c048003808001a50099088040080801d001848802c09da6000a24c4bb401fc08146290017f48102127e60004a1ac86c001208008ad09bf48802e08004d5005bec801a080988100041880120c9841b00000480420802f450006d0804008002ef008e5082303201d003946da118001e6f632400720800c9101861880503538e8000c0800e59006dd0805413e05800102b738800b00800a9701524880a0026b380036080010d03c84c801a0800089029018801608022e5001df4803c08001fd03723c80506b9e840012064be002c40b58cc900000881681234e8001008004070091f8801a080052f13ce14803403e55c0120,
  0x4315c4003c0804e1700674c8072304f10004803ec600004080701f018ac8800608002e310d31c80440800fa304b6bc804682d5080020080a74d0002a8800c0d1320002e083a2b500017480180802a7300156c80da0564a000b808009f5001dd080e608009fd001cf4841804d6c400264d43380004080006d08000ef028c21001a080033b30e22481c218fbc8020a03c56c010208047b1001a9080840816ec100038880060800199080055100ca4d00422f0048001c0812be3000240801208008ad019b548030080ec210001bc8024adab7c00120800eb9008c70800c34d29800ae08003550568bc809c18ec7c0024876f54008008164a10004dc80160a5690002a0834d6500027c801e08000d3200ca0801e073ee40026086a3800040801087594150803c08214b500010880080801a4d0030b8803c1f1d10002e0ffa4400180800ae501a2ec80b408016091d4bf480a81bd53c00f8,
  0x832cc3000054801808026c30029dc8042669f78000c0803071012cf0800c080154314326880122a4374002a080015d0e73008134080006dad68a88250080b9b700031882ae0803103019e1c82e63dc4d0013a080220f0757f4802404432c0040089204d0000cc80180801ad51ae074802a0800b297d46f08072080227f005c04801266808800502304c8000a08009eb61365c80300f51540018080077900f864806c0d236c000208029ab0140f8800608049df0080d4801608002b308006fd007b310012068fc400540800dc900750c801a080835100023080540894e800180801aad00438880b8023c28000808008533cc878808a080044300864480c001c8a40598085102b00036c80de080159b039d08800809ff36900000880c655c3b4004808006cd02099c8046080003d08000c1175e610002080032b00608c809408043a501104c800808000d301778c80480803c9700145c802a291e00000601f75c00160800f0d00aab8803e,
  0xc8aa000300800a213de340802a6a0e640096d80a4000468b9d7c00080e0054007e2106e8000408000df08002dd06f42100540c3978005c049c4000120801c3d00a1ec804608033fd001050809808107650000e0809001bd40001e02d1ac00280eec44005a080189d000c00801e0c2afc00ec078524010e08055630026f0859a9b520400b41a500c000c080a05b009a248040080007107950c803c080ca9300530480540a3d6400669a56f000364b8e14007e08016d30154c8809e0c3468d00000480b40800fbb1cee44806a0800d871a2a108036da0814006602a738001208051a3013d648018080011504dbec800c0c927c00120815f9b0003a8802608025cd0c6a3480d00a6b96d00000c802c0283f40012837f20008e08011fb04467c80240802d1f0005c48060025014002c080282100cfa480220800469080069d0037e1002605e81c001c,
  0x1c1a2c00b40803e570078f4805e0857e47000288800e080335b002b04801e0801a6900bad080120812a37000154802a375e0800060c97cc000608222c100010080786364d00024085b50d0000c8801c08000530bf730839c7b4488038c0dd540003a0801e07100d04803e080bf4d000b908046024414001408115450007e48034baf864003e0ac448002408029f3002170800408001af04df28804a09808400160800029989dd8801253301c000e0800fd10a7758800c3f2ad00042080010f01642c80364eefe000eab8718c00ae0806673000590800c080083f058118801215c1b4007e01ce38000a046fd4003e08a7edf000028800a0803b11000654800201caf0002808004d55f010080060801aab07edbc80a20c6930007204bdbc01b608275ef00006082366849d40022080007f033f30820a0beac4016805d68400241d0c040032,
  0x24aec0006080079daab89080124b267c0002080092b0039c8801049bc1800de05879400382303440022084ef310001088080060a1803dc06ed6001a0080637100c020800a080a2910094ec80860806a2b002fc080660800aed05c29c808e0e68080014327dd0011803f300003e0801933000a4c8010080722500021c803e0801369004ac8800a0808c990010bc801e8b84080080080106901a1f88034081c7fb000930805625997c0016aab51800da15bc4400520801931000f0080a46589880040080011b3c9a088078082d56f0000a880e05eab18002e080284900066c803808013f301cc5480ee2461e0006c080016f0dcde880120800209a8bf9485963808580004058650002a6d817400c60800a3d01ee7080660803e2302c5d4801a06f6d0003608003b91f594c8006080028d02a148806408012b90c2f10809808145d9000fe0802804a8b00002,
  0xbcc6c0084082bec50001f4807008004930d2f54812006ab6c01881342040030db58e40016091dc55000048800c216a5000ce02e2d40054080dd230015c4801e080ac39000bb0800a080010f07224c821c08270eb0004a4822a08a81cf000070805408001af080026500a1390208080059f040938801e08012d10111cc803e0892a00042080ffd9002bfc800a0800f4d4ad19880440801b59000c4080220a59540062080052f07dc08800a08046cf003804801e460de80002414d84005215b0400120080068502280080440805da3028c58820801e708004e080089f650ae48014080229f000f048004988224002021c614004261f8280046036aec070208001d300c1388044080008303fdc080420807ded0068d4800617f530000609b1dab0000148012080046900ee0080042aeaa8001a0f7c3c003c08117ad00013c802a0801acf01a5b88028081a569001f688086080067f00c3c48040,
  0x8004fd6ea5c48006a0ae2003da163dd4023e080052900e0d08260080009501cc70803008c0f0001c0802395007998801e7af28c003e39c920005836a35000020478c400160800d81039480812e0801a4d002cb48010080eec100099c804eba4ba8003608031d50044f4801e080afab000540800608016f702c34c800e08018a706dc4880060800a1303cc8c801e04f8b0004808004a90044c0800a08006d92005bc807808045ad020454802610bcd00138082e1ff00050080342238a8008a08005d1003cb4811a3d6c5004620a9039300000c807e0800dcd4bef108014ad48c800788d0ec8000a0800821007b0c8012080015b080016f037441009c0800a97aa82a88026d71124006062063c004608000c720a750800e080b7cb005d14801e4262a801660c3fb400e0390e5c0054080271903e4ac801e0805e390008d880a2080033775df3c81720800119056b8080720800b47013a048068,
  0x802a6b0149b0807804ef200090080015b02b900801c080157f276a38802652c9840016434850005c07a13800109b4948000e5534cc01f808013bb3a71dc81da041e2800420805deb00164c801069e0ac00ba1555e00054513bb8001201b81c005001a67400120802c090009108046080119b0c71dc805a080c8ef00195080a208002f90063fc8006084a10b00018080480800c1186ea70810ebdd7c4008a214d4001da0800e59040554813403514c00900801e9500275c80060c3208003c181000003408005cf003eb8835c080079d14206080582c0f10002008000470800053116d71000a05d8ac00140b10d4004e175408005e0d46f40150080794b000b0480261e5b10001e01badc002a08000e9027a60801c0800d8b4b48188050080c635000db8803c0800aed10f010801008016ed0f9630806c0941169000018801208035b7000a1480e4,
  0x8162df0001a88030080024b00f818804c08017e911b500800e01d824006a08005950157b0800c03a908004a0801d9515d604801c47a024002a081c73500172880b40802c35004b308014c057c8007214126c00d60894c210000d8803204459c033a08014710c34e084ca1f14d4004c0696cc004808037c9003474800208015050999e080ae080c10300181480240800b89ac2f8c809cda6524001e08000a708000c1061199003408008f9045660806603b76c00240d18bc009008000a70496448060080a37b000ec4810e0be5f0000217aa3c00062f5b80002a0885e59000104804e0800a9f84c070800c020dc8001608a82e300006c804803cf84008c0801ec10008a48042080045d05df20801609c58a500000c800c0a815c001a66abe8006c8181d00016111624022402bd8401da05d06801ae07dfac003005de1c004a0e12480024,
  0x56cac00044067f28002e080094d004ddc800e0840e8f00004080360804937001abc80dc080032901b3fc800c208b9c0006080277f000618803c0800335088e008086080071f0432d480c608000c503a23881f208030fd05b70c866c0890ee9000044801001f554002a0ab1980038080098508465880160803afd00936c8036171450001e082e8cb00027c80140928ac500002c80360d4f60005e081a53d000174800608004a30481f880240800047783a50803c030f18004e809664005a021948002033bcf8000408036d10603c0802008009c718bf00801c5008c8003808003358544088010080122b00ead881200800b1b0ec058810e12bcdc002c081e7010002ec802a2259b00060080006712ceb0817e080486b003f9c802652ad2802e2d58da4031808064c10003ac80520493b000483bb20000300494a0001208004551a069480960800139080035903b971001e08eaf9b00003c800e,
  0x8074b100028080640802a73073cf881800801b551ad9d8821608002830088ec84da080058f05da98802a08077b300243c8032080002f1f4120800acc7e9c007e0800c8304fd70806613a31c0156080006d080011904c669000c080003d488e808056080102100e6148012080090714fc9080601e9070000608005db0f33a480160ae888000201e9940012088c100012068254003c08007cd0035d4805a08091c100ba40803002a5e0002a08000ef01fbbc8072080016101b3b881081ab04800640800db748fed081ec0800061080024b2306b900140800c6101289080160841c4d0000cc8044bf7674002a550fb8007821f608000c584ec0025e0800dc901fd2480220801d3f00084080264a518400a608001c12765e8819a6e0cfc00160800115079ba880a205fb44015e104f3800ee080048134515c802067ee9c000a080169f02a4f880205f0d68000a17672400303bb1940012,
  0x8002ab00704480080803001009b5480281a588400720800cbb7832888008082ac190000c8802835581800660804dd70123b4801a08032e901a858808408000e508001fd0e33f1003a0f138c0110081155700053c815408661f100003c806c09a8a8700000c8002080055700f1b8800c1495c00058179490002008046e5004450802e5202b40018080461303c17482e4080060d014da483c0d90694000cc295b4005a375e300010080acbd00465080141646f800548f54c00040089b3a10000c080e6080092b2631d4801e093da800a0739098011a2ceee4012e4a0a0800520a2a11300000c800e08117050007788028325d280006080de6d000144806c0800b23002304803c08011d10dacac80c6368a300002d978cc0058a5ec0400542a2ebc002408000c703b04c80260bc900001008010af07bae080181eff90001a0c5d025000004806409741c001a,
  0x1a01800ca0817a4f00048c801a02cc6000340838cdd000168801209d3a400382f95e400ba08013070036b0812c8a8d88003408380b10001b0809c080062b00487880240c45f00030a527f0004808003df014700813e08004a3c72f0c80a208000c71b45c081f4080b01b0001e8824c01bf400016026c7c01b208001190d4c308126080018549b314806002ab6c001008018f5001164803008000f108001151b705d008401e9540014080015100fca4804c1fd0c400182c505c004e08019b5024ff0801a080033d328aa4801608064a30002d080c8168fa0001608003470c52bc801e64c7e80026510e8c007c0800dc74e608481860c193800742aa580028808010690029b08226080015d0109d481ee082e957000658804201e724001e393f380060086ea8003008677cf000098802e094704000603d800009c0801c550009d8802a19926c006c,
  0x800083a84bfc803e0800373017c60801e094b440030080081533eec482e6080084100e388801a081f5550003ec80425162800030081658900052080a208026c900083c80760800a93015c908014080285100063880166bac3c001e1a21a0002403379800022e40a4002a6f9bc00004315108002408002c555593080aa0809aff0008ec807e0807685001220804e0984340042080137b2ae80084d4080048b00741880a008000499ce3e8804e0801cb50af14c80060803a27003bd0801808007bb007740807e080161b0eee9c802c08006490040dc81e00bdbeab00000480a2093b48008a0806c7700184480460800347025e4880060802615021cfc80560aaff0003a0802fcf0040d4800c06381c000c0800679021bac809c184ecc000e9e5898002478fef0002294830c002a08003cb06d518800642e7e4001e08036cd014370802a080109301cbcc8062080023b097108803a0802755030aa4803e,
  0x4732c00120441b0000a0f50dc006e080004fa4a920802808000612483d0801e0800c9d0f2ea4805a08059bd003a20800c0826b7f000828806202b6c40048088cc4500002c824ab2c62002f41cb9d803ec08009a9049e2080222bfd4c00126cbe98001e0b4564000204179800ba08001f30190cc8010080019121015c801a01b0d0000a0f459c001e08004bd036ba0804e09de23d00000c80020800e6b042a4080164fc884006008053f3001a3480380c48c79000004804e0999c8000c08005176f5690800408041ef001848802002fdc800180800083068d28837e23980400f4080a7c900215480320800989003230807606d59c0084573c0c00061bc7b0007e0800c77002b7480360802a250005e883240c63c000de080006503b16c8038080033d08f23c80180e0d7400180801d390116a480c009df9400f4cc759c00ba0dd838001e,
  0x8010030055008004026d48004e0802209001c148056080022300817080a208017d50015f48226080024b080026902256105707e4a40006c08018d9019668805c5865d0004e080006508003590b95b50004083cbfb00009c804e0800fad1605f080980804643001b408004080440903f738804a92101400a608001bb00c888802a080571f00cfe4800c0801a0503bdcc8002738b08002824dd8800720801e8f14d1a480500f3eec0078081309100162480060b21a75000008804635d90c000e08023510371f0801622e96c00500a6a2c00481f9bec006c0800125013a7480300804bf7008dbc80420c06c8000a0a6ef9d00000c816251048001a0080b9a7000bc0863a08004a300d71c801e080061f027cf0800c766218003c080001308001fd55b901001208008bd027804802a0800e8f0027d88014082bdd70008208054081c9f90001e8800a08059e9002ed48030044c4c00380809ce900f77c8006022418001e08017c909fcbc806c,
  0x48b700036098ccaf00000c802608003f1065278801203023c00180703840018080368b001e1c80420801db7094d3080040800a9f002c28808c04ba1000360801ddb00219480344fd82c0072bac6780032041a34000608070790022b880040809c7f00d560801a080143b0c57f4805817c364001e049e00007408396eb0000588024183830002408001fd00ff2880f00803469009e988216075cbc024c20477c0438080123700d45480165f5368000e08011630445f4803c1f65740016080c4910028c8803c04f29000180406e000060800a9300605480021006f0002a08008e10185cc80400800bcf0175ec80742e2d34009a080bbc90029a0802a755c4c0048080df1f0002048006080222100bd308018080281b0006c08006bc77ec00a29ad0d0003c0800049054678802a08d9e4007e0800e3b1db4288090080007f747ca8802015b9c80024,
  0x1d178004e08257230007a4808601d3c0000a46b1d4000c0862ec006e0813cb5002228802202bc2c007a08000f1080015100f501001c18000118e747880180801ba701a7188074685db0007008008db0020d0802c0800329080061700aee9002e37cb0c00081ef5a400460800fef13a580801e080b06900566480245e0cbc0018088afb30000cc800c08028db007a1c80a4075e9c015a080cd9f002d7880cc080127300a7a080aa2f951c012a2c863802ea08001c959bd3c80ca080004f08000710728d1021e08329570000d480a60800061031968801e0d44fc002008016c30fad0c800a26725800440742f000342984e800140801849000e60801e0a936c000cb0044c00520804ea10004988036080031d080052700c12d0032c82c480028099794d000018801e0bdfb4006808364c30000ac81180809c4d00027c80661f2e40056c08bc28008e59852400e44bac5c026a,
  0x800d4f56955080de0800f0d02e4948006082145100046880421943dc001211c0a00014082317f00024880060800b6f001d2c800c0803b1b0027c480b41000013080002b877ea50036078e00003641552c009c0804c79011eb48198ac9dcc05e806bcbc016e15bf8000163625ec009608003a9136f68804e080007f216f248072080139f0105788042046884002c0825595000c5c80aebddaf0002e11d69c00381168f4001c134ea400180806b590002dc80f2981ed8004608ac5e30000248072080b70d000a38801a02863c004208000c5045b5080a80fcd60002240092c001208067370046c8800204fa2c000c08019310009348064b8154400542c97fc00c20804a6b0070e8860c08297df000190812c493d3800c008003cb020c1880828bfeb4000c08000610b226c803008067190106ec800c080b179003f6c804208003ad009060800e2dbb64002e,
  0x80014b130bcc816e0800853005bf8836008016f90067c882ea0528d4003008009ad00ad8c800c366f0400180d5a64006a1af08800aa035cec001008000f1080052701bb35001e185cb8007a080eaeb000b5c801679d388004a08008ef3b4bd4801e0800fa30040a8800a0812c7100087c803204a68000280840f03000450809c1aabe8000e4c4864002ec30d8000a40a6cb93000008805a080962f0001b4809a2d41d000020809f7700437c802801b78c00781484340038080503f0004c4812a06406803e4080013d059b8082f40801c8b035b38802a08176ad0002c4805a0947a750000308014081a771000cc8800a081cbc700192c80201250b400120800623043130804213c42c000438ced4003e08000e508001150ecc790018126c88000c044a20009009ab80004c9e5818001e080006d080018d1b768d008002084c001e05f810000a04f3a40066,
  0x7c13280002041edc004e083972d00009880482a6d880004080067f0af0208074080cac90001a8811e084ba7500012c800211a338000a080166d002a9c8002068620068a9a79d4000c0818ded0025e4801c089ba4000c08000e90dd5a4806c0801c4f0151ec802c139f7c001c080025738a8c4806c311f1c002457195c0036087119d0001b0809602f76c006076e90c000608000d302e51880f808009230027b8802e0801d7b0033b4805626b8800034080175d07b2b8802a0803c9700078c804a035c30008e05c4cc0050080089f52a6848048080103f02285c80c0088b2c003a0378f0004402f1980034980a000014083e39f000148801e081a6bf0006448060081f907000a84802a08001b7015298800406fa8000a843d6d0010e081a6e70003b4801e372a68014001a728001e0802665015f1c80160801b371e0b7080240800337a5aa288012,
  0x81c50d0003288040089745300001880789e5698006c1e960000680807957017330802808003a10532e080a40f18b80180036028015c033220008208002415eef848008473f3c013608002777844a0802a080493701faf48050080040903b86c8082080006d0800841029a190002a0e20c00880494c4002a08000e903390080687163f003c0322db0004c080025f011508807a08090c10001dc80100d862400180863abb00002480660800151cac66880b008001a3080074f01083900044188600060080d4150005a0804a0ae43c018a08006d90043c8808656051c00a6083eb3f00006080f0080c577001200805405ad08006e086790700002c803c08012df20a76c805a080099b0081d080240803bf5000658816c0802519000e70808a0844c3f0000b4803e0800049240fa080164e74ac006854fb8401da5b29b000ee08007c901442480480800fa323e9a4800c08012af00351c803208138010005988058,
  0x100006708fcd8802408004e1309bc0803a083010900033c8024080015100c7d4802608083b100f0f880126e4de400820276f0002608020b1000c5c8358d42f1402c60dddb800c605c4ac000c080751f0139f480300805a1700088c803a0800095213bd0805c08004090635a88030080258d00b4288022082cf450001bc80600806f0d0015cc807891797c000c08005d50031bc80de083437f00015080a408011471fce98806408008590797a08086873f1c00520386700036080050b006354802c7fc1cc000a080075500367880020dd26c003a0800dbd0011a0800204f6cc00b20800d8d0dde98801a0800c253a0114839c080120d0068e480063e284000600800c6100170080f01075a001f0080045d133440835c080008b08000adbb5b49001c080d29d000b108018a18260000673d40c00060800f53001578801e0245c400120800cb500163880060ecfdc000e080336b041180801208008bf0e270c808a,
  0x8006533993d8800c080f4850007e0806008005ad003ae0802c40916800122bc03c0034a2a0d4001e080032ba0aac08056080251900109c800a08046df000a8080928172140234ab46ac05e2080017f01439081120801159005a24800cb078f4005c081f80d000764800a084c0f10000a880562626ac000c42101c00340800c891f224c808c37258c00060a236800103fe718001e0801297050cac807e0800283008e80804e0802b55048f24801801bad400022105f0002409455a9000028803408009ef11310080c008898000ba5c3604022e080001f14223083ba080016718384c829408009fd0045cc803e16d12800220865e0d00006c803c5ae37c003e063920002a08001e7009d0c807e080095502d010800c080010d011be88016080151f0137c480505195ec002a0816a230010d880580801e8900e3e8800808027a7015ba8807c156a2000240fdea80068,
  0x8054d10111b0803c08062ad012248802a0804513000a64802a043e500052083b00f00042c800682a0a000180802921001650802c020048000a1ac69400d808007d300627c807208020a102c490803208000e308001153714bd05d608006fb060a60826802efb0002008009230ed350803409258ab00001880060d21d4001a081cb490008188064080006108000a702d8a100c2080026b0074b480040802033002f048038a7117c000c88efdc00282d7b84006e080007f07c06080522ca3b4001292911800180801bef017748809c3a845000fe0809cf100016c80ae0441c8002a083cf950001f4800a08001fd28e150800c083e1c70000a880b4168b70004e0805b4b004b3c8104080211300580c83527bd8d80386059fbc002408026dd007354802a78e9c00004081609f0000a8803004cde8000c21edc000b00800509024d6080ac05a048003808000d3080010101ef69006408001f701d4f0800c,
  0xa3bcf00024037c68000e0836f5f00022c80605fbafc000a080015b080026909fac906842dddd0004203ccfc00140557d400160800647004f3880080808225003ed880160803d3f00675c801e080abd7001fe0805008004630d9940809a080a85500015c802c02f5dc005468f414001c0800d3f0fdfd4806201e530000a08001bb01d454805403ceac00260814cff00174881d4081a23f0002208022080009708000a30414b500aa080028d27a14880d0080e75500124880a8081be2d0004f8800c026ac000a4063ef800280816e07000468800e08013190016ac803c0800a7b00e284807008002ef00920480d201aa90002001c9f0004e080b11d00328c8004080258d00dbb480328310b8009a1529dc007a080082975d460821a08095b900027c84b2080a40f00066880480ae821b0000088028080046300d12880120801145001be480960805671007d28803e0800ce353f74c8016080013d487f5080a422c5c8003c,
  0x80e84b0012c0820a0800cbb001ac480ba08001a3018bb8803e11065c00042dc4ec0008080f689005ffc80420800c776740e080040805d0b001b4880066aff44003e08086c5009bf080120804bbb001334805a0802593005108804808000132eeed8800c08008c30f3b90801201c69c00fa080004f080006b229ea9002a08055d9008c1c80661f99c800600801c2d0273a881340800f2900a9908604dd9e68014c076d9000780807439001220805e08005ab10bd2c801249b540000c2d60d80014080010d0ef480801e0800f7f002dc4804c08486d700003c805c080341b04295c8076022038000c03ab90000c0802851046188801808090950084d8800208006fb007094809a08100c1001ad0801219a97c000c0800c9103e13c802601c8e8002a07991c001008000e5424adc8036080928d00022880140829d890004a0807c0c1b78002a1ebacc0080034b94000c08000bf08002331a578500eaa43cc8025c,
  0x81eb7d000ae080020820659000454807608003590cc390801208008a573cf4480120803eff001b48800c0800373041af08026776b4c001006ab840044080043f170884800a08000bf3929288062080580300602c80160885ae7000138801a0802e390190c4802a0327d0001c081d8550000d8808c210a4000243008a8033c06818002f417c378028c080004f080005903c781014008005ad0244008016082b3c00300800ceb0d58f48044080285d00853c80160808105007440807206c414007807674c0006080008b0664e0800808025b10294b08024081073f0023388004c16680002a0800aab3c5424806808044a5002efc8022080044f0751c8801e0801da7006864801402dbec00160800b930070f88036529e840008c687ec001e2a025000161ee2ec007e03b5380066080152500c0fc803039c18c002c0802987004334801008003d701c5fc865608001c9007d48804e080830b00ab0480be,
  0x16bb74008a877910014263ee44002a7c465800061a0ae40018022d6400240800d8100195c802c080028107c3dc80d8080118100278c80060876a1500004080105cb3e000680800cb975185080881da24000d408009230022b883460800d030060cc80500f24f4001c0800c2f1cf73480501e4264002245b31000128030f4001208001b717440880ea08002f903fa4481e8080015179e76c826e33976800f80801163003818800a0801327305214800811683400060802c0901b868803635ec640048080016f043bac80120b6588002a12ef6c001c08003b33255fc802408007f7012d748008097954004cc6ecdc011c053d44005a0cbda0030a08005fb0025bc802a08008236c769880060800ad90278ac80780800209021b1c803e0800d2b06f6808148724bf003740806227000968801c3b99d000900800fa7001830808a080524b000aa4801e,
  0x61f24c0046080020b0800347017e81000c0800067048a388096153e1c00240701f40098050cbc00480801cc90286e4805201d370003616bc9c006006afbc01864bf79801d4080128f020730801208000170dde148020046ef400460803275000cc0800816e4f0001c080016f0284b8802a087ca590000b480500512d401240810b8b00011483620499e800463a083c0156080305907a1c080de080204700791480020fe98000120853d5f00028c805a0800449098998802808008f95eefd880500a13f3d00000880661b856c005acb27d800640807d63000630800e0804205008684805a08040210188608034080010d255468800c2fc220009608478eb00024c816a09a5c87000020802205124c002c084739f000044807e080139303b8488172081ee89000084800206e320003408014d50034688102100002b0800043738a5d0170185b84009008148a30016fc81428aa4700236,
  0x2b2d4007e0812d25002ea8802255cd1c0050379f94001e39756800280ae3d80066080f03500015c812808002594354548046081c2650000f0803e128984017a080015b5a55a0801c048d98000208006b901627485520828b5300044080420800cf701c5bc801608187af0011d080080800d13001880801e080156b003ea4806a0800101592a10801408012970017a880360504d4000ca10824001c0801d350045b4802ab78298003c08036ad032640808a19c254000601cfe000f606048c00720817ec30029708182080eac700062c81200fd724003408001750177b48018080358d00398480060ae58800080c525800700800a6f04774880a41c34b0000a16abec00361b9930001e6d22c4000c04536c005034ebe400a8080448f02c02c83a208181810006288024241f6000c608034f101c66c8064081b0370002f48062046348001e,
  0x8009eb7915f880140532a000344bb418001a080163901c8dc800a0beef0002a08002090b9a3c80622e157800d2900dcc021408000b308003b3014f65002c2a0bbc001c080016105d59480c851eccc023a08119e10000e8809c080e6ad00070080dc0801b4102ec0880142c8060004209eb6c002408101c9000cbc80040b62d40018039354009609fc3000360800fa70030e4805a05b2f000260f84940036124978001c08000172f57a0805604fb94002a08007eb01496080580c9c30002a0937ec000e08180bb001b408046080139d18195c803601def800d80803f0d02386882c606fd64007c080064d036f6c8180082b2d900042c8002080259f0107f0830602417c009c08027c10008bc810c1b1b3c0030d97484000c08c3c4004204b858000608013d5044724800829f23c000635f770002201b7440014,
  0x8058d5000360803865f47000720d1a3400580800a3900317481f40800727109564805a085f5f7000140810609e4f1300000c8096080546b002718803e08febfd0000448010107c64000838e78c001ec5eb2000463d608c00600224f4001a037be0001252675c000a09f5d2b0000188072050694002a081384700015080060529a400441c59d40042080b417000ce8802edbac2c00440fbccc006412f4d40042080009508001157d33e9002c0800c070714508018081063100176081200801b4f0a0be083a0080078b620be08312080dca9000ffc80547397c4001e08026ad0ab288803c0803c89000660800c080044907a9b8809008030b90878b880240800233069d20803c080043f164dd880500800071035638802a0822a710001dc8060020294002408027a7000f1c80400802ed3001e84801408006470494a4803608260ef00014880ee080097700d5fc803e0800dd501778080482acb9001b4,
  0x57d5800046600f00030080002fdd31f0805a080227f00099c80f80483c4006601fcc0004027564004aa080030120fcac83a8031c5c00060800ae54622108026083315100007c80180b1bec003a0800ab509ff6080203b90600016089f8e1000024803208000e508001f7043b110012080a24d00b86c80880204e40074081cfdb000124811408003ad17c8ac8012080d811001528802e0b0cc400540800a97005c348114080980b0010d4803802e39c035208024cb0066a880320490ac010802c37401fed29b0800a0a090c800240802ac5011df0801408004fd002d28807607a424001a0366680022080025108002ab0080950098080644300125c8036045328000a05967c003608021e5002598801408003550053e080280917100048208500014a1f593c007a5a28b8004e0413fc00ca0a8d3800d2025b9c0398079a5c000a,
  0xa90c84007064d9dc001408001010ef92c8018080055d08006f10054650060080102b03b5b4801c0939840012080065b01950080d208008ef00fa14803207c0d8007201c40c001c089034d0000548066058230000e08016e1006f34805208000df0800515015271006e085258300008c802a08029750906e0810e29698c016008012b9026eec81ac15d2c4008a16fc88005808001a50903d88018080025f18757880240809a25006150833e8ec23400be080cdd30001c8800c080006d3c636080aa03064c003a0803c970300a8803c8bd82000bac0393c000e6019f0016008407c50002d0800c0800239cf9fa8807e08004cd08005ab007bb500144a69fc00167502880026b76a1c00060803a87003af0807e0810339004e5c808a08146f5000c4080340800067061a588072080555b01440c801a080e6bd00014080160801b730013448080080016106edac80401094f40018080004f080023b0fc65500741076fc0072,
  0x81006f00014480fc0804ed700a80c8090c2a0fc00b4d794b400ce0801693056d1080ae0a95d40178082c9710003848174ac773c0056080080f002fb081cc0819def00055880c81f8ae8000408132cd0004e0800c0801a110072788062080749b0003ec802401ff24001601a4f0001408000ef01484880160800209080047f021bdd003208005e7008b588084c53e900022080597b000f5480320801a350008c88264415be00220080076d0181e0815c0802e3f011b688014646fc000280800371007a708062080022308002f503c26d0058aa9424004a08015430633c880f6860edc002808000c17ee2d481ce0815ddb000a5080020802735001094806a08003d702710880de0800607015c0c80140801307000d8480182ee3ec0036566b7800a0263a4800c008004eb0abd3881ce0816ec500009c8062080babf000758801e12af84000a0830c9700025880260801183006ea4803608188ef002410800c05628803d2,
  0x3ff00002603ba1c008808023c9011b8c801a0800b4700ca90801c0800241006ee880200226d80064080063d00957080b00800a3900253080c00294100312035e8400241d981c0022080374f000420804808016091f1850804a08041210112cc801c080f7eb005814800c09db3c00625674b8002a080bc23005f84841408018550165048090080016f34f7fc803a080d159000168801e8e42d4000c08059170005048002035e00000a231c54003c080015d08002ef0174550050080137b0205048004094be0d0000248006080a43b003e4080cc0524e8003608149170004bc8020901144002210000498750e8801a2460c4002208014e70066c08018087060d0001b0801e080feb30029ac800208001bb0093b08018080116f003820801608005bf2dd9bc802a08f8fe10000608078285570005a09e58bd00000c814008007cd10762c8076080173306bfd0802a080006708000e306bc3500660b5350002c7e5f780046,
  0x801cb7057754804c63d86c0090080069d398a9c802008027370006f48018033bec0036230968003c080145900215080ccaf302800ee080263f06d1dc80620801349001438803c0dcee0003c0801a030a12b880e8ca870800ae08000970a0d64853a08f1a8003808007370062a880040802351053cd0803008000c54ec2d08002080161b002c3c806602b760002e08184eb0003fc8020050ad400060802441048c08805401cd3000880800239026a00807408501830000888130080194500094880f0081dab3000b28807208000fb080011b010bcd0050655e2c000614540800a20bfaf4002a01fd50005202748c00322762c8009a080c03b009abc80720802eeb001dd08008021e80001209a5340096080038f424a3080100dfcb000ec01eb180012082e95b00009484120d89f0017422156800021b6e1400180804b3b014f248064081768900009c8006,
  0x801093006254800c08001cf007c54802208175e100075080501536b00046021d14004a08007eb06ba1080ca0aa2d9b00000c81dc0879c0300017c801e08000830f4df881c008006a1049ed8801a080a65d000eb480220801e0711efb0802c0811b6300021880d20836b21000074803a080001f08000431b3001002608019fd0016ac816c14153400a808040eb00ce04809608003b905c3a080b601e61c004801e43402a66d1c18007e02c95400060533b0001008009f5035bb08030080025704a25080966b949c000c0800049080059903dd4d000208003290373288078997d18006a080531d007d7c8006597dc8000804ca78002a080268f017d34807e6ef8e801ba05078401520800065080075103250101d80800641c2649083aa5df82c001208011d702985880102d3198006e08000c1558c7c802e6ed4800018080004308000bf049e91009c081ed31001518801e0804787006d748018100000d080007f8470d50026787be00042,
  0x8007cf002e44835c04684400240f1e7400347b1074011c03f7c400720800b11015c28801604a39400140214e4000a030c000062085b55f0001ac801006e4fc003c0800c0b139f2c800e09da2110000088024081c11d0002c08010080001f1d11e08018023a90004a7e0214002a123f6801fc080d495000510809225848401360cee800144080097129e518820a08001cf13c284805a35c55000fe02e49c001208033d30075708016635d24003006a92c00480b59a400263efc48002e9a334400d40801a9300440c823e0250c8000e08018e52071248060083e8a30000ec80d809d71b1000014808e08007cd005b808014080bab5000cb8800a2aae3c009e2384a800360800cfb07746483d04fdae400660243f0002a0929940044085c663000214805808006a3005c1c802a08001b12079f08078081503d00012080aa,
  0x34f4b0003408002b369c198801208000d309fe048032021e600046999d5c018229161001aa0800133a91dd481da08075250015e880220800089936ef480ce19e9c800400800b65001a888018d20ee80002bbadd4002807f6ec00240801dd7000924806204e758006a08050c9000e94804208001af08001b1009d8100300d7e20001a08016bd00304c80360414800004080004f0800083124d89002408070ed001650801e31026c00181d55b40030080017b08006850112ed00e0080283d00155c810203fce001b40805ced0004c8803e074be4005e08044ab02610080680653900034083a4bd000078806c05ea700086080132700244c800a08094e70113d080240baeb800f28cbcac0018c0e384002e080010f080021d03adb9001edac6f40026081cc75000130802208002cf01d94c806e0308f0005203f4ec0092135da8022008000e308001fd05a919007808005cf00a7e880c6,
  0x81a9c90002b8800c0802fc3028230802a03bc34000808012712a2d44800a08013190065b88018080138701ae08815e0f158c00e40801999000de480c608054130002f88004181170004a29d91c0064080072711c514801e0800b51032e688018085acf5000288801e77178c0074081259900083c800a025bf0001a0892e4002e080026b05be008084082c9f50003a8801a39ea4c01360804255004cf880060802a83012384801a0962a8004008014330272588036059964006608001a569db60826408001011d40a880380807faf0001d880400843cb70002b8807e091c5c0074a35d64021a0802a01018990832a080e0b7000b4c80964fd7900012080075500470480021d8a78000c1e583000180803e2f002e6080180b4250003c0281980010c0ed48001e0801e250126cc800c080037100416480a44dc51c005a123f08007236a2ac00cc080107304177c825e,
  0x81698700015080020b96d4b000004800a08a2941000018801e5454540072080031308007cd005479001a080261503bee4807ed035b8005208052bb032c348008080017b0c556c80280803e5704482c80360432a800260800d69028f4c80300800049080006709c5a5001e08014e70109f08054080016758c53880120803e2300cafc80060ad3b7d000008825c9c5ee0009c082956f000978800c297b10000808001af00afc08016a408bc01260800e3b1567688108080287501e018801e02b1ac033858363c00a2080006da705b881c255815400c408000b5131dfc803c080521900c3b4802a0992d000441bf7d8001e08010fd00aa8c802202317800bc92c7d0000c0800a67006d28800a0800aab002dfc8006399978002601e22c01dac79838003a0e1bf400b608036530511b8810008001a3009528803208036e30004648018080267b00b3cc801608730610000a887525aab4c00402055b40006,
  0x85d14007e4441580024030760002208127f700183c802411a834001a02f620013004fbc0004208001250182f480480221f4009c075fb4009c0801d2301f62c83560320900016080033b087a14805a09a0b000c054b790016a0cb8cb1000004800626197000540ac3e8006c0ed77000d208097b700b58482f817c4cc002a7644a800500801e2f000c2880060802fab02b354801c4a055c000203d9000016086672700005480c0080015b02d1d48014086962b0000a4801008006ad3d48d480140808fb9000794801e5924c800841363a0006c08000430f4628808a08c3c9d000074804c28a22c001a08065a1000848805206e8ec000c080551b0004d48074080157d004dbc81e40800a7520972481aa0800f29079f6880de08310130000fc84980801fe7001b3c800203581800a808154d30032a8800c0801069075710801813e9a00058,
  0x1ff60001008003fd063840801a6a2064005455c37c076608001c10087d88002d0030c003a3469200096161c7c00660ca6c80056082361500080c80543ecd0400a00801c450350c4802408002f514c4cc80081343d4004c080e525002f4c801a970090000c8d7498002a080038f0328c4801c086a4950000e4800c01c1dc005a08000ef6c9480809e0bc7ef7000004804c20de94009c08406bb000084800e0801a7b000ae880160803db50010a4802c080035f110b4c805408d7a8f00001c808e02049004be4a962c031c188cc400504cb7c4000a0215e80020a54b0800ac0240f000180802285000a20800c2fc7180050080023303cc58801c0802b97020e50800e15a42c00d8080421f002b4c8042d48d6000600452e0004813a4b0000a116c7c0044cc301c0004080018508142c80120ba2280032,
  0x800371028b8481340a00f40058080006d087a8c801270f470007e0800287010c74802c08007b50338a4806a08000b59c8748802603f4cc004c063bc400fc08059d100477c80e003da1400120803daf0016788060033f88000a07cb54003e02271800180800e213438b8809408001df05a480803c08004fd684108813448e36000340809da5000228864208021dd03dd7c80121343d000080a528000180a0ba45000010803005ad90004e0855d4003a08003ad1be3a080201562600016504da4000208112e50002f0804c08019ab046848802cc7d98000220808153000264803208aaf9f00009881301de608004201fdac009c0800593091bfc802c08025bd00c1dc80520ac44000980e95d000d008002e300735080140800e9543fc888048080398b003aa8802802c0e80012080007f04d88c8030ac2c3c002a962a30000c0800139080023b0a9c09008c,
  0x800fe900ad7c80920801b31000928802e08026830007bc8014080696500427c804023edf4000e08058d50076a880040ad10000060810a2d000264800c081bb590001a4803c08002c50209048026095e2800422fe46c00042372f40084a247ac00a213f44000f008009e336432084160800f5b0d8ca4804803d5a4001c08003b907ffd480d2080006523c898803e11551c0016080181302736080020801ca50d9894801805d35c009c06b0b4008a080448f000ca0804e0800d8b0108ec801c0d5ce400780802e3f03108c809208a556f000098806a0fd2b400020b24e0006a081d93f001a4c804208005a70a5d688060085eee5000168800cb32c50001e081826f000f24801a070040002408003f1011fd880be74ca3c0032085eb47000058803a08191d7001b3c804408001b75390e480d6080071f014c7080421601ac002005a25c0046084840700006080740804bdd00bd088376,
  0x8016191b3b90809a02e494004a08013190013a880a0bdd758002c0289300292066954004e0ccb7000605ec47000c208006d309f82c815a081e4e50006d881ee0802ba5000b5c804076ca1c00024962280036a12b7c00101b6c9c00240321cc000e08244bd000158805a080f2bf00083c807c081698d00045c800e080016107a600801c08000bf04567880a40d5880014a080c911000c5c81020824c5900008880460890da900002480bcd700b4003a080037300e310800209ce14f000014803404cb54005c172234002806c6e400ae0800df30028e080869291ac02101a64a403fc21f46c000c0802e3300208480101d7384003292f8a0004c080a985000d08802408010a3003c00804e0380c40006080eea30003d880a82365f800e6cefb9c0084080010714a05c804c080002f05f94c8012080327700685880721108bc0024,
  0x247a001bc054ec8026a08006ad03f91c802a08005ad015340802815ab90002a080399500057c804a0808b5d006238807e84ca84001c21f654008474bdc40018045c8401ee0804b85000d4083a808068ff000290801608101110012fc802a0859bb5000030800c3c0588002423145000140800cfb0016a8800a081fd410003fc800c0804ac500402c80242d78540014cdde64007cb9e854002a080016701bc0080440800515172778802a0802c0f0139cc8010058854006608003b3010fc8803008009850017e8812608250eb00035482a20800be9065bb880ba0815aed00049480548d634400de0818695000410807008211a5000d50800808001a3123680805e081737d0011048068223b94000c080ac27000f6481426615180006080b79500ae54800e1035d0003a6938f400320adcc800580812db5000228809c146b50002c0cf5980046b753ac012e,
  0x9b554003a080330703a860804273b30c00f230a0e8007c0803379000a80803002fa60006607c71c0038082db8d0000dc801c05649c008608005e702096082d00802597001d00801001ba20002a08002ab01b9cc803c19b9b4007a2cc1e000e2047ebc01ee08005bf07ef808006020fd4009c060ebc002408017ff0022c48004583c8c005a0e9838001241a4a4005c0e7d3c009a0d567800547408800012534d14005408005290036848042a5d4d0005402b308005a080096b25001481b20812b0013c4b553801980802d070a1b6880da698854005e49a26800d80800a21013038803012a8a80002a67b4c004e080064100e1f88018080259f000878806408002a504a3108006080f941000414802c08444d700010c802e08008dd05b8308024080120d096a988024080855d0005a0800808043690016f08078,
  0x2698d80046a75b240032080214f003658803a08001d308002bd02952d0002083272300017080480277000006080068501aaf480e40581bc0052080503f000618803e0801357000fbc80a207d0a803b2080beb70033cc800c08007d30074dc802608000d305e10080120801159016984802a29c5e8001c080090500b250802c0cdf18000a08045410036b4806e08de737000038802e44a29403de0800bfb00eaf08150080095f3a3a1080ec0801cc9000fc88012080080504d99c801e01e428000a01dacc000208003b9468200801c08040f7002ec8802a080013d03a05c80aa0800259c603e080640864d9f000078808c080005308006a103994100d6db347401aa0416400080068140007e0802363021cc4807269506003e20820ed9000084806c08000b301dfc4805402f82c00260d867000580800a9957a260800c0b4048005008005a701ceb8804e2141fc00ee0828d95000630809808000c708002f9072c410036,
  0x800d8b02d1e080a40f171800dc08002f914ca60804e080152b04cecc808a080007f08000f1246b71000801a020000c08033eb0385b880220801369002ed4800e080a691003388802e080594b00318c8014056fec004e08030a90034488006033d1c007893dbbc00183ea0d40006451490002808001f702ca008038080637f0019d0815a0803577002814817056879c0072080d5590005d8803c0aeca0008402cc9800821977e4003208007b50262308012080662900040c801e0a53f45000010801608527c30000cc80920800eb9009380804808c8d00034080170929536881940800e5d329fe080ca080189b0501cc8264042e040048080be270029c4801840911c000e08002e3080032b00dfa9004e0800653002a44801803097c0096080080f003310801c080b92f0005b880e40a9290002c0807c6700e69881e408008db0063f08056080417b000d04810c0809c01007ee4800c04575c00362d05580068,
  0x8000fb080010f1755c1002c080051101676880122c9324019277302000100800de5014280800c050c2800480802bcd00154880120941ad300000c8096080006d0800083124759007808000e90ec5c8804e0805e8b0033cc8014080006d02be448054054eb40024230654000a3723f006542fbdb802280812e0b001968803202387c001c31a394000e0800c6d0393e0800408004bd20b12880180fc108002008001190110c8807e0810dff00071c801e085533f000190801208113b7000e0c803c09173d300002c803c08d975300001c8046043d70006003483000860b35f40006080abbb0003f880120820c4000cad0774004636087000141425380004080663b009c0080c8083e5b5000070801e05b73c001e16b9e800640800977523d10800c1d3aa8002a01e444002608000e908002870a976901480802f0b0014b883c0080312109eda881440800067080008b055b6102f4080bb0900b0e8800c,
  0x9cd948001c08000b308000c7068941004808050fb0011d0800e064dbc00be081ed1300022880a8080cd9700028880080800407018ad88012036fac000605f608000608000c10685c480f0591adc001e08af5530000a080121d69cc00e8080042500a1048068059af4001e020ce000041f5ca8000c0800043ac5e4080aa127d0c0094080214f000d1481a0080c2110010e481bc08a856500002c80880800f4f0020f4846e0bc6a0007408c13f7000058800a01ecb400060aa898004808001c1008f58801a0801bd11d7c8c8022080df37000cf0800234c46c002432b07c003408004190a9c74804479d4d40012065a50005e08011d11826dc80660800d0f01d778804e2ba94c00120800053093eb8806e080012508004ff03201503de0805ddd014d708030063cb0004808001850bd1a080280564f0004e069aa4002498f5ec006e0847d050000d0801c0800e6b679ea8806c,
  0x804445004b98800604654c00100808b91001ddc8006080166f00744080323b09fc000c080031d0b520480240d100c002a0801237000ed88058080007f0f64388074029350019608000a308000e9625aad000e01ffa8003a0bb11c00740806d3100034480160800191ce6940c05408015bb00ac9882c00801f7b00c958846c0812cdf0030c0802008009a3698f0080782cd950002803a4400002080078b04918c806008000f136f754800c0800d7918faf4806a08006790086d080020809ebd00797c804e3f3cd000100d653000127a4924006c2bd9dc0096080008b080010d04c8d90170080d7a70004a8803c2c8ed00196080fbc5000684801201f9800020080166d0016c08060d00e80001239c4f4000c01c444000a08008bd0031b083aeb10f8400b4081a0a10002ac801a080079d8d97b880243386b00042080712100d5d480fa127668006e087b815000064801e081880b0000a080b4,
  0x691df8004c0802519012060803623cacc001a0ce0c0007c0cb65800ce03388c00ba023348006c080060d041f20806a05163c013e205dd0023008649a9000070803a1ec42c0002080bee7000748801608000b3051d14805a0df7880254069b9000120800a49010d8c80e2084408000e080014b185cd480183005a4005208151270024a8800e0b3194008e080008308000df0cc421000208021130234f48094080ac9d0003fc806c2f802c00061287f0003808003cb4941208016068ab40012080001f08000955327d1008448ff78008c0602f0003408001e702efc8802c08005e70051d0805a0800c6d001b1480ae4400e0000608072ef0071bc80a20800f2904ec50807c08008db001938818e0800bb9002adc864cbd0bf400b4080156701a1cc805425f0ec007a01a72000309f3b80005a0800241007dcc8022080017501f848802408002e7005c4080a4,
  0x8002e705c1f881440803661003a1081900827ee900015081e23f4a24005e039c900002031eac00160800af323790080140800757571018805208000590994d4801a0807ef7011800805e0442bc014a096871b0000308194080023302e708802e030bdc003c03bf34006216183000f008000a701df308136080127303596481140800c9500698480c8089393d00001c80720e02a800fc187ab00060080022d0401f0800a08000470800191059e5d00f20243080154080e5a5003f90803201e2b4000c0aad7c000a563be00036080ed1f00014480541ae614003230b5780016081c2a30019a4805408044c90084fc81402165e401ae0f676800ce2954a4004c02853c014c080614b00345480a60800e27635ca0802c0233c800f622219c01ba7d8bd8005a080010108002090601bd00680c7e7c002808079f3008724815008002ab038e14805a0366000044,
  0x81b947000570803808000c508002870125c1007c08004cd003a68803640203c0038081fda500137c80fa08e59ff000018820606ec2400300b5cfc0078ce2264021a0800223283e188248080006114c76880462de6c4001e0ac590001a020744003c08d432100007c801e080e969000fe8803408002590b61c0803c935b980014080179b0029e080a21e14bc00ee0ff0000014086bf5900020880181776080094080b6ed004980802a6b0f4c00602058b4003608006f70d4100806c04762801ca6ddfe400280228e400ae08010210eea588104129e20033a08006b903465c8026080463904bee0800405fda800420802141002ebc8032080406102c05080421f2554004608053f500372080500e2e8000400800053454b00800c0429780012080159b00561c80ae08046df01edc880087acc18003c0801a7b1ab8a080b20e160c00de0800e751ed5c08134,
  0xc8b04034c118e540134033f94003c080013308002f901b8fd016e03cb6000b408020510006e88036084fef100010c802e084fcf70000308018080004f04d7c080200800097086e00800401c2480014098bbb5000010800a2a2e8c000c99276c006608002b3032928801208000530b39ac808c32cfe400520800c91004158803c080b11f00018080b40fd8d8023a080430f01134c81a40803aa9000d7482f0b71dec005404d41400647b90b40020113e24000408022bd07347c806c02181c00fc023ed40038115d3c002808007f701d3948018127ecc001e08003fd00bb98806801fda800402fda98000c07e5a00050080a41d0082c080120826fe90004f4801242a10800d6a6b8c400a4b640dc007e0800abd001f48803627aef4001e26dda000ba1b0d9400f047fec4012a2a26e8007e0804ce100db548006,
  0x9cb36d00000c8032082f10d0007d881c8080b65f004658817464a4b001da02e1fc000a0b9598002c0a733c5000010802808002d7133200800c08000978021b8802a080153d0183b480060965167000018801a0803703002414804008019330dfbfc802a080017b05988080a401e9e80040080910300463880380800dd30136d8801c05175000600803f3b000b70801408004bd002ee8802202c94c00420816b1f001320828e081b2c50009e48240034d34001806e79c0030080446f01d40c80440598f400880800e3b0071dc8074630c7c004813627c0172795240020a035ed400120812fb30010c88026080122b00d96c805e080042703e700801a5bf07c00120804645000508800c07c330001e080009d01ecbc800a0803775024540804a28d5f4001802189c00480b629c00a80804cfd0017e480520804d2700a3988168c51d6800088a34d80036080dd570026cc815c,
  0x402d0001c08001a518f498802627facc000aa67e3800240810b950035d08060080050314cc10804408085b7003c388066080156b00ff64801c080373f0010bc801424ae04002e0800c610097208050089cef900010080181c1c50006008003b91dd11081080801c55020c0082500803401021de0803c08001610ba2e8800c99fe700026080089f8dd5c48300852e8c000c0800649c4d5c480040326340126456d38007408003010320b0827c08006cd08007c90039590066080152501afec80346a31ac005a635c70001e0807d77006aec80180856efd000054801a09b4700010080f48b0013b0803613245c0008308e34000a0800ce3005100806c08000350800923048829001e6cbfc4003eba8db000f60804ea10070c4802e68e9980054080046903eb80800c735ac800a2080044501a19c80242e248c001a0848c73000058809408003fd12d080833e080021d31140480d2084f20000a,
  0xfc4600012083a073000044803009628890000148064ab8574000c9155ac001e08001c92fa480802409b628010811e668003058ae08000273093c001008079af003774801a08002690070f080e20800a490a9b3c800208267c7000698803c4cc6f0006c080094f00999883ae08003df026b04810e080d2e9000160802acd23ac002e08013af04cb308084082f64100010880623c260c02640804be90095e4804219f0d8000c080002f5618008004080119b342378800e080032904322c80600801c8105240c80e2080035b0c1638801201af34000cdbc32400320800f07001888807008003b900b058801e0800779919944801e06f1200074080b22d0007e8806a1b6a140030082261f000084808a0814d530002d081205130f006b408016ed10183881c808001cd00d0988014080001d11df50800a080143b1255d480203296840030082649100062c8040036c0c0018023b44000e,
  0x80194903459c803c0801613024c5480140b5684021008c63d7000014803c08000a75d875c80040278c400ba080033b0044e8806c08009fd004770807808005f30e64c08018080002f10323080202b32500054044158000a19911c001408007c3019b74800c0800d8100283c80cacdb9c00026080207d00431c807c0cbab4004e0b0160000284fc640028080051118864c803c13427400120800925007d70820a0800eef03822c801858fe24010408000e902665c8124080c5fb0015cc81ee02168000ba04ebec032808009eb0d2cb4800e8d5de0002e02cebc0032080009d1d5d2080ae33fc2c00300287e4003a01a0100038080033501e4c08058896970000c0801b2f011a18801e03b5d400500975ac002808023b10746ac81205e736400747b72d403400f558c005c3488b4001608000250afd40802408003df010ba8802c,
  0x80aefd007e18807a1426b4000c0803db50096d48018080d0690008bc8016ac18e0001e080010f0bacfc805a767190000e0807a1b0004ac8022080cea5000210802a0800269080031d00ba55001808011f5010044806e07d5700102080137b01b554807e8b4ff0024625e914000c0801915000a4c800a080139d000cd8801a080ec2900020c805e08112ed0001f8801e5b4f7c00242088b4009c08062530072b48218080410b002a9481f657def000060755ac003608000c703aed880141a5eb00058080f367000d20803608016e1019f2c8128021df4009aceaed0006e227f9c0226080821500067881b20800eb128f41480520800007080007fb37181001e0aaf64001808003f10f4b9c800e0c810800240987fd3000010804e080014b4f4f2c8114080149f02216c8174425a0400168acf18007e0806ae1018f84800c080049d1bf1d4801208000f105bb60802a08014b100189c80b61617200352,
  0x800097080049305eda1001208000a30b3f4c80bc1a3c14000a02df30000c08000c72e83a8803c0800455ab5220803608000d3ad1e64800801df840030094dae100001480b8080b0b1000174806c080059f06e64c833c080195b0d5a5c823408e3ec0092080030100a89880401000fa70011888032080049300f94481020800fad001d90803408006410073f8807e088ef6100003c800e0806e81006850808a080003d080033b076485004808021970117f4800a08fc5230000188008696118001202222c003401fe84005c3f0fdc004608001eb57c6a8803009ca2e700001880bc080445100da20803c080694f0029188028080018d0151f8802c080189d01178080720833115000074801808f1b3d00001c80420b1eeb900000880706a45c8011c034b100022178b9c007e08013eb01719080300800edb49983080e6553aa4048608000f10f5348834c0806d27009e408042034314000c09ebd4003216b440000ad5cffc0012,
  0x81621100140c84260eb60000060802f4102399c80120ab4300016027a74000c080eb8500072c802405a894005cc1a714008402647c00161dc028001e0800871002de4801209c09d900001880ba08002a52546dc802a0ed7b000140478d8000c0800e21002590801c08001b74c5d3880c6080245f002574803c01dea4000e080cb530008c88010080371b003cd8806609b9c4003c01d844001208036050006f0800208005fb0090c4803c080028300e8e4800a15c480004e080abbb000bdc818008001df0b847c810411c10403ea04a0f804200807fcd0006b8800a0804cf101f89c8026080092f009a588004990d200002080864100173c801027c50400860800eb904073080720804f09000404802a0800f31000fc8800a03c74400200800d55001334806a08033a1002130805c08008a5002dc8802808002a508006b900b0b900d26e6e8c004e0817fcb000108801e0806e7b0002648036,
  0x82c9fb00040c8052080008908006ad03ae31000e324d54005808064c900252c804e08010a5001248803204aa7400b4080561500035c8162082db5300030881ea0800bdd04c884808a0800b1b005b50802a1a3c4c000608202c10008708030576150001808144e90001208014080359b080e8880a622f20c003c08016b505c49c80f20803dab00145085c2080025772936c800e08001af080023b00c551001e08001eb21925480240802485016bdc804c080090700c06c802607e848007e0248cc002e08000c50800139017d91005408012cd305fb8801a1d054c001c08013d918d02c8036149cd000600804b3b016290808408008ef3e6d18805c080adff0010f0803008004bd017890806c1ca8d800106850c800383dcf4800ac01ed50007808027a7000ba0801e2910cc002a082767f0001508018080071f0faf20804a0800b9300b494805a083ecc50000b8807604b38400680801de1047c4480a6080038f008bb0844608054a9018134815c,
  0xc044c0004082a0f70005048096080013d08003d100e8e1001a0414040030b67cd4002e08022e1000c9080d2080033509e5bc830e0803701036790800c045c08006c08001eb187f40807c20fb0801d673c624029e08003fd1fa6a0806e028ed4001094cf8c0086085be8000408002b3058ad08038082e0d90000e0801807de70000a48300c0042080b81900028880f00805ddd002268801a099ec37000014803c4a914c0012082678b000c888034080031389760080441ea71800228e20840024080d73f0001148006080151f1f0560803c08009fd004e1881f808009a902fb388110080293f002c38803c0f06e000220805aa1003834801a080064d4e48c8804608000c507533c806e08009ad20e40080820800655003da4802c0816a590004dc81020200e00382336f6c006e080044f204a4080cc18042800220800515c02e44801e22f63800663f260400080802f57061a2c803c,
  0x1bbf3403a4226c34002a022eb800042800003b497808002b3ec3c001803218c0028080142103a25480504b628c01f80c571c002eab501000300810c4f000ed0805c01aaf800f60842481000064805a080143b000fc880540842e3b000490810c0804a0f000cd88006082f1f500026480240801d7d146154804e244908008403a1a0006e7ba2c4016e08064f9000668812a080021d3a95fc809608009d901a50881dc08002ab013c10807e080010d13b85c80e80804c3302a7d4807808009850282cc802626f228008416dae0000a087c3c003e08067c10002b0802807c440001e15ca44004208002f9062700813a2e571c0406080014b080030500f181006c081a1a90007688032080127d001a8c80061abfe8003408001f700a9b0803608003e50065c48006080191b0163c8803e05152400e40800371034a6c8106080092b003e88800c080165500309080060800b9301926c8068,
  0x80221b00246480040801bc500a5cc80240823be70000fc801408009a3006854804608014333a7f7080248c92c800b4158f400032080006d3507748012087d30b0000e880100800ed5024d9881620803daf0447cc806e02c1e8007003eb68002c08004d52b52c080100b4ea0001a08016e50019dc801e0800a85007a30805a16a74c07660803833050a30800e119b040052113af000320800af1001a2c80a0025e540048090504001a1d75a800160801e2f01bbac800801af0c0004080637700948c806cabb88c001e60da10002c0cd238001c0802881026fa080380800139080016101fdf1001e0801bd9000cdc8040aaa0fc008a0800097027f6080681120d00010080201d000870803e080976f00374c804c0800175017064805a01a448003e786d4c00d6080068309e58082d804903000c4d8a038000e080220900296c802e04f9b00126080052f01b6548030,
  0xbc4d8c001408027b3001edc800408047bf00492c801a0800dd5029950802808003df005a0080480800305021030804408031a90140c8800a53f994008a080115f256a40802a02709c00c6080431f0055e0801a39730c003a0800517041f8882280897e6b000018801e0800a6700b574800e0b37500022626a3c004e08001eb011a3081f8080006118c0c08300080003d08001a3043a410120080001f13c680800808015170256f08096482d140042080061f0a10c0801201e91c0012080075702f3c88012598b64002a080018d00cd00800c080017f02e46880b401e68000060800257060a6480ea08001bbad5fa0801e0803e09016e648034080611b002124800e080179f027fa0802279c35c00087468dc001e08007090072b08094080098f0b59f8802a2cbe24003016b99c00d2080074f8b0cb082ac0ce598042e06e07400341889ac0032048c70007e080b2f900bfcc802208a7263000090800e,
  0x80085d158604806e0882f8d00002083d00888c0003c08103cd001a888018080062303fbe88012081474f001d4c801ed5e7d8002624f1fc002808306350000e4802c080847700587c801c08007eb00c68480840816b83000dec80260801d21063f38812a0832b6900062481e60bfd1800566958340018080f2410039a48036080079d0027708060b4d810009028e250000c02bfe800280810b5f001ab8809e3597ac003c0267d4001608002650764588012035a5400f0080215f0045b4801e08ead31000018800c0800e5900fa5080780800a9f002ee0803e9d2b2c01e60809a7f00026882ac08007c90043c0821c0821803000098822e08006bb08148480342e85f4009c02019c00200833ecb00017c803608d63db000020806c0e48d800289dbdf80002080011501015c80460800fd3033648801e039d5c001a08009551880a8800a6bb6ec001803033c0030080043f080055d00bb150030,
  0x800a39016c9c803c080099b2a0c4c80120801813001f48800401df4000d2086ff610001148026155ef0001c06ac38000604449c0044080571300142c80b20800a212a31e0814008001df0ce8608058694b900074080092500404880d008000a3052638816808098410005e8807a08013ff0013ac809c0804577004d6c80041c0e3c0036080e915002808802a080017f083f7c802a358fb0001e080074b1ebdcc8042cdb9900056080332b0037e480100800a8100bf04802acccb10000808020470060e080121ab55c00820852a80054087d31d000090821e08013af0d55b480e408001a502c48c8120080bfd5002f6c80120813caf00012880046153600024080349701b318803e05e09c0130020784009c081f0bb0012fc80360800af3064ab8803c06c420004e080032b08003ad00804d001a0940003000010806613dc24002a08000a301ac3080b2080011b022ac480aa0474c800f0190028008e,
  0x727d7c004a0803ffd007bb080160804855000b7c803e163288001c080048bb06c10807a1a312c002808032d100098480020800623076988801e6685e400420800c1103c5c8807c08017412353b0800e08001cd00eabc800c0805b67000334803c01e85c0102026da0000c0e62580324033f800040080096b01890081820d60cc01dacabd88000a10079400ba0802a65069240805ab809440096080e609001aa0804e0804997002e8c81d6a3071800100800419040bd8800c05cb200014029428007c0800017c5c64080260823b150002148006289b58000a08007f76de2048032452ab00040080122901f0b08026080004f0844f480ac0800b030042fc82c608001c908004fd00d041011a02a9ac000a117e88002408034af01077080124b3654005c08132f1000b548022081e8b90009f0800802810000ca05ea1c0072080509300040880aa04b02c0228,
  0x8032ed0016bc800896a5c400420993ca90000208046389784004a08017f31aaec0800a0949d7300000c809808007b5808324806c080026906622c8022081aa71000f60803201d084000a080188f001b4880c0082d7e70001c8806e081aff500031480061835800034081b7c10013f882e212f5ac053a02ef20016408006111352d8801e03f1b40030083a51f0000448016080032b0513308018080004f0f49e0806008013690317a0800801d3f000165b659c002c08020ff000bd4801008026c9004b54801a16f558002a3552d4001e18f3c8004c080120d3090f0805c08004931d7e788016080004f09d9ec8048080189b000a2c80f00a4cac003c08026f500177c80262b3868007e0baeec00181838e400060800335006a00800c1201d8000c080782b0031708030080018508001c100bd110034080163301af588384080326300720082d0080003b08002f909d86101ce0214a401aa080044fa500f08036,
  0x7c9cec000c2198f4002408001510e4ad480860803e0f03de58801e5750a4002208b0980078a03c3801b008000891af83881440363900186089dc2d00006c82840800b8d080914825c08031ed000a2c8042b9d7200050080388f0007408066cff81400220802429000630802608b22470000748024198f04005e08001af3704a08026080df4b000154801e078848003a907bfc003c88f2b4002426052c001408000f1080049301c8150030080afab0002cc800c99a3dc0006125f98000a080391d00092480120808ecf00bac0802a08045490013ec8044081027d000d048156080352d005fc8867c37794000140c1d18000c01d0000016086da3b00009c804a8068c000720230bc001c08052ab002ea480020802753020420800a08068b1000b6480443679dc005803fce4008608000c51ddfc880a604e21c004a0800851005518802804d1a80012,
  0x811a3d00070c81a81ced2c0012090d8000da080127335da9c8126713780001e0800cbb2c42bc80a80c3e9c003ab12e80000e091894004e1c595800820800515096c6c8066080023308002cf0166c9000c0803a03002a60807808031c30119d0803c02830800624aeb1c00340804b4900048c800e080e21900485080040804289000be8803c2ee210002a08000970bada480a414fda4000c083a97f00008c801c08014751edcec8084080042d080052f00648d00360802fdd01d130871608026cb02f28481aa8ef73000420d81e400b8059dfc001a080a937001fb88022080010d08002f90182ad005a072f3000060800fb3013344804e5e7e68003c428610001e08092a10003548060080170f0098f480324518b000180806b39004000800408000d313cf38803008000e308002f5047bf9005c080644900ef208042074924002e08004d504fe0080080833acd0000d0804608000df016b248008080c9e30005148070,
  0x8004cfabc69083060812eb30006e4805a9702f0005a0ca23c00560543100042203c6c00840581b401603e48f400360806f3d0003d8801e05366400a20603d80020043b38004808050290197c88006080619d00085c804e12a7600052080acf10023dc810e08003719a72208020160ea00012830464002a4eb9a8000c080006d08000c50719f100760808cb10023f4800804be2400300804f6300803c804878026c0016740538030c080055d603c608308423f70000c0bd6c801308c0538009243966c000c0ba9d400102a60e4001a0840b2b000038800603ed6400365a2ab0003a08016ed049164804e08005950ea9c0801409b9d8001c080ace100066080660803c9700e31c80e00800eb104d974806a0803cdf00d980806265515c008e0800f31116520805c0c4b9801020801e6d004a9c8238080006b080010f0883bd0140,
  0x838c8f000798800c08001f31068008036080109d0015b4800e042a48001e03251c002a08004cf006a18801c1ebf10008c090328009a371e5c00020c96e0002e080026b00b1e4808a080232902a51080240435d80014080059f7cca808022080138b0e034c817c1fc9f40016451ed80348080098900a39884b8109108002e49b42c00360806db700687080020e293c0058080689f00e06480320801241001858800c0800dc70155e0803a080563900072c800c08000bf32094c8032285eb000160801871004374800808000890240a48012cc49f0002a08061f100170c800a0a903800140538400004124938003894ff48002808000fb1150f8807208311e900053480b4100000b080015d2e89e540560ce180000cbcac38001008015c5008cb88056080700f01454c80420800ec30014c880480800089080010745d029001208020ef001a54808a0800fe9000f70807e6de17c0172,
  0xda4fe400660800c4100d9c8800c370c200024080006d77bde8805c0800c11731aa0802a080630d0011fc8042080dc9f005cf8801c080042d098d30806608073e5000294806c0809e5f004884800208011f516ce988004080051b05c9a08036889494004229c4f0003008000490800053455191006208088fd003e6c801608298250007e0810208002c5021ffc8030371bec01280805921001634804208011390032c880f408004ff00810081d00a3420004608165ef0028bc83da0800e2100de20805a0800be90021c4824c034a8c001c0803e110482c48008080d51300011c801041198400140c014f5000004805e0805fe70064688066806b1400308b2f3c001e5479e000062115cc005a0535e00006080fdeb000294801208031a902043080321a88f4005a080b0b1000418805e0819de10002dc80781bea9c002a01f6c8004208c7ca500003c804403dc7c00420803f0b01629880180807957001c8880a0,
  0x800f675fffa080200806b75014ae0801e0800fa700be24802a127450009004f91001c808001e701d3208018a252f0004683496c002a2e7f700008080047f007c4080045acc180024054f300024080434f0158b88042080020b0095c480620800d211c14e0807ecfee940036ac7a0800520c2cf404500816c370001ec80c86ef3b4002e0800c250039a8802c0800c6100251080240446d8015c0800355006b50817808013af00300081460800047046fdc8070028aac0006cd50a800140c7760009c0800a130c8b78805408003d101ca80801808026830af9d0801608001d3053e2c802c159074002863f24c0018082801f000e1c803e080e35f004c10801c08000fb029d488066080143b0035948012080044f02f208807a1c4ec400f408128e1000b9481822f1c6805b8082b1e3000568819e0803d85000814801021d38c00480805a11011e2c806208067cd0014d88052,
  0xa3d874000c08008414655f4803208305210000f8806608005e701099c806a08320f300007880b608011630192a480120802f0b01b2388054080b25b0009a080040299880018a88538000cb2a13000240bc68800360800ffb00309c80320800c6d0087b880220802291009a148056080625f012b1880220802c23001f14807407278400100b4834035c080160f26418481540d17cc000e045580005808094630061b080d4262648013c0811ecd0013b0800e01c5940036975f380010038e3800b4087b1e1000060804e085011100006c80de0800c7300a81880325fc114001255cb40000c0812253001df880280c7fc8004a0435a400460fa038005c08063f5002f80804008025f7006f00862a08012fd0248648012080254b083a18801e080004f08000a704fc2d0014080089b07ed24801609abb790000188038080368b00957880dc27093000200e88500078074c2000a0,
  0x80477d00042081760802ccf010a3c80dedc42a800103f8568000c080009d08001374b75010042080032b3b4e04808c080c85300923c81c2080005303bd20813608007457019c4802408006b913d4fc801a08090e90079188034080184d00c1b08032080527300476c802a7929380006c81bbc000a038388004811f2f801f208000c7080017b06d6150372032220001408025cd0036288042080cf89000524806001c84c00be08008e103aab880ba0800151080019100c42d01e2178c4000168bce5400505a569c005808091bb0001bc809c0800925001adc8006080017b1339808008611e10007e0af354002e06406800600800aa940e4f88020080f4df0004a8802408005c90081d0803c01a0f8002a0800b4701912c8012164ce0004208018a717a634802e080007f0e79008066080024105f3648050080017b18b3e4818607c2f804c2a6965400405a7adc00c865abd4008208019ab0068d0807e,
  0x800f07011424800699a5c000540802635023538801ab9d73c02740808e9100024c80ec3ca7d4002e08008710027d880200800599018f08802844b1e800c0080004f0648788072080025901eabc804a0801ec5036dc0800a0fb8d40048080cf3700018c807808195a3000c9c8078040b0c005aae1db8000696945c005c0802b6907cf3480601bde64012c20e7b4034208013ed000c988012080170f0b831c801c080483d00135c8020c0c84400fac1a2c8003c08014210014a080547c3638004e0802e3307c8b480060807e61008d30801a08058f902497480760813ba300171080242fd8b80192969c54002c08046cf00041c808a209368003a080102b2a498c80980800065121c4c8010022b9c00420aebd0017c0809043002b1880d8080f8050003e881d4080b885008140819e0b1f6400a8510b4400948aaecc0036125ee0001e0800071b40f548042,
  0x815ddf0000c0807a0ccb1400ac08002f905b68c8038085dcbb00005c800a043dd0002a7a097c008c227be4001819fc7c002e0800949001e78802a05994c004e08022e100ceb8801e0802b5500d1c4803c0800047080077303be5d0032a0bd10008208005fbbb58dc80724bc2580074080204d001720801603c8c4000c0894baf000084802c0802861000f4c8052093c6002f074e30002d0095573500002080d20800b5d0c688c815c080975d00a424804608002ef08003470253c9003608071c9001164801e08002652bacd0803608564dd0000fc801e08019a901ae6880722c2a1c006c08009fd164874801818fb4c00680801391125ddc808e44bdd0004808002c5032c408062080345500e81c80407e3ffc009e4b1940001c0a1bf80014042d600016042a8c002408040b700276c803e2c5150001e01eab4005a0800101017c00801c1cb46800781b01f80006,
  0x80b9630011f0802e878a0c000e317938001e0800acf01df44800403b3ac0020080134303bd9480480bde44004808010690268e4801c08007270b2d1c803e08e403d000040803c08018d100096880060800c5b251b248052080011b0156d880fc080c91f00036080b02ed2400514454ea8004802227800aa25d8c4003c27209c01980800035080010717689500161889a0003c8a87a8002a0df7c4003207505000061c6a74013e03d198000a080005314103c809c080014b080015b0aad25000e0804fbb0003408004cb458800a80800fbb002c88800c08371f5000150803c0999b7f00001880140e7f10003c0811c3b00042880301ca278002a1fc13c004c0d9dc400ba161358004a0276d40090696dcc03cc0801087082ffc816857ac640004080235301df1c802ac3b400000c08003f101ee288044178d60007c08002cf1867988054,
  0x8127b70007fc801802791c003c0c18bc0054c6332c010e100ed000060802f2700098c80340801c3300891c800c08005ad47396480560807207000388808205d654003e0801e950012e880be1dcd2400c0080d08500036c812c05bf14003c080a3e70001ec81fa08021e5000d7884260800259136b7c80360800517005a208010080009708000e50666c1005008566000220801e17003f3c801808028070372fc80061e20a0008601b1040028116f940032901360002e0801393000bdc80c8d3f934009a0825955000fc0804a032d1400e20800167011898819218144c0050080563f00274c800c080006b032194805a080314b01c168800c52c6c0006087cd0001a80802905011f108300073950033c08007d30080e8803c7056c000140801fe7012e088004080faab0026d0800814d380000a0801d3500350480200800bcb01cbdc801004aa24009e43c9300060,
  0xd08fb0010e08019db002194802e6c35e8031a080009d3a8bfc8046080011b08002a503c01900b60801dd7003a8481cc08002230165e481c2132630002c058bc800880802a2f0cd3988086080100f060514802210f038000e081f9210001fc800c1bb26c00061d850800188fa608001205f554000c0802a6d00354480180feb9c004804022c009a1568b8004a088aea700010c80be0800eef0039d880384e71a8004e080179f0027ac806a0b75b800720c3fe4001e050fb800020ad20400465f0b38005002d36800580800a21023c88812e0800b0300f9d48172081c80b0001388030205ea8013412296002ce01bb4c01c40808f53009b8c806c0883d8900001c80222bde2000b62f0a7c00c403a05c004e01fe900048080006b026700801e080017f0574a480480808dd900027c80120800f530150908008046c000042,
  0x122a3c005c0806ef300793c803a08007130082c8806202f1a4020a08049df00fbe0810e080283100c56c82500801a2f000aa4800608003fb69b9e8802a080080f8b6e248078dd985c005c0804e5f00074c80ba082941f00015882d6080521500300480100844c2900003c800805abb4000408001c127cb4c806607e648000608000f1080013d25353d001204ea08003c8c92b00006080015b64fe6c801e036e2800e61c380400180c36ec001e08005d100e8908162586cc4011e080243d000db0803c0806bff01f96880b408159e3001b9080de08642f700003c811a0800199080055700ccc1002a08002cf020574807e080009d313e90800c03ece8000c08076850008408024055c08005c042740000c0856e8005408000d350d80080060800e1d01823c804e102dd8001c04d3a0006c4f009801740800049080020b17d721003089f700006e080993b000184802a318df00028080014b08003590430810008,
  0x8012d1033000800e6b4e5c037c080095500558c805a0861973000078805003f818007c080032b05c2e0800e080d17d002e6c802a080244301c9d080b42be2d800220800f4f08dd448024080d88f00038480180804dc90065348062080dbf7000c2880120944bc002a0806475005b10802e080004308de4c801808b018b00002480660327d8000e08007eb02f41c805a0800b8d0d17c88090b57fa80058178ba801ee0bf60c00105df4bc00787466ac019407dd2c047e08168f10000a8800e08e1f3d00001c80100cfaa40044126c5c0064082e1bd0005f480560736700046080094f8b2bac800e08008efc60c08802a08020c500098c8088464f4c000c2f040c001208021b308d5b88008080035b00f5f8801808049b5002d688226082e0ed00060c803e0800cb9032cc080e20b44ec003e08005d574ba00808226d9cc001e052ec0001a0801a6b00e47c8028192054000c,
  0xdbd0c0058080136d204ec4803c1f06ec001210000055b20008032082706d000064804e0806ddb001d00800c086c4ed00002880306fc12800542a7a200012082892d00008c80580bb7f400d8080684d0013d4804a0800989004e888064080057731aa008074082506300009881d40469d00442080312700cf84818e0800d2b193430816608008510034a4805a056430000c048cd8000c08017f3179a60808c0805ad30297f8803008028bb000898803408006d30024c0801e1949f400020800b47724400803090d22000a801e5f0005a080169725001c80ea080096b00ad38801cbeb0f000660257940090081981f00042c803e08003ad005348800c138730001208138cd0006048004080864d00f6b48032039c80000408013d91d0298802c15b4a0001e080362303411480580f7a94002a0800a9901f6e08062813bfc0082052a5800fe4a204c01a80800293011ab481e6,
  0xb0bb0800580801b050012188038089c080016080103d1ced14805c5bcc4c00ee080002f0cd668818002b96802520800133975ce4805c082a2c50008fc801ed16140001c08000711e235880500263a80106247aac03a41b818c00340802507024354803608000350b4cc0800e0808d0b0001dc80420800cfb00256080240277a800ea081ef77000f3480220855c390000c080504ebea000100818afd000480802c0358e8002e02391c032484921c0008064c6c001208b270002208026dd04d70c80121481880030132378006e050624003c08d64c035208005f300387080f00810543002bb08138080f241000b40803208001250131b480360885b4f0001108006080062b02a0bc807c080062311db948056080005941794080722b44c4004e080050b044cc0807e080e84f0005cc805411d304001e53df2000580800fa3009150818008010a50443d08032,
  0xde1688005208028d500057c8024080008902afcc80321181c8004608002390fc3e480540a364a100000c801208033eb0012c0801e207eac0018080008b08000a306b70d005408021e9027ce480660804c73003a208018080a9bb00c0f0804208f060700003c803008002e7022284806e080337f000d90801003e37000240804df900052880260e81e4002e08001f7008ee080f815f170003c06587800702461680030d3f818001a0800b9901b05c80342d9bdc00262180b000be0d7e2c001418f37400fc203f3c003c0bc50c05d608005db456df0800a4c1cdc01260e82f000240adbf8004a20035c001e080246b090b38802e0800da304550480ea0f7278002a77cd9c0032100009d20c2908022d66b84001e08ffd0003608173a700036c800c0800c2f0ac92c8036080008b10d94080aa080baa3004dfc80040803c6b00702c80242e4cac0032,
  0x806fbb00aea4823e08146650007988026053b24000c0800e09362014802e09040800200802fdb0015b880960a8f340004b1008400620800ed1009230800c339f6800600806ff7008ae880a0030408003208005db0206fc800405891400061e8340002608017c9001e7c802e0800df30049f880ba080eaeb0060cc812208007cd0cf9e08250080002f0a9a4081e00800d2d07860080d2048234003e08012c1074660805a0809665000904806c0808aa3000b7480f6148be800060b989400060f59b0000c0a81555000008801651036c007407617402280805827013b4c80060462b800160800b1505fc1c806e083c883000140802208008dd80f934801e080247d090e40801e0800f6b042d5c8006080a04f00b748804a0261a4003c08056ff005dbc80040802dd30027e4802a08174ef0000f080a20a4a6c003e02b5b001fe0c90387000004827c26ddc401eca7ae3c004e,
  0x6f810003c01b468000c0c1bc0009c08006656a756880740ecaa00036082a13f000b5c80040813b2f0000e480b00801d69021b8c800a2ad6380024080205102bd7080ae08013ed0083dc8024cfb4840026258b0000120945c45000014809a2201e8003008cad8014c051490007813a3c002bc05aaf803f0080009502c6b8803e09c32c0004080143304d7b48006044f58001e0a866c008c08036e30057f480541064240048102ebc0046080002b08001750b34c1006e08ec9c003a8ba8b0005a22df3400ae08000ad016fe08008087c7ab00005080120804e0b005ddc801e01c190004077ad500038080085f15ec00801e02a94c00540800c11018f1c801e0315a0002eb22b3400c2061f000048101ab000d251ec5c0364080018521291c80b00228040066080017b042fb8801c01b7e0006e,
  0x64a2c0040080580d001dac805c0304e40004a3dea40036998f58006609423c00180f2c0400121ff6980050080014b08003c700c8990034080042d0800493005431004208006f70266c48008095dd40042080a080010080163307f0f880360800dfd0a62e4803c080248507a69480420800269145230824c0800aab01a3e8810a08725400dc11cc1c02b27542780006080a6df00317480080803ebd0266e480480801eef17ab748072021c8800047ba2900098080229f0c6520800c97ccb8002ab6bcac0006080d40f0001b8802808008dd17f3b88104081e3050009b08016080107b015714802608004430544e8808272153c00788da6bc0014080011b03eabc800a0807c9300f078802603c78400460800095a1c4f080b00800949004990844a72d33400460d5c300014087702100005880300800aed061c8880be080156b00adac80d4080955d0003bc811408027ef002b248016,
  0x1ce940028080a5dd002c4c80540800fef0323948042080001d08000df4a7541008608003df0141bc80280be65c0036080024105ede8800e240e44006652a6f000b20bdb7c008408001750fe7e481020800b8900dda086ec02a3880004080018d010d40802c0801565049a78802a0800a630021f4803a69afe00002a96f1c0054b1a54c00165922480012046c5c002cc4d3d4000a777e88004808003fd02dfa880620800fb3009d64809c02f2b401ba04ae980032081b9190018748064080049d080058f00731500142a13f4000413e2c400325f94080010080dc6f0080e88002080f0bb0004b480120b0590001c04126800245a9ed0001e08108050059948026081d1c5001328803c08001df01ed108100035fd0034405fb7802f421df4000c0026ec0010208bc627000014802808023f302880c8002080022306f5a88034080026507f380806e,
  0x1e789400360804a87000b8080166a6f44005a873a20000201cf040012080296f001e28804e39b6cc00e808009f520e02c806e59ed900058079f800020030d4000349160c800780800137080013901ea390030034698009e082a3b50001ac801608002f5009f60802a0831e0d00014480a80b769c004434fbbc001e08041bd0063e8801e1e67cc002408058c1000d048072111950002489fa88002414a640000a296814006e3cbdb002ca080103d00c22c859a08009ef0022e88052ad415c0008b79a0400160800295b3f628800c08002cf007dd0809808001cf00dba08018080059500c6b080102ce9b00006080161b000ce4800203578000240800a81146398801e04eab4008208016eb027828802a045bdc00300ec2440002279d40005808010b10545d08072519e7c000c1a37b400360801ad500169880b6,
  0x1f648800840800301010e30809608016192595fc80fe080b6b3000428800608017b900b63c80240803ae50073648064aad00c0012073548003608017d50c35ac807e08450f500012080020817f5100017c80a20808e8001ead030c00580804eaf00263481220800b89009d588234080015d053f0084c00801ef7000780804808000f1d7a6f08006025464006e39650800780800dc70016b88022038334002a128280001208001c9041a54809699c270003062403000ea0800e4b0ab8dc80122b6008001a01f03c003608168ef00164880480801807000ab8806408073f30034e0802608029ed07a00c804808f70400180800d0105579c801e0818e7d000f0880220835e8b00006c805601bd1800880801f6709db78837a32158c002415c7b4007c080146b002cac808c0801319000fc481de08000830800167032bb101e608002cf06963c801a61f9d00006057fbc0022138cc000aa,
  0x37cad000aa01c0fc001e0809b9f0076c0807008000ef18a0e0802a08001f708005d500768d001a652d1802740800dff005b508086080402b000a1c80280433a4004e08940f100007880981c04d8004c0f6b1003600800fb50bfd908038080524b00308080220800665022e6c802a08ddbb5000018800608016b5016b0c805c08014b100a91c801e07f718000c0828ae3000110801808008f50327a080181a731000d208000a7015ecc801c021f84001408028d5004e5c8136b694000158231970009a08006bbc11d24811c08067190006bc808208001df046ce080440808405000fc8800a040b3c017a080010701d9d0806e0803e630014248046108e580002080075103df7c805a1d60f0008a0a493c0046042d50037e25c35c007ab7f6e000601ceb20002a0807f4b0009348016080109d024660800e0807d6300287c808eb018280014080c1cd000500803a0802e2500318c80ea,
  0x8a3fa300004080a80800611016210807c0809733005418801e0800a3100adc4802c0800b5d09650c805208000659b94c08072080042d3ec1fc809e0803095011060803a2e280400da08001510800397036279035415577000280802507078000806608d0141000054801e08018e50513a88048500058016e080017b04ef0c802a0800a7f287d1880087bc2a80048466e980078080092f00216880c4080073702e26081220c5559d000004804c0802b8d00852c806e03f1280046087b70700006c801e08b4e1b0000608062022f0c01c286400801140803bd10017908004058a28001e0809cd7005f94800c2006dc005a08017cb072d2080da08001b71f39e483300220fc005a37952800100800eb704f5a880121205f4001a080b4950010a0805e080013306338480060ba3a8002408003a92af39080e40caa8800501c37f8001c080099b00c2108066083e2c000624b9e8002a080044f00387c805a,
  0x802a8b0053208160084b65b000120817a9414fc00800800e351d1c2c801008017410aad54801211cf58010a0805f3b02516c801e080076103cf5880780800071aeb068803c0800259742a90801001d8b001f8080890b01206082000800115080019900eba1004e54628c003ccd0054000a080002f0800161162be9001a080358100568c80227aacc0009c080009701abc88038665e180028080134f00499882065c6d1c000a08014a1009108801adc0454001e08005bf06b728803008021c700312880161eb8d4001e08009ad005a308008080150b019c60803008022e500668081cc026c280048081e23900067882c6080055d00881c80d2029768007019bca800cc07e210006e02fe9401ec0801ca50019dc80660224f0006a1b8e140018080042509768c80124e7de80054021960003821313001023398bc005e0800a3d00a53080a808006bbb5ad60803208015292d312480de,
  0x805b8700327c80120800043080020b0711d900480801543241a28801e0800133020a0c80840800e0900906c8018070f5c004a1792c0007e0804735041f74800a0824ecb0007508098080006708002e70a1e01000408000a36a4fe880140800251080033702bb71004202d604009408001150b2e3c802c1778ec00107f2ad4001e080011957da10801808002f9070a40802008264a100010082380264f00014446af80132928544000c0808f450003ac803a0c877800d201b5c4008653c6a8009408106af0001e0837a070364020a085a78003448cc3000360806d5d0055ec80060a6f3800140807faf0008f08072080036d008a648022848958001e081057f000cfc8042d7d0780054080040904e900801e087e1c00260e6d98025c08004450060c080620800d1307c03c801c080034007a0800359004ed0804e081df7700175c800a0829a91000960800804d6f000e808003f100bf408050,
  0x80132d196fcc832a080fbb700557880160809a55000cb48066080189b06ec708032080285d00bef480ea08251830001d88066431e6c01de08001910998708002028a3c009002d63400220800af3023e08807431afe000122a71e4001006861c0060419184000608007c90057308008023c00007008317350001e0800c08041150241c88074081e83f0003e0800408002cf2292188696080e3390002c4800e0592f0000a070d7c00324ca4880024082707d00007080f40872b801b0091dc79000018801eda9754000e51827000a2081cc4f00008c803a03940800200979f9b000028805808024cb0311b8804205fd24001808000b50ac82480a40802333001bd48006cc4240000a080312d036684809809382ad000014800c0b276c003008004190354bc8082080006d08002951ee101008c080b9a70086d88034034c8001a6793d2c007e0801c4f007558837e01e1c403a0,
  0x14b07800483369b8018a08001af07d484824e03507800780801c09009688812a081a0e100063c8048080028313c0d480384761ac004008004c1010c44801402db74000a07cae8002c0406c0001e3faef400160802831001158803c9ddbe001ca080033b08004a9008ecd00a24db6880046586fec000e0800b57008920804c100015d020c88802c4b1d900004080020b008e388032021754018a0626d000300800a6f96e5b0805453e57801680804627023a4883ba080a82b000b3480980438140004080880300105c802c03e6cc00422df6b0003c052258003c080326f011b6080d201e4ac006a080dff30064c88030080100f03dc3880a20757ec018802c8dc004e080ecdd004ad8808208082b5001dc4804498bb7c009c0403540046067338000e08022630aa87c80402fc51400200853c2f0002848028081125d0007d480b0,
  0x21eb800563549bc002808729d100005480ae0d03500020031b500034080014b08001a30618a9008a22a574008a0800fa300d8c080b011f360004208285c006c08149c50004948024080269b076a14802e08007137f18e0800c08058f10016c880e606619c004808e3340004189b94000601f5a8000808b6a800e4080153705ac8081621c39ac0556080025f01167080020801bf70cbe54801c080165507812c802a025680006e0bd0c5d0000048024a9572400042b2b340092080356f023270800a04529400020b1aa80066080652100c31c80460812b35000cc080d80800607007b90804808000a308000c11ba08100a8081e30d000090800e0802e93016d74808208176d70018308056084a2970000ac80600826b9d000484805404bb4403f40801393020d3c8020081273f000bbc800a08698c30000c08008048df0000a0807d4d0043bc802a137c58003008001d38238188008,
  0x27e9e8001a08001f70171ac80246bf5840010080094d0bb134800e0836ccd0001308012202034001c040c2c00c8080092b00215c8018bfc63c004c08005f30044348044080065b0046c48054080a3a900032c8034080121d002d54800e168e6800640337e002c00800083611fe0800a0800b1b00156c803e097125d000010800609c8a4b00001480700801d7101350c8042087fe1100012081401d6ae00024023e1800cc13dc80001602b9440080082e5c01f80802d6507555c804e31f9e8004008001a50b11c8811418dda000020800b9b00916c800c03f2bc003a080037304b810804208001a3008b8c800cc6f9e4007260f5d00036080bee500534c8024093e640044098da401a20800935025530816208027370028a482a6b15e80005c0c5a3800101ffba80050ab1558000cd695d00070080a993000bd080382c47a0001c,
  0x80051b0bb77c800e12e0e0001e999004001e0800e27036f68803cc13870003a0e72ac00300800493003e4c80180800d790066b4806201b8c8003acad87403ae080158f0081d880542b989000260807ef10004cc80160803bff006048801205d2ac0006080124109bda88020060d88002a0802e37063494803c080063d461a94807e081fbd300038081303938a00026080033502470c859e0801b31001bd880021b6994001e0800c5f1ce7888030080899b0126e8804604b1d4000e0818f25000ef0803c37c4d8003c2b5aa0004c07ee58001408000e9078c20800cdc91c80028100000d08000b573b3d90002082f59700029c8016044448001809f763500001880140800fa7003850800603bbcc00401ae674003802a004002409714400ac08013df0082d481d408006ad1791fc80900801c8b0144cc80140807e2b00031c80123e9600000c080122b01d06880d0,
  0x1c794001256e9380048071478002aaaaaec00143d88b40024081fa35000104801e0274e8002209a05b100000c805404515c0060040cbc00303148d400aa12f5c800240978e000520ac31400449951d40040080033b0103a4802a0aaee004ca6e4164001c4cc2fc04380f1d7c00745254fc003a0802aeb003078801418dca000101fae8000740801a6b000e6880120209d4000a08ea703000060800650654400960800db70036488014080010f0d1e00809c0802719000638803005dde8001208118fd000bcc800408008db36f42c803611a390006e1abfc4004608118810042d8802a08000591a31b4800ebab48800120802e97000964801c080d65d00012c80260800529004550800a080062b0054cc805407faf4000c0d800c009005367c009c0e3cdc00082a184c004c,
  0x9d204000408afb400060800ce302d54080381cced0000408733630001c880200844a41000118800a08005a7023ba4802a0800265080060d00fba10024080026b080028103b749003808003d700dcd8803a08003a94266248006037ea8000e0815dff00019c801c0e54ac065c080041b3edcd48072080373f000d788024080023b007750802e080009d2a9b64802c0805fbd00559c806401a3dc00680320ec006a080308504d790810a021e5c002208006470081a8802005b928000401f890003608000bf08002e3040a05000208006cd181280804035d000008a08003770a58c4801e0800c4100723080020828a0900056c80120b1158005201e95400320d80800144923ed8034e080101f00313c804002cd9c0054145d9400120801433074a90801e0800e9500846c8012053df0002c0802ab9001dc884f80845c0d000058810c08023dd12ad10806e2ac14c004e080135d020288807c5aa8600012,
  0x80064d3d14608008088124700013080be08005cf1f725c80064b45a8003c624750004a46bb8400640800f4d4f7454802a083663b00006081580a0cf0034e7303f4000ad9254000080805d4f0022d080100803401002190802c04c46800ca0804ea101e684819e1ea2d8000204496c002808023450025bc806e0800cfb02370880a003cca801b808005ab005348801801da28009a5c67cc000c0800a1f0102848018080026b025b6c8054042774000e080004f08001b13421b9007e081b7c1001474807e080074502efa0806c0808f8d011048804c6d82d0000c08005db06db78800c08008db0a7e80800c080067f0044b8804a21bb0c001e080021d0405b886e4080040f08567080ee0801efd00d2b4804e08005150ceb3880f6080038f0ec8bc800e081f435000f10804846f64000285edc1000545f6ef8007208132cb00051c80060801e8f0f3a6880560802eb7012e6c804808002e30dc0548024,
  0x80099b035f34804a0800a6f0799d0801e0805abb021f8c800408008ef8a51b480020800515004a388018080075101c1f8800a081bbf9001fbc801e028f38008a06cbf4001e0c42a8008401c17000c608032c900813c806608094e700595880260841adf00007480060800aa96aa7a0809c04f0280018150f58006604306c00341675440020080e2c1002d2c802e1be388003654e2ec002408000e502f814c0ae08231c500019880180469c8000c14a69000120802ce902649c800e0621500028693300000608670bd00018c801a080136d009940802808011450521d0801208a6cc0096080004908000b304e42100d40801ab10446c8802808014750c481884aa08077210004bc82fa0800b5d31dee0800e0800cf7045d34800408016a90f8e7480060adc70001a0802cff09fa9c806c01c94c0006080af4f000a1880247336100018080a6d50001a08010080028d06ae0080029f98ec008e,
  0x80055d02ca3880de0801fd30008e480640800853002514806e09dba71000008803c08024fb000a708094199d580008090d180258080113900795880720804307009d54826a35bab001866d0b14000a8360d0002611f4bc00400801367008e5c801e53a738002008006b911f668804008015d700274880060803cf1006d2c8018080022d00bed4800608004e1012960801a08069d300440c80b2be86480006080006d52e27c8006080044303363080a416485800f4080201b00af8083cc08003e5136578804a08008c3001b5c806a028c8000d201a00400f803e1f40246080aa57005320800a08000ad641784802008001df05356480529178680090589ed8002c062a5000b2080002b0a2bac80443b4be400840800e59013574801601cad00008080058f074cc0807808213a3000230803008006c5352d508004662fb8002a0805fc5021774805a08001011682a082a215bd4c064c,
  0x8044fb007b9c8104080385705a6ec80464fa7a800381f43680052080007f170ebc8014c8542401420800527011c58802a08173e300017480440892d710000f4806c037ab4003a080010134a4c0805008001d30db5208154080187f07bbe883724173b4002c627db4002408003f500940c803408044bd01bccc804e08006b91ebc70802c064658001cbb8120001a52a2540048080014b053aac800a022f3800f2038c1400120ad9800322019f2c015e080016f072980801001e3600014af4fa8001009d668006c680ac001521c861c010c08001f30fe01c823c08003f1025d8c804e3207b0002228ee940042055068006804eff800280800abd04d388801a0805567002444800a08018eb02304080200800097170c00804608004070a413c8002d95fb0009608023d502e8bc81eac0ba30002052fed000dc0800e7d0f1b488038,
  0x801039004f4880060335540016080109d018750800c08093c70010c8808c0814ce7000f208030197fc0002e080042d1afab48014300164000a7a6da8000c01b7b0006608010510016d4801a087a13d0000b080dc080038b00661880060803fd3000edc806c0802e0303075c80141fed64011e8853f0015e0807f3d0003f48144080069d49369c822e055af000f40821b3900046880d8b59de800500817177000208800408000a71bd89080061d2e3c000c2ed8a4007e080044502c8b0802a0dd964000e0810489003e20801e08002f99acf8480d608017e1003cd880544caf70000606acec0354080025f0e856c80fe08002cf04e56080121f70b4002408049e704514c807839be7c0072080e1ef0012e0817e08074b900dfa4815208000fb0a010080160809a910003e48024b44bb40062080006d08000d304967900720815b47000b5c808a08007cf820ff0805a50b0f4002208003df012b58804e,
  0x8018b31a43fc802a05d16800b008012b3002ee8801e08a2bbf00001c800c04e46c0022080003d080018d040591007208008e9025764805c027c040028080017f3b57048032077ba00004080201d0114788054080062f010b90804a10000290fab1c803a08004090063d88020391a78008203309c000605a108005604e71c001008000f1013d1c80140801f75000884809408003a102724c80e60805a6702ec1080041a9658007808001b1008628804801a7d80428076b5800660bccb4001cabf4bc000c08064c90004ec80667d0e50006e02764c003a08001f70ad52080021236ec00829cedd8000808034af0623188022080109306042c80e60aed531000008801e06d5a4004e2641a003780803637064910807c080160f00841880242d7ad0006c16cdb8002a3705b400c808389dd0002e4808208000efc1ed5081daa5690c01b805ec3c01c2,
  0x97b2440022080580d00a74080202b0180002e6e733c000e13f95800c408000bf080010d01428100124f3a4c029a08001c100ce58802c32d8b0000c02582800300507e80004080064d0026108002072004006008002dd09f84480040a164c00540800ffd0f9864802c08000f108007130111f502d6043c4803a60800b8d014e5c80260800ddb0085c0805e88b9e40024080036d004344803627621000141c920800c42a1b6000a4080c8a1001ca8805e080334100bd6c8048b5a7fc000e088e4c50000d0806008004fd0124d0801e080d5c70043e480041545fc004e47f91000b60800d5512ca9c804c08014a1095c7c80cc0804531000804804a01bf200046080273501c1dc80140839769000044806a0800059080013da536a9023026142804f0080108500ec58800c08002cf0d50c0801eb219340002080179f1c5c8080d8080462703a310805208b4ac001e08108110002d0805a,
  0x802cff00d13480602082e400442fcdc400d608020a104fc80820a6ace84017a0fb6e802b20804165004674801e08006fd071448800650ce5c005c080d54900049c805a0800175046820801802c7d0005e08016e5028b24800e0816b1f002ed880420808735002a5c80240ba8bc00040801aad001a1c80500fd97c001e7193d8007c5f4630033608004450a84d4808694c948000626c4bc00ae0802275002230802803a6800020080163d0049c080780808153002d50802a0941fc002417683c002808048a1000e048078080348b000c0c80140375bc00360f5420000c080078b001df8805408546950000e080280850a4700009080482f10c000a408006470031b8800408001f701ca108050080010d016e7080fc081484f001798804014c77800327708cc024a0802b6f0045608122a7d33401927e1f28009404eb1000200219b00006,
  0x30b0f8005a8fb12c003c0815bab002dc48034080018519aa3c803e4157d8001008287570000d8800c080d8670003c080988e3e5000160807f43009a1480ba080bd4f00069080d4080a745000c8880160803ec9002d0c80180801d751400948024080a3db006f3c801833d5fc003c0f4a34000208001a508001c90692a9005e0800aab004e54803c08dc3c0008064cac004ea6f5680054963ad00040093ab00156cc05c40102080624b00d2c08476c4183c01c610b438000e08e476f0000748004080026900c9248038090f60700001c80040800305316df4801e08029c30411f080320800a930031fc8064033264007402bec4001608047c3000690800c08002bd061428801e080288100101480380801b31017f24802a08002cf107a988046080010d2f95a480620be7d800d86e5da800180801b41000bd8800a06c99c003808017ff002fec803608003fd6c8e58829a4c7c440028,
  0x8008719488a48022080014b0b16d880060a6dac001a08000b308003290a467900040800de700a590802c08c027b000098800408002dd00f150801e02e1640014aa087c003a08000471d0da880780800c9d0c4ab8800e08116f3000134800acdf248002cbb6fa0001612de3c00660800c9500358880e40800af3024ea08020095c6000160800d210368048072ac3ad003ae02abac004804d3c4039608005ab1dac18817037a678000a03fa2c00140c35e40070606f6c00860801ff307df9080180802e9d0089c0800a0801a21001d7c800e0800c730032b0803c01e478002a08006a30e5c3c8012d401a0001211213c000c0802acd000a6c800a080250100117080060823b490000e4802c080260f000aac805808001cd28c29c81103447ec000a08e91f7000018802a080016108002f90538d5001a081dfed000280800a08017331c500c8012080d7bd003348805c55ef10004e42e8940636,
  0x802a25001738803c0fbf30001c187ba80054080010708001b703c45100fe05395c00160802635000f78801e080217d01e3fc8018080ab0b000a4480809390ac002408371530000ac824601ddf8000c077c5000128eb91c0034046b9c011a0807105003870809c527088005c08067ab002f00800609e2cc01424d2bf0000c0802719003fa880480ae438013408009553c9860820a080093534260480781d09e400100802ce306c3cc80180800251153b7c810e08039ef000c9080240245b80008556c280016080ff0d001cd480127fdef80024080013707d700808602cee4002203c8d0003c0800ae70e03b8802008170bf00062880640801a891708b0805a08a078900006c80ae04b8a00048483e1000080829677000380806608008dd003a0c822e08010c900f1d882dc4f07e00102080137b03476c823e0800989022c2080bc08038dd006838805a082446300035c80cc,
  0x80044302a100805405d7a8000a40d6dc0036080033d00487880300803d1f0012488008db2a38002407646000400800a970056a080e00800b03003e20800a08084110024b48032023ae8001c08b29000180fea000122080075705f78c8042080bee50002f880ee51f8ac011c01cb64004e377dc80018080553d0006c8809a08007d34859ac81a60ba298026408001af00b330804808002efabc28080280801237013d70803001eb1000486120c000144f06e8008201ac0401145e0524015802716c000a080275f01ce488032080250704267c805a08001eb242fb0813e8199d4001e0801af304a248802e039624001808124bd00063c80422614f8002a081b74b00030c808604df48004c080017f0386d0805408d3f9900001880740517c00142080f0470000fc8288080244100119480e6080245f00212081c092ece000026636f4002a,
  0x806bef00a220806008019ab018620801c0853f17000048810a2a80fc0004467664011408082f900a32c81f808000bf05b74c8002080254b0009d080100800617bfa9f08020081a5e70009508012a8055c000a08002c5334668803e0803eff00e35c800a080008908003a90c7cc9006e080480b0007cc80dc08ec99500006c83024aa5f000520ad114100000c812608007b50186c080ce0b42cc001008017f519b8c4800e085cd13000098802402eae000040816ec50001f880bc0354a000d808010030bbe50802408309410004488076080191b000a4480300814aa9000474803e136ee000d20a5fac001c0801ad71b47ac802c0245bc00240802a9d034c9c802802144400c606490801560800b230061bc86565056d00024254878004008024850009a881320802a730771cc8038080260b027b0c80240c943c00b2073b48001a4e4e3400222f55f00002080beb500026c801808049030006d4801e,
  0x81465100010c805219b09000681224e000401d8e60010a36f7e4001c080089f0183fc8008080585500cf1c80a84275a4005a082309500010081120d323c015c052fbc022e0803b53004e1880d4080ae9d0006e080040801acf000fd8804408098e3000250800a0800295d6f6d480b408089db010aac8030080013908003a901dc7d0044080c8db0001b4803c0831a7b0001fc8036052948005a01d6d400764b7e18002aced03c01405d2e9400de080189d000c38804ea0d03c005a0800f5b001c8881fe0800257017b04806c0800b2d0f922c802208208c90001b081dc0801025002008803c080d0ff001b8080700830c3d000360803c0801d09000888801e23fde4003c03999c00129d6890006608078250014ac8020084547b00007c8028082058b00060c801a1c78c0002829adb0003c08149a7000168804eb1dddc02be0839a000148a4fa802081367580044,
  0x800a8b0ee948800a0803335009774801a50d85000cc0801e25117c28802408007b506935080824d20bc004208030b90232f880720800061080033505d15d0044024134001c045f2400320800025853400801608031d5004494836802365c000a080a12f001110804a0826f8100012480060800fad54323080beb1ea240006080033b180fd88008080431f014c68801819c708004820ca28002850e2a800e06123b801c602febc015c080c0f1001af480720800029080002f0b4fc1400808035d5000770803c2b9988003408008a5005fd0803808014a100302081f609a515900000c824008003a13d9224803e08197c9000758805e080016f080028702fc7d0042080159b068808809e01a86c00360806265005390808e172f44002c38861c005e080038f2a7620806cb22ac8000807e41800a0080bc3300517880024e767c00c6080020916733881b00800313011be88118084a62f000078800c08000890318008056,
  0x8402f50001548048080c6a100203c801c08413c3000474804e08054c501c7588006b262e4001a0803d7b00098880ac08010e7163830805cd5e318001c0802e37000fc0803e12a604004c08059e302bf5c8044080159b004fdc80ba07ca90030642403400e20a152004524bebb4003c0862cdb000154801608005810052988024567bd0004808038d500b7c080c0080010f0800565019bc1005697637c002a080094d001cc0801c082b0c90003788014080051704046080220800e4b04952480240800e5d031eb4800208018c7023d7080120800e590026748064080de610036548036080e4310006a8803e23ecac00c417c67c00720800ab504b21080420806e1501a5a4804a0866a2d00006880a00801a210a2588803001dc8802a008006df004368800e1dd42400280802011037d7c802c5b71140088080024b009f3c80ba0800f67005f1080c608001f700bae4848608006110037c880208ad268005a2d5bac0006,
  0xa7640000260809bc50040948028039a5c00b608009851b95788028080036d00f67881dc0808f1d00e510817e085494700018c80120d53900054785c88002608000bf261734800c0939e5500001c80360802f0b003118801608001af106ddc80360800ed1018b4080420ba504002c1cdb3c001e15deb800240801cb7155c20804e08a96790000348060085084b00037c8022080bbed001d40807a08d4f2d00001480a22c174802dc1b9f10001013bff000188d1380006e0800293219a04809a0818f5900015080360800ec3007ee480e41d40fc016808000fb080013903807d000e080148d0111d082b60674dc00f208000bf0800727014501009a70f6ec000808004490fe99c802a0801169004838800a0defb4000e080e8a5000268809c08008691b64008178080366104b0f080f807c3a0008408015291d3dc8807299682c007c080392505928c814a080017f00e1a8801478f380002411d0580006,
  0x72809c0006081f97b000520821a271374001e020bb0002a0c2454000e638d400042081cf0f0006648072080060d2c1508803c2a7ca000180800a2122a0f0804809bce002f408000ad0bd8f880de0fea6403a808007eb022e148004080023b7d21dc804808000a70574748054080003505e0d4c00c036dbc0020080112d001364801008cbcfb000084803608000f1010128806c08000bf03d1d0806c02ad080042080075700570c8018424c5c000e0800665022d38803408001f300ac20808a47222400480801e2f0fb3ac80300800cb58f93f480d42b12240060080872f000f148018028f7c002297614000780804bcb0035d0803c080503f000978800c0f30c0000c080004f03f9d880140800067044e00800cd7285800220800377006ccc8042149be00006080709101e38480bc9a420c000a08001fdcda8f8805601b3ac005408080c90001e484a80804d4101737c8072,
  0x7905a4001c088404002a0800653279390805408005ad06a18880740802629000a00802a08ff92b00003480ee080c4c90004b080185549a0000808005cb11f650801245cd24002808002f9004ac4823c09f464015463a41c029cddf414010c84c264000e09d1d150000108016b7d83c00540800c9d650cdc802a0802cff000708804a0803f37022b7c800697c7c8015c08096a700adb080f00de4f0002e02454c00140c6ecc0010171a74001208001a5080040f00aa59000c080060701ac7080500800de7063470808428788800342800003c734c08030080510b00042080260691f400a20800373658550815601ad8c00420687e00502045d2c019208010f105b3f880180800da30131e880fe5f273c000a116088003c068ac0001a0b56ac002e01d6100036080017b04d2bc803c71cb8c0006144b40004208175e100288c8008,
  0xacf41c00140802e97000a54814208208c7000078819e080221b00ac2c801208079cf00880880500801ae3001588800608070ff00280c81688408ec007c080060716a73c803208061c9016040804e049ffc0004080047f113c3480140361e403fa0801777043c80800c0285d800320801c8b0078d48040aa70fc00146eef3400043e92ec011a07a460005a080030500a92c80d84d261402425f6458017e080059f8249ac8014080070901bd3c80160cb5f8009208004cd0d837c800c080189b00a03c800408019fd0366cc80080801efd0252dc80fc080107b005e0c815c0812839002f148136dcd988009828a8d801020800d1f001264801e080cf9b00906880107c2fa8003c075930001e502e0c006608009490370c88002080064d0488a48016394788000605652c00b408016e1022e0c80020805e850004408064080178d0626b8811608011270371a481ce1ae850008a,
  0x82218f000580801e0c058c000a7527f0000c080410b00aae880140800e1709a0d0803008030df0006508142251ff401a001d984011208232690000a88026080394d01e7ac801c08026c30634d480142e82cc001c08bbfab000024812608000e9311bf881b6080051700558c800813b6ac0018080a58b000acc80480b2054001e080064d05b700803c149d38001008089950073c881740801ca500dc8080029dcd84001c0801e130087cc801a27e3b0003c3a61f8004208001df01d0848012082adb7000a9080520f780c03c80808c5300320c80dc03990c00f0321d1400de080026b00b088801a17609c000c0a0f4c001e081230d000b2080100800301902640806e083be8d0004fc802808072e3010704800208214bb000190805408018b9004108803621641c00780805179008af4805a04fe58005e0803139057e1c8026080073704d9908066061dcc012008012af061db480d0,
  0x816669000554828808002b300b914800a080146b07c380800c080aec5000dc8801e5af234002402a45c0056081dea50012c8802e0804285004164800803a7cc00166c2fa0008c49ca7800dc047c7004fa08005511abbec80220d5f7800183492780062080135d18c9dc80120816a4100058080541f08b8004608016db00f3e4802a72235800121e7df401380800649005ae4827c083bbc0030080049d15171c8020390d3c001c034e9c0024083f3a10001ec805693d960000ca261a8002a084dbf9000034803cca0b1c013008009ad0044dc8002bd12f8001e0800059029414802a01f7c80136082726f0002ac80080802d07008854803a080010d0141a8800c6246c00026085407d00002c80361f7a28004c080e1c10005d08014080202d0c54f8805401b9200154082257700091884d4067650001408056f3020f488048080356f008368800c,
  0x80667300a29080360800175080032b03bf35006e01ac38010086f1d800680801a2300c118801608007610bdabc804a080063d00cae880220952b0700000c801e084108000204afb400420603b0000c0ad588001208002393b65b48022059d900006080015100cabc802a07ef30005008078fb002cf0803033559000f408058c101fb78804e0809c350003cc808ccfff64001e4a30c8017e0800a3d07fcbc80300a8f14b00000c804408013eb00422c805808030cb0004a480a208004430800577004381020c225568007e091e740046080052f03fa2081581716d00064227f2800fe0815589000404835241b0c80048192fa800261fea240040bd51e4000603096000380a2e6d7000010804003747000141133c8000a2b00a400060801997035418806ec14ee4001c080d7450059348032085790d0001d080780dfc40002e08032b700314480e0,
  0xeb5a0000c080a1350008c880160802fdd024d44801a0802593001658805808041e700dfc8800208000e5024a5480a801f984000c04c75c0018082494d00022c80240a9c7c003608063ef000298803a071fdc0116315178000408003d12418c0800801db9000100ab930001a3e6edc000a080157d007f388006086b8bb00012c80da08066070005f880ae080100f0014a483e4080205f00d49c80ea266e100058080448f004560800e04df8c00109b38a400148e0b3402700801723001034812008000250d4b6c802801d01c000c081ecb3000264804211d690005a1894bc00489fdac4000c0238ec000e0321980004bb6590001e0a6674003008198f5000294801e0675480104036fb0006c0a5709500000880160ba32400320804a8703e0a8800c2a25d0001608014d5003bf4801802b9a40032080010f027d708730,
  0x800167080017f06522d00b4080005352214480d8080bb910009fc810e14b0c800d8080147100c9188062080089f06274480fa2aa02000141206e8007e11540c005408023f903fd64800cd698a4001808c39c005a083138005e06810c008c080669500061c80487c804400160803d9d027ca8800808080150022888036080078d1632ec80240677b400d007302c0176080548f0014988042154c9c0048740c84003008113dd00085480220814801002b808098080c905004bb08076081bb5d000204801402e6ac00de080434f000680805e08004e1005bd481b0080890b0007bc8048300d74000c0886bfd000114801a08001bb26eb98806c080f547002bf0806a4e6b34006c08016f9002b2c829a080008b08000d30324f1010408038b70034d880a640625403120227b800140274700084370228001c349b30002008003590800443015791000608005ad0050e4807e022f780024,
  0x80025908003e500cf7500a20cd468002409362000540802cef0049b8801e34820c003a0801931009408806c0800a7bb1c6f08026083f90b00004c8048223904000408013eb0a8294819e0a7070003808000490be8a08064083247d0001c8816e080044500dd7c809e112540037c67e2880080722c080054067720000c080044902349880d85714a800540802ec3060fb0804022de50003e08018b3100cfc80dc0806317000564800cc394ec00262083e80040080366d004ba88032080224b0073fc81c2085aedb0000708004138588005a27b3f40002080010f0e7d108070080013703b370803259fb5400340923de10000248018ab3444003201b59000160c8ab4006e0801ca5009538800c4928b000640800d3d073c38805c205690001208099fb00072480424e21e800a008010f300cca880aab25d1c00520800b9b133e9080ae021f3c02ac,
  0x513e400062bac28004a0800b99041c8c809a080565f000d5080e0180000dd8157086780822cd30002208018080045d11dfb0802ea8b94c000cb46c0c001e06db00001808006a10062d080180807e550086a0807808009050032d0808caa1148006a08002a505cb7480b416ed8c007e08001a301f4a0804e06bf3400060f8a780038080017f050cf8801201ae4c000c08035770234ec805aa754180094080012500d5f0802a08010c104bfb480441ff42c00400803599002214803c08005e74251548030584c4c008c03d234004e3eaba8015615bf4403d808136f90000bc80360806d2b00608083fc3e26e800160802513028794801208015f7070188800ca046a0000e08069a300257c80400415d4000c080a001004d948048080280301c434801208003df05a618802a15f33c00ba080325d011cd0801a0842e5700004c801c7429ec008a08000830348f08002,
  0x800257008b34805a080016f00bda08016080051103aaac802a080024b079aa0801405f0980052082b0c10000fc8006197f58008a0802eeb002b2c801a0801da70056808028439bf0001808000173b2b008002269134003a0296280020080010d28dd6880701357c80084080db91001620809008005fb01b3c08056535a2400366551d8004c03bc70004e1f3c140014024674004608009f7028ec0800cb9686800f8601b08016008145c7001758876a08317c5000094803a02b2f0004a4683ec001e0800359005720803a0801bd1036dd48026089c2e70000a0806c08006d3004bf880d80813b1f0014d88060023ac800180806e330026088012064a5c001c08053870003848008100000d08000c14ca4c50004036c6c000c84c8f400a8143e5c001207e3d8004408329e30009a0800a18a76400240801b6500e3f4800e139148009a08008053108cc8048,
  0x1f320005a0c42cc0008081ebcb00083c804c25cf8c001e08004092c4a088050043a18002e080058f2631cc801405e7d4004608024c50132d880320b456c003a08010a5516780802008001070686c08006081ffcf00058c80220800199018270802414bc9800620800dff0062448118026dfc01042dabc4006a01ff38003808022bd007dc8800c08003052d97d08592082818900015c80d8080013300c4d480b008008057a9504801c08017bf01bbdc80141bb34400240800b93002f54808208004cd00333080140fe6a8005a0810cff00056c80280800ac11109ac804208007e1007bc0804a0d129c002208a5b8000c08000e9024810803032fc7000600837c9d000210800808184c7001160805a0804c0d00272c800a080026508002f900cc19000c082de170000c080920cb2dc00a826aed40700080166d01b51c80360800bdd0026a08038a80bb0001808020ed0050c0802e0421440008,
  0x2e7b2c0044080683b00ae74808e09037800661d63dc003808001a304072c80160800dff001260803e089e0c001c098954700000c80140825f91000ed480100cfce4000e664198001c0800dbd04be1080720860d4b00006c801e080013308002a5033e7100720259bc000606f780007808011050015f080ba080144d11f6348192080a00d0085c881227d0f84028208001ebb61b90824a08000430651e4800c08000a7022d6480320800b8d006620801611af84001a08004c1077ec0801e080bacb00042480300802b6d00e9ec8192040880000450f8680006080166900369c807a080074f107ac880a808008c3127e38805a08107770056cc801c0800175031824801e0800c6d00a80080180800b0304cbf0803208006c50eb43c8028080035b04b27c80c8061b74021ca4cd1c0208080979300096c80a2080017b01d40080560802bfd0a42f48160030fe401a4080080f00aee4811008057af0006c48024080d6d900215c8022,
  0x8017ff001cc482d00809c4d0053cc801620000076046c880a808015c53177a88014037ed00184276ca8011c311a7000224df424003cab1df4002a756a20008a08000e50729e4801a567ab800940800259030ff0800808002dd00e7e080ac83c898001e08008adce202c8062094b8800345d0420008adafa8400480802c4100162c806008008530605dc80660804e19000a5080b4080026500c46880500939b80054083fa0100008080361d6aec00a2080004908000b50ec3b100c6081480f001484800a082150f00009080c2034c7c0030124814007005865c030805014c0066561e900540bc7ad0001e0800455019844800a1aed400030080001d0800043718ce100620a61bc000a0800bb9041208803c6b02b0003cbb78f8003e08000a701a23c801608019cf007b90806201ba64003408006d932e65c8024080075103951c803c0809743004704800c,
  0x20df2800300862ddf00008880f008ad67500005880240acff00060ad7230003404e558003c3ce8500050080006108001192478d101f208009e302a9f480f00a26ef500001481cebde2d0026408016c3008a58812c0802f05006f50801e05e8f4006a08000c108001190aeba1000c0800d21001cc8801a10ea94003408036530007bc80e410fd7c002002a6ac0076080010d17c3b880c808010a5001348800a4ed05c000c11925c002a2bc518002408b82f1000060801a396eb4003a08000470800167060d0900ec080bcff000560801602df3c00bc08006a308ceb4805405497c00640ab54c02cc080730d000284818a0800fd1015de080ba03b8a40014080032b080075100727d001e01e0980010052ea8006e08fc44002208002f90164e8801403c16000169424ec00a2080025708003cb00bbb100841a27e8001a02d1f40046be4178000e08f03fb00002c806c,
  0x11da2c000808be47100001c80a80800985036b8c802236ea18003c08008332702a0801208003377e4fbc80de0801837202500810ea23a2c024e81221800b40801e6d00806082260803455004be480540801e3d002de4815003c00c006c124674003208038cf00a7b08030080028700a2d0807808014e7004c40804e28cb1c005e3a7718004208003df0166ec8006080062300d398806e08d2abb00001c80060d97b0003608015650252648018038524003c088512100003480788b3a8400043b2cec004e2d7a5800026ad17c0196080c39d000198810e08027c50d707c843a08001a501925880a047452801980d45680066254bbc000c036aa4000818469c003c08001c9009664802a039a78000c0800aed0046c08076170d0c004808050a10296348008080224f002c14808e06334800562423cc001606a5c00006020a9c003e,
  0xa0d8802421252b40046080003d0459488026080d67b00423480780800b93010e448090671b7c00100381240068084635b000094800c080451103d0b481500800edb159c1c80cc0800eed416f5c804c0ba8c4010468dd3c0102037328002e3b997c00300800bb701530c800c02241c00180805ae50002f480b4b032bc003c0802ed30009cc80320ba170008802df6000ea0804fdb0003e480980800c25002a1c82341414ac014a0800097028ae080a8022370008e14955c0060080009d07667480b60806989001088804c080015d024e70800c781518000c08038b7039180802a0785c40044080006705281cc08e0e83080080bdc5a802c4de170000c017f1800024278f7800645c0550001817f7c000445347880004080228500a950805a,
]

theorem S0 : RSFrame.seg 52999797000000 52999797998152 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110514104500454144545510455044114505514045154145441555550054515104105555141155105155055555115505545114555555154455544555154555145154555555555545555155145145515155555555155555555545545555555155155155545545155545555555555545155155545555045555505555555555155545555155555555155555551545555555555155515545555545555555555555555555545555555545155555550545555555155155155555515545555455105555555555545545455555555155545515155155555555555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999796991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52999797000000 52999798000000 52999797998152 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110514104500454144545510455044114505514045154145441555550054515104105555141155105155055555115505545114555555154455544555154555145154555555555545555155145145515155555555155555555545545555555155155155545545155545555555555545155155545555045555505555555555155545555155555555155555551545555555555155515545555545555555555555555555545555555545155555550545555555155155155555515545555455105555555555545545455555555155545515155155555555555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999797 * 1000000 ≤ n → n < 52999798 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999797000000 52999796991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999797 <= b) (hhi : b < 52999798) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999797 52999798 RSData.cov b hb hlo hhi
