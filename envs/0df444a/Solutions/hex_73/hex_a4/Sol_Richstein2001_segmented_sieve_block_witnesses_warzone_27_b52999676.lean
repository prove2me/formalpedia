-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999676
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:01.861806+00:00
-- url     : https://prove2.me/submissions/506028c0-03da-4031-9a52-f7f8f97a2e34

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999676. Every even n in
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
  0xade0b400660806fd70119c080040d7e98002461e1b000aa12a76c002205ffb801be080032903421c800a080016f033b88801a0b741c000407ac94000808009251986a48066070070000a080038b2382248024024b1c0098080095f002d4c8060080226700104c80f4329afc002a044fb800b408037450132c0804208000ef06255c80a436adcc0366544bb80346093da4006222b84800046a3c50004208005ab014a3c807a213a5800280c31f801342c6320001e0800be108366c802805175c00080801273034744805a095a6f9000010801e08268610000d4800c01a0cc001c207174001e08009550189a8802410000356bafc0804408015cd054ba8806408006fd1184d0802008008330271108010080031ddd8650800e08003e511cc248036083b5d90004b880160800ab5001644800208002e3008768800a08012470c73748042081bff70002409624,
  0x1ba84000608499870000508004019ff8004e59574c00060872793000060809803e53000dc08006cd0cfbe880e0788de800d62ed7e4001a08001e70800265008cf9000408004190061b0800e2ef88c00760827a9900007880900f7158008c086590007c201cd8025a080684d000dac80280fe934004e08001cf0800293026539012601c95c000808000ad0741bc818a08003f119c42881ee4b3574000c022ccc0052080146f1395f080500801a8919a63080b465dbf8001c839cd0001808008210057c080260ce614001e09c26b5000008811a08004b1017a6480b2080295d002fa080420800d130019bc802008568af000334802804a22c00620803379003de880700802033002418819a08001010593bc84d80485940014080283f02c6148028080be8d00012c801ecaa2b0002603e98c00280846e2b00011480d26c8bb00032080048100af84802a08ff16f0000288066,
  0x2d9178000a080bf330008ac809008058ff00167480260801d210177b8801001fea800240800427015d80800620ca9c00360809085001758803245020c003a2d38d000980820a6500010081f00800469019aa080ea080016708004c701662d05f6080fb93000fa080780806cfd002f308034033678002408001df00abc0802a13cc5c0078042324002a0800ec300e7d880240734a0000c30e9b800020807b9b011adc801e0b3408005a080205f0a3bac80c00801c4b000e14801808024bb0071bc8040044f04006008004d50eeb3c811a081002d0000f0803608053ef01b5ac806060ad4c004e08000b5035028803e081230b0000dc8012080008906a35881000805f47003b58807409592001020800b6f06fd3c81ae080013d19a70082c608ab25f0000d482760804d83008a5881500808cc5009d88802e080044f02b9bc80500801ab91d836480280800257006cfc80a8810654000608443ff0000c080126e628c0020,
  0xb997c00245490fc00180801727026394803c34683c0062023e4000fc0ce078004c0804be3002490815e08005651f070c81b6a3b72800be08003c7076794801e01d250026c0800e8f0214d880a00804e5f03aff8801e0801f910045e4806e0800305009ee080c4080041ba80fa8802c08215f3000c40802a36590c0036080260b0636808030084a60001c080041902c8f880da08768d90000ac80ae08032cf0686f880280800509100c38801a030a6c00700e2eb4001804443c005a082c93b0000908062080374f07840c80a6171780002008016af0e09c080a0080024100a500829608002bd00a5ec85620801645041550800837f9000028080087101ebd08014030e98006a0830bf900009c804a235ba0007e0801549001b4c800408008dd0060b4802a087eefb000168809008004e1009d38811c0805917012ad0803c080006d14d80880181176980010b45aa8000e08056d500034c8012,
  0x80058f007c1c800c0800ffb1d612c80220800335073f208018392fd000020802615014a648018080c5db0016dc80dc06473400564c41b8007008004c106331880d87b92b80344080015bd81ac08030475820006a0801a690016a4806e95e2b00036c5b9f40030080810500be3c8004080289f00060c801a080d603001bf880480802f27039da880dc74fe20036c074c28004a0dd29c006c3976b40012b17d3800060970e400180e696c000a03016800560808bd90118fc803ac8e4b8004405cf80002207a2bc0030093b883000024809e0795e0000a082e24700012c800c05289c014c7d79d4023802ed1c01c424c54400dc080112d002ba4826608001bb0140e0800408005ab233478801a0802047000a9c81ec70d35c002a0801d4b00b8a880581f4d4800120822c2100036c805c080769f000244803604d9000046,
  0x85f1670000308060080073701221080b616222c01b6095cc800f40805c0f00def0800615a044000e0800fb5312e18800c0cf2f0003c07dd08004c08047e10021c0802c9272f80082081727900095480a82e3dac000c03c114003608003fb0070b0870e080035b00f5f4800e0801931007ee8806456a930002a0800595006dec80140800c0700157c802a0844f17000040800c1871180010080426104bf788018067f0800360800029bc7534802c08006490026cc80486c7cc400068663480030080016f00afd88048030818000a080130d243dbc802c01bfd401a8080098f03903c80ce1cb2500040081b347000090805c1a9ca800ae40f58c00b2080b41300aff8803201bcd40006263ff800900cbf38006c1a635000a029bad001f22b0a040050080319f00283480a60800053880740826a0801541000f24801e184050001a,
  0x2eabcc0052080268f000a50801e080002f08006a10787bd001201bed0002401ae38004e0800d0f00168c8014024f74000c200cbc000a0a09c80078081ce19000b28801e09a6a9b00000c809c0362f4000e47fca8001c080002912e40080261ed73c007c0a1e54500000c801e080170906078080440ddaf8002a080149f0d5dfc81540806a2b00a38c819e0802e6f009fc0802403ba48004e080118d38463c800201e5680006080033d0ddc0c8016080006508000a71dcee14006544074003e1d3ff8012c34bac000e808014b101b57084a6080c93700023c80066201b800345b3bf0001e0801855022a4c804808104f9001f8c800c080014b252c84801208008bf298398803e0818a2b0002cc80c6080029500896080d0c3bb80001408840e500002880180c51b800040f20a00002083d627000424800a080013d01a298806e0800425075f44803c0881afd000064803a08000291434c08018,
  0x203540006025018007e0b36840024080838f00062c80120801ec11778808028080013d01a01080606b0790006008433ab0002d08048080040f37fda08062074fa401b6080145900aab080e8080340105f820858a0803b23005614809a080006b02da6881c401bf5000280378000008080050b03763080340801b830050e88018080ed37000af8800c863940001409477800ae14fa4c002408040db0003ac80040801bc51906d4801e1b0ff0005408007e1062358801e08237e5000444803e080e593001130802a02a1c4014808007cf06a98c80082b153c0022083e4c50000d8801e08000f108001eb1b645d008c0806fe300032c800c0f0454005808009f7004ee480080801a2101403c801608051c1000e40800204ce440004335db40002080178d0013108064080c173000348800c03573000124d5ddc008a4074180464080033b005e3084a408000110e4458805e56685c002c,
  0x59478800a8087c14d000028800a080094f002274800c0804adb00143480920a56280052c2aa7401ce080c3bf0004c8815e083f66b0001b4801e0a3af6b00001080600803e77000dd083fc081a4b30003b880e2082f6150001bc80ec08cdac00ea08017c900cc58803a1559ac005c08cb37100004c802860af14000e08003f50792d0805e081bc77000984803c080031308006bb006d2d001a193268000a1d08d4001a0906400006081f691000154800c0800209264a4c801c080164f00120c8036090cd8004e0800e5d00dd34803008017b901f02c8108080041b02ab1c81e0080043f02eb2486f20801051007268800a11787c0012150bd000b40f82c800300eb7e8002a136dac00020358d0000cc17d58004c080016f08002650288c1002c3095c8003a0818e210002f4805608133bd003128800a08127330003e4806e080cdc10026688024022af0001e1832cc0022081e1cd000630800e,
  0x8011e70467d4805a0810be50037708036080210d003de4800a0fd170001a0803be30034048066080245f001810804608000d30335f480260802d1d000d288034080481303b970800e0ac3e4001c36b37c0042086508017c8fa08000061f63fc002e080003d12928880980802eb100051880de5d931c0018c0f58c0034082ef970000b480120801613001050801a118ebc0088020ea4006608019310016e08044080066500f6b8803603ef74002208091330088c88090119fe803cc080524302c4908026590e1c00940800f53469c2c803c0803d33056b44800e0803e6500072880e208019932216f48020080021d006d6c80121ac8400012080288100cfdc80f0028c9c00602509e402920805171000cd880840816a7500033080ce08000e302f6fc804606fb58003e85157c00100800cf7001674800c08001c100d50c8008080766f000b6c805237974000080eff300054,
  0x49b4b000c008013f3020df0817c0bdcb8001608009d900440480140be0a9b00000480160800ae7006dc880b40800e7d0023d0800e5a6724008208001b15fa9f085fa05f91c0164120194004e088508004e6bd67c004608009e3002a3080020800bb9034dcc800a0803a1f045438804809e5281000018800611bc1400360a0470003808002d70800373008981001808000650ffad080e2080035b14dc3c804a18ba38004c08c0a00026317bac000c085f1bb00006480160281100008080028d012d408018080055701f570803631835c00701110fc000e0d7ba800646dd220004408010af00b0f8808808035ef01b5e8802001a2e8008a0828fb70000a4808e01dbc8000208000b50321c480480735d4003a0510f001c80807597000fc080200800b11020f80859a08b44c3000094805e213b7000322b405c00280800af300399c8060080263f00cd74802c,
  0x304a8000220758c40006083d3cd0002d0804e08002ef28de8c8014082a94d00005c80843af73c01300a8ca4100000c80ec08015f71d1adc803402bb3c0002081188d0010c080967c25e400ae9d66280018220208004661e33c00300800e8f051fcc800e02bd00005a1bacb4007285c828026e0800c8900ec7c814a100006d20bf98802008040a90017f880f6ab5dbc000408004d5032964801e0806e8100028880260800b890292fc802a086578b000188801012448800242ab88000f0082afaf0000608140088602700002081200866c8500016080f008003479b4e0082640804c07015958802e080004908001b10945850030080028101875c8006080137b000b708038364c0003ea0f71b4001c08004490ddd24800e0426c800401e3cd800b44235d00024080064106bb388036080089f01272c8020080850900eefc801208047c30326a8801008070510178f8804a07b8fc000a,
  0x21378005c13d500000651584c000c0222ac000a080051b0125b88020173ac80010039be8006c100001d48951080ba10695c007e081170d001860802c2c4488000408000c5016140801e3f2754000c130e84001e08055e7008f70802c08037f702aea880a608033a1007314821c0a2c9c074c080013708002590770cd004c099692500000c8026b0f918001210eb540030085493100007c800a156240002a08041ab055104806e080015d0800251070c11000cb29048001c27ccc0000818c470001807ac80004c0cae48003228609400040802b13000d8c802a020fe8000e0315d400a27f22680016080d873001ecc803c0800233080028700816d002607d168012008036bb016dd88082080107b00917480ba0800cf700a5608210327600018c359ec800680805fd5022c2880d23ea76c0124021a2c0038bd2b1c001e,
  0x80141b000e30803ac0b16c002a4a3cb80008080010d971b88c08815d578003201e494001809f79c00465e8348000c080e8db0017108044b2ba280066080949700f4e480060800a390181f0803cabe9d8005806250800480edeb8013808059890033a8866008015f7000dc8809e0801b7f0061f4800c42dbd4004608002f90b1138810e2f8fa4001a05f43800a0080015dd14228802a0801d3900d4c480da02bed0001808004070aef20801808529f70001f08042082e73500013c801801bb9c0016080004308001190478b1000213ab7c0012080015104788880284eaf980014188030003602365c00428adf4000040800e95003468803608462a10001148230089d9c300007c80be08665630001b0804a080080f3dfdfc851690c19001000800067032eb08018080006d048d80807e08002e7080033b02b5fd000e0800d0109e01880060800119025184802a081b5f90000888028,
  0x8003d104edb8805e028fec0042dbd1e8005403111000780800b8d008be0801808002830800427020e51003608147830000cc8030790af400080800d1f01df0c80ca08006f107e900804808000df0617d0804e165594000c08000ad06e81480128636e8001208a9717000024800e08003a111fa28800aad7a2c000277dec000400803be1062dc0802a080676f00828c80200800fef08254c80100801da7090924803207f0b80040a6702800740800be90094408010142020002408002e300e718806217f89400220806c59007fb0801a080064901067c80820802777000f18803612b724005a47f9b800c0022bd800308fdfa800b4073110004e1a124c006e0800c2500b15881660775bc05ae0821277000290800a0e811c0062035f98000c0800ec30cbce080661090cc002e080e903000438804e3f05640092129cf8005a090f34b000044814a,
  0x8001670e84cc8018080eb81000cc48012080169f016d60804619d63400de0801c73035da8802c08046d5000bc0801008004090760e080300800b990348c0805a082250500011480f6080039760b520818c1c75080044080f58d000880804c15274806c808313750008a8803a04791c000808015910017848018226e0400060800821001ce88004080f6eb006330800808000bfbff080801c3b1348000e2cfc6c002208011050049688014089d400016123fcc002a08005291644c08014126ec800120256ac000c080160f02dc7c804c094964500000c80202febbc013e035978006608003b300e614804e746fe000220872e3300002480420c0ca8007a13bd8400044020e4008a08b1407000018806c080010d06cb10800e09722c002e0810d81000528804848bc5800260805e8500097480400a2d44016401bbd4028208045d903e0b084025c096c002a,
  0xa9fe805860800551096da4805a097008003c08002870b6610800c080045d00dbd88012b39ab4005a080112d064380804208fc719000024804221f5e8000c08013870031e080021c4be4001835e3e4001638130000120d671c0002b15be800840802b6d0015b080940802359015c48800808023f90033388060034b88004c054240000208002b300c4dc801c088d1e500003c802c061f3c002e08000470374108008081c30d000340802e0800053080018504263d0008080370100d8d480c6080118d01a8d8804e0f74ec000aa8b4a8008c080033b056380801e0455bc00540800a6f0b31ec829a080585b00768885e208044bd01a03c802224e160003e080e183001004805e08000df090d3880720823aad000c9c8020092ab19000014800408015b5000f2480300bc6dc003c1a1534000602383800200801fe7001888805408100610001d080400800511023c70800608005650529bc8038,
  0x8002830900b480ce080007f11ef7881e42d15c000d878cf90014a499df4003859a934006c080083303bda4803608754a3000038800a0ca614002009d032d00001c81000800b3f004e84807a0803cbf0233808136080088302cae4808a07620000145ccfd800de08006cd15c86c809608000a31c37908006042d7c0036081ac1d001778800c3f7e2000a80a44b0006a080813100060c817408007130043bc82fa69ace0001e08059e302a21c802008028db00301c807c108684000c080157d0134ac80140369ac00ae0829c47000530801208058ff000bec806c086fdeb000104801208003fd2e1a708034169e78005c2791f0000c0803c4f000568801e08278cf0000bc80b28f7318008a08000ad038f04802a080a64b0027f080200819acf0008b0801e31769c00dc086616d00005480bc080314b000484800c08022f70578cc811208589c9000048800e01d6bc006a0802b3301d0b88038,
  0xba29f40060080d42f00630c805a08021dd01bf0081a673da5c00dc0807859002274852a57e588001c08069c100249080140807b3b0050788054080010108001330442610010080003b072d80800c08000b5030c188020b8401800240bb3a0004e0800e2100151480405d4a7c012c08002871c7fac801e028e90002008a650000a081381d0002dc80143f3d7c005403dc7c005408042230056ec80243e0c140046080025102e4d0804a01c1b4004e08007452bb1a0805402cba8019623e4340260080158f054224820276d448001a024e6c00360ac4fa10000088048081a6ff000fb88006022aec005e0d0290001a023adc005e0800515062460806c080315d02bde88042204f3c01380801f49000c6c801e020d780030080008b35ff28807a341e1c006c0800655006f4c801008004cf2107bc804a4d56a8005405d77000ac08308ad00031880ea,
  0x7f45000222a6dbc00500826a7900009480460800a491080c0802060d10000f060b26002986a04700176080036d09963481ba081bfd1000690815299a0c4003c2e83a4003c028a2c0010080727f006a7480720871a0b0000a8812c08009a3002be080380803a6d03e590805a32a03400121a4b38009402e77000f208006fd58d63c80a60807e2b000900803c0800bcb4d1e88801e080718300114c8018a98b6400660800923055770806c08025070078188020243fc80006082b1a500026c800a05e128007a08006fb14db3c815c08299c05260439200042295f5c002c080052706abac805e09a3087000018806205dfac002a080a1a50008f0804601e9cc00202800ac000a08013490142b080140ab6c800820800139037d4c803009ae7bf00000c80740aef640042ae8f4801a214d36c00c0082d0f7000204800e3e16080022,
  0x801087010f20801811b830000228134400222ae6e8003c4b54f00002090434002208065530141a8801a0498040012080cd5b003590803408003f568062880a402b2200006080063d006784801608120770007688006081518d0001448042080224f03df988012191e74002a03096000f006fd80007e02682c0030021abc0038080240b0f3d24801c2bb06c00061b1ef0001409bd58005a080220900473c806412e8ec00064fc740000814ffb0004e4e5fd4004608005ab0318a8811a080e00300039c807401f354018a08004cd13aec8822208113ad00018c8192183d50003c08000e308004bd0130390054cd029001d40894a8005a0800e59002d5480020932b33000010803008368ed0005908010080064133b9d0800665495400622efbe0003089f4400048545b700006081f30300007c80600f1d14005a,
  0x644828007e080075117fb9480f674cb60005e080017b11daa48030080158f000fe4801e0800bcf004638809608005090800529004945000808038c50037dc801608086a5002d60804808005c9013c50801e08361ed000114803608181f90000a881920815eb7000e4c8590080f499001f0c80ae08027a70035f880540837a6f0001a0805a1e899c000a0641e8000c08045a30051c08012080021d00696c80320800089208288803a083bf5300012c80480805761000d74800c0800859029cf480320801073002948801c08006a100840080060803fcd009b4c803c085fb0300018c801a0801639035018800a01e23401142b500c006e7b0a7000400470d0001ad84b04000a08009c71cebe880321942cc000a04a790001408012b5004628802a0800a3d309a2481c20801ab9058b708576080d415002e548054080014b075b2c80b20920de1000048803c3f648000020801475044c84804c01dc7c0050080035f0045ec80940800713c6291c801e,
  0x3f804002c12e6bc00100807a110002948012080015d7be2c8811c0800f9500173080066b9dac000665e3d8004608004ff2f19b480140ce30fd00000481024d20a002400bdfa0002428c348004208003c7031ed480040801c9900d74c80bc0f49dc000c1ed95400582aa3bc00300800a491e9e3480780801b7f0f1e3c801e080497301ab808048080061f01d250800808000ef1208e081540826a3d000078803c194c40012e432cec01480279fc020608001af080025702f7090006083740900004c807c0860e8f00027c8038737f0c002208008a5460dd080180800aa90bb1a080080809a75006130805208004c108841c804e081fd410000f080680840e1d00004080f4081058f002538809c01cfe0008608155fb000274825e080753d0002c882a608021c1005da480120800bc301254880220268140080080044f016784801232e100006475dfc800140800dcd006c70809a08637e70000cc804a,
  0x8001bb20448c80a4082c1350004e4805e0b92b00066080061f1db26c80f0080004308006fb05e435015c0368340032080c6a1000278801003b41800f801c028001e08017b9000afc80480824c79000b9c81a201c308014a7d9bbc001a080386f001480809c29b538022e8e651c012c0605e4003a080008b08000fb1d8261000e05423c004e614a58008e080194900656480bc080c27b00025481d84fadfc0018082380f000264803209a81000cc0800c9d004558800a09877a100000c803e05ad5800040800fd3001f20802a100001d69459c80125b03c80006088d64003204bf58001001ebb8000e3b7fbc03880807991001a1c82d60800119023b808006178cd4000811527c000c080cb99008d7c800402544c000e1888b8002e08000e32698bc813e93fc9003a23acddc0032083a3ff000158804e0800065416c0c803008006fb0292648034,
  0xa5d5e400560800d8b139748805408002870184f080060452e4003c08868510000d48058d54ee4007408011c300c3d48078080df370011748078089372d000074803c3893bc0040035544001a0804bd9004c78800c08004eb3cdd908084080152500189880285e7358006c08c46000b61401ec003a535980006225889c002a0d7ca8001802ca9800060804165004c7c8036022fc0001c17bcc800aa08021d7001204800cb3227c0036b34d30002a372134003a080039701d3288048053c2801a661b2cc00666c2ec000ee2521bc003e0800989002548801c0803f6500e91080b0484c3003e808029a700468080fc080156704abc8802c08f8cd5000010801e4cfef4007c06fe7c008c2d84c4002a08000f1040010804e1d54e4004608082f9011bc880069194f400260807a4b0147b0809c0804dfb006da88052,
  0x31ec0000c0800e5d00af988060080008b080011b1cb16900380800fd30030c8806c7afae000c0066f20000408837770000d880200802ff5008228801c080293f0253e08036080146f004b6c8060326b5c00ae08000470ab8e8808a0800ffd03186c80140808843011044802208034e1003e28800608a636300003c802a100002933301880aa2f4cec00160800577050ad880a81888f800f82fbb3805ee08204970000d4811a0803a630207388022081aeab000ef480aa08003c79495b0807c03448800320f4ba400600800ef90016848046271548003208023f908a07c800a080058100a290803c8c7c1800080800b992315d8801608036350004a4803001a51400061b8f70001e0800c83015954802008000c7080014b013f250028086ff8f0001a4803007c94400500802c9f04cb748018189ab4001008001b10090b4803608443d70000d880120809b450007bc83180800679ce3c6483ae66ea7801aa080033d0c0c9c8030,
  0x84155d00053c80a20803d7500ac70801c1de188002a5f44ec004e0800c89003138800215068c004e0813bb30001b8804603a8540026397f70005408346eb0001288088080f21d0001c880020807b35001aa4801c27924c01d608002cf2e6510841202ab34027e024e900046395b2c000e080069d09de988012080a10b00337c8004080031300d4ac80060800493531c908030081a8090017d0800e49bbe4004608039dd00cf78802408006539ee74080f60e6bd40026080094f0057e8800a0daba4000c0846b790003248006080033708004b100f6910012217c74000e080074f0bafb080240800b9b25f208800452c1400056080722f00ab148004080080f4bcd2c807a0803a13014eb8805803a93800d4080040f4318c08594080241901d07881f212b024002a0800c070015a08016080213500e7fc8068036bd4000a100006158ee1080240800c1108b3c8800e08015910058c4800a062448000c,
  0x2d826800380801a3f01a828807202887401842c4f0c0302080070900f488800408115e7002fa080725ff994003214f8a800040833d0f0001b0809cb8c81800500809c9d000268803608000df0102948012085cb01000028804008017bf0177488096080d321001104800608004630249f084a0080038b01cc7080240800e4b09cbf880460800c610104dc80128fca48000c0800d550023a0802008014590022a0800c0aff4800361a7d1c029a024808003003393800462c970c004e080018d19c620802685d3fc00280a3166b00000c8036094e685000018807e09822c00180819bbf00027c81dc080115f0d9dd4801e6cd358001817ff08001206c0ac00304d2ec4002a08016690023f080580800abd03b580802a0c0bac064e08001bb31929080183a2420001e0d9f14002008020ef0011e480a208003050251608010335e800006080184300177c80b0,
  0x805bb10069c0802c5e4a280006081a14700175480300802e2d01289c806c079d7405080a73f402520864ef50001b08048080024b02da2080060800c11004254804a5e75c0002e08002bd00756c803005de3400020802209030200806c3969c80034080008b080025f02454100261bf82400a22dc850009a15051c0176081066d002ab0800c08023c900417880280c2da800980807b710152d8808420def0005a080a80b00253c803a0800b570139088014025420002a213e2c002e137a9001e20800cfb03314c838408540cd00019482e2080063d0272e0800a080028108006d300c60d0068033efc000a495d3800540801e2b0024c08098080296900113080160802e190804b4801215234000300801a2300b160803c02a618002a149c7c006882ba0c00580d38b400020249b0005e0feeec005006f2e4008eb19a68002a046b9c001e,
  0xa67b7b00000c808a0800a9f0238f8806243ad8c00a008000a308000ad01c1c5035a080019108003fd021db1009c4e50880032087cfa500004c809a08005cb1def80805a080a40f00234c802cb1a4b4000c080013953b874802e237300002c467b18037e08014d5000f0480040872d8d000024801402b06c001008591400b6080010f0be2d0801808007d3008240809ca77448006408000290da340800c08000e3080065b0104e900240801c730215a080681b15d0001c080136d05bba8805c0801d710007a080600ec7e0002207d3c4002610f0900084226bc80024080af9900130080060805c1d025064806a0800edb0045608248852650016c0800167431ad880665791bc00146d7a0400fa080035937839081380e23e000bc0803a1f004808804e064b3400ca0800191080059300b1a9003e46f48400a6073a10001415c6c800280808f4500dd28801a568cb4001008002cf02fe2c8072,
  0x81ac690002ac802008000bf4634bc80700831a2d00096c8026a9b14001440800ac10018f8807e0302140216071db000187cb86000240bd568004609891c3000024804274f9280078080034711c71880480808ec700cd38807408017330aeb20809a080092bd3faac80627724c80004080032ba11ba08012082552f0000fc80c60801b4f00a5f0804e5718e4001e089aa0f00004880840d8db0001e0800ffb011e2c85a00800293147594802a08019a30ae540803e0375040012c06320005a081a33b000304807008a154b00006c8090080017f080024b00bc4d0032702de800420d9d7400760801a210020e880060866e4d0000e48048596514002c25c37c00360801afb00dcb880180808321000598803a021354000c08032f900072c80c608002ab00b6d08030033cf0018803890001206d2ac000100822da70002a080500811ae5000200810c0c47280056355f040010,
  0x86244030e28c8c800480801b05008c38803c513820004e080c42d002e04800cd11a04001c080006508000e314d0fd40260acfc5d0000088024080961f007460800a087fd930001748014080201b0040648010080378d00d9bc802c08ab2bd000074800a0a7b3800440800f31177ad0801c08000893a68a880ae5a714c003001d724000c0f156c01f40810e2b00012481a208018c1005a48800804cce8047e02b9440018365214000e4e8ec000060800463039dcc802e3b1528003c0801a030079e0801e10b4a400d2080018500f780803608af2400388d133c00660478b8000c08004cf0359c0809c4cf5b80004080019108004c7023581013a4b2804004c08032f300107480360311880092080676f00ef2c8004093663700000c8074080275f0e4fbc809a08022250078c0800e0804285035e3480a0080010f98a1a4803208001cf081800838425d9a8006c080016f25c060803a,
  0x83fd0004408004a90f84f88072080007108002a103f3d5024a1a9730021c0800c7301f9c8804e0800de50e502c8018089b827000024803e0800cf700a070801814c0e0003602d484002e6cf1f800680800e7102af28806a0800c250941648006083b60300019880140800a850215808030080276b0bc320804e0800db70029a480f070763c003608002770273b88120239908010208000bf07a6fc80040805f9501796480c61ada20006005952004d40239b801aa080017f02349c80ae51b5c80008081c5910000888060081a3cb0006f880780802a5506b3988040040e7800489fca08001408032b30270d0801c13b22800080802f0b005cf88030865a98004c0603f000320eabe4004c0809b9f000f3c803e057ce8002807936800120800b11007a1c80de26b72800080820ab50000c8800c080074502df40807e080f13d00013c80400804729003dd4808008162b30002e48580,
  0x1d4cc000808003cb0306ec803464d0dc007a150910008a080033b05c41c800ad1c05800a81c56d8009e0800355004b2c81900801bc50342e4817c0800ed13cf19480b80804ffd0006b48024030d5c01102bb95c023e42c870008c221d080010083ffb5000168808618670c00124e97a8001c2f3af0001e080088307f044802a08002ef66c1e0802604cf0400121857b0002a74e744009a800c880042033c8400fe08430550002388046b2f35c00ce083f61300014080280806f83000a5080200800371031690804608003b306515482d00800059029f34803e06c17800f42b6e60000c1bc0d800f008004073a5d6883b6305c1400700821b9f0004a480020810f790001d880600800a1301b6e8801ec00ddc004e1ea9400016080480b0158c4802016f6b4002e31bfd8003e08036f7001d9c800475c60c0012,
  0x376b000a40800853003c988052143de40366083a1870000a8815c199200003808009a30024708010080acd90074d08036ab77040032081737d0002e0800c08000950b1238802a088ea4005214463002160805e4500bd8480a2027420003e082cedf00031c800c08002c5008e048036081434500062080b4076978003662314c0042081b4af0009c8800408599210000c080060e045400d446625c00483f96a4003c025dcc00e2080002f10a4c083f208005ab005f0c800630d15000040592f8002c08021f5010d90801684542400ae1e4758000cb8b87000260f06340016080321501add880022f8ffc00668935b80006bdc7fc004808007370025f4801e55265000340303480080020168012c50fd10009670dc74002e0806493000948807e060d44004a08010930017788004080079f002610805a,
  0x80281f0a66e4803c0800e27354ae48136080067fc2ca9080fe0f362c023e01e1f8003208319db00011c809c4458d401aa07307800040800035abf60080862b16d4002408b1ec007ea63f1000300ecdd0000a3c2d24003c05c1cc003208160b10003a080164cb24c00501e402400c022b61400163851b8007408005bf0cdf00801c08135d7003ac880500803029000c288084571a20004e03fc1c002e08012df31f2a8802c7f561000280800b9b02388080ae0800eef14b524803c98ebfc008a09f8580014080002f0b0f9082800690f0000e57fc14001c085d06d00006c800c0817b870022d480060800025080011b9916c9004e153e7c002c01ebec004e08004fd3cc008807008015d7000c788012080107901df4c80266b0fd8001003af38000e0801e890065e4801e08278590005e08022080030501e41480480800ac101b7d480ae,
  0x8065530031c08088087e58300009080907a25f000020808717004b1480520805c1d0009a8803c08005f302eb9080060801697003d8c803eb41a18003a08006b900500480140801085256964800608e3c0005419e208024a0832dfb00011480448f4af4000c03f67c026a08012cd00173080300869e5f0000508034023628001e63a7ac002408168f10009cc802c080071300e0fc80b408001eb08003a101108502940cf61c00de08002a10a60a0802801b6f000240800a610034f880143b4b60001e0800bfb132874803c080c3c700017c80400801fa500138c80180801e0b015684800c0800f6b014b2c801450aa640046080005904cd1080fc08547f100004880e4100006718bcd08410077dd0002208009fd21a89c80260804f250056c08006b1ad84001e08016af0032188018079438004806d89800226e99c400840701ac00182dc92400240800c5b167cf4803008004194f29e48020,
  0x800293165af0800a08016e1187764803008000b50e40cc815c08009eb0614f4816a080028108005b300f85100e201bbf400aa0809e2d0012c880fc08010b1120e8080d0bef02001ec0800e211263a880aa080605300319c8034080df6700024c800c8125bc01200855fed000114814c080a9fd00164c803a8128080092a4213c001808029a100088c8006026588006a08009c7002e7480380459d4003438f2a40024084468f0001ec800e080166d071678804608040a900093c802608005810352a080d0092d00014c0ef3080156070694001c4b99840066080073733ceb880926e3c5403300802e370073848058080228701013480021bec800064087e22d0000a8807e080038f00954c80265adf10007808427030000808088080006b0d3e3080960aa336700000c80304989e400320800be1003680809c080303b011df8804808279f100057880520c186c000c080465d000abc8092069938024c,
  0xc093e400da15a49002389c27000110080c32500076080521e7b54001e0800577009000801a08018070e405c804e1cdc90000408015430050b8800631e54c000608002d70462f0811c3be528001e19309400100800a3105bd64801a0800557136d9880460800fa70f35ac802c38362c005879d5d4002608005ab004bc880e4305e60002e0d3b3c009e1c6fb8000a0807b77013e9c803808002b30286848004082b01f000624803008001cd024fcc80bc080199700f0ec85f40801307026f5481ae08000d303c4e080560808ad7001cf4800c0382fc000408005ad1d1cb4801a082e1ef0006e08082081f9a900012c80726db318003008003b3280d58800213cb4c0060080297500a4ec80040800a750023c4805408016db035b5c800c08016a9289434800c08002f501590c80081ee524003a037a700006090b7c0008060854001608000e5080029501b31900540804a890015008038,
  0x80337f000464805a08016a900829080166aaa5400307e9e340054082b50d00015c817408011690190bc801265a1b0003e0266d4001c422964001a029098000a74b80c000c080010710c05c805a044a4800b408005b301b6c0808002c2c0004c2e8378065008000490800139253ca90004080328d046680806e08b968900004c801008000f1136f8c800c080519702607c802408004ff020c64801a082a75500059080180800fd114f2c0800c0800d87002d288016db459c000208077030017688036082b7c500009480400d7a240020080014b1ab2dc828e851f90014e028c5c00020801b3704dbf080602a053000480814c2d0014c080120e5e5c00160803f5f04fad080308c8a70001e080010d042d74802a080037102b8008012da2974007a08002b30afad8820a5b0b5c0414031034000a0800101039b28803c0812e27000120803c08006d9004a28800c080013d4988108036,
  0x8001af1deb488020080061f015bf880300800c7300294880281fb7c8003e080004708006110528dd00ca2ba3e800146d60d0003a252a7400f808005e798813c801036a8cc01dc0e185c048608001eb08003cb00a139011a027cf4002808369130004ec8030080025f08dbc4800c08063c501a2d480362f0f400044047768015608000b508000c101432d002208057af000318802a08008e9017a0c803054e064000c08001eb00b694801e04ac40002a08006790328a4807a04fd4800724530040052080013908005e701d1f1008c08000613638c880721b9e2c005408035bd00113c802e3bfeb0001829ea4000f6c86bd400260a5dd800b4082227d00016082a60800eb10122b4834814099c01b6080047f081ec880060bc9607000004801c0cf234000c0a5084001e0800e090042c08014b932a80010080001f23abb880aa153e5c009a08bd2f5000030803208007c31e19ac8054,
  0x8000250b74808366080068309180c80f231eeb00016080c75700351c8014da32c400400864b410001ec8006080ff71003c90802c0774680006085213500010c80280e06c4000e19bfa00024022e3801cc080a6ab0006c0824c091ed11000018802408001cd010560808435ac7800260332ec002a028168002208397090001ec807822fc8c000808476c007e2f6f38002a01ad74003421054c05164e0ff000900806f3d0009908006082cb1300066c80560801169002cd8801e0309bc000a0800f29001ba8801edb0aec00206869bc00d80804c7f017d44801e36460000040899925000018805c0dc94000180dc150000c0a2d78000c1800e00010080016f00dbc08032080157f0b3d04801e0802d07000ee0802a08000e33958dc80540800b2d018464803a069b70001a08023ad03c2d4802a080051100bd38803608001a508004a9008c850112,
  0x1a420004e0800e590c99948052321d20000ea80a2400d62ee5e8025a08039c00e408001011ebccc81540801b5508987480da080003d084d00800a080005308000a763a615006608022bd0a75e080920d14c4000a081c871001788803220b09c000a08018350152d08038ba3800001c3f62e80042080477d00126c803c03eb2c0066080001d080048b1ffe01003e0817e8700272c815c2c25f401080805a1700128c808808053ef0003848012c8938800aa0211dc00ea0803a5101c9a084c62a7494000608003b900ff78800808d718000c082ca250006e080bed49cac007208035650015c080240801697001338804a08017e101ab0c8040080146b025a34800e0aac6890000088034080017f9e352080140d7998009a08003cb3b9c9480f2080017b08001c10d67e1000a084bc7d00003c80ae10233000080e4aa001d4087728500002881980245a8005e0266dc006c08455e100012c805a,
  0x80f0400de0804a1d00583880bc08d273d00004081ba0801543192354816e1a4ff0001808955130000c0800e1c52ec0034083a7170000b48020025b4400780802f0b00a91c804e0808771005b90805208002a502625c800c080b1dd00656480300802a2f0151748026080130d001838802a24810400280746c400560801d7105ed388004080018d13eab0803c0812be90007c880420373ec007a08003710049c080fc01fb6802aa3e07cc0086080623b0033588018058f8800580800c5f008a4880083033080004338490000c560bc8003c08025d90038a08030080079d549600805608008bf00269c804c0800745007e2480260806e45019f10807e08001fd014d4c80040e8bcc002a080bd8b0001c88050022aa8008a14c8fc024c080135d0083cc80285774ac01d00815d730000c480880801c3d0050dc810e0800083041370800206e11c0012082f5010006b8803421ca200020,
  0x80063d0634f8806c44733000022b8ab4001e0802a8907933080420e99e400b837d1fc004214e6c8023405b0b002f60277ac000c587f0c001c0807f630003e48060039e4c00b4581c6401880846cf70001cc827a08096c1000288800808021850015c8801e08035710004fc801206c098003a0800cb9106a34803808009e305041480420804459034a30800a2ccf04000e0802029000860801c080008b0226688020247bf8004c082d1970002d0802a0c503400780809133002e448060080148d0a3cec8072dd14f8014622670c020e0800455105fc081320fa014003008c93770000848002083b311000668801c3441c0004802f670000e080563f00046c80d21aaf5000b408e8a69000058802408003050067c084180800fef000f30802c08021af003d488082080c5750004bc80124017300044080187700135880180814669000a48815c60f9a00016,
  0x38b26801660391d4001408772790000dc853e08137050009488026085aa2500008c800c85477c0010080a0e5002eec805451942c0002080065b02b5f8804617e44c001205b308000608071150004d48054ad46b400028e3c40005e4c6a04003e3aad68004e0807e7d004c4c8010097c27900000c80240801bd701c50c8108080c55100096c81b808001c9036a94802e0fe17800020800e2100532480c408058ff021d4480480cc4d4003e08004090296b080f60c6efe9000004801008001bb02898c800e0f0bc8061c08014210337b0801a0800a81004f84803404077c001e0304f80002080010102497c801e0affb8000a2af114009c0d152c002c0842e570000f48070351dec003c089507d0000e4805a0b30b8003008000530a64888062080138b00fba480a00800abd0017ac80f208000b5022120803006b440000a08005cb0058d4806e5424500004,
  0x837d6900009080800505f0003c0802a73007e6880160264540002100b880012080034700900480300711c40034087a740006117c3000362a216c0042367200003e08051f502e39c8048080058100697c800c0805c0b00367c80601f9b7c001e08002e700a5a0807005e500001e080074f01a58c801425e514001608071830050d0803808029c3000a0085f4080093538ab98828e31a9a401860a4a28b00001080cc10c7480016080b69f001a9480427a7d08004eb7fe3400060808441000300804a08041e7016f9c800408001b100879c80260b2138001c1e9120000258843c001639fe700024095688000c080023b68ca90805010a590000404c21800180800713d1fec88024030ab00018080010137bc008036038364003c7fe1ec00240802419042fb4801e08006d3002fe880021415cc0064b032a40002,
  0x2672c001c11621400143571f4001813258c000a0801db31314c080540804229004548800c100000b46578080667768a40030080015d0221dc800808040610092848252080c95f0007a08114050a58008425c970004604b99c001e120228000c1dc550006009548170000308248080712100044083fc0412d80030093362b000028801611d89400ce02d3a00010080109101a100802c08002dd080039700d8f9001e0803b1102ecc480040812acd000144806c080928300021c80181aabdc001e1a75a000802ceba000165462c4000608017770234d8800e2bfb0400d83078ac0058089de4003630a50000ba092b5c0032c5df58001008185d1000c78800e0800eb1065384800a08008591589b8805602620c013c120f0c032cc2222c02ce08003e52036408210080229f13abe080ba1eb334003c038a9c0012,
  0x4ac13400e40ea16400300810dff00059c800a080007f03409880607c4808006c18531000080803c6b0030208046080079d01d394817c084feaf00017c8064080128f01476c81bc08001c100843c80440806803000cac803008bc3d7000014804e08044f9005f3880160340bc0066080007f033660802408a65790000d880243d281000120800ffd0bb3bc80c008004250cec6480620803983006638806a0801d7d0073bc80142d3c340022084fef10003a8802408018fd001e6080c80800fd300683081f802db20002406ab280040081014b0001c8810408013810017f0816e0807e0100dd44800608007d3001ef880042a312000240c3a98002c11d20000ca51a554004e080864100fc908084a157e8005a055974006833bad400220800119b625008072132ce400f608044170018308200080adf500145083061e5d14001201c000003408014bd0fb6e8805a0a0daf900000c8080,
  0x23334003608023830017a08038080232905717080a80707e0002e0801c8b000b648044080a42100e6a4806a01b01802de03988401ea080179b016c68800c10530000300b08e00084080121d0fc6d8802c080005905bfc080220800a6f00312c800c1c8fb4008c0afaec00420805633012ef8805a03acb400a008006b9015f5480bc087279d00004c83ac080748d00e07c80a44d3a1c000a0800ce5003768802069fbf800780803e29007f4880100800ed10d6f38802c230a80005e080073705787c8086075758005a73301c016e021b68020e08006070029c4808602ed000052085a39100021c800ca9e7d400240809589000bdc80240809ea100588c801a084f3270002808070080095f1aa420801e08035ef02a12c806208001250d17e080160d4de40030080059300bb44802a0807c49018cc0802a080388f0009fc80e0c2a08c00f6038bc0025808001bb08002a100ab7100c6,
  0x837c6d00066c8024c03bc400920e38a002100802d3b000bc0801e02bb0400f05f03e4002e080280700c7088032d5af9400280681cc00085dcdc400a0437eec001e1b8f5800260803707000ba48022779448005408005a7112ad0803c0801541007098807835db28016a025954004808faf4011e054f48010e08324d100057c81800a187fd00000c8074085d86b000254806a08002ab0149708018489b400092083c8bf0002d481960800b0300447080cc086b2b7000048806c0801c2d013200804408273f50002a8800a1f271400a40f5f84019808020ff0023a481b60800053080006107cd81001808017e9000a308024080cb53003908817e0801b4f0af43480f64b0a200042b45ebc00360801da700e670800c0800e4b002e68803e25e974002e0800397080078b0057c101320800acf671c9482a8080071300478480600f788c004e091d7f9000010801046a1300042,
  0x80a7b1000280803a55cfd400a20b85d8003c080013900b6d08062826454007e01b0700028934d40016e547cd4002c080728f003b54803008082150049c4800c0803d790299ec80ea0801ff30073c08006081aef10000d481cc5af62400500840cc90002b4806a08043cf0009d880e60369d402444aedf4000c08249b30003e4801e080061f05760080440e1fc800580800dd5032538801a0882440006080044f170d688018080649f0018b88004080943f00021081d0090502b00001081b008e1923000010800608000ad393d348016136368025a4f2a24006008021590088f480580dcf5c002a0d9260004a027d7c00ae0800095080024b018af1001e0800a6f0115348088022cd400b4080384b00af2c8006289290005405aeb8009c02b89000960814ccf001374805c08407150000a4801608006b9044a0081081340d0002403a03800921dd184001c,
  0x81929d00015480520378900080080099b739e70803408030b9067c68800208015670111c4800608038ff0545d880120802cb3001c94812c0825e490000d4801008013370171e48024084f07b00003c80120b2ef0006e0800cb30029e480106ef43c006e080f7eb002db880d60beeb4007a08008710135888064080005905a0f0804a08a4fe900007c804e0800b9949ed6081424cbd2c01c20800a6704357881320800503374664805008b8bc006c080522700effc814e080502900786080f8108010003a080158f012ccc804a1031d8000a21312c002409ec96b00000c8074080103900269c81182b28f4009608607fd00004880fe116b7c005441c1440046081897d0002b880bc033860008a0801d530206e4809c0d298c003a0c4020006008001e701c32080ea08000b308000fb02577d02120800d13002c98801c32f730003c08091db0007f88002249554004e080337f0410788022591abc010a,
  0x8033fd001ef080080803e57021ce080100dbc0000307b79200026047cfc002808a3cc000e080184d0eb9188172080160f05c9dc803602b008006e03b11c000602b87000043eb248002008003b9094d1880ee080363106852c821e01ed700034080cf5f0003d88050080edd7004778801c0800095018510803c1d2e78006e0490fc04244548cc0206080a3a90023a880360810f750001c48052347c280050082b0c7000bc880180807a57000b78802e08022870030b4803803e31400280bf694004e08038e1016f508006aa4fb4003608003fb08004cf009a09000e0836b21000694802a0811933001c88802e080042d01836c807a01a288000a2482d400b4083af370006fc804e0800fd3030480800c08002a1d3b9d880b009eac800900810d35000428801c08003010096f0807a02d38c000608002cf05fb108072115934010c03078c04da08002ab0117008206,
  0x8000b3064104804408001f30e625480ae0800335004db080120800a4999131c8046080007f0800083021841004808005990032d0800c1bb8380024185010000eaadd4c000608028d500da9880580800209131088805408000530321f0806e080ce650005ec8046034cf8003e0801ad70c8f2c80360800de708690081186a641002d608020330008dc80d2255d800014080144d0031e881c0097578011402601001ec1cb588004e080d57700051c8084da5b24000208274c7000bf0800683cfb4002a0809715000eb0800408005cb004c38809008021af006588800c080078d02d690802608147c70000c4805a08001372ac89080182b7c60004e08008e9003c14801808054e900d27c801ccb1f3c0008080409100071c804805c02c0078080094d33dbf4803c0801d35026f8c81242a8c64002408029ab09ef34819a0800ce307ad50802208004690334ec83740bb481100000481e408b3e1900009c819a0806fd700be48801c,
  0x8000893d4fcc802801ddb4009e0800133010f90806c7cd3680028081e475001998802c0801f0d008db0800a0882211000024800663417000aa03821c00040802d9d07a99480f00688d4001e059748005a080320900069c805c08d8c8500001c809c02312c01cc080a4ef0001a48080b00bf4014a080199900dbe881f80800cb30014d880ca08003df009bac81080800b5d087b3481a677ba78002a21851c006c0801ebb080084814808026290147fc806814ccd4003a0802209096ca8802a08007ed07e5c4800625f548005a0800f7f009e64806608005930df548801e272964000c09792c001a0800a21003500807012912000780802ccb00f690805ab1afbc002c127b740010080156501b33c80320800eef188da08030080188504dd40801e080025f0aaa2c813c040fbc02761382a001047831180024080008b08000e92aa5d100720beafdd000004828e08001e71195d0817e,
  0x8003df034930807c08000e306a4888020080c4f1000ed880340801391019fb080fc080bfad0010088042170afc0138080009d08002b304745503146ed0ac005a09328a700002883d60800a97147c6c800611673000a423e0180016628adc00183a449c001a0801387000e18804208000132d3c14803603fc6800604ee5a8003018e4c80028080fa5b001ed8800e0f5e54006c080496302bfac8048086f03700007c8058c9ae3c000808000d301c384804607a4d80048080406703c5288020080f180016091494005a08001250751c8806c06dc80002a0f149400440802f570057f4801c080099b34a88c80869679a000b20802af101e4a480020345880358561be8014c037f90008202e6ec01140800c2f5fcd0c81fa0800f590a07f0814e08001a53b346c806008000d308001150c89f5001208000df07ff50803808067e50054208048083a8bb000190802208001670a4e148008,
  0x8b65f00176080073707120c804c0801a4d022ca4800c7cdc6401e60805083000b2882f4080b6470031e082e80c5190002a081618f00021c80444c2fdc004832eccc0012080014b726f40803c0803b53002ac8802408ec00006c080991f005588805a080040f0d08dc8016080d55900130880420d7d0c006c023f04003802926c0018b117a400160802b3d0014a0804a0804d65000364803a0839475000318809c0802c41008760800e0800dcd00130c80305e135c000a08011153b74508044080096b00e93880e80c2f88020014df8803b20890c1700005480b40800c910020ac812e0497500046aa652c002608001df0132388060080074f00f5a8819608004c7007b0c800c01ddcc001a0804625007cc0801e171014002a1acc5000825bbf6c0002080a72900cc58800c081d327000250801e94967c000a0801633004440801e12eafc003c03b2bc006e,
  0x1baef000440804e53002998804208009d90080bc83ac15293402040801307380604810a080018dd00b10803008021590013d08004080a427001008801e080018502118c8044082a02f0008d4803c022b14000a02d618004a0845a690004b480465d0d3800300804c2d007ed880b4082f3e900051080b6080721700741480100800f29001464801202772000320808c5d00082480a223c7880004080283109d77080620802ec100273480966b48c000a20803a87002f5480a6312f90011a08046790006fc804e080011b806e2082e83713700326964394000408000fb080024b12831d00140a4b4c004e0800ed1030d2880580802ed30008e880260d94b400481905dc018608045f70004608054080170f092ee8801c0800cc7047880805a07b4a40044235c94002a01cab0000a081b69700024c8050075eec001606645000240805eaf00232880440545c0005408ff6df0000588094,
  0x811e5d000180803808040df0003b0801808126f7000860802a18fc44006a1f8fd8008a222b4c001a08135b3000170803a085a94006e080d1e3005ea0806404e888001a96b62c00402725bc003803f2ec002e08033c1013cf8808008021b300a238802e9d6fbc0014084ab07000044837e08b74d900009882a0080033d04a608836c43c9c00022080035f01d454802c226acc00100836a030000548050074b4c00220828c13000360807245ae9c0014a2f884007625cf38000c080025901ba50807e08002dd02d81c80060371280006080082300657c80483d5e4c003e0390500018080c1bd0005c0802808143e10018f0802a08d9b400b408009f70175d4802a08002a15c08e08012080075502b7648026212c90004c0800dbd02e0c880360548c400420800469027ac8800608013670bc73c800c46947c002405c03401d608011fb005b308010,
  0x8000e532c790801e08008bd46653c8032080675b0005b080b40801f750c9d188438080a98b00122883d03a3338000808625730001a8801608002930067d480020803463000508800a08042cb00402c800208000df080016f011601004c08043e7003b8880aa06cc140018080dff10001e4807c2491bc003611a780000608019cf0e3f34800e07a188000a076adc006e5cc7f8004c0803a2701ec90808c08001914c01188028026118003c2f3bb0000cd65498001e0803d75000d5c805c0805c0900151c811408a44c02dc08007570061e4801c08001cd01896c85889cb0c4001e41448000063d809c001e20b63800080841257000218804660a7c400863d7410001e066304001c080152b368e2c8096a3be70000e080010103e48c801c080280700186c80062306d0000cbc356800485e9d58001a03c38c003c08000b311b7fc804c5adc2c0012,
  0x1c082c014832486400244ad2ac0012abf6180014080021d105b208094447d98000808023090bc3a8801808026c9001378801007d508001e029f6400360801433096f90800c080ed41000b2880388cc19800de080033d08005d100536d05aa03b3b8012c100003da2bd008008019ff00028036060008a096348900000c802a080034744c898805401cb300008080028308002e300b081000611644c002a0800cb30202608036c396ac00180706b4000a08021fb00a350801808004ff0240c080420807bef00f2f480320a822f500000880c00808ad1007c888090080489b000aa881e402c37002c0080003b08000f1b1755100a04e22b001ac08005cf002738819c082c6cf00006081ec29ff8800060800dd54342d4801e0c5580002a0982605000024803e080151105ac7080061809ac003037145c000602a928001808006534002e880160f378c003208013270021e88004,
  0x80081508fb00801008aac2d000060801a080128f031bdc800a08006fd002238801420a53000340813ba30004988060c131b80036080a6d5000174801e258ba000060800e3b00105c80960810edd003d08849803ac68007e080007108001250491c5006e9c856001e403e0280030080085900622880020830439000284803a13c140004203387c0006368070006e0807b8b0004dc800a167dc00030320d6000da080215b00085c8076080e357000e40800293aa4400280800a9f094764802c11e7a4000630e788000c63193000b20800095030d2c803e09116d7000010804808000e523fc00801e0800d7902be5c814a08031030160f0827c03b588033c0b86c00034259e78005a8e90a4000c08012370e0b748048082b29700027c800e0a77a000701800005be23008036080353b055b9c801a2eee6000280804b3b0013b080b408001f702fe68801e0f945c0014,
  0x5ddf8c00140803b2300da748030080a76b00024480302f6b94002a087d783000028802201e444001e0807cdb00f79880b020f3c8001c0800c416da19080200801d750048d08018080552700b000844a0d04a40010083648d00024c83563678e0003408002390b55a88006083c6710003fc80f00800ceb0d6ca48026080009d033a008066061ae4005e3418f8008002d3c8001002cf58000608e638300002480320899f800060800ddb4d53b4801e080139129f0e080226182dc008c26d47c007c0800b579971ac803c08025bd0016d480182e6ee4001a61f190005e080022d12e664809c0f46d4002408016b500282c8030399b7c003808013eb0043ac8016100000d080002b52f4b90020080048b00e378808408048ef009730804608003d7b68ecc80124023c00008037190000415712800300800dcd043908804e0f08340032080963b0002f880b408197770017208030,
  0x81d83900155c821408000b308001bb08b86d008689bee8002408042c50072b08018080496902dc40807e271c6c003a01bab0005c080051103ae588082080374f0021fc81f208001df0c47d08038086e4a900004080ea0853fd500002c8028080035b24ab9c804208021f11472e88050033da800100811227000618804840ecd8003c08035a1005b508264080075710621880f808021d7004828803c0647600228092025d00001081320c2b3c000a0802ea50044e8809e0587e40036080281f00a01080600313f0000c08077ef00ad98808e0802897009d2c8152025dc800dc080078b03642080488ccd30003c0801da500b8c880a2080005303866480060800a93008778801e080185500297c801297e94800380801bbf020318837608000830f6cfc80260807a9f0004008040753180005a0807f330044c480f20803fd3009aa8808808003df009c18803c08001af221820800e03f7c4002208004a3034500808405b9c8011a,
  0x80004f080030508245d01ae15ad58004808063c10003a8801208018fd02c7fc801a5a59c000460802ccb049f8c82cc0836540100080062b0058d4800e51f50000761ee154006608030290199f8800e4d026c000c0634ac00840816403000b3c8204082abe70001c480601ccb140042081f7c900014080cc080018d011bd88100593508001e080045503a3a480125843e8000c0800ec3073410804a01d75c00280853c2900006c801a080004f08000978ba309002214390400382c12440036164588001c01bb4001d60850e3700003482080802e2d00266480ba1a1bd000321227c400ac0868d9b00003c84e00c4884003e080040737052880186584380058080078d7d0e088032031c64001c08affc00183494ac00500800b8d013ec4806405e37400140831a630003dc801832984c006408041330017dc80c0080118d0195b4802a081a02f0003308092,
  0x80089f86a484807c229ac4001a080720700e6c8817208005090198fc80e0084530500019c8088080041910269c804449282c00d20800167606d48818003795800169b4954005a090e38500001880bc2e0c90002e1575e40098081672f002a1c805202a960001e08149b700231c803c085bfc005c1630fc00040800a93003f248036080001f08002b314cb81001e0801d2300351c807808012df0045cc8032080824300745080101ce330002a04ba8c004a0802a8300c928846804667800280f3258002a57719400ec06f52c000a164478003c08058ff007cb0801e1a654400180801cf30fb994801408002f505440480280801a2f13b72c800e0902b00060372d900012080023300dfb48286080005325d9a08068081515500059080a6085d37900006c8056081fbfb000608805a080496d0033c4805a0a513f5000010801c099d513000018808008011390010b880ee08014e7093cfc802c,
  0x8013073ef8d48020080252709ce84818a0902e29000018815808010730047c8810208001611a66fc8120081830b0002b4816e080017b02675882520801537000c64804c0800ddb001a64801262c958002a082c91500096c80782faf24001408009e354e0b4802e9c5d60000c0800cf704dfe8802608b44a500008c8012294bd80006080a1ab00c89c80040802b3f00cc6c80180800a9f010b9c80da080064d0055a08018081a30005808018d1006b40815208401f900010481061a2290007a4925740784053de400381781cc0036dab9d80018bbc6b8001e08459a30001dc8006080827b0091c0801808015650e059080289ce7c00002bbc2bc000408022bd0011ac807e0805fc5001a58803c1b3840000e0244cc002a08001d3098f30801c08000c1015c18800659085c00ec01bdb400340800089080065b01b84d00560587600064080020b0e398880de49596c00123501a80002,
  0x80028700d408815626fa8c00100800b1100789c8006b3ebc000542294b800600800223007158800605bf2c000e01d3f0007e27086c001c13062c000cbaf2ac000e084f9ff000038804c0801f67014550803015f3f0001408186290027588046080acf10067a4816802c1cc036008001a300e0dc8008086a2dd0000dc803408036bb00135c811608003a90fcc38825c0815079000150806208024d700127c80060812c710034a080dc01e2b80032080275f026fb48022080033d01bd8080aa0a50ac0006080768b0148a0805a084ad8300022c805e9c303000121800005b6a75c803208002390075f88034081564d002c408008080010701b350818406586800746d50400010a4f2e0016a497dec00420809f77000da880049f87c0001208000f12074d480260800a3103d0f0801813d6e000dc0800599629a18807408004931a1200811e02be240012080010d091560805a,
  0x8089ef00044c805e08003710d0e188036100000d41f8ec80022cf498004803f4780034080006108000c5028da1006c0801f4904ba38801e080321501eda4800c0812253000174800e1771a800040801b9d151110801208000c708001af0139d5002a47737800148a3b50005808000fb032dc084940800b1b0118d8800a0237cc0024080411100059480500826dd70000bc80704fa8bc010e0f88e003de0800115020094800e19d2e80004823ec000361460c40024080cf3b0004a4801a08a42800242442d0000c0800503b3c288801208000b508005bf01a145003002fb2400a208003f101a630801811d100002209401c5000024804208000bf857a188008023f380078032998000a22f1340380081a0cb000304815a08008ef0049508032100004f18ebf48006c87d0000181cf090001e1b2fb4007e08061550002f8807601d814009208400ff0000f88294080253103d4208024,
  0xa17b0400320800259007168803603debc000a08017cb1beb68800629922c003e080038b0283c0804899059000b40818415000a8880782c09d800ac08167cb000480800808002b300b0f08012080090502c0ec81064740c00024602088001a08116b300050c802e6dd8c8016805a1680008080184300117886300803991000cc8803a080103f031bb480540800a13593fac8056080023b07de60802a020e3c00640803e2300041480601110b4000e2e9dd8004e0800e710232e48012082a385000188800a08000c50cf3cc802c08033830027dc80102b4c64005a4219380014025fc000240800b51a4bdd8801c08001611f1640803c8ce15800c60c5364003e0386c0025844e51001c8086b1cd00010080ae0800de50c1f9c803408004fd0ab60c804e058e6000120800fef0051cc81220800bcf01ecf882e22613ec001e080147100779880640800527047b5080b6,
  0x80085d0103e08066024114006008001eb02252480440801ca5001c548018080023900a5c4801c080749b004d94803208001f308004c100f8c1007821a6100090080015d00d910803c0835ebb0001a880d0080707500f108812e032d0403824de038017003a868010cb03ac000380801ab905af108078b84ce0008a0809b93000a34801001e204005002fd0400160800517003de080c0080058f0908a0802a08003f10827dc8006080878f014280803208010a3004574800a08003cb0b2f98801e080189b0cd1f48020084e93700005c803c020704008808002e3041a0c80a408003b3029884805a2009080006058eac000a080004970ed68800e080055d57eb2480963b40e0001e08023a7008a4c801c08049ab02c0c483aa08111801ba08797470000b4818008329e300051c801a08004eb00d390800c081a30f000f88802801c6f80014d0a320009604e04c002e08006d9347c88803e08005ad0c731c8238,
  0x23f7003260800fd9008ee4801c03201c008c0801b23065a94805a0800419057e8080100805ad30046e0809008075bb001d4080366f74f4004408021490234ec8054080068501b254802e08002871d0ad8808a0471b400cc3e24c4003e095e88b000020806a080003d08002e325a635033652e2a000b0080017b078f80801e08b40e300002c805208000e301ffe080264b641c00240357bc005a067288003c08939710000e0806c0e41a8001608000b508006530187bd005608016cf0153b0800a0801aff001a0480f20a6508012066faa801d836ee680002080958900041c802255f2000042bdf7bc001201b8e800a85e0e4800cc08007bb00cb1081020800b8d0103a48462080069da07bc8809e080019122374480060800425348ce0801083d6c0002608004e1080075500502d0006080443b0005d8800a0800bb75e6f7480b401d63400aa1ac758003c0b3660002a1d7be40016,
  0x80057734547c82340806b9f00179c830008037df008c84805222762800c6080092b83be0c801a0800527414568803c08001d34e8e3080540972880082099f21300000c800202b720002e0800bfb05fc1c806c49716c00241184f4007420df1400640803d0d0038f4801e080160900b47880620801867001a2481965f776800aeba3cfc00f608010a500ad4080263304e400b2080a0750002d0805c0800aab00be18c01202146c0124080115f144b9483720800ce500193880241179c00020084085b000380804c02bb4800200801da5002fa8806639643c0012390b98004e07bc34000c2559a4003a0800fbb00291080145409f800540802a010131c080960800047080010708074501cc080109d040c1480620c5dc801ce2f5bbc00e85627ac002408005b3060b1c8066080049d01e558801a0801433000ecc80606630a400460800283014cb88056081309100053c805e,
  0x83f0cd00006080a83815d000260686440084080118145b1f480400d0614000608001c90ad6108008080cabb0010a0802a0a24040052466728015002a4c8025e0800b5112bdfc847a080534b00034881380c3b28003208083530001b4803c0800653010154800c08165c00a608009ad001ab8804e080e62900027c8060949704000866c584001e08003590bd70080280800043080009503af510062080269f0038cc803a080045d08f6e8802008020b9008bd8800c081736b0007a08024c72f08000608026f5001ccc80905023e4007e080594b007eb0801204451c003008572db00026c801608001f3147000801e080009d080014b01f8b500241514c4006e01b46000061046240012027670001ebf9aec0024086774500002c803c080002f0800925051b2500369ce1c8003c063610000a080127900225c80a88069ac0062045d7800f60802acd03abbc80127ecf880102,
  0x17d9100006080114701336c816c189b64017002444c030a08272c50009d8800c08121d9000660805a082a1db00036c80600801105000e7c80382f28dc00880803bad02f634805cbbf43c00064ebd38001e0800833002204802808023090c030c80360f3510005c42e0a800109a8fa80078080003b08000a309eef9002c0df4b001207a21b0031e08fb4c009608009ef04094881060800ceb6956dc801e0825009000120803801e2b0004c08002a130ed1880740800ce50ec1d0802808dae0003e0800dd301c8c480be473928002a05360400324621f0002808057770008a081bc08006550150a8805008002f5034658806608008e9006bbc80b83d6fd4001e080014b1a0d90801e022fbc004208022bd02445082000a4e1001de1a519401e00d3284004a08419e90005808030083e1010001a0800c080d8e9000328805e081e757000084802002b28c0016,
  0x803d1f0033108222080406d001d44807008002dd3c1a7c800c0800c89001bcc807e1f2cd8003608026650036cc806c080023308002f500c775007808005db012bc480300571bc00420fd2c00012100005965f1b48012080011b08001cf01867900182c0c28007811986801ca06ccec02a6034238000a083f31f00003c804e08000e508000e909e239001e1124dc000606d080002676637c003a08010bb1a7fc0800812d1b0001008003d700b970805612d4b400ae04b7d8003c1135d0001e0805707005b4c808208014a1002910801818ac20003e0800869009f4c801c719a240366086760020c0801ae300abf880d004b9d8006808008f90d01f8800408002dd055b30802408014712e1fe8800e327f5c00044c3dac006c08145b700120c80266aee0000160801f0f15d434807a0803191015460811808000fb0e0af0825a08000df17e034801213d0180030371f680054,
  0x86d16c0006080125f0314388024028d000024080003508002f513e369008270641c00860800e1705e238826808010a3065b0881440805dd3002b5082400365100026080727100020c80060800d2d01ce88804c080010f037aa08050055640001202243c001008003d1008d9c80080be8dc00a608058df0008a08098082cfc3000050800cb35778001c08058150196e0808a0801b4104b4bc80b008e864f00005c800408003cb08007cf0048250038047d1c006416fbcc001a020eb80064097ef004100800709435df080165fbd3400da03fbb002ee0800185678d2480cc0d17d4005a3c2308011e530b7400260269c00034158088000e0800c6d01b424801e186e000040080018500a980802408008e1036978803608592c0054025f74004e5322a80018080109d0189788062080023900862c803a080005903c9608026080684b000754815a0803df30019e08008,
  0xdbfa90008e080b0e100c9e4804208005cb002fd08032080078b933ba4804e081cbc5000310812c08008ef04b038800c022a6000302234c0003408003a1013f38806c20c400003cba1ea8008c0804d2f01cfd0803c0803119014a388054a5ea70007008042290005d0802608222df0004948016113178000617a96c00081c660c002a080098f032ed8803408f93970000608050080460901648080580564f000c6080042700825c80aa294610002a0217640082080107b129dc881c21d77d4052208000b54021b080380fb7200030487900000a02ec1400907085040038081188d002d4480dc73d97c0098092fa3d0000148018297374003c6236740046080763300b940805408017d5010218805c080585d000aa0802a08277ed00005c805802dce4005408004e100c2648108080157d01d19c800e458858003c0801517006f5080160949a6700000c8008,
  0x1727cc001e13aa68001008006830034f8801808005a7004398800e0817d2b000bb4808e0801c450031b08008080ae59000340806a0b36ac004e08031210006308044ab399800ca28575c0042080026b06a2f085780e3fc000480800ddb0085708054080229d002db880b402e120000404baf80002081e761000104803a03efa0003e08030b903a64c800437d904001e30e5e0003208000bf08000ef013515002208001cd00c2b8801808000adb3e30880c8080ba070001e88028366af8001e4f155c000608002810680a0803e080017f017e9480660800abd002018812a08a39610000b48102080258d000e40800e0cc6740024aa5cfc00180804b6d002704805808001a345ae0c801408013d908a73c800c28c5c4007e0d4840000608074b100287c811808016970113c4817a0811999001830845801dc2000460802ee700248480120800f0b016d7080440446d8003c8b141000c0,
  0xb103d803621d95e4002e01d2c80018080017b7c2d68802c08edb00034080838f000cd8819a08033ad002bf4801c080d631004b0c800c0c264c007208004bd00cae080d2d2a1dc0024109734000863a35400420805491001420802a0433b400120801a6b04b5d8805a64dfcc00420800e71001850801c0811e6f002f88804e151404002004b05c004e0806109006e008180080032b021500801c7a056800980809b170037b88004080008301c17080c808008ad01ac00800608011450090048058080017b080017f00ecdd0044c3e27c0444080085f009d0480100800ae50b4444807e0986580008080026b212f98804c6e9130000e08127c9000a1c801c1e990c009091e3cc00060cc150006c08016f9009708800c0801ce1001e00801208759e9000054809201f0d800a809e986f000008819c1832d0013201f2840050286964005ed74c30006e,
  0x80dc610001b0802003e3f0000a05ffdc00200890ee10000a4803408001990139bc811643bb48013c08000fb166a1081685c19c000d8046fb000507fd510006a02772c003c080022d0d24ec803e080aa8300056880940800043048300826c08350830000c8806c08003d77123d080700ad7f000120803d2d002394801a2408680046097f28500000c808009946400280804ce101cc74808a065ec8019a5ea2f40018623cec00300800335018034808802dc24005042f5440040080392f00630c80440840a410000dc807008614d50000cc8080080e84b0001cc80780833cef00008c80660eca10006008020ef0022308016080039701110c80201e4634013208045d900328080a205f62c004e0800955003e208006062bf400040800e591094dc802aadc2f8003c08034ff004ec080021c6bc400700a18140036080003b080006baaead1002a080014b0150548462,
  0x8a840000c08004550dcc988002084478300013c807c0861219000054800e0800a7f0a789080520801f0d031b8480080841a890000ec805a080011b0800125060a790064080015b00e460807e08004e100342c80b60bd6c8001e0800821004eac819e080481900238082e8264130003c08004190be0e88306103ce40016529b000050080970f000920800ad8288c00300a9854001e08003b90052b080300800133069e108008080048b01ebc0807023bc2000200800d0316fd608028080008301dbb0806e08000c7033664800a39df200012080098524a02c802a40a4a8003c08008591dd93080247e8b98001e081506100078c80540801bef0012b4800617d948000c08000c1020b20808acf6a8c00020329d8044239ba8400c20803571003b80803a4d352c00565ae2600150069a4000643732180030290118006602343c0212080451102ce28806037bd88001c,
  0x80f7630008d480220803fdd00ba008042080009d0c3f3c801208c808004258536c001a08089ff000be08004036a08000e080a11b001c64800460060c0012500550004e03185400020800bf573181082f81c41c0004e0a02fcf00000c802403459c004a76fb28000aa7037c000e01b818033a08c238d00009c801a080040f00ba1081206427d0016638c4e4001402218c0190080011b104b2c8030d7e494005008010f1016cfc803415534c0008080038f08004fd00826d00240800293a69c9c8040080bdb30012cc802412cdec00c2d083700048080582b001180801c01ac88002c080062369abb0802808001610a43a0803c0802719035e68800c2be9f000422dff3c000210a188033008082b100053881ea09cec400e60378b8001606b1fc035411d2dc006c04caf4006613afd0005c0800af1018458804c,
  0xd14a08001408050ef010b10833cd87bc8021a0800a13008fac80180a23240006d5cf78006c037830000c0800509003e58807a08c2c9b000074803408936530001148026052ff0008e080017b0800397016dad006c01b75c002a08025010afab8804208002a558122c804a0800a7b07165080600800649008a70803c1a2d180046080046305e86c800c083492100005480800845bab000064801c0788dc00380808c3b005e848012080103f0099f880b40800c770049a0808a0800c5b07f6848058083e2b70003cc807e03f5a00014d1b53802520b95725000004846e303278005a12a57c001e0b0e0c90000088010080026500c97880600801039003a38801a0cd474005808000c708000ef0250ed006008040b701cf8c807208002d705d060809c0800a930dfe1880a43e5160004808000610800239073cd1001c122ec8000c0808d850087008048080279b0f3630800c12ac08001e0cd82400c6081be990002108026,
  0x151334003c0801c330008cc819008005570080f48402081c901000120802602b58c000c0801b2300115c801202c068001e19ca0c004c2372040042080030510b000804202ecd400360432f00126081668500024c818008016f90013bc81e6032358003223f3440024a61f54001e0807a59007c3080240e0b280022080024b186d74801210b660002008045ef0409608042081dc5f00049c8040098c32b000024804401e7cc02320809f9100561083740e9b78005e09d670100000c8056080146f01b52081ce08064c90028dc800a080152b0020d080f803664000101634a00012358d1c004ed52fa000323efbac003a0932587000018801809b1d8000808b04ad0000c8802a08a741100003480060801c3d0035f8805208019cf0ba504808c0806fbf001784816008000e308000e5013675001a08009ef012a2880180803ec90012f8809402dd200026099df1700001c802e,
  0x80d4e7005e0c807e080031311792080d6c219b4029008003970105f48058081656500276c80b4082742d0001ec801a117008003a038db40032080106951dd50801c0800c9d1312f8801e08002bd6370a48098085bf400dc07df1c005c0a0094004c080002b08000711241ad02a007cecc00300802a2500bbbc8020080134300fdc4803c90008c004c080c10300726c80200f96dc00a808481730000448016609d9800aa1dfd1c0070080566b02a27c8132080556f0015c081a6080169700b9b48190082707d000d5c803c080184d0083048032599cc800c0988328006608011e72ae06c801e080f8ef0051108024080046300b018806404092000200800ae5010fa0802e0806113019f44802a08011a5052530820029a7f0015a091fec000603cb100012152db40056092f167000020802e0c21e4011408000d3014f6480e6096550001e080142f2a344c800a080ac00062,
  0x8002090800329008f050050080bd9d009a1c808a1fc7e000161af394001209177000120542f4001e08d270002a4038cc00380e7d34000a08009a301d3b8803213b61c002a0276a0005a12be0c00a00a925400d204f9980050082fb3d000578804805ace803e40966fd3000010801002f430001a080003b080026b069e75009a11e6c800240800679231540808a85098c010a0808927006ff88004032f100098171920015c2f025800a0378798012208043370006148024080067f007cfc8076081237f000450801408014e703f80880be08041e700aecc801e91b690005a1dbd1c000c0891bf1000084800e2aecd8008820e998001ac1339c00160316f8005a08058ff0058a4803c080ffa7000114834a081a9bf0008a880d825bf980012080da3f00369480227858e000de304cd400381e5e2400cc,
  0x36e68001603788400020694a8000c08003cb080050b0089010150086034f0000a0800c080876b000c8880340818805000420816419afc800283051d800f8084c10f000218800c08009e302cec0802242bc94002c56da7c000a0800cfb04fd10807a08006410137cc80b8080af5d004584804a5099f80066080179500aeec8076081b979001560802a040efc00020805a010003b880c0080152b0df258801208008dd002f5c8042096920001e1a607400360a9161f000008814a89192c05f2692f400012081595b000174807e080637f001aa080020800b9968d2ec80221f8e88001a462d3c007808013df00a67c800a2f38200012080010d056d3c8018080013d080026500b5750002864658001c51f4b00026080404501f93c8022080008b055800806c080b8070001f8801e0817c5d000e9480a8081cb9b0012fc804408000b50800139052065002a08126890008c0807008299e90002a08038100002f08d110802e,
  0x8000a7220bf4802e0555a8000e64649c003a0808717000ac8800c080d9d3000fc080020715cc002e01a22000300801843072f00801ac7c60c007e0802ce1001bd08232090a4c7000024800c020ebc000e09bf60b000008804c080006d02226080180823647000090801403c0b8002211922c002a805e90002c55e9f80070080103f00d45880301464a800ec0805cbd000a40810e0800bcf453e2483d008a29af0000b482000a1024001608084250033a88018080047f198a38801a08136130019f48046081dd9b000198808a433944003801b88400c00800b9b0029cc81544d11ec005408002c5162c848014081ef1f000df4805e08003f100ff9080140800fa1004b6880240800fa3014ec0806008042dd000500805a4f2b44000408861a10001148012080008b08002ef029be1005604bbbc0040084b22f00008480a8082bdb10000b481ce080321d00235881a4389c40038a08174a900168c8032,
  0x802ccf0115e0809c01f008006008023a70704e8830286f39c00b80800b29120894800e3b7c38001c0805449001860800802d6b0002a08002238157a48046080210d046230802a0803eff00194480142af49400300826e750009c4804801c0540006081001b005c4880dc08000474773c0816e080095500629480620401e0005a54481c010e2a803000ca080082701242c81ee0800f53002de0803c08f9d510000388006168f44004c0800107c64cec80300804fbb03b4b480320800cc7001a008228118a50014a08015bb000adc80940ecc1c0068397d54001604d20800242af030000c2627e800328a0964000c08674bf00007c805a0804aef03567880220801ab106344480de227dd8009e27e92c006a08019b100289880060800d3f007c7480c60803a13001d4080c20800fef00291483122d05f8023e1ad2340260080003b0800061364175000443fe3c0008,
  0x30ab1c002e080010dd535a0800208000f101edac800c4634d4002ea012c800420802d1d00e364807e080014b013128802c08008053c9910801c41b4b800502d756800480802e1f075f28809a0a6ca4003e7b4af80030224d88002a17717c012008001b108007f700e2ad0178080238300f6fc81b2210230029417ceb801f802a2780024021ef0001008003d108eb30808009d07000342e32480036213ec4001a08007c90032a880880802429000f7880320800aab01516c802208041350009f0804e50664c00120800a6f0ae3308062080033709115c801008002512ed5bc804e080e8e1003db0805a148be4000608150730001b08024064008003808fa98002a08041b700e324800a0d4cd0005c064d3802d49a3d7000184ce480006e080036d28fedc802a080c7e1002d10801c08000dfcda8f8800c0801381055200801a08006df280bf48016,
  0x1ad894003604afe8000847db68000c08001618aeb008006059114003a08093c7002b8080985859d0004e080109300169c81060fdae8012c080051b042bd0803e08003370459a483b2080232f0310508132b1525c01640d8734017a080abbb001c3080840800871067a98801e047a2c001c2c574c002c08221ef000074804212f65800420805a7700380c803a66c90000aa08000b545d9b4802e080485b006750800624e5ec00080802507009494800a0803bcb0101a0801208001337d885480b60a0d71300001080240801c8b01c65880b8080a3790015488002085a7a500007c80060800175365e48810c024c90051003009002b8ddf9a000320419240012091e015000038802806c46800e0082061d0001e8800c08000610deb50804008002ef00d65080680806f8f0009e080060373cc003c0812ab70005ec800a4ed878000c080219508caf0803c186528003e,
  0x2887a0001c0636d80024a91160006c08009a913d2c88006025644005c57ab34034c58ef3c019408254150004e48432080cd25002aa080ac094df3d0000188008034a18003008a07510000288016080224f06e5bc80660803ab7001ce0801a080568f0007e48028080033d022524800e08015d7020540800a0812175000114804408003a91da32c800a032c700038080092f2756608052263784001208a37c500001880209f7c48012a02d4bc00240c69840068081799b000ca4800408057b50130d48050089c1c9000034803c019ea4003c0bafac00d2080a13500ed108088068d6000025d23d405d408405fd00018c81100802e250520248010797a8400b4430224000e693ad000d6067b0c001862769c006c4be9ac006e0800cb5009560807608004cf0049bc808604e1780096080107b36d64c8006080004708001c90deb91005208008db1f8aec803c,
  0x305a60005c0846d87000068804e080206900085480a6080046900a74080aa0800b9b0026ec806a080006d080026b08539900060803cf700560480020f30b800c61ac2dc000a08055b1008e08802a080009d6070bc80381c1b2400700850d9100003c8008931d0c00180c7fac000a1ed23000a8c341a0001408dbc9d00002880183abe6801fe050aa406fa0801df5041028801808020ff018b88800801c1c8001c081a1970014a08002dc2b8c008823c22c001808019930011ac8048095c4c002c0c361c002408001d30800503015905002e20f0d00020080d289003b9080420a633c003408005ab0065f4804e083b017000228802a080009508000e9018f25004eaf8af8003e08003e5106b348016080115f09c5d0801a080098989ab8c805e0801709000cc0800c080f637005388805a080340100bcdc80183d608c005a251cd0001e08001a308003d1012e35000e1fa8e80052039654001a,
  0x8298e5000d00804c069ac8002608007b501c94c801008001b708002a500a045002408010030f6c8481b81669940096080309100084880040800df3632cd0806c935d48001a0811b670013e4804c42993c000e0802e7907451080660260fc017ead5de8036e080487900042480d01f07c400503bf914003c080599f006b8c801608026050017e88156092814002a137358013e57fd74004408026150e20cc802a0687d0001010cfb000020800f4f0371548036a3cca000e208006790091148078022e0c0068b05f94009004c12401740809887003a8480120366d0003403865800660bfa8403dea10c4002600db8800004d2f978001e080dcbd00057c809e08003f56460008016081495f00018c80420801d7b0d55708026106ed4001e1e4288002408083b9008a8080463a109400563bcd38000c0c7ff00028,
  0x8000e308001e701cd710132185a3c002c081090d002f0c802808c1889000084802008020ff02130480221fc260011c0832ffb0007488010080380b0039d8805a8193fc004208001a3501bd080a4080963100671884f23aa3a40108049d24003a0812f8f0026a080960806b3900311480060809247000378802a08010bb42615c800c0533c4000c08000ef0800151016b3d000e4ed3e800061320ac005a080011907b178807208016e52ebfec805208000c7219300808618a1a4006008008e9006694810608002417cb0a881f40801ec50095c0801c1b4f6800300807b3b0005b880185aae780002080a699001b7480a008007eb024174804e2dff18008c08035dd003b808280daf580011412001801ee080024b08003ad00a5f5001e08a740005a08432c00060812eed00278080100862cd50001208006085ed2700003c8140089b9990001048046080031d00bdd8806208c45c000401bfb4002614f2300018,
  0x8000970607588034080001f080004f32fcd1002a3eb6d4001a08002ab59ccc8800639c29c001008000ef080010706d77d0012080052f04dad880026542bc001e08003550832e88012083dce700013c805e082893f0001f8801ab87ddc008208002570151e0806e08055d900119c847e08008ddb7dcc88038033cf800420804c93014a8c80223b1330004255ff8c005008008590eb3ac8076080546d025b00800e08024f7000f1c8042080070900d720825808129610008908018080636d0135808138533690002207af040002080062b002788805284bd0c001e1a359800b408016e1089b80800c052278006c08016db009ff0807808002f50204608044080016708003f101a109002808009d9001d8880120803daf00060c801808011c5002eec82a6080eaf5005e388050c14af8016608005f300267c815806dfb40064098fdc00200800e5906b6cc800608002650150b88034703890000604debc001a0802e1901a2d08130,
  0x8306710000e8807208c993d00001c802e0800c9d02146880240659a0003e07870c003008121d9000ba4806608ae48008a0c245c00360b973800ee0ac13f500000c842ea79d40003c080fc4f0043488006058d44000c0804f7500413c8004047244001e080017f11316080122278d40030080262702dec480c60800833002b5081a604ecdc012a37fd100006083c3b90000848032c3d24000420805c4d00602c80120217d8005208001b7a6ded4814a511620000e5979d400306d7c2400480663c4000408004ff0172ec800232f8480054082977300016081f208014750c72ec80c00924f7f0000348168080cb5300014c801c080088301f9d480240814563000b1c801a0800427070ee88042080019900a15480ac080bc8300314480440a95ec02aa0415800048169d700006233bec0018839184004e084318d0004f8800208005d50c84f480ae,
  0x67bd0c000a09fb88002cac72d00028080006b080017b040e610024080009701d838802a0801025005e74801808014b1000d44809c0858ad100003c801e501720003608173a7000c3c806c08002e718acbc803e0e8be0005808008ad00c87080303367b0003c080083f00cfa880680862e09000088805808006a10d0d888074084fbc1000110813c08003a101da78816208077f30008f480ea3a6fe001500802bbd009840824802ffb000109afc5000140800be900132880060290ec00540801b4100480480d6080e9ef0004988258344aa80056080031d006a6c802a68ca68000a08108f500344480aaaabbd0001c0804b07003dc8805c080345500cf80800c0d76c80030341f980022080ae610008948032ad7b20004c369b88000832c8e8008e084ec5900003c806eb633c00118080387d015450828e28569c00620806e81014770800a081548d00036c80440801e1307cdbc8036,
  0x80019902189880a00a768800120800c0708271c8014080076d00777480520bd738001e778704003808008e904d464800c08003d701663480960800191010a68805408125cb000ce0805a021014001208001cd02661880be07caac001e080009708001e72ccbb1000c7011480018080262900a908802c0800eed011cf084681153a000d0428b80012e08009eb001b1c80de080673f004e588096642fec017428edcc00060ad408002a749984000a8069a00020122ae000b2080715d01d79c805c295d0c000408002411fa46c802a0832b3f000348800c4a1270004802d480001e0802e39000a5c8024093704d00003c807802709c00360801e0b0e8020804208024cd046014804808001191730c48012080008916fff880720801c45143b2c819e0dfa8800980800647008b88843608001c1089c64805c77603c0028a577c4000203b8a000301bf4400012,
  0x4eb0a401140488b4006c351a34003cdc57640034211b3c01b20800d3d007ff0834805300000ea6e692402be0800829ba40f08022080261503729c8006080045500b5e0805c0801a2f0175588094080017f093a80804808016cf038b50801e08003d100b604802407f8cc001e3222f0009609d242f00000c805003c43c009a082a997000390806c8a4008004e0800c77001adc80380803d1b006df4804e8f2310001e02c7940012099bb0002a081d5030000bc802e080246b0095a0803c080134900bad8802a08013571c2b7c801815ff9c001a0803b7b0005f080160805297000cb4803c080253100daf48066024c0000c6080025900a8cc804e6ec238003c08078bf000d20802a08003cb004f148756080037701356080500800c250670c0803652201c001c0801b4701effc8032080fff10004e8803008071210006b8803429ff70005c08057a1000ce8807c080021d07b3c0802c,
  0x801139001e5c849c080625301fcec80060802d1d0b1a808018080277301197080440802717005eb8801e080189b01772c800a01ba98004e055a64000e086540003608454d3000034800c08003290af6f4801e080092500a000800c04a42800e20800e870074c480060800943001c08801233d5b4006e7951d8001e0f88c4007e08000d308003f501cd2100040e6298006203262c00ca08000c70800191228781001e08086d7005b448006080642b0014b8806808000ef01463880820825cfd00044480b608001c90b6888801c21c6c000ce3c418401a808010f10531e484ce8bf09800240837a35000270801a08bdd4000a08078dd0120188042080309501b06c8002045fa0001c08004930513d8801204ef24006e01a7b8011a080227f001504801e080015b080033501e98900540801a8900377080466c20ac006e0734180042080121f05d0ac802203726000140803bcb0193b880827558d40050,
  0x807853000308810208dee4019008003b300cccc808c03c094001c08012411927ec80120801849019c50802a08008e90074f4806208003fb011fd88048a32cf80052081e17b00075c800608028f7001968811c01be2000120832e07000064803ad7dca80056950e6c004608004430198308042080004f05feec8008042d0c000c0c94b4005208002ab0b0dc0801408001df066d488070080003d182e9882c414a570009808d406b000080806a5b1d3c02583800003815ca4c0de08000e9010ec0801a0816bd300151c800c08000f1011594803008044a100a78c80280b280c000208007cf00ab40804e05be5c00486e05b4000c0800de50014a480240d50a4003c0801fbb00428c802e031620001808005d57568d0803e08006c500f53c800c080009d08930c8048080833300d45480780803b110005a4802408446b300042480480412c40088747d1400de0800301009a388180080279b003858819a,
  0x80f44b000df0803c03348800280800aed0065588020088389900002880340800239043920803008367210003c0802a05442c00240804fd902fc048006080013969e4a88024383f1000aa02fbfc02109733cc001665f4f0002a080474d006a14800663333000420a287c0090080391d0007ec801808011591166dc803e080098557f100804c0c4338000224cff400b201d1000026080d9a50003f4811201a7900006081c41500036c80060e5008001e83a9cc00360801a350217b0800e056e8402fe0612a8000c08044c9007da080660f0954004808002ab0b5c8c80d20248a0006e189f140060075bfc001c0be74c0018080dab300141c8056080808f00305080403966f000840800869023da880380ee8b800220903fc000808130450005ec821c036be400060809b63000e208084a62c2800a0080026900a9388248,
  0xd84b0002008029230de3508018083a0d50002e0804c921198024c0811f7d00021080b602a10c011201c3200090080143b01bfc085105201a00006169af400267d03680022312b4c000c08023270d2624801a0802a8901e488801c28000038d22808018288a50002008000470cee9080224ee9c400860815faf001dc0805a0802fdd0088fc802836b1240008082e96d000244804808259cd00036480a0080017b068c1c80d201ed680008062ea800480801a7d0014d8806408089510032d0804208002391fc29c8098080afab004fc480400805b0f02da74800808012d1012bcc80a00e205c014c06754400180221d4002e080a4590051d88024045420001808119cb000450804a03b0bc01ec08002e7036a2482c4080eaeb0004dc81743fd75c0004095647b000024804e0807aed011bb0802043edd0000a3a17fc001404304c020417177c004e,
  0x803635016358802292900400020813f0d000610800a314c0400060803fad001ef080660befbc007a08008db04211080060802b7b00dad480640ebbcc000e08015970c3d60803a01bd2c00020457a80022080014b2b53248042032d60003203babc005e08017bf230f40805008014cb058960805a0800269011bdc802a1c2f28003a060a7400a48625bc0010080078d02276480020f8e5800180779f80004080006508002590c7801001e03cdec01da08000c768e71080c615d9d4005c5dfc1c03be08002e71682d0814c381da8043e0815f0b002c5c800a2d2028003801ce98001806c478001008bd9eb0000a8809e081544f0030ec800a0807c69000dc8802a32a9cc001453d88c00240802cef0286f4803404116c003e0800f171a9db080460b7ccc000ec9ffe8000a4bb04c002a08013f30088e0803c08400e1000078806c,
  0x80006508004d5029561012608090c5000db4804e08018490141b880847b0910002a084043b0005e4800408001cd06707480321a4110002a080001732b66c802a0811a91000278806c181a50002a04c26400060800e8f3e5c9081ce080a3db0011e481203c23d40040bed2ec00420c6690005602403400a60261d8005c087dd1d0001008060080cf070005c082e60b0f7c014c080236b001cb4802a080ec29005008800401e18000600564c0001e2dfef4003604a328001e21633c003608744dd000150801e02df24000c08002b32fab4c809e234620000c0801b25000bf88088a04358001e080006b080039710d5ed002a03de48002a08009fd001d34805008172e50016ac807e0800eb700228884540800a67013d70801e0f6c54003e02d39800122f75e4000608030cb02b65880280800035084078808a080099b0056ac80322acee004741576480060,
  0x8000670ea608800618ebdc00cc359f8c005a0802bf9000bb080700800f3108acf0803c08003550084a880bc080adff002f2080660523b40112080827b0003f0833c080096b025f388336083f5530003b4801e080138b03afb080381109e00028081afe70000f080448ac44800180800335007bb8809408002f924fdb0800219be6c003c08007c90250f4802813fb54005008ab8c003a08003adbc52f08054031de800a808003b3098bf8800801c95800a811e53800ba0805dd7000364809008036ad003b6c80480216ec001c2bbdd4005008003730e5424802806c42c002a601788002c3b89000018b610b00048080116f0517c0802a0803bb7008ef48070064eb40102080648d012a38861e22776c0072219618000808112f900011880280a5f78003c64bbd00032081b0e50000dc808208003cb0bf568803c0388b0000208015911697b48006,
  0x8082930053d8800408128ff000330805a0dbe1c0002081ac5d0000c8802a08044c90097c4802a02f1b000400883f2d000030804a0801f9d079ec480d008000c508000e32eca35025a16614801de5bed5c00c00d161c0006084e10d0000c08038dbb6f002200806ebf01e090818608012cd053d0c801a550c10001227490c0048080e28700199c80062017f0005443c0480010080d1ff0008e8803e0800cf11bc5a4807608004cd1afd608014033c98007008003b90b6568805608024df003b8c806a08040b100ef28801a1264fc000408006850bd054806835e20401a8080064d0a17e4823608524c90001f081f8418420003a374484015e0a519000943be7b8006893b60800100800301079e48802a08013d507e1448018080094d3d5bdc806004502400183b4aa40026080864d00a1d88034080528100063080e4081096300019880320800cb9005bc48012080029321d360806c,
  0x800e75011a58800c08005d5003c1080240803145098fd88006931064001208005a77c04a88034d52a30000e0818f9d000574800406432c002008020c3072df480583441fc030c59ef7400061c1e08005c08008c300442080180800679006d70801808004090ff7c0802a08001b108005bf00940d000c0800ef94731ec803a0800059080074504db21007236f4bc002c3142c4007c0807dd5018d14804408001391b506c803401fb540092080083f001b88801808005650cbdc880ac0ead5001bc08072cd013cf88020080142f0dbcb880ae08363d30000448064098594b0000248524084103300033480640456b4002c0813d9b00019c8012080492b00e288804208014400dc1bef340092080018d0174c8801810a3480022095eb3300000c80960803067043548806008000b59f3318803c088d35f00003080060804ffd00d65c803008093ef0007ec80a208000c1ca7ac080aaaa3ecc00240e5d6c0012080ede30002008114,
  0x8007bb047f508016029454003208b9a000361bf9ec00287b957c002a080031311a990801e207ccc02c4416f3403c2052fa80018053798003608000c5ad9aac807008001394a211c802a080001d0e0ce88030081b99b00025880960e9214000e07c75000288f2a40004a08000e5080028301f97d005e0861787000150801e0b0c6400260800359027a8880e416bce0000c0803bc3006e78805a080337900e11480a202f470004c73fba8003c080092b004800802a092ca9900003c80080808281002054805aa97138002208014a100d734804e0802c1709283880d4082420900016081de08013d93a2f3c802608781c10001a88022a6886400241a538c007208008416aa7a8801a052cfc003c3ba70c003c08008efcc574cc0160802231000708800c080732b00108080961eb28c071a0800053037e60800e02656400220804997000e40803c0801c2b0035288020,
  0x8021350092e880b610241c0028081093d000294802c0814b010014cc80ee05ea5800e40808e63006810800e2ccb240012360550002408000c70357f8802a080094f00977c805e0266b80014028930000a080074f7a7f84810a4a81480054080715f0137c0808a19610c001c08027a700111c80ea0533a00074b006a800fc08003b90b8540804201febc0060080211300091c80720800e5d01b3e880540bba5000b4072f58010208003050ac9cc828008185cb001734801208018a7014520800698094c008c2dbb84000a1dfc8800080804d8d0011d88028081ed2100019880140dc16000340247c800120803e810034a4803e080039726be38806001a978001e0801efd000a3c80660810f510054d08196080015100b30481aa08004fd4dedd080240c0828001408046c70028a08004151d5800860801ab1007dfc80100801f850046d4801a3bada80084,
  0x802203003a008030080009d01d1a0802206d65c0008152f9c0096080545300176080d8080072724b050807c042708004e01c85400020800259016ac880ee76c44c0026092fc25000010800403c13800500806f0d00027880100808fc9000d3880ccc48b70001a0e36b4000a08003590179e88014445360021682766c00665a221800b22150f4009c0440c402a802d41c001608004931b4590805c080cf9b000638819808004cd0646b8822e081981900061480600814a17001984801c080109d0df13480841473cc001e11f430001e0805d41003b048008080f2b900032c802e080faab00040880360808ab300156c808a080097100c82880847c8ea0006e08055b7000e1481420809f950066c080080809e2d00049080060842df90001b4800c2eaaf400a808180490006648064386d2400ea03a920024c0802ccf00fca8824c08014b700405080ae08002a5006bdc8006,
  0x66c8800be080040700936c8030080a09d002d2480921016380072081943b0000ac80840df084003c59e37c000a040bf0002a080314503b364800c14430c00060809343002b9880720816ec5001efc829c080099b002a8c812c080e1f70006dc8052061380006008007cd0021c0806605117400440646cc00400806f11001b24804a656b28001038cc58004208008db1acb748264080011b5ff4e4828802745c002008403ab00014c802808020b100168c803808662400660800329009dd080220805873002fdc8006080002f0549c08048080045500d47080201994b000400801a9300117080380800ef901d300803669d90c007c080026b0061748014023edc002e2ea6e8012c080028d1cb3c0819a0803bad00679c8024080363100febc8018d31344004c0800dd50024e4803c15789c00620b8dc0009671b26402ce03c258022a080c5a10002848012,
  0x2b9da00014095e480054080016707d110807c32a018002c06088000240801d4b040c5880fc085e02100014080ae0803607060e6c8072080010d08001a51efb010046080013900eb448042080061f005a308012080024165139c80120801471001ba880c608006f100ed0c802408070f900174c80300839d430003e480a2b1b49001280816c630000a081bc41cd38033c0b7b90015c6b6b8800640801b590455108012080cea70055bc8038053384001001dc7c0020020f9c004e086685d0000a0801c25042800060218dc001e080049d400620804e080e2570034ec801a1421900016080085f7adce4803c080092f9a266c801807e51c009008030e5000fcc8272080249b00768881c2080118303eaa480120946da9000010801008129d3001890803e08127790018ec808e081b2530000a8802a089decb0000fc805a080183701d6d0801204a34c001e20a690001e0fce1c009e0801ef7001b088078,
  0x83b6a7000050807001f0b00078083643d0000c0803e2472c4003a080ece7000f9081a409c429300001881a608014b1007e1c80fa1df958004a5147fc006a081140b00012080088e0b10000c02d56800720800329625b2c8016082e181000528803e08007cf00c794804608000d30355e080fc06d7e8006c08039910281d0833c08004d585996880e4080011508003c7011bb100200814009000b9080481969c0003008037070078a0803029b700004808000d302d7d0801e16b05c002a0800223031ee0803408043cf000be8805a01ae5c002c0803623000df4806a083dd89000288801e4eaa040072080a3870061988020080013307b778803c67124000460844a1d0003848054081a9d5001e6c806c1c9adc01c40580e4003c0808b9300262c80907da82400180802011007a2c803006d9fc0252083e45f0001608006082a7b70008d480f40896cd90000248024080006160875480d403158c00ee,
  0x80195b023d0c81f819313401a00800067042694801208026c90163c08028080148d037650802001da10034203b9a4006c08005cb003e0c80c6080022d03cb18801c08167b30015f0800208011c50048bc801c080027708004d5015445001a080075102e0a08012081f26d00145c803408004250048b4813402c1340046b056e000060801ead168aa4800c080013900c15c803c08099c7003c3c80180987cc00ba08001e700ae6080660238ec004208016971514d0805a026e5c003c80b734011c7e62d4005a0800239080067f008a59058e035864005e1d2320000c4a1258002608004630800745003815001e615680000c0abe780022080259d000bc480d2080d6a5000180807219b5c40122080673100e34880100804d510036a880cc1754a0003c080006105b9688072293ea4000c086c3fd000054803008003f1707ba4801a080a4f300a6d8800c0801b370ea3808004229248005a0800f2926dd8c801a,
  0x809287000c58800c082240004e080625300035c806c080063d080078d002b6d005208306a9000168802c087d80d00007080e2080493d0044348012080011958fe1880ae76c434004437a74400b20802e330481e0800c18de18002c0801b23004b108012080006d04957480643baad400020ca04000ea2b6c9400c008064db00baf48168373624004603291000960800287073884801255b84000a415e1380016783dec002601d900002408b73800ca08daa402760800f5b0408a88306281afc000e08019331d67508046365064003c080137b00ac1480503ce8b40078080997d0097b48036081640f000290801c3d402800200817843000098803c01a1a0004e0800d810031c48052d4d36000064c4f4c001808010850010bc80500bf10f9000004802a080204d007f9080060800859c1b86c803a035df00092080040f7af8fc80ae8fc6f0008e,
  0x80003d08000ad157fc1002a30b0b4001010770c016a080003b049e58801201ed4c000a08000715d93c0800605c574004e08601f90000a8800208026ef00cc0480280801b6504632c800699c43800140800b93011d50c016887934005a080b23f000810800c08020e7001a58817604046c02ee035c9002026cc804002602e900009008014b71afe60802e0801d3500b61c803c0806b2701b42c805c08a41e30000a48102090db63000050801c0814a010013c8812e02b8a400b8080085f0123b48042081e2c9000438801208011a10094a4800eb5d1680012072e5c00481b9f1c007e080020b0117e8802e0a0b65d00000c8012080048107f458809c081b6770001208138080130d028b90806e3378a4002212b0d003f0092636d00003080500801d991bca90805a095ad5700002c80ac08010f100167480320575200076080b8190001ec82e2080009d294a50806802876000065487ec001e,
  0x80033b011544803e08004a3017b58801208025f9000d0c801e08006fbc4e3e8800461cc50002408005cb05c328804a08000e30800137220ae5000a1b8e20001808030fb04be7080064f2e7c0012409680003c0830b63000108807e0803497000b9481861e510002a00807aa100294083c00802be70378c08030458a60000e0809d61006bcc804808004c70065fc80880803455039c9c806c0914ac002c0800623c91f8480820c01b000500800a67065870802a08010a542f55c8012080b587006578804e0b6a44005402ce64001c500934001e0800a61104b20803cbaf378000819f708002808001f3014f28812608064010009b4800e0800c8900856080480fd610002a3a1d2c014a080260506d19886ba081be9900009481120800c5f008490802a080024b01a5a4802c080017f00b704804008646c0014081a7f10000948048085af1f000104801608090c1005c4080062b701c00540810e77000dec8026,
  0x80170900b03480f00800f7f01b09c82e40803eef026074804608007f709f6d8800242cbd4000a080002b080016113af71000e06f4cc007e4572c8010c42c360009e080181d01403c800c0803ee700048481a208002dd4b4d58803c0800175080026b05c671002ca50cc8005408000c5036e5082fa08026690d10ec801c080045d1d7a74802408002a501a6ac80188eebf400780806a07020d9c800e03d76000e40800b470c27b8810c08001152c18408270949f2000200c3f2000420829503000884800a05ec68008408d7800092071f8c00340d0df4000e03a568004c08001b737c4408020566b00001205fce4007c08020890018cc800e081c4410001788016091cad900003c806c080263500e4e4809808005c901e85c84aa0804dc9000d408360040180009c08005650179d8803a08006bb042e1c81020803d1900a230800e08002cf01217c80b808700d300015c802c0803d2d00a18c800608a3e370000208016,
  0x8466ed00012080245956f8000619ab1400240825d110001a480208824cc001608012cd0ecc5880140804c79018d1080881112a0004ac4f1b404201009dc02be0800a9f00359081c273178c002e049350000c080002f080004f822649000c2133c00030080a2890014a080540800a8b03b8988008080033b004ef8801208000c101c69c800a0802ff9026250802a080008b08001330a51bd00a8080016f08001cf1362e540185b0b54000608004551bf2108008107800007203b44c0052531d38001822531800ae0808717004bfc80380803cdd0041a4816008016e505814c800e0d4e6000287d079000aa082ccb70006748058027bac00fc023784050a8b41c0008a0d9df4001e08004934b0390800c45421800081e6578003c080094303dcd08034080151702038880080efe18002420bfd0001e08069c5009aac80243dc81400469754800012,
  0x8000b3373974802408039e50022748048080c77500014480200ffe0c004609d248008a42cc540026abfab8001c080023906b8b0802a03bc7c01340800dbd02e65482be08001d3099638814406dc70007226020c02986977ac017404866c001a080f697000820800c09f3faf000008802e0801e2f01f674800c06cd2c002a08003fb006c008024081125d000c18800e0229cc002803aca40012080074b0109c88014080025703a700800a080138734c16480eac52ff800da0800e270caa14814a1995d0003a1112dc000c080187701929c8012070260003208000a308000fb71edb50012045728041e0eec4400b00800ec32207d480529b7af8004407a45000160444e4002c3e16940022081d72f000a6882220ec7b400bc08008330103848006080085120fd408024080233300105880760812e870006b48002022a9800600791a80034,
  0x93464d00003c80b4080008b6e1aa48032080081501018080ae17c314021c8f5a140198080493700034c80520800a85009168801a2d9c2c000a05163000024458640006456d40004c524f58001e0a617c00a8080003d40ec8480660800fd1001470803008059030230d0801e08001250236c48030080f6dd00099c803605cad8001e080521f00177c8038080413f007cc4805e01e3000060d03a40041008002950155e081980800a13001df080460851b3b000144800208c0e9b0000a080280881d000300800335007d70803c08049ab041aa880180867a990001388020267778001c0800b15091ef08026085962f0001cc800a08003f5018e70814015eb9002e20800c2f176e048006080006708001cf1c6de1006a0801979001f2c800e0800ceb001f1080102636d000024fd5cc000a4d57b800600808215004758802c0801ddb0079a08046080144d036c6c800c096fe4003608592670000308042,
  0x8cd3c00264ea250005e09ef2c300000c81d40807e7d00075c81aa123ac80092080062b03cd3c80420381d0001808029d70227608072dcde4c00780800e710029bc80060802573021c80805a51a744003c571fdc00060804513016058804608004c7028bcc806c04386c002422299c00081767ec002a080033b01ef58802865e878006208040b7002b9481200b9a8c002a08023e30d5ad0819c0753d80062083a6e50005ec815408080e700057c81b80bc4379000004804c111a44000e08066d1002fc88016025bcc00a808002a1080031d01cf15006208054410223a880a00802b13000d98800e08a4d1900002c804c08010f3001af4802c23d464014e081c303000ba0814608126ef002354801c085dc310000fc80a8080de830008348014792b74003c08224400580801ea1088ee4807e0800a75150fc0803808098dd000af082be2bac5400a8948e8c001212332000ca,
  0x23b8c80018081e62b000e688024080489700f8b080060244c40010032d84004809e75400080257ec0022087f91500018080420801ad51acf34800808051d300377c801006fbac00c20800dfd0042e8821608762c500014c834015fb640224241b1c0096125348001c080078d823110801e0802db3014f64805a038400005a08003fb01ece4800c030f3c00a8190d34006805218c005a08030fd00092080060801a17015b6c805204d550001e080268f0007a48038024e44000a080026b080028d007231002a08003b9021bc4801e0800a2103c1e08018098cd0009ecd0cb4000a080b8bd006a20805c96d6780018734788007c080298f0c8d00807a04d54c00820801e2504879883ec08033cb04edd0806a0220d400420804ed70037c88068062f78002e08001a50380f4804a04c07800c61687c4000c054c94000a08003a1388fe08012,
  0xf7e04003a09412800ec080b7f5006700828804e490000c48ff38013c08002d716fda08044834f980042080158308e46c807208000b302423080b80826bc700060082e408006530073d8806608098f90023d480580800a7585e0cc80061985d00018080002f08000530b05810084395bf8001808038a7001c38800ecd0edc00d002619c003e0818a3f000fd0800a116454013e0499800048055830001a0bc3907000004805a080008b08000c78ae4090090026648004201ae3400e22c7f60005008006474f45008030085ccd5000260804e08009350720ec801c04e9b4005acab168003c0800d874b13e082a2bcf1dc003a02adc8001807e7c8003208016131165f482a645f59801200801edd0108888064023a00001808001370e2dd0804211cd6c00620804325001b8880d6080e45500072c81c808024af0029948038d05eec0040080af7f00033c80aa,
  0x80005302fd5c82b2162e5001ec08043570005f8801008007eb6866b882be01bcb400a80800d810ff6548054083bee500009c80180832b390000e4802c08137fb0001b48052100001795188880381139380004206d600014081a3f300012880100d1cb800a8081c8910000a8803608a7af500009c800815e62c005e0824c4f0000908062080a90700ba5c804208017ff000e68800c127c300018216d00005402199800340b51d0008a08006550d9c5c80020d0e58001250ecdc00d20fc550034808004c70a47808028080004f177ed0800e01e00400fa0800a7b005ca080782f34900114201e8800140800ae504a3e0800408140990030a880620801e4d003e6c818a0800c8900390081e6779e4400500e8e7c001e082997100020880043330f00074afdf980036605df4002801ab74001a0800bcb2ddd68804608085a50060cc803608000a3080035f01c081001a,
  0x35038004e080010d01e4c480402b8d8c004e080ddf5000a208038080040919dd10817e08a9c9100003c81c20814495000c3080da080061f088124818001cdec006c080009708002dd108ca501e009db5c01360863be9000078806c08089b90008a08024080771b00310880b001a068000c08003d7144da080520800ffb04d2bc8050abd65400040295d40006081651f0004088012080015d041f7c8002097133d000020800606584c00220813391000990826c10ff28012a09e87400020283a0005a04c814007c080235101a2a480240801b230396b480320804c1b006d7880105caeb80002089296500003481a208000a33cc120806c080062b004de8803e0819d87000a3c800a0800c110136c8800804e358003c37ef5000840477e800a8086c5690001788034080bcff0004b0802a08003d1005a548060d3fa3400140844cef00004480a2080035f01847080ee08044170006fc80907f3aac0050,
  0x69edd4001628831800bc08279a10001d0811209da71b00000c81400802239033b14801c7ed86c00623e06b002220800a7f01654c81da0b2d0800601058f8006402b8f000c6093becf000024801a080077316f790802835aae000360898fbf00009c80fc083a8bb0003b480800b64dc004e092ae0003c08008270041c88022cc4824002608159970001288006080cfc50034f4802808005d102610c802c0da47c00300800cc7053da480460800139052e1880d2657da4001803beec00f64c0ba8057608004c712485480060804e91027c00820c0314d801300817c0300013880ba08000d3d65da480020a57d0001c0800bc307a6b8804a080243d005c848012038fe0006c080220304c8088004080003b080003d46ac410030080055d0479a0806208033c100218c80060814b490000d0804e83869c0006080005311f0c88016080370105283c803208163f900165880a0080011b080028d013f390020,
  0x80366b00bc64801208007cf8affd8852408134270001c0802203d854006604bf9000540818b800200802c35067b38800a080036d3e556c801455aa8c004e0800295036910800a08017e9009d5c804a0859479000098800a0801d75001b0c80060800bcb0086b8803808013d90010e880060312a4005a080881b007f58801208027ef00541c800c7f7c2c001e080035b9d2880806606a6f4019608071c900ba7880f605ef5c01021b90d800020884a150001648024042af4008e0800e953757b084268c17bc025e08004cf325fc8806e04e41c00281b16ec006c0962863000024800212aca0002aca2c64002e0d7790000e069a4c00342f856c003208166a30003f88024cbad400048cc1ed00060082a145000d90809042c8f0006a814dac01b008054df0203dc8002055838004e0800151039bd48052080d04b002fb8801a5d385c0078,
  0xfaddc003c0318cc0008080076d009f1c800a08024dd0024c0806008ec8000242cc628015e17242c00063b821000480fd96000300800d4f0e2b8080a008035c3000b408012081093300110480c205a3f800c60800167555b2c80e808006790104f4832008002ef006494807608001df044d90801e697f44000c1055340002a3aed8004008029c300892881620800a970041348188081d9ab0008cc8196081dc5d00007880800801613005ae880160800083080010f72c2ad0012080f2b9005fe8802c087f9fd0000b0800613ec3400280387cc00540804aef022a9480840823d4f00033c80860800fef00488880100807fc90037088074167dd0002808003fd96e2e08020080189b001be0807e0803419003e0c802a08002d701a810807208010f11616e4813c080004326a00c802008005c9014f248124087757500002482d608002835d1b008062d4a3d4001801fc6c002a09b5b8002208476a50000cc8024,
  0x800199014d0c804a080545500ad80801e08084910005fc807c036cfc00500800e7d01281486d20801949173cc881aa0801b9d003bec80160803b390677e880240800f43002dc08024099c94b000018803c043c80000e08001f7009bfc802808008290b25b4805a080078d077760800613dab400060802e390056b880ae080080f002334809622e9c0000e0803be1002af48006080011908001fd0375090022080017f080035900d5b5001408002332e2224802a0801acf026818802208018131d82cc804e228e88004809456030000188024080002f0709e080ae08010a5005d3c80380804c610035fc80ac0233940026538090001e0800a8b00b3ec83b8080094f13cfd4801208001cf843d208036242454000e080f2bd0001d88034080b8c100681080480800aab296fa0800608027d10031bc809206e03001d484b82800e80808c89000fa8801e0800653008cc4805645bd7000b808000970196208018cc68100014080024b026be8810608000c705a4ec8090,
  0xb4dea8006e0801549001f04814a01fa1801920800cf708723c800a0800097080014b01e7b10026080d6c700049c800aa70a300018a1e74000080de23000300809017000190801c08004d511a708800e3b87b4003a1d28d800b40802aeb051ae0801e787a1c011c0857f91000034801c01a484009608004cd0377e882a65d843c0110081cc490017ec842a08006470334f88144080013d00d80080201a0840001c04db08000808003b3004da8801e509ca4006406372c002601c348002808003fd0c3828801e080031d02b20c8002026db800346e5ef00014080899b0029488052223194002c238cac001610000b30922208054051708003201ee14006a080009508001f312de01000e0c61cc003c0277b401020b624800660800053132df4800a08031d5006948803c08034d301fe90800624e244001204ff200014299c180052,
  0x11db0c02f42e71440006848140005241b3a400c60800fb3056310800c97573800084df288001e0685c400040804b1f009e1c808a0801b2300405081b80277a001c86c44f0002a08c834010e0807133000aa0800a08000c5017124801208000c1080015147aa39007808023950141a88002080065500f9ec803c0800e1704b9c4801c04d25c00ea080017b080023305e171005003d8700058269b20002cb63e28000a0217ec008a0882877000060806c080a76f001ba88018080667d00d0f88042080051108d39c803c08a4bc008a51c85801ee670dbc006008327010003f4801608000a3db9fc0801401ca98001e926c240076080340f0005108066080015b54a07480f00803bc3001e3c80365437c800120806785008f9482cc0204d4006008050d500b2548006085d72b00005083780800bdd003860801e0ab274000a0800acf4c2e708006bb7ba40006,
  0x80509f02214c80f208018770c9ba8808e069e34003218171800c603172c000c39014c00300801e89000f1481609a52dc044a074a90001208000e929e41c800208002b3022ad8800c13c490001c0800083cca12880142f9b3000180df3a0007e08ea3f500001480d60804d0f002cb88162b1537c00560803347003d2880100b6508002608004250bc4a48034080214f0b8d1c8018585d8c004401afb400520801ae300325883c8889b58002a0800e35001c5480541be534007207565800460800aa90d6eb481e62a1a1000900846601000090819a0862c03000034800c6c0a9c000a0800a9f3edc9080380800125198ca0801e02759c00520800df352aac0802608004fd004dbc804e080187d002a98806404f9b0000e0800935a608d4801608003c75e57f8801e1694f400ba08c5d89000078807a037f9400780806a67007d2c8196ad05f800aa,
  0x4a4ff000120362dc02dc044d8400c208006d301db1080280651c000a4a138780024cb91b000d8080164f001280812654db44016c53e32c00080800647598d8c81fc0809e47000d8c809208005e783e01080042386f8001483f3000016080001f213dec80121dc790003e080300d03337480462d2238001e64d19c00f2080146b0232b880acd36fb00008801160006408010fd2a84a88024d20210007a08002c500d4e4804e080ff49000380815a0237cc00a4cfe5e400280809f73004d04807a08001859fca40807608014b701221c82e42685ac02620800107080059f011b39001a0803d3f003b5c80c4080031d019d348156080085fd5252080240815bff000108800e085512d0000348012080017b00e038801c1db4a000ae0800ffb400bfc8012080c5c30001e08012080253100525c800291e7b8001c08080150057c08038020dd0003c082d5e700069880d6,
  0x803c530310ec800808002dd008864802208005abc63d0881500800101017508806603096c01a461f314044a080017f439260819e1f3be400560760d80016130164007a081bea7000128800c08011c341e2808018080016f016bb08048080021d2eaa408012080201b0009ac80180800a31a4923480d2040348001e029ecc00282c13cc003c428a3c00320801e0b004760804631c58400260b597800180801565001a4880280e638800560800abd0022c480be080089b209d60806207477400e208019c722ccf8803202c2dc027c08006a1597c34842c080f01d002924803c080531d0007dc806a066fd8002c081565b002f00800c080d1690001188058080446f005ad8801a08014bd043d0c802e0812d6f001518803c0800fb509d350805c0801727189f58804c0804bf101272080e00801bef038f608010080008b0800425044a01002a0800d4f028e24801208071c30002e8803c08043bd009db0804208034570006fc810e,
  0x910e540230080a6910003bc801e08003370056488018080012500d1c88054523e400060082ef4300008080b40a217800484b9bc8008a081458b000b84801631495800020802a9d01d924800c080055100815c80941441bc0002081546d0007008064896f280042279bc40002219ef00088080037300fa208002028b2c00400801bc500834c801269a4e8000608020e30432fc8098080049d1ad43484fe026bc002700810003000ca08010080040f00f6c08072731484001a08001d3689348802e080067f2274248030116c94000608001eb014760803203f334002e080031d0700e0806c36ed48008c0800b2d03293080a203132400c408000c107209c801e08002cf208cf88026224f14001608078350002d08002080ae6b00098c80487a45ec00221d40d8006806255800100852cf30000a8800c0802149008d908084081048006e09c7640058,
  0x9c080008e0bd2dc001e080002908000476175f900120821c070001d4802608040b7003c288034b751f000068bd154003c415f4400c008f426700003c8098082266d0001348012c9006800340800ed10225f08156275634006c0800f5300485483aa1a2c7800040854bab0001b0803248784c00420b0ab80030058498000c08007cf011170816808032c903b380826408159070000b8807e8e5a04008201c518002a033f54006c0805d3100f15c8042530da80024cf4a40002a8bc95c000208805510000b88030831cb8003412db60001814187000420a90a4004e0800581003870806c0a1928006201eb9c00ae0836473000358806a080038f100bfc802a08005991c4df08474024d3800660800b9900255c80a8080101f58212c801208011ab1f20188050086f7090000f8806008010a508ce78808808005db06a068802008000f108003e5018d290052,
  0x80011b053f1080bc0800283080040700dc79000c08044290013408012065a2c023e0f16e001da0814bc00d408045f700788c800c080214f000734800a08000a708001e70aafb9000806ac48001c082f1d3000090801465f828000408042b5009720801a0816a77000fa480d809cf340078061804004636fb400026080585d006c4c8010133014005a0842431000420800206a61c00128fd808000a0359ac00b027b72c002e08006653f80b880088357f8002808006bb1d57e880b60808759004cf48070084ce4029c08daffb00001480181e374c000a226e00001243bb0400740c537400460481380212159a0c00ca080002f0a3c508392080007f080038b05fb9500060801e95002a80800c066bd80034d85100003c089ef3f0000188054080137b0034e0800c07087800c008000b30c043881be4ef3d400f6586ea0002808000892d11708008,
  0x21c2ec002808003050915fc801a4732d00088080f881001ec08018083219d0001b08036080876b0002f48026080010f0617d8803a0d6c8c003608023b1007b188074080d2830004d0800a080061104a604801e07a7c000360a5864002a080139d00a38080800d4180022e8a6c7c023e080095f00c6188008080247f009c58800c08220df000080800a080cb3b0005348012080016f018e88801e080108700669c8032cd9a08004c080d74d008130803808033ad009b20813e08001e703c37c821a04b4b000620821dbb0000948042080025750d29880280800fef012be8808a080015d9d6fa48062080183507be80805a0800a7b0f600480be0823e210000f0804429e13800460f71f4017426cc1c044a0561c000069d7ebc004a31a9e000061e5854001e06b3380096daacac0022082e4350006a8802c70b5f00030409cf0000a0c9d74004e08005ad16b9008018,
  0x80340100240c80320f0f40009c04254800549c9da0001e02360c001c1313ac000e768b50004c16f5a800c815c908007c3c4d10003ca757b80074024a9001183bf6a002e4080021d0a9f8882a60800edb0053cc802e0800cc702bb90801e08000590898ec802c69c164000602f69000120804a1d01db04803cc0a5c400060809f7d004e28802e08001a300eb44806c1df6ac00f602e698004817e5a8026c4f6460001c082e96700064880240801ca3023e20800e08015b502e48480d80802c0f0267bc806a0808675002940805406bc5800080801c190071d88064b1204000060809ce30008c4805c0800b51022e5c802a08000b30407d88066dd332c004c3d31640012cbd120011008005e702378083a6c230ac002408000df02b23c8030080a6cf00015c808c08000d301321c807e58cdd8035a02af040078,
  0x62d180084036f3000140fb0f80078429dd80066080188f002b9c803a080eae5000a98801408000fb049c70801e080124700854c802408aa0f900002c800a0800d7900931880d20801f9d156fcc80f00871993000024812e2285f8003c080617900050085bc12bf28000e12b144002a0acd38000a0274ec001e0800c5b006228806e0800607044b34803a08023290b4be88024b778f0005a080972501041c80560796f0001c02bc3800560800fad0036ac800a080017b05c838800e0fb714002a0b8d18001cac965000560e7b0c003c279284002863c6fc006020b95c003c4b090c007808008bd11f394803c0364440018080549d004284803208002930f8c088024080015172eec0823e0800265069ccc81e2080003b080015b0a6901003008088510002e08298081a9ab0009908198080016145f9c081049936f8004608000c703537c8066080011506c420801e,
  0x8006d305c30c80b4086838d00013c805e080020b08004cd0076e10020096143b000020807c08054d1007c0881940800737012a00817808f651100003083260805e69010b2c80222f4d800020080227304c040801e0f625c001648bb680024156330014008102fd000c1081da081db570012ec801c19ec54004808000713b18f4801e92df78001e371d84005c080471700075480040804c610017c4807a08004e12546f88004080567100ac20803008003373a8600803201f4440010082b5830000848060b80944004e69de600012080044f0231cc80440866adb0001dc8042739eb000400800ae58ad6b080027581040030d97624007e080421901ff10805a0801b4f003e8c83240800cb90ba77c810e208e28005208037450111848068081e1f300007c80464af508006c632a60003c0804417000798807e080510d000e7c809c03f66c00360800607002d18802424dd4000080801319001670801c,
  0xa6958017a087acff00013c802ebf0fe80380080b80700087880280453480014080ecb9002b60800a3eef1400089a4b940010080022300af5c802408002dd65727c804a0804d29014200802208a1a401d401efb400ae1c4fb8016401ff90028e43c90400060800a752c1fc8804e55856c000a08003a923df18800c034800003e7b45ac001c08000a30181148008272b9c001e2d6d00000a0800ec3004b0c804a057e080064080830b00063080b00800e5d0558d080280801ad700a9e0801418852800660c191c0346080041b00f12081be1c2f2c000408017f50013bc80540800259722064802408004ff0c726c818c0a188c004e062c880014033d9000be09a92c001202247000500800bdd2352d08028080015100e88080c008000b304e000807e081e0c50008f480324e4660000c0800047108cb880360d9f0400cc,
  0x8000e901f5bc80460800a7b0026408372024414019202ff2800c697110c000e377410001c172c9801a606abf4005e080023b020130808c0c65d80042080083f001ec4801c080502900336c8020a2be2400060801655003a7080a212efd40154cf8c0400440800bc3008aac802a0f7a98000a18cbf40002080062b760d3080821d57dc000808018e500397c81660800bb72ed1f080080800ae700b1a080b84079d0008a08008a5159744802a14ef9802064a743c00d24510780004d51350004472065800165ef56c00864f9790006a2caabc00546b74a400604a33f401680800ffd3d8b04818e0372c8020a08003ad024ca4801e0802a2f002518806c08490810001c080460800a85006b4c80027514f000100803a87036510806e0800449016274801c2f085c00020805f0901cef880700b80680098,
  0x8001eb009920819c0f1008007e08043af004ecc8032084054f000188802a08006d9091d84800a080325d0010e08026235f0400220800281035c10807e02f58c008605120800d80b459fb00000880060dd0e400760dfc2000260800061080044f051e8d00b20809d3d00027080320bccfc019c08057050023dc83980803dcf058e1c804604b528000c0800463066780805020e6a000340814db5001a28808a0800b9b004f1480020800b5d0eea6080b80800755047670825a035a34002208008e90c8d788038080125f01853880a208284b900083c806a0a66b0004a108ecc002804c4f400960824c37000c6080420dc134007408174a9000f94803a13db800038917890000c086cf550001b8808e080baaf000144801e080010d0bade0803e0fb12c0012080016f070600800a0664d4006c080005908000b318b245001e080079d02b728816a2f9b9c000a160dd0003208877610000948060,
  0xc413c00720800c89311788802a084fefb0001548058080a7230004d48072775b300056055f6c00060301480058089a180020080026500c3688004080020b50b08080024ac93c00160800a93645e708044613bb8004e38080c00ae0818941000890833c04788804f6484eb4005c081e4f30000d480880801b6b011d0c8014036a9400100801345001c8c804a01b608000a393534000c1034ac00480802fa500135c800c1847c40180084584100036c8042080fc59000bd0800e08002c503e4bc803604cda80066181cc40036a59250001e027454000403227400921719c8002254c77400500800b99017744800a0325b000508afc70001c0800c0b46f668808c08055e70006e0809a08005d518bd6c816808002930122348032365668001e08006792e7abc801e080c24d0065808018080560b000350810004b6300038,
  0x807d3f000d84800c08c86c003a0800bb922e8b880c00800293007e78800c080113900f3308062086d5c001634ce00009607a0ac009663f4c800e6225e54004207bfe800ca0c8b44034a0800151080038f00ab7100880800095080013d6774610036080012545d68c803808003ad0173548052049da000060812445000d44801a12c0e000c601bdfc0028059c4c00807ff60c00d06f8424003c0a1bad900000c810e08002e7080059f007a7101d0080940900b8d0805808001cf02fd0080020804b0d018dac801e01abc0002a07f9ac003c071684002e08007094767d8804a43bdfc00a6a681c8000813c26800344f8e400018080184d006390800e08013c3000f7c802808001612049cc8042080201d001f2087800818c5b000ba080c82bcb100036080d52300158c80224944600020d518e000105ea88000a808229330005708006251a240014,
  0x493dc001e046238001008005fb005c28803c0801297004c80802408852310000d8801e08000fb01fddc801208000f117bb18802008001af08004b100ba29000a477ccc00062405b8008a080fbf30000fc804a066890000c4b7ac80096080041b01edf48004083db6b0000cc806e0819283000ce881240823aad000960803c0e65c803ec080d3c9001d90816608040db004fd4800808009fd006f048046167e980018080187d00f9a8803c0802b7b00540080ba08001bb02376c80ea01f9f800ae0806073009edc801a3c1b68009a0800ed10435fc807890bfc4008c08011c300356c800c1211b400780801025036a9c804814bffc000c808394002808172bb00186c8038301664001e08003d7782e4080961ba8640082080013342ddd081b2088dd3f00007c801e03c1d0006a08000a708002510dc26d01220800551006fb880a00aeb28010408a16d10000508148080004918f180806e0800209006d7c8048,
  0x5feb400242c4e6c005808007c32e4e2c80fe023b70008a081f1dd0003d4806c0825129000ebc8034080722f0007bc8036080006d056190800e080518f028a5c80160834ac9000438801e0800ab5041eec801e6b11b000963cb70c0036096318011c08002ef00dd6083480872e4500007083123b471c009c0800cf1072fec807c08005db00d65c800874d05c0076198c00000c088f38000c12e4300030155970000c08003df04fa5880903db5880006080016f36657c807e08000250d0e30803074a570000c01dad8006c08856f300006080020802f510055dc803c362a7c002808003f101476c802a080149f00abc08020080d4270006808006c5bbec00161e69d8006608008db00f45c80240800a9300c0e4805a1e9d80006c080ffd90001388068403478061e02be7c029428d644002a080733d0033e08046080071331bc6c800c16f0140014,
  0x808675003e7480900847daf00037c801077b02c001808001bb1d0ea480020332e00010080103905cd0080182df8d00026c3abec0024a1717c007e029440000a0390cc00740819eb300026c883e0814107000258804a0234dc003c147a54001802d83c002ea138500018143a00003608009772554ec809c0801433005bd4805c0820def00008c80040a714ed00000c805078c86c006c06361c00060478280004253470009808322f1000160800a081f0bb000594803c08199af00009c802408030fd000744801408040210003ac8016080061f1bf3488020329db8001808014d508ef8880221f097401a022637c019208001cd01e82082ee08005f329962c8298452c7c002c08008f5009c34805a8428d800180d59880076080474b037b54800c0800115a7ff34802408000c541124c803225e668000a16ce3c002a080831b007440800e,
  0x2ec6480342374d4c00fc08167cf0002d4801208020c504fc58800a080042d0122ac802a46152000141ebd680022080089f026cc4800e08360850001e8808e08ce75b000024805607715000340800493021708807408002f9358840800408221590002b8804856a9a800540801b25005580802a026994004e0a281000182c99a0001e07aff401400800c0700478c805808004b12e67c4809802fb0400be08001a502a8b8801a03b05c00105c8fd400080800737baad5483b818d61402c013754c001008004d5002ff4800e08017d500ab98805201f914011608006fd02286880de080011901142c801c02133c009608373db0005588020080010700ed58800a08008213af50c802a15dda0013e08001cd1ad81c8008,
]

theorem S0 : RSFrame.seg 52999676000000 52999676997176 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414514515555514114545554554515551555515555555555555555555555115455554555555510515555514554555454515515555555555154515555555555555555555555555555555551555555555555555555555555555554515555555551555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999675991808 0x0 D0 7587 = true := by decide +kernel

theorem F : RSFrame.finOK 52999676000000 52999677000000 52999676997176 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414514515555514114545554554515551555515555555555555555555555115455554555555510515555514554555454515515555555555154515555555555555555555555555555555551555555555555555555555555555554515555555551555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999676 * 1000000 ≤ n → n < 52999677 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999676000000 52999675991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999676 <= b) (hhi : b < 52999677) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999676 52999677 RSData.cov b hb hlo hhi
