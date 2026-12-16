-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999612
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:32.12949+00:00
-- url     : https://prove2.me/submissions/676e5480-8ae4-401c-9932-4d2b251ee479

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999612. Every even n in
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
  0x869fc100003481e00801aff001c6480040804f6d01bdec80120801181045c9080481cbfc000120800a310d398c8054081fa2d00009c8026374ac8002e080144d36228c803e080035f006770800a0800517c5709c8002050f38002e150744001e08001b102d660805adbe94c00fc08008c30cd6a4808647c1e800240211600028082a03d0000f0803e080211300185c80ca0800209205a40801202205c000657f7500068021c4000a60aae95100000c80aa08098dd00446080ca7a4aa401d603d9a0046e5a4ebc00be0806193006c7880263f380c000a09451f300001880140800eed00178080640801231005148802611b534001208053230088d8800a322824000c08002650332ac800c09d0d4000c0f4fd400420800c770026e880980b54c95000008800608e76790000348024301fb40018a3f48c0018073e34001c12348c00840253ec1526,
  0x8f7a4800600219880018085fa47000038800a020a3c00a808091d9000384800808010691e8654803408168970001a480d2364188000c3c5ca0003008003f502d3c0804e0b334c002a033db00036080321700f5ac8072080385f0010808068080d16b0001d0820451eeb800660800329032974805e22c920004408003fb9652b8801008096a7007218807208006cd01c8248006038c28001e08034a5060aec805a07ed98000608000530383dc8042101058003005cce801b00d1ad801740800493015ba080fc080031d0723d88018080576d0212e8805a41520c0050080152900f70c8108556cc400488761ac00240323840004080094311d72c8006080151f003c7880ae2d324c0056039b2002520271fc006003c1cc005208006d9140bc8800c100005969a2c08044080018d01aa988058026fe8011a2d4d64005c080005308000a39f30c50270,
  0x5c54b4004c0819bfb0002c48006108150003c01d9e8000e0801d5305315c805408002096a829c80820a3d70003e08122ab00026c800c08026cb027d64816e03952001380800f6b4b73f080281ba2600014080061109b8e8800a0800a216e5794801275c480008401bbe800540801945001ad08078470e20004a35e05401960800071033c6080120800655004734807e08015410054008138c2349000a40948f9f0000388042080538f00d08480160a6f08009608027b9001fd4801a08032150018e8802a0800101080014b1ad13d00a80800481034c6c80100fd9ec002608bb080046080787900368480060801ab1003150800c08012fd2e2138801e082cfc30000b480b441597400b6080044525f74883b42ca1000160080037300b4c08006127aac000c0801367015f54802608016690a8dd080a20e711c012c1a064401f8080141b00cbbc800408206990005ac803c176f64000e,
  0x800251022760801008005bf0048008068042b500006080062f040654800a081b179000150802a3f5994008a080edbb00316880020801697023a64808e0811c770001c88254378da0034e08036530326e480f008014b7003f9480240802f09048c74801c034bb4005c4ee1ac00040817d400b0080dded0001f4800c0804e530003ec803a050d4800d20837fc005a061260009e0800af1007a9c805e03bc5800420804327015b34805a0ff9f0002a08000950210fc801e024ea00030226a40000c0804d0f00052880320809f6d009fec80160800641003d3880085fb2e8001e3d318c0040756684003812ea1c00ac8e96ec003c433f2c006e0210b00034083f2f900004880080801a890009c880781dbee8013608006a303c2c4802608000c102ce70835a04ec0400160fab90001e7e6684000e0910a8006a08007e14112ac8008,
  0x8062650002f4800608017b30469b08008080019907bec0805e18291c009c0c8b4400920801f01007e28834608085a300cf3c80380801f0f0709648034080095500407480120800a7f003360801e6c9f0c00249ced9c005a08305810006788360039b5800980801727001a688012240cc4003c08108cd002e1c807008b826b0000b480320803feb005438803408eb21f00003080c808736790000e080280800161017f1080120a6af4001e088e8490000f0802a14cebc0002055498009408105f10016508020081da190001f0805408126ef0012b8804c0800083043650800808046e5000560806401d5f800b008005ad0d686883e40a38e89000010826208014d501d8ec81460801159001ea0801c100002b39ed48800c2e01d0001e1abe540072080018d08001a5015031009e080010d01748c8132080552b00869080240801597086638803a080298f0040a4804807f4dc0054080052f96d464800e080095f4ad200804603891c00aa,
  0x51d7500022080107b00b73c80240460ec003805f1a40094b256cc000c5fe2cc0608080152b01420480120ae620005808001fd22a1f0802c0800e21003b088046080013302f0c48012081bc3b0002888042037f2c000c191d9c001431a5c400120800a670020c08042089b19d00005c80400dedbc0050080044502590c800608005db06dd908046093f0c001208338e90000608008080043f0050f0801c110778000276352c003c0800edb3096d480580801c2b00d5b4808c0806157000bbc80340800b295c4edc802a08002e3214de8800819dea8001e021ebc00280800b5101539c803c10e29401080801aff01095c81d6080187d0af2988094082c6830004e081aa2365bc007405ee04037e0860337000058802a080035f0098e480480419e400a8080116f0030ac8004080594d02c2ec8060080028132efec80aa08135fd002198800cc4fe80002e25d3040024,
  0x807105003214827008035bd02c4a4828e086553f000068801e0800a9f00294480a2088557d00002880be05e074000c08c8e75000024805a08028750125108044019f28023882d6b8006804e088004e08072fd000d0c800408000e90cd77c801284c3c0001408005510b313880880811ce3000108801a081462900340c8064a4535c004402167c00161e04680012c45c9c0096080aee9000198801a08016a90286fc802eba133801fe080050b344ba4808c0802ba300982c802808000e301905c801808003012b6404802c02f70400dc080170901068c82b40802d4d07ba64811e08455770000f081a61f66e40006080417b005b4880060800745007f7c802e023af000265c4df400960c4fd8004008008ef009f788042036504004a0890f2f0000e0803408000679f4de8801ebd27e40068085340700011c807808cc491000034808249066800020801dc50056a4823e0b42880014,
  0xbdb51c002432a95c004c0800bf50059c4810808b8f03000024820408002f5215214807839c11403ae0888000150080089f0278a0804231524c0006080016713e1b080200842d9d0004f0807e0800347006974802208003c70c5d308002080134500556c813e0a06d2b00001080301a95f000161d33f400060800065080092302ce09000c5d4260000ea18cfc001e3cd168002408014cb011f80811a0819c2d0000ec8244080025f08003cb01cadd002659ffd8003c0804f250028008030080b9b700022080460833f910005c4800e08077c5005ff8803028d318020a65559401020800287048080807cb5ee5800da0803ed7001bf481560802f0b0807388022463734000218000112fed6080280802dc70b8bf08032101b84003a0800df302f5688056080b4350018d4801008005770857dc802a068928002a46302c001e189e8800780801b3b04bf1880cc08003f17bb2808024189df80092,
  0x8030b9002ff48024080035b1005548050080571f02768c808e0802f270405c0809808000c1012d70823e07c22402cc0bb93c00400808f8d00084c80660c549000e6082371900053c800a02e95000a2c9e7fc0012080015d01f608803c0808f3f004290802608019b500a5ec803c01dad4004808244f1000104804e1be78000060800dc701b7fc80f6080455300f848800a979b5400140807d1d000334800c098c28f00001c80280817113000114803e080df85001898804609a2fc0018080025f00660c80720800095444df8807408773d100002080e8d8cb10076ebfdcfc001a094d0000a0080765500144080560800f25012cf4800a08091f9001500809e080317f005074800608007510351f8800a020754004208021e507ce60802408002c5080044f011b9900200800cf74860c8806608687fb0000ac80460800a7b03dbc080387d1e500048080134f10ffc0802a73897400301bff140016080684b019b60800e,
  0x80bcd100629c84380270d400240850039000064808a10b8c00064030bb8003e08000a7080018501e58d001809cbce900001c801c0800d0f056124804408b2abf000014800401d85c00123524a00008080006d080064904e9d1006678c9ec00060800d03004058802a0806ac100076c800408000110da58c802c09058c004608013ed003078806e080050b94516c804803ed14000a0225d8000c07f4a0001408009430064588024133a9000700800b65271f5080202cfb70006c0ebbb8002a50570c0006c92c980118080690b004698807a1b817c0094080df01000264832c08002950913fc83d808004a91fb2548076080368b03be68807808051f50037f88014080179f001a8081240806e1500bda88030760788003008001615e92788014043030002a080587b002d5c803a624dc8003c08013070017708002080011b02c174804e0c0350001801c24000360bbc6c0088,
  0x80028dacf4cc800401c53c005634a0a80112344d54000e080103f04f4c8805465c500001c0804577005b68803c0802dd3003750801e080115f0b39ac800c0802195002c64800c3a97940090051e1c00364a2d58003801e53800341000011080008b270d81005c0396b800c4030b4000d20800f5b07b32480900dcd7c067e06dc8000780b85300060081ce970000f0800808003590a7840807c08c5980044051040006c08003d708b688802235b32c00260eb5c8000a08020b90477fc804ad310900030311c5000060800b7b0b56dc803c080236b0011b480723d7698004e1a557c0048081e61f000134806c0d9544004608007451954388012080022303f2f4804a02f2a000160a19c400120854f4f000330802672d10c007caccd340096080141b022fe08026182b5401c01cbc540258080002508000ef72879d002c,
  0x800d2d1fc674815e080050900faf0801e080e035002e7c809027f81400a60a66f80054080321d009360808008066070003e081361775c40236080a4c50021f8801003f348002c04663000045e0ff8000cd1dbd000320bd4940004089496300002480c208000e3080061100ff81006008001a30766c08370080214901fb60800202a10c001c038b5c001e0f7db800602e81680008082542f000148807805e1a8004602c27400c808031ff00949c801608000590341a0803c09b7c5100001880361fd45400420803f67010c0880121338e4003808ce01100001c80220800cf1010f2080140350c800240800c95002f90804208b9eb100007c80a60801ee300c4e0803c0804db30007f8805408010690045c080540b25a80042110b140014021cf40006080258d02b5208028166c50006808002d708002e70211c100248571b8064e085a0a10000c4803c08023f90099dc8024,
  0x8331730001d4809808035d50798948076084737500012082e40a5ea03000008830a0800481013434805443c6bc00fe08002a1005f608064080986f001ff8802a080652100102c800208008f90070c080460281ac0006091a61900001880380801af30b1de880180362c8002408000d34b764080040818d5b0024d8801e048dbc004a9d2b38004e9a6834005a088928002202e614004408006f16dc80480ee1b25b002100ea210003c0819dc90008888336bd4584000ecf63b000d208055b10004fc800a0801d4b000858813e080110b04d7e48062080003b0800581042d89403a08001611aca54800e082b2890002388030080026b27daa8801c13b390002c08098f50011788016080035f01c7f4800e04ea100024150f880064080002b72000080e002c0c000340804b770063d880bc086c047000160809c08092d50025e880420805449007ef4800c080b8670006748076080003b08001af6167a1001408000c70634488046,
  0x800083021e5880440802195001ff080d8080b82b008da0805a01ab84003a8e4538002a08002696b8df480420ccba0007a08005d511c8348058addd74005a08000c502aaf88036080b07d0054fc807e531ba0000c08051df000948805c048730000408007c91236188014c0b060003403d0680030695c280048804dc8001264fe54007e4dd37800e64768c4011419ac6c00541553cc001c2df6b4000608001b119aa18805a08005fb715d64805a32c22000c003fde000200800f4d532220801c1a8e4800200800d3f256e2880465f1594012217b5c800340800d7900ca50807808032cf001440800e080221b0065fc807008001a30ab9b4807808006f71f19f4802a08002a5677b808012427df4004e02c34000680800aab004d908084083471700080880220367ec000226ec60002a316034001e1001f0000a,
  0x166860002408011152ca1c8800c080003569e58080061a52e4006608001cd043e1880de0802b27004284804813f7dc003001a58c002a08029ed0013f8800e05fe54003608001155909e0800c082edff00005880040c1b00000c08006fb090df88072080164500200480d808005d52a0e7c80d40800e6b17650c820408002810e137482320800049080009d060cc10002080975d0032cc8028080008908002d70d36a50050081842b000614803408000c10146ac801228284000240800cbb024438802a080018d0ecacc8278084975900010c80a00813e310002c4802004edc4006404a7e40042080cd51003e58801804d718001e08015b502a21c80140800af1012d4c8054080300d0067c48022340608004e08056e7001d4c808608001fd00814080763780b4006203d6d0006c080fca7001538804c084b539000120822a13703c02dc1218bc00640800bb72d0d5c809e081eeb100065080e208065b900027c80a818d0140012,
  0x803cc7000c74805408006a1005ac4800c0805c0500178480729b365000040820def000108804a0804d8100249480ee033a6800307f5798003804d908001008a31800480805b25001c08801a0808eaf0026cc80180af4b4004c2a62f40006048ff0010808569bf000060801408001c137f598808e092b63900003c803045851400240800f47000f54801e5f43d8005408002cf037650802408018b9001ae880c2b7f5540048243614068408032ad008e04802408149cf001eec804c082f61700065480a208058ab000288801202c9ac007a0802c390a5c70803c0875d800a0080150b03f948808c0800fad0292a0800a080402b00168c802404251c0066080015b6f1698801e184a34003c5533a400080e346400100c0b94003c081d0710012e480320cfef800280b89380038080538300b60880c6080398300f2ec80340800d4f0013ec80660801bbf05b578800c,
  0xbe056c002a05775000060f189c006e08043ed0098f8801c08045110008d080181a1d8000062ca2340006052068016808013670126a8822e083be1f00011480d808088ed00081c8038aa3fe404ba081a66b000108800823eec8000c0802fd1003f80800408000c702b938801a04312c003008000d319412c8030027934000a04b2d000aa0800577bf81b4801e08003d7004420803c08001f77914b88046181d34006808025730034f4809012f2540042080280d006d7880242fe220003617d4940022080002b080004f06be5100140fe2480096080215915bac4807e0800fa100112080040800d696e008880180846a75000288800c6b0d30009235b81c00280800af10a7a6c806878b5e40076080144d016860802408000a70bf59880667d463c00ae08010250016b0806c085d78d0001c880480a0a8801fa0af99c034608090fd001c3881c408016d3003ac08036,
  0x82a57700006c803208001df0a2638802408003c70054d0800ac14a3c004a0800b1b012418800c082ec1f000050804062187000060800e1d02e194804a1d1010012a1b5f4c00aa0806f850107a8827c08095090026908358080440b002e2080540802ce109acc8805008048ef021b6880ac080259d000f00805a081c3df0013ec802a1000017628638800808031db0037788036080673f000dcc800a09aea8001808c9e8001e082d19d000b1c808c7f739c003669405800240806c83019070803608585fb000184805208050b7035fa080920800f4d00312480300802113000fbc800c09dcfad0000148016024948005003e15800d008000291d788882061dd34c01da02e8e803f00828caf0000c880580805219003918801808010a5006ac8803225fbf4002a080023b03faa080427505440018b82aac002e08021f500b130802c0800067129778801e0210bc0094080dd230006248008080808f001f7c8070,
  0x1d66c00e2080050300457881040801a05002150805408218570004a88010080730300109880063066b4006208001670263a880240da27001b408000c7167e98808a0800e71003d148090080568d022df4823c08842a500001c8150080085d0061e4802808000530ecd9c814ac7369800180894271000048806008065a1000348801227c1ec002c080013301d77480241bea7400180801ec5001994806c8a47ec00c00ae88400280800829428e8c806e0a8fd0001008009ef1bd2f08002080088320fd148012ba6688002a2bf55c007c0326ac00ea081069100073883de080045d01eb6481ee03cad0000c08117670003c88054689a500048ab1a800030080e93b0015a08004081cc79000c1880146c55d0000c0800ac1020a98802e08073df00029480b4180000508000356c753d000c08135070006e4801e6f714000740811fff0007d88084080187f0075d080368cf464004c01c5fc00a8,
  0x8000c50bd46c80b2080cdbb001d88804808015f70a8df8810e033c6c0062060d8800820537b401440349bc02580812bed0002ac80ae01e090001a0802f29010a8c8012080026b0555b8807008016e50010f8801424ffb0001e0908a6100004c801e08003f1003d78800610d5c4002a08002f50d9dd8804c01fce0004a0ace94003402865c00f00806dc1000ad481fa04d8f00016062634006224806000e8071d3000501a2a90003013727000b20cfcfc001e088fb002be0808cf30003fc8014055604001205ed4800422a6c1c000614f258000c0801cf3010700802e08005ab00867c805c04a11401c6080013305016080c208059b100029c804006d944023008009f50273348028cfa4c40012081881b0003488020102cf8002a02df4c00187ad844001803da0c0070080229f001494811c,
  0x3b4a400fa1cd0a0000c080040908005650056b9000808011f502612881180805243001038806808000e51097988034080059337be70800608023c50021fc806c0831e8f00005481f408016eb0093ac806a146af000080810489002f60802808001bb021db0803008001af0c6390804e08002650b80d4804a260c800034080098f0051488050080085d001e98805808025bd0036a8809253b834003608008590100288606911b04003a34d56800020b9584001803a67c002e07e9a8000e556b2c000a327a68002008016551b6958800c08013ff00dae0808e13e7440030085de5700009c8012080004f080006b088e01003c3ac578001207c5fc012c0803ee10007d4802408011e7260acc8006080315d014a78803c072240000e479b4c00d202cc8001e4040ae8003e0a2a6c00040590040018dccbb4001808002c501de4480080824de1000244813812ab5c003c,
  0x32100021c0802aeb01765880140801c2b00fee0801817ddd0000a24423c0050024a8400f62d21b0006a08188330004ec81b0080240500b7cc80664cf290002c0807be9000308801e03c6dc00d608024d90137d0803801b3e00016080021d3020dc805c7425a400f685e05000826788dc011c082bcb50000c480c61d3918014a0201ac00400806703006f9c8026739228000617f9a400be01faa0007a0803d2d0011e480a20801df500e608809409aec0001e0800c6d0ecc3480fc080230902c904812c08190c10001448030080004905a12c80a20800949001d708038080011908003df03fb2100400805b49004c2081220800db702c8c4813806caf400461f1460001e0bc754000e11ae4800660802c2f0075bc82340805fb300121482020c6a50003216cad40054080064900d4848060033304000601c1a8005ead8bcc0014,
  0x8001190c081c80184c55c4001808002e76526bc803208002d706cb80801c08000a30344b8805a027f24000c08009a900606c801a086b16d0000f880040802b69003240804e02ccf4002a2800003aff110c04409522f3000028801e0801fbb000dac8012080030104a158804604a33400aa08027ef0064b880f608045a300119c80e2082e499000168800c2b16400006080189b0a9e6c80240802f4b00e55c806214942800d008013af01777882960869b9900011c83ea2c18d8004257e3ec006c45a16c005208009e3002aa88044a12180002e080c91700339c803c080108700162c8086b66ba0002e08126050040bc8030023e2c0048109164001e082093f00073880960bb1c40030083c4190006b4801a062498000c1000049745540800c2aa628001608004bd1fc56c8024188544003608010210c0798801208013570021cc80380807bd3001e4c805e080020900e1d880740afbd00088,
  0xa330ec00180a9a1c007a023668003a08055f3000984800e0801db7002258800a023a84003e17b7a8004201f504003a01a010000602cc1c001a0812e0b000190801c0635b8000e38c6440016080016100b79080140814bff001958800a66384c007e0809275000348803008321490005588038080c8ef007f78810048415802c40800e8f23f22084584f08d0000a08014a1005ab4808608001391a4850804c7ba098004e0803215007d04801a080810d000cc8801e0800977015754803a285558004408001e702e9f08012080d8370005d480060800107024ec080300806e81016d2080700800883046b0080b0118be0009a082bd290003b480920b9848000a01ca34001e57b598000c088b2b9000060801e3ad9340044080439303b09c8066080493703cfd08366487f3c03543b755c013e0800be91fd6e0801008001c1c279c0803808052a500a0908046,
  0x264300048080062f0dc4408188264fb0002e080012502009480123e7e100020634d9000480842637000260803c03371800c6080040f027ca480d60540f00128729b6003f6088a3c0010086020b00012c805a0800c11026ca0802c080468100e91880300a1f9801240dfaa0000e4c292c006608006ad02a5088022080017b0362c48012080060703105080120800a970694ec803c085822b00003c8026086861500003880043a6f20001e031c44000802eff40058080006d0e8e6c8068cf6c7c004e4539b800de04ceac019608021b5002010802077f8300016080076d0026648084081bb590006fc82a608127130001b08012080094f012804841039c9d4002a0800fa1103108802e8661e400200557bc00c60818c07002110801e0eb5f4000a08002511ec840802a08000bf06848480121318f8006811382800880ece98007e,
  0x8017c9031c048190080002b0ae81c800e0800a5740bfd0802e422ebc00302f0e140042085fd91000030806c080009d034098805602c824002e081d3f50001b0803208006fb786854801e025ed001ae02cd3c036e080fcc500069881140800cb9099370800c0800065080011b44c1b9003606b03c001c0805e9f01167c8056165578000a15162c002a0800025080009713fb0100500276a0000a9d326c005408006f100ef7c80fe18b54800520800043070ddc8002080dc7b000d00810c0801b8308c4d88026032134002a04a5d800541516a000a60800025080003d17be850054080049d06159c802608005ab039aa080acc41a78011c08000fb080010d02711102b626c1b4018e080c8f90009388028080a2b3001ab88012082a27100018c801817dbac000c08005cb006b4c8018195aec00748bea3c000a052020003c0833a8d0000a8802c02eb7000ba1d6c9c00180825741000aac808e,
  0x800985261350801e0800fad178f6c800c080050305869c80582b80e4002c4b7414003a08003fd40b5a0801e277644000e0805507015da88028394cf8000608001017f14e4802003e98c013e24469000181d6080027c0800c6d00200885440800175080038f012001000e080033b195634800a080010f44f79080743b1638000c08000e929d3d0801c083cef50005e8800208028bb01354c801801f424009a08004cf536d9080060672fc004e030948006e080509f015ba480340a4158900000c8036965a48000608008ef206904806c02418c001408168df002014801608013df0141608044083d0c90006388034080207d07b4b0803c080aec5000378804e01b504002a0807295017ec8801208000b5b50134803208078d9000740802a7b7574004c12e6ac007831617c004a0802e39004f3080044ac9580068778588001c0812f9b0003c080141ec23800902616e801e6,
  0xf885800dc080008b08000bf035671006e375cac009a0dc62005601bfa60001008012312afa80801e035f34001808007cf00609c8024aa544c0122082df590001b88066068c8401140ba24fd000004802a136dc000ac4e0978001208002cf37da0c80300dc914008403294c002c5845dc00120805435019ba0804628d13c000806bcec001e08111ad000578808e097260300000c802409efdc001e021df800060800ddb0259448078080467b0009b480120832f2f0008b880de1717d40050080080f00725c804e080085f0f44f083dc08001f31d350883d20801c3318dbcc801e03346800547fdd300014185bd80042082380f0011d48022025020004e080015b18bb2c800c08004bd080061f007c45000208c7a6900003880120667ac0070080277f04971c80567521c8002a1f7bdc00064e2c38007054c018002c0801cf90020608018,
  0x78a09c008808018fd0e5164811c05b01c0136472f0801322e8204005a0578a000a4080139300702880420801ead0015a480160815da9001ea8805c042e90001c08031730059e88030080015b0153d8805031f2680078090f88001208011a500326c8072063bc0006aa6a88c003208009d901338880340800f6b00aaa080e603b63c0172b8047000c608019cf0415bc802c0818c71000b8c8012081bc73000d48801c080183712a41080e01ad310020a026594018a08000530a86a88024192780000807ea10006c0800821761a388048080166d00905880640806c77012b4080bc04da5800e808006a302437880e6087faed000044800a060f48001e38b2b400060802bf3000810802408026ad006408800e0801a4d07ecbc80600800313004f94803c2b94bc008208631cf0000308054080d1030013688032080b1e50001fc80220ef3a0003e15230c001e,
  0xa739ac00260801163001db0800c0805345000658802a0800397017e0c80223495600042080322908ace4802cc208cc00160520f80002080003d108d8480a60801cb505b1b881b80423b80006081740100083c809035dbec00720801e9500155880ac08039eb00b1f08104058558003c08018d7004090814e0800371004314824e081b4a5001268800c186e600018082a05f0002b0801c0907c5d000018805a08025cf0041c480260800c4100264880dc0201c000127f8f54007e09f4e0010266c2dc00121516980020080107b03d1988052080518f008c4c80c201e3500334ce37d8002a7c5024006864744400100800a137f7ed4802008dcf4006602228800dc084cf39000060801ab2dd4c00ca080010f558d388170080006b147aa881ba0beecc002a0801cf30073b0800e08001cf064234803403a23c002003eb9c008808ef97d0000548038,
  0x8012fd005ca080969fcef400600800f7f03915c800c08005cb0033b4803e0824be70002e0800a08000e308005f3018a5d0054080396b0187bc80140804e1d01370c822c089feb9000054809001cb54004802180400da0803bcb00508080720803b5f03c25480c6081dd5b00113080a20808ddf0010dc81c20feb8800a0023f58000658626c000203284800460484a4008c08002dd0b417c807604ea6800ea05c75400121b92700014080fa990002f880040800ed100a5c080c6a86c3c00264dba98003c0668500054076378001c04d7f000389468a0002808007db009ff081dc080258d00e1e8815a080422903d824818608000e908004cd011239035a052e9c00145474cc00180cad24002e080024b5e97d0802a0800257080049d00729d001408016cf0055b4801c08000c10800119358b0d000e070ae000648e96980026080003d05f03c80840bf59c001e08007d32aafb88136,
  0x9db60d00001880140801a1100d690807e0800107129e54805e71896800060d992c00320800a8525b8188004262620001e0800dc70434ac80240800679012d2c800e0803413004ac080240258c8000a119ff400660352f80066080050b12792cc0fe080713300c5b080602cd730004c080478702ed8880b47ea950005008018df0014508016080f5cf000d2c802a0829c27000090817aa885ec01aa08002e3119d7881d68841ec004808aebc005a0787580066080aac9000c14804e5a7a3000220e7aec001208079a30017b88024080422f002220800c08033470075a880120804a1d014a84804a080006508001376730d100ac31f0c8003804fbc80030063d780246080006118c28480f048f47c00300254b40010080121d00134480120800b89015768802a28bb04001e0800185037c6880380806427019d98818002db78012c080899b0145c0817208053ff001a64801e,
  0x19b24c003808006ad4b64b4803c33a2ac008a2bddf8007c08018a705c64083660800db7056e44835408002a50574148032080bd0d0003f880123063340006149008000c92b7600030080061f2cb840802a1e7f9400463a3860000e080160f01b8fc802e080329f001338805c335f30001603e8d400e00802ea50012f480160801633001ba88020082678b000088804816bbc800722e870c001e2bd0980016080098541c1fc80a20969193000018800208659c900005c802e08003c708003d700769900020cab94f000004800c1f30840006032a5000280800b9b0a33e0803c080a5c10001688048080045d03aa88800c08000f11722c0800808e46fd00001080640800209325ff8807a080121f0a5a34823a02d200039c5b3af8025208002ef010c6c80520803ec900b88080140801a2116697880101de90800c6084fc7b00018c805c032b04005206c81000080d87c00004,
  0x8007db13804c804225ad38009a31f1ac000c02448c001406fd4c0090080036d01a9cc8004080213500471c80f601bde000c208003cb04d1f480c0080277f00184c80a2053c48012c080553d000bc083fc0a17f8006006320800101f4088001802a4980002c3b55400c00808249003784802e2fb9c8001e0d679400069030f00030029f70000208004cf40e33480400a8c0c0020080511101f14480160832d9b0000c0804e08002690a98e4806c64c8cc002a0800871201b88802a51b1b4006232776000a008004a32a26a080cc07a2f8002c01d770000a080914f0105fc809c03de9c00180800d690263dc801e08004e100ea78802008148010000c88004080711500ff908050080384b0006b0800a0800d0100f624800e0e3d20008e08161710008348050080178d06d2f480168c6898002a0800fd32b34ac802608004810228c88052,
  0x6501c00300a710c00080815ef90000ac800408002ef32c8a480120228a800449c6af0001e0857d150000448052080029547d6f08072093564008c080dbc700010c80060800c0778c9b880400800f43002dd8807e08024cd06723c8008be709c00228866c80030080227300cbe8804a0600d40072080006d0800097083d41002a09824c000c0945c6300001c8060087a19100004c8016080707500043880f80a6ffd700000880d67451640168033ccc065c080a17d00026c800a0800e2f00eb5080020876c400460bc9a000383a2d10001e0b71cc002e0800167080017b108889001e07a574001e0802c41002ca08036390d440006105408000e0804e2b0003f480241df2fc00120804fd9000520804e08006d36733c48018075c7c006a0800683013b0080800801e8905260080160800599005154806c080444501158c808608008e93dacf0800c117ec800100800d790024188026,
  0x23b28002201a574003e8a0d1800124c3b34002e0b32c8001a01de0c001620a2e800c82e35f800ac2c9c40000661632c001e0827bbd00034880122948040024080c3ef00090c80383dfb1c004e137300005e281394000208c0ae500004080400801639000cc080cc1c6848003008d42af00007880a218267c0164080ab5b001534813c08173b100018c8026992eb80058032028000e022b340024080040f3c7634810604d3e801740da9100086080204d03f574805a687190022854be6000cc0812af90000e880540800e59090860804c3ff2880006b439e400440802ccb000d3c800a11202000b001ca0000602c5c40001c08166a30007c8804812f1380014080041b007490800a025134003c058df4001e18e8680080dcc1d800662da0dc04e4,
  0x804aed00de2480a85630c4003c080799300191480780800d87001b6c8002080031300590880c453feb0001e0809d27000354801e0818f490001c8803837bc38000603c01400580800f07018e04800c02f3640020080043f41368c80780803ec3016afc809c7ee11c025c08001751a892c84e029688c000275ec900028080041b0b8e00806c0801fbb0043088008080016120d1d88042080187d0018a4803c080188511b7d480120ccec80082dbfbc40014036cac00a208014330032f880100800bcb03400880120819913000114801a0a5df0009608197290001dc80460efd18000e35e084004208083e9003658803a080089f00221480b408001cf1d4864805608004fd0466708046062904000208006a31aa4a08012044c9c00540500ec010602d91802607278b8042678c64c019e080285b013580802274add40042236e0800185aaf980020,
  0x80038b023d008020080107b00ea4080220941ac00180bd5640080082393900071c80ac081572d001df4805008004eb08006830031fd003a0398a0001808001fd0a21b0805408031a90013c880aa08000ad02c6d4802e019f08002c080070900220080d60801a3503417c834a02d7c00046081a6ff0001bc8152080002b080062b0a21f1008aca30640058080115f00b7cc805608044db024da0802808010fd42c81080360800283080028d028ca500380800c0b0859f480288e9224006e01f0e801d429402000461133040024419274005a0812509000108800e08020111575ec8010520494012e08013c300be00804001de8000422105ac00440800293915fd4803408993bb00003c80840809f0500045c8080251444037008018431e8fac81200802803012d1480ce08593d70001a880900800593005be880961f4f8400fa0800133208c38800e5212f40034a1628c007e08000590ad4a880122f0b740018,
  0x87682f00002c810608b09fb0000188060065ec80080087809d00006880820800d210b3ba480660804561000ac881c40be1f0009c08002ef0d010881f82fc57801604f6e1802e80801021572f5880540810ab70001b08062772f04004e0801b2501a8d0800c041de8002801f6f800720803119000e34802401b8dc0012080f2bd001fc880560c026cd000004809c0809c49000dac80360b8408002212aefc008c199334001808003732192cc8030082986100006480220801c9900094880560818c5b00204480520977580024080049d92256080d808019ed03d4d0809c080089f0309a8809e030ae400d2080039751d918800c023b4000b8080159b00b1908018857ee0000207222c003c0a61bc010e01a88800480814ad900036882140906db10000308230080b82700025080120855e670000748190082ddeb00006c800208e8e490000588006224084005210000131015c8803c,
  0x8001df00aa88800e03dd54002a0805ca70005f8809a56ce1400c808ac1030000c480ac036b6401440802f4d02d89480e6080252700189880b80800d1f0540a88020089c01700002880220800b6f009f3c801e0383e8005426f0100048080321700276080500801b230b0e00802a02adcc01b6080166d002bc08022026db4003662d6f00032095735b00002c8028080a7650003cc8024080017b029fc4806c0500ac004437cc4c02fa1b284000104420e0004a08089db003814800601d98000282907f0002a08000f1080026903d37500300826887000e9480062fa8100068080f50b0003a081da03703401ae08117ad0001b082005b481001200bb7f000060ca577b000004802e08012b3001d28802608031610083ec80060801ca30151708022093a5a500000c80240810f69000174800601a508002408000490359d0803c08002a10797e8802c080e4cd000160801e0804409005fa480a8,
  0x80122303512480a40800293080049d0169ad00360801241034ba0801608000bf03ee2c84ce08008f5009498811a080008b08000a3067ced000c0801a7d0020f4809e0800175068270808a0475cc00a008000a703b484808a307548002a01eb7c00020800f5b00b510801008cba6700009080241476d8005608039a7001e64800a427458003208041f9024d4c80126ede20005a3f434c001e08027530013d080f632582c005a08000b5064130806008000590b27f0810e092b4fd00001480286dc734000c080052f00879c814a08029d700349880920802905005c548018080235100f6c481c2080201b0491e0803a080139300549c81080a32e400180827be700015c805a04c818001a100001733e0a4800408011a70057b48092075538001e0800cb30013ac823408029d500f9bc8004080018513311c803c1191540080081fcdb0006f4811219edb0011c50175800047297b0004408008db056f18801c080b3f900027080b4,
  0x80154107c95880042c0bb0011c08004cf009d88805a031c4c00700743f4000815223400300868d970001cc80900800d790f0f5c800436b22c001e1bbe50004208002dd6995348050a2ddcc002402c18c03a208000971a2c008058460a7000c02708d00068080df9900010082700802acd020ba0801601f0a4004e08002a5b74158801e08006fd00627c801e0801f01028f2080021237fc00227fe318007408066010019f0828ea3d30c0010236f04001e434fb80012094d99b00000c805a0602a00020214c60004008002690b86e0804a08058730002848022080834100055880385955c8002e6feafc001808006bbbbc83c80360657600014063e08001003fd380066081c73b00012c8026081432300350080280800b93001cb0801e26b7340048080023300c33c802a08009c71071308056080038b08008710053cd00de0daf48000a,
  0x14c0cc003c51014c003a103e48002a020394001440cb6400100810a4b00051c802c0800a13dd0f9c800a13c890001232402401ca0879cab00006885c8080100f003648807a68a77c000a382d40000c03d54800120800265040e8480260b6b88003403a890000c08000f113de38800852bcc80048080082907ae5880d0080026900a2a88002081557d0008a480109836dc000263f6500022923c6400260821fa10002c080be080006b0e03648062212780000404900800720800de700237c80746305fc00064f402000185e1710005457ab58001608001a303339c80b40800c95003714827608b26d5000078846e080059347f814801a937588005213773c0014054b9c005a08100010021f8804e0800ceb0308548016080003da68f3080146a00d80016082918b000a2c807408231a300053c807201e9d0003c,
  0x87d411000058802e080083f00ab24800e2dac0000340801ac9022368800e08013f303eeb4801021dcbc00362ce9b0007208009ad3cdc5c80029a9da8004008001a301b4f8800208119a7000104808a080673f0006708040080086900d170800c07b9d800260804e5f003184803a0800305084af8801e080041b049d7c80aa3918b8000c0800a6102b01080342bba68004e080006b12c0e480060802807000a2080ec083ffef00008885461e625402880af684002e049470000602220c001215636000120fc33c00720540480062502f84001e0848b45000038806408011050027f0802402b158001806c2e8001281eb7400180801feb001794801a080629f01b490804802a200009408003cb00b4788018093cb7f000018805008003b901eff880040aa400002c09128800100826d2f0000a880360800d0f0055bc801e0dda60003e085f76b00020c8030,
  0x8d1780142080035f0800373019b5500c208002650598a08018080283f035db0801808129dd00178080b22d13ec008094d164002296ea480024080002f05c730800608014330028d48018080102502e6ec8024081681d0024fc80ce0809527008750800c0290c8000c080085300be4080be08277c001e9c64c8009e033b3c00c610cfc001d80869d003540800e71009eb880720804d510097ec804aa84af0007608005d500279c821c080015b180ccc8030080049d005afc805608000e3057ac08024055078005a04405c001208086cf0087e0801808034f1075230801008007610033308014041558000408003ad028c2080327e779c0010080038b004a64808615f490002808018e50032408066080082120facc80c63702480002ade99c00600811f51000f1480ca080015d06afb085de080cb65001b048102275c50005808000b5105720803c080010d809f58803c08028bb007ad0805c,
  0x80373f00aaf082e808009253686e080100804ab10016808104080c4f70001b880180a3cb8002208302dd00054c80244ba7f400360804a390009f08060cf5610009008003b300e2b0800c080427d00e088803e0801ae3003cac80660803b9f00539080b205252400f008df84010a0d886800460822e37000174800c080026900738c804a0805f57000380803a067cbc007a0802659014638801008000b508001b70216d90068025d18000a08004d5018a44801a08002410438a080460800bcf07dd0c800c080c7fd004cbc81880735d4028610000112b6ce0812602003400445a49cc004e08000ef11fad0802ab09fa4005208011f5004008800e08032b3000484800c08002dd006964805408118510005e4802e01f68000da082c0401e6082241d000200804c0800359012228801290f9240014047e1c004c08311a10001448054196a34006e08001a301910080281a9010020aa6019400da,
  0x8011d1418338839097b798001410b4700042084224001816d7ec006007f86400960800eb10016d0805e5cae340078080028102841c802c70c6e40028021684001a0907e800122787f4001225ada0005443472800900fdc48004206997c006a080016fc69e4080300800599011d608090080271901674080c8125dd000120800043080006b04054d00fc080064d0be13c80eeadfe08005a0800fe9006234802a020f1000500c2410040cc20aa8001a080f88d000c34801e08040250021f8800a0802f570554f480c2156430000c0803c6b05af28800408011470272d0801e03399c002c0800377172fcc824a0848b69000048806c0802e0701a55080a8080092b01068081a60812cf7001fac807e059d280046081e4310006b480480804f9100047480309d1b8c002a02d348000e04e524001c04fd0400aa1993c000a8,
  0x818c9b0024dc803c1a4ddc0052088bf5d0000d880080a6b98006a08005ab320d24832c081192f00010482bc06938400180808a4f00078c801e0800751004098801a080218501070c800a082e4fb0000f080260801eef08617480042fbbcc00240a8f12100000c8006091c22d000048801406f0a0002408213830002a880acc01e00003e083b0030006c481900800ab5b21c94809ec6a5c8007e0ab36400220801697000e588048080a1ab000318802c180000b840b0080fa6dc0440074426e0c00880800c7700198c804a080038b007b808046093dfab00000c80861111780142080279d01c494824c041c3400068133c000180d1c7000201cea30000a181c4400140805a9d00233c805401edc400060801843001220806486b57800020c8dc4006c080ad53003f5c800a08018c70545888030080170900286880560e1784003002cf6c0148080036d445aac820a,
  0x7fcdf400561c4a28000c08018d1024c2081020c4bd8700000480100956c1300000c8030a80894005a080109d01195881ac5a5c3002dc079b38000a1a0ab4003808025f708a9a481600b8e0c00fe0292780058080689f017388800c9a575000260869ec0100086d1ad000024825408782c00220800c0b02806880069d73ac001e08020e30032108008080007f557180803404852800380245680036080099b0028cc80761161f00024080a8970001f8800297214c0090080616f024d0480280825f750004bc8096086edbf0000a882ae4d3f8c000c08023331363dc81ba01a28000140800a9900171880100800565205698803008001850644288042023a0c002408032c9000744801809855c000e0310400004023ad8003e01d41c003636ac10006482450800020801c270ad35481a2080b2c300804081bc0800f0701612880aa,
  0x80c4010002948054028a1c0014a2872c003ca1bdfc001c049a4c01e2dccbb800780803f790053c8808a411a1c001008000ef01770c800c6438cc001e08000d3c63bd080b419fde800325e892c000a049c50002c04c958006a0800101019f8c80b4080017f0454d4806203ff6800c00d9fa800180811a25000c6880120806139019db480280803a5b027ec4802a080036d00a20080601575c00008097bd7d000010802a08009434c1bfc80ae01f8800028021b700014082021b000ec881720f6d14005a08035650445b080c608042d30042b48354b544fc01c8080002f1c9fbc805402ee84003851ce6c000c0800b990014bc805a08013af03db68802edb7e2401c40803263001fcc801608021e90bcc88808c080112d0890e080100800c11019f8080140805f7b015c38801608435b9000294801408c3d1900001480361992380022024ffc0018,
  0xb39d000d8080032915d1a080081d459000601aaa700024191e78003a064854002002c02400520801253128b508056080121f003ba480880890ac0032080028702a610800a0801e13047604801808004fd00b6048014a09c84003608001d3080044900de99001e03635c00605948ec002a08537110001b88028080028300e268803e475ea400a6290a3000b008003b30150d0802430437800301472f801a408021b3011a4081aa08042cb01d44480881741d4006e080018d6c700080b408102830005c881680802abb000b6880160800d550041f4808a0806ee9002f58803008e1aa3000018803208047ed0044bc807010000970d8b94801e9662e8000e080303b0296ec8028080ed11000534802408031a906bb5c820018331c003c2f1adc00280841bc004208000c11fc93880f008001d30fd9988212080023908004a301d8ad00be0dd4a8004a0800a8119753c806a080020908006790084c1002a,
  0x801d7b199560801e08009a300b34c80181c3f44009c080aba70004ec803e1be60001a402b17804a4139610001e041adc00220a1bb0001e68f094004208004091dee3080680800133046720801c505428009c08b9095000030805a080135d02f94c805adc0608000c062070002a088a0dd000054801e080813b0004e0802a08100970028bc803608001c90080a0805408217f90013088060080535d009be8801e08017bf0b6f348056023db0000408016070d5768803e08005dba4a844800c08001b70376c480160801cf9001d288014042b60000a080694300ea8480541ee8d400362b5af800a808001cd384618805a080235900387c80020809413003d70807e0538b4006a2843a000140fc4d8003608061550109f4802e080055700f810805408007c3002808805a08006c5048e4c8492259dd001ce022f74004a08090df002740804c333588004e080020b080031d027d2d007e,
  0x41c1800760800a497c93a480320800abd3533d88016080013308002e304a81500c80801b5908287480a8080452b003afc810208008050aca78804c080013d08003010138c100800804297010fc0804608008db86b11c80b6083988f0002488046081125d0007748086688c7000c40d411800440821d8500022080c45f5f0800027fb5fc01ce0a9572d000008802408032c9005e3080400800287130950803c08000c10800329058c69000c0248a0001a0800061074504802817ee5400365210d00018089a00002007fe4002140806ffd003a0880060802b6d00b58c801acc0aa8000407a55000c207f4d4023803942c007208004bda498f880800800f4d011608800c0802b69000d6081c231238c00b813a6f4000e08027c10012b0801c081568300025880360802089036294805a03b208004e080224f000ad4805608002650b431080dc1654f80110080060d022d0880a802b5b8001ea1d14c0016,
  0x17a1bc002a08000d3027d80803e13752400c42eb21c00720801d3f020ef880c81f81b802740800d874183e080200252a00060050060004c0800107092418839c0814b33002d908038080018d027320804c0901c800aa3b2414003a0c5280005c2ceef800300870de30000f8801801b81800520c3dec0014080512300034c801c080010d080025903ff3d002008084130077a48072080c1e7001430806a0807f3900726c807e080569b0003c0802a162dd402d00800e17286c448140080059f0041d4801235f4f8003605687c006a0801d5d005a78801808005510066488056081aa6700010480dc06606c01a4080001f0866dc80b635e42000a60802add05f19c807e08002e72ceb18801a09ff3d9000014807203cd40001ec61d840042d5e80000940801e0b01b888801a4209f400ba0800c610054b080b222a07c002008045ad001c8480228e8fd80008,
  0x819db3000ce88268080114700c978800e331a740006080c46f001b5080cc987c98018603ba94029a080017503e8a88096b6ff84002e080878f002070806263eb0400820804a8700532880126415a400122fe1a000180801229000e7080d8080139d08fd0080060801f8500435c8038809314008e080006d080013d0438d90050033cf8000a0800a6300e5a480268fe7d80028081a34b000348805008a3099000028801608880c001e0815d69001410804205e89c00560a9ca00018080527300ef5080e232fe14017c596f9c015c0c548c001008562550000e481e2080007f01dd5883f40800b99008490801e082d12100006c801e092da1100001880301733880002080094f4e13fc80ba087a23f00002080160299dc003c080031d074cac80680801aad000cc4800a08080cb0088988044364bd000300800a8b01cf7080182afb80007e08019510b048c80286de7140030,
  0x1fc1806f4081a2f30002a0803e179b340054074c6c006c07c5bc0012055f00001c08002c5007f68801808009ad030f78804e08004fd19f17c805a0803145016e18803c4c7430003008008ef00903080367d24ac00120a82a0003c08016b50036d8808c6d8a30002a08001b700d09c806a1ffd28000e082732900050c804804461400549b3d140022080089b0043b080380241600036080207700668c800c4717f400360211d0007c080059f02b428832c0333a001a8080108507b8d0844c02dab800041c4910006655c8cc0026086f341000038806608016d9004594804c0804c9300182480181e216c002408000356e391c801208008ad0029e8800c08000610fbf40800808013910283308096086599f00002c8004080095f857acc80060a9590002403f4c800260800841003e2c800c08a31570000a48036092d5800880800581003ee88080,
  0x80831b00d44c80065d07b000063b2dc4000808002cf080064700bb55000408889e700002480560936321000020807c0800d69003af880200e09d8002201f44c00b608053f5000a28800a1a70fc002c4fae7c004e09f950004cae3348002a08004070515f48014080073701014483240a663c04a408007130020b4800a0826c330003d8808408033eb000990803c59200800422225f4000c02b6a4002a08000ad080017b0fbe09004401b380005219ce9c000808067ab00117480343750e40006080438d0023288090da1c48007808006c5017478801a080055104c07c80341844f40038080219504e9f480522e6b48000802a778004808015370033b8800ab747c4002a08000670465908024080db17005778802008013d903a958800405070000361720bc005008017f30c674c809a084cecb0002408048080d1e3000bd08014080166f0011c880240800011ca2c40815c,
  0x17d118004608004c14bfdec803057f2040066080001f080002948a381012815f1d0003609745e300001c84b04ba4d4000408005652503448002082ef3f00048880340801b650041708006081fb7d00041480060861d800500804f2d0045e8803601bafc030c080464500112c800a20d8a0004208001b13ecf648006064d7000120614c4001803f7740030080c9af0069b4801408010033e356480580800515017c4c803c08d37ad00006c80b408000d308000e305dfb5001e0805a11000978802a0801da50057e4800204c7500006d89dcc00ac080063d334f14802c1ee42c00240809ebf000dfc805208015110608e88080072bc8003a0801b59001b3c801a0808c5d0005c0803c4da81800e40801ec5000f80819c0800ec3007de8801a1719340090080066501150c800407d43c0086065ba000ee0800137043e5480300cdf2c03a40801d9f017ee4800c0801e8900a634828890329c001c,
  0x1611cc003808016f905ef0c8004080d75700276c8066a37508016419d66001a40800e950023c8800a2a1a34004402b1b4010042f2f4028a028e2800360807f4b00392c8010924d14002408024850670d480360800d4f0c71b880a85de9580002080107b12dc2480120e54f000480e2120002e080151702e464806c08056d501c4ac803c05c37c000633d428014408badcd00006080481eeb50005424ad28003c08042dd0043b080060800481004434800c03705c001a080785301ab28817208011a500144c81fa0dbac0000608034ff01b904801e080157d04053880c0d1d308003408077b90015308030026c70002a08144e90011c4801202aa6800120807759002454840407134400600809ac7002024800645704000340802b3100db188008959ae800160800649350e14803008027e30615e480140589e4002a08002ef0126408084,
  0x80efad000288802008011a5004d388030080024b89d1788028080465d003168805c080413f000f208004179bc800480809f8f000168800c08031610060f080440284380018290db800240816ef10023f0805a080229f001234801e08029a10062c0800c1c84a8003a08020b1045b64817c080051b0055dc80722dd2980088136938003208150b500026c8180080434f0026bc831601b528035c081248700098080540ae659100000880040a719000140800bfb031078802408162070000e0800a082a34001805f364004e0801163037c80803e17ab3c0028080085900d4c4800602074800140811da1000f80802a0802d1f004e5c801c02fc64000c4d9d9c00022a2ab8008a08bc6b300008c800c0800e8f00226c806408014b703d764800c08038dd000bdc808a08004c1034b1880da0259cc0064080184d04d79c8122080043f6183988174080a12f000530810c08001af02ccb880305666280036,
  0x9894e5000010802e081e64d0002f4803e08000e9215728800408021c70008d080240804b6d000528800e0810ab700011c803035a34c003a0805cc9003b888156080469d0134dc8006080299b0a9fe0801804a250003203b314017e08006fd0037b082720800455008c8c801208082f1000248805203177c005001ccb4005804c1c400600800e1d004bcc801a8845a000ca0806f9b001e0c82a6080023b006cc0808601c4cc001eaad08800180806817000f08802e0801a93002214804a08002cf25fe9880161dfb8c00442164c400183b90cc008a0812469000be0803c080017f2d53988052025c2c00f0080136d05ae94806c03a494002a080029300fb288032080023b08006c50071ed005a0d3ee0004208007f70080ec80c40800d69002b1481f208001c1122250826001f3100112080189b0045e4819a080120d07bec88024080632f019cd080a8080049308948080040640f800600800de701ac888018,
  0x16e2dc0032080306702039880040ad910003e2d8fd400180804aed00e5e480d2080a9b10002e0824408dc05700001880d809625800081eb0380060080b345000e98802e09b58c002a0819cb1000498808008066d100048880a8d0844800182469e800065dce6c004810e9740036080041900a7e0804e0800d1308ac94804808002a52fb754803a02c28000240fa8a8002c0802ff5038ba0812c0b0f83f00000881ba6517bc008a0216000008080103902dd70807609c444003c08026dd00063c80020d1b78003a080016f03f1d48054044f4c0096a5edc000bc547dd8034008002652592d8801a080048b095794815a0832e0000e03600400d808018d7009004801e08014e301c73880041424700002203744003cdc6c0c000a08001011755c080180800a7b00297080381e87a001080800377006dd081e608009d9022984802a,
  0x800aa90cb2688018912a3800121586dc0012080021d0bc7608032067ff400040806ae70038dc800c08012b93ea474805ab62f68004a080c25300737c8082122790004a038204000a585af8009e080009d08000ef1cfcdd001e075c1000526ba4bc0060080100f00186c8042080075700457880b001bc3802aa45a47c00ba08173ff000a20802001dba000dc044fe80032080038b0096648030080023b0259b480040e38bc007808032a7024a748002080070901011880ba03120403ae7ade48000c08004a9014300804608599c900009c802c0803fe902dd9480d60800c6d048750800c080008b08001670796c9004208487ed00003c800208002511b9230807018f3f0002c7690280024080bd1d00079080a80809941001f00803a029ff4026a08000df035c5881c22e10ac00de0809e3b00034880020815451000b84800a0801f3900156080300800089080025f19e601003e08096fd0092ec8034,
  0x286568000a080c4cf000474808408004cf02fe748098080009d08001d3017bdd004221c0c8018a08003a901761c80c8388ae4000a080c145005130806865d3400060080127d1cb20080102a44a0000208071cb000b748006082150f000f70806a06f3cc010206c168013208064f9001d1c837403e83400a85947b400300800c410029bc80c4b057940008197fec001c08059e90009248062080015108004b101fcb900a00bbe780192080538100083480d20800047214620802a080157f042774800283f1e800420801a890f4f9c801208038b7003920800c03bd080070080153716d29880060807bc7000d2c801a08370b50002388006080040901831c80840804e35004e4c8082270450006609596400e0080401b00135481560aacf80138081718b0001a882fa0802d1d00e2fc81a408030d700118480220a01e8007a080045d241f1c801c4e82a4000603855000360817b85000bc48096,
  0x1fe74001e081ff2b000218804e4017f400840800ce3009dc4801c080736100f78c80e40638940008080df850078a4803608010510c46d8811aba2c4400040a86fc06c249f47800040871b3900003080741568f800fa180a2c002c0805b190027ac8006395630000c080006d02ba488064080f4990002d0803008222d3000570807214244c00060804eb3000300800c0204180090080e5370078188038080057701d76880040800139014610801a08004cd1c3f7c805808055b700108c804a699b48003489fcd0008c08025cf026cf88028136788005a08000f108005d10262d5011c0201bc000414a60c011a4b0a2000500809a61000f40806a25e48c00260823eeb0002e0806617c4c400180801b3b001db4806a0800167080042503def101d4ce4b5804140809b63004980802a080289f019e6c80500800125becaec8006080405d002f8080400800335356400805004ca600024,
  0x800fa1108f1880b6080285b01785484c6080002b872c40802408006f10f88388122080dab300638c80540767bc001e7ceb50007e08022b7000df480288417f4002a0800647006bd0801e081c4fb00021c802c07e71c0012504cf8002814ede8004e0292d4000808059b30248e4801608001fd136050802c2341d8000403a9500006085a6f70002348038080015b27176c80ac8fcf4c026a080101f064848804845ece803b4080004fcff990809e081c0e100013c80ea080035f0b8840801c0800a1f002aa8804a0800377080040900536d003608006c50424d8806613df6c007c08185950000cc8026ad300800420800ae7006584805e04fa28002608103bb00033480180403c400280d428c0032080030103137880544d0ea0000a08018d712ad1c80900800481330cb4803e08021e5002050803a0800c83074d6c804408dc8b300001480221f8f900038080092f64af00801601a5ec0020,
  0x8001f737b16880960801565142c44800c01e35400545b6cd4003e080013302035080188d6380003c080102b025c188082082b9f90001d4802c0858f9f00004c81420800295009b28807208bc72f0000548062080006d123980809612872c035e08175e1000be8801408001f304dc5080ae0febfc000a080130704e0008024ab82080012084c8400c6080238f00f528805c0806b89000350800ab83d4c00aa08455ff000058810c08001eb08003290271510026059e1c007008009f715a98c810e0801aff062e08800e0b1a0401a877e4dc000e080051100dd00811e3de804004a08f096b000010823807e54000c20d02ac01ea0806971001c08801a0ae7f40012080139f010df08022194964003c1a12ac0014080042701b944807e05233000661ea74400d008017e10013a4808603a11800160b19fc0042080094d008e0880360804db10010bc804208007db6361688030,
  0x9575300070080037309ab9080960261fc00300800a75001fec8030080c4eb00012c801208333fd0000608090080125f002340802608004d5059164800c080076d00254c801c08000077e246c80d2080001308000170d54810054081836d000498803804cc4800660802ff9003e24801c08035a1005154800c08096fb0007a4818608002ab2b7f4080981cd210007c08048e500058880f2249bcc007208011d100b3f082261d39c401760878c800400803095007ed88048080013901e1388030038898011a0823869000b348008024b74000c12517c00224eb058000c0ce310002001a29000d008007f7014cd0806e12f304023208d296b000030800208018b90022b4800408004191e822c80180804fd90004bc80426c3210009808003c7d4fda08058293df00032080040901dbf480de08009c700aaf08076020cf4012e4346a8014a0800b1100418c802a506d2000100809d550032408054,
  0x25465c001c080006708000c1077665008408caed7000084812803e65400280800d0f02c724810a0bf5a800820ea33c001a0e047000360800751173684819e1b82180066080a6f70002bc802208a526f0000488074080962f0007d082da38e104000815542c007c081710d0004d4801e08000c5080017f35ff29004e080023b05742c8012080305500310880b608ccaeb0000148052999a680048080958f00c9a8809208000d304e41c8058080005308000b30300cd000e080052f05481880d0394608003e03e5540078721e9400fc08008bd003f7480460812805000108800e0809cd9003244800c08010f3002404800a873750003010004810574b0801408031ed083788805a0804d65003754802e08000592639588056ba23cc00180818fb900019482cacddab8048c0800455004670801e3c1d44006a080d577003d808050080df2b0006a0802801a910002abcca3c000e7af7a0007c245e68002c,
  0x800b7b070e3c802acf93a8009c41d2a0003e0d61d4001c080f4df00182480143f8b1c0004080006d044f7c8012080033d1601b880f802078800708f9a7803b41951e000902fd300032a0e8d7c001a080018d8e9888805408f132500001080060801e3d01322c807c080142f00246c801a0805f770002f8805a0fd5ac001c08000490a932c80147039ac0018083412900010c802a08000610263008036080794b000e5c800608004a3006218801208009c700182c800a10cdd0004e03726c012c7964f40050080017f08001bb02a97d017e080059f124740815e080035f02316480dc04d43c00383d922c0036080bc77002db0803a08004251dbdac818e44f5a00270080011578560081140802fc300978880040702900030080143b0130b080126b9a84002a0800a933153a8807808002ef3545588014046820002829cf70000c0800059080009d24520900204f44b8004e,
  0xd10db800720513ac005214b4a0002c0ca048007608001c10800259035f7d002608021f10cc1f0803408010730027788008080610900200880705c7be80038265ec80060026fd805081531080078080202904cff8802a804d5c0068080d469003644805e0800511016ba8804e3ac014004487ae7c00340800373022c2c801805c604004a080262700fd888006080037104dcbc8046080013900f240803002bc2000080800e270868d0801c080ed79001db8800e5a8f9c00280ac164001e08000610adb50803008081530004b0803e08010b1003334800a296280005051fee000f0080092b71da008084658a7801140cdc3001d4042c88002804f75800720549b40030036114003c51e2bc002001a71c00dc08460210002dc806e08001c117f438801e70fc94001e08a2abd0000d080ca08013f300105c808c033f34001c,
  0xbe67c006608077e1005638802e080016f0469a4803204faf8000a086e97d000054805408003d702df54802033c86c0072080279502b718856a0800283012644804e5e356800660800337020d2c80420825b5b0001188004044fa00060080055102d96080360800c0702ebcc8006080a40f00a578804e08017950082ec80ae080f3d7000810800c080491f004d8880449d9190005234ba14009eb65c30000a0ce0ac002a04b1980030080eaad0032e880060875bb900009c803e081d86f0006e080b202412c00140800eed01828c801602f5f8006208001a308001eb0c26bd004849aaac003a027d2000860892df70000a48082080624b0023d0808a08423a90004ec8464080217d009e14810c0d626c00742b0fb4002a1ff7200040080092fdd48a0827007e600000e01fd44001e042f38001c080011b042090800c03307800020800cbb00f394804c080094f6d7d9c804a,
  0x99e84d000018806608003a9691e9c801e0800199014250804e081834300027c801acb1ca000961698dc00521826d0001407a0f8009a0824b690001ec8092889910000c080010108002d704f8e9001c11bd4000c8080f02f003e30802209c411700000c804a0800a5701d8b880f4080014b1cdbb083140803b1b007aa880a80801ec500bc788022080543b007194801e12c37800024dca64006c03bc140034080125f00768c801e0800c0b0055f8804201ab4400129d185000360666cc001e0829a890001f880800807d3b002d28809608d6cf7000014839c156784007e0800aab0131c88004080ba5f00024080784befd0007e080406d04c20c804e0801e3d001758808c080138100f5208022827b2c0092131548021408013af018e70802c71f79800229d1844000e581638000a080032901095c80302fec5c0012087dee50000c080480801b4f03e850805c08132e90007188012,
  0x1ad0b4001a05e40800460840bc500026480241361f4004404edb4005a0800833004258802e193bcc015e080042501a78081a80800f7f0044d0840a08041f9001abc800cba4e64002e10687800ae612b34001403452c001012ff0c00325ef420005808001250800233020f710074077008004606cdd400a80a799400e408003f12673fc800208002bd0e24e0801208212330001cc803a03ad58001a080170f03f6d480ba077ba00028098670005a100006517c2bc80021fdbd8005a0800c89007244803a08004bd0031b08014080012505ceb88052080026b00fe1c805a0fb5500692080305b001994805a0800dfd00dbb88040080016108001b1025129000243e1e400220808cdd00171080060800dd505df8480500a105400b4150b6c00482f15e40028080010f08007ed013c4500060806dc3007050805a080722f0012cc8014080582700430480180806b11000b6c8046,
  0x2807e400ea0801afb00eb7080720f485c00d2080b5e70081e88084080814300082080a20800af12af61c802a4e9fe800d008f4180066080689f00858c8042080076d55be28801e19b93c00480804855013f448044080010d65532480300805c0f011b5482681124dc004e35b788000c1c8120004a080c347001c1c80420a4866b000008809a0b3d240018088423500006c83502c1b54015c0362fc015408707b10001ec801e2f96e8002408042910015608054903f780048080fe630037c8800e08005cf02c97480060821ed700028080040800fe9002298802c0608e00060033b2000063fb95c004608006b90274988026080540d00280c8084081413d00044c80340800347005ae4808c0802cb7000efc82a4080037304d034803819c1a4001c49da24002a098970003602e0ec00240800eed001efc804e0b35e00032087f82900007c800608035170011b0800a,
  0x9a05b700001080306dab100046080020910842c803810001af377564801e06eb78001e080010f0f9d5480900800a7b003b3c801e0801a9303df00800a52b99c0032080d42700041880066c3ab4001008009ef0026dc80245b4fdc00c2080033704d39080a808005cf010340813c08135370001c8815006103800380800a13002378800c080093500a2a0801c08008710156a8800e7cc9cc005404eadc009c058b2c02da08b9e8500004881162b4af401060800805001f808030080045500e0a0803e08032d10618c4802e0803f67000ac880200801f97004f18804662582400240800bb90bb41c801a080963d00950080460808285000aec80320819a3f001d3080420bc1ec00460800709408300807208040bd0157148332bc3468001008002e3080035900682900cc1d9a000060080fb8f004d4080380b4fb00006026c8c0004082429b0000fc801a081bb690006b8802a0800599010e74807008001cf00afec8128,
  0x91980006c0801f990906a880260800443009efc800a08002330a8f4880363917f40060080020904338c803c0bfe8c0062061360006a87b04c00140800a85002ffc80360802807001cd88022755bbc0012080000d4515f0802c080015b89868880600800be900bd38805e084dee100009c810e08052ff003c608506080875900035c8052080033b4b9750807e6aad54000e08006b900b48880e8059238002408003a15be3c0802c080103f00344880062cd9f4005a0800f7f0ad45880720807f87002a8c80302f6e54006a269c700092050fbc000608002a10ca3a0802a08077cf010f0c80067c0280004668a35400060801a8720521880061c87d400020837d090001e880100800097129b28801a08003295f86e4802404e3f40058d80c2400740800a9f02659c802e20000056e98f883c20812f1700031c81549d18ec005a0800de50157f8838a2f9d0c002a0808215000f008068,
  0x2e921c0004040fbc00a8461b8c003e0805d17028340807e0804aef02b17480ae4f6658004e20f114008212b9280026448f7c0052080027703877880ba080042705ee3c80020800419115c6080be0812e2f0022ec801e080062f4d1e5880900c2778016813fba800322358f4004c07722c055a4df648001c2d23d000180800b47021420803e080258d0006bc80040800e6b002acc801e6a4520002a147774003eccbd1000b2080133701836c80120bdaf801042b9900000c0801003006838806c08001254543d0800407f278001a04231400540800f4f00ea2c80ac080015b3a0a4c80180a713c00503db9ac00180e6e5401660b92f800c8080dc270004d883400802e7f00f5e8809c08192370002408212080d72100419c808808023d500f174808607e380007e2123740030080b281000d1c803c08089ef000af48016,
  0xa4e200144080215b000b88815c4331a0015c08001bb0800665010609029408000a367908080140805471021ae8801c04cda0000e080007f08ed54800608032ad000548806608029d7041b0480184c01540006080005908000e5100271002a0288a4005a31f778006611974c02a40a39bc00141c9c2400660800301138c20800a0800bdd0055bc800608005c9050f4080021e7094000c08020a1053f54801e6e4b48007e0bfb5d90000048036080004705e4008082080057700ab3c805a3e82180056080de3b0029e4800c0800607d5884c80a2056740007808008a5001d508058080dd390001e0806c085ab8004808004cd02d25880a80938a6f000018803c080045d097fb080b65f030c00840b2f3c01fe080402500250082e208039e500060480ea2b29580088077ad8000e0483940022080033b0b65688024080052f003d508042080005908003ad043bfd00360813eef00054080301063e00026,
  0x8005db020070814002285000cc11813800480801bbf0022588028b91f48015808002e317eb8880dc02d930000c0800115080017501dbc900180225a80018929bf8000c08003c708afc0805a029d24000e0802077015ad0802e08043930004ec80b642ad48007e0806db700c2cc8034092d24006c04791c003801de6c002430a4e400185c2b2c00b202106004201000053602ee08086065d04008880da44002a1d56500116090424000c22a81c015408cd67500003c800c080015b08001bb00cbc5003ed4755000220f51fc000e08000f1080a108048080009703800080b2348aec001294009800fe08000fb080015d00fe5d002e0800ec3017520806e08008217cefd48078080048b1cbe8480040497f4000881c4fc001e163600001e08007b5011854803a2a3ff000c2081141f0001dc813e201950001008001cd053a308048,
  0x6d66d40020080109105a62c8012020db0003c0eb9b8007e0806713006b8480a8080134f008e848034080fb4d00060c8050a1ea540022031f800024845b38004a0844ae500004c802e08002ef0a4c2880bc06e65000ba080457f028b64860608005c9bc4350801e554d44001c33db9c0018083d8fd000264803c05ba64001208007511d99d0800209754c0060085f51500022c8024864ab40046086fd19000108803650fff40042094c33b0000188024025bc00012080922f0006fc800c0654b400480800e7d1cb0fc8002057890008808023f905e1a080860863517000094801008004eb4461b480a808629110000e4805c084fd59000154846e2bc21000580800233537660802a080024b0564e480084347a4001c08013f301bef480080433f400060235d8007802e8f8007c08006df191100800608002831c1304800eb6ae0800d608016c30270cc807e,
  0x80657d0021a480581ffdc400aa08021e5000c58801808007f70241b8805e0807f6300087c8042080023901f7b88050080085f4658a880600802bfd028f2880040815e99001050802608cfe7100001c8010080134501a1cc801a021550009a082c7c10000fc805408016450d172480ce3a6258015024053802f8080016f094848826c061db000f61ac9e4001277264000e2083a55b00027c801808848c90000fc807208003e503ef88801a08a3f6700001c8004107f640026044a20000409f4bab00001880144fb8b000100815cb90004b080020800139046e8c80ac0767c400cc0670bc0014080027715c09480340800aa97eaaf4800c08016e109837c8006aac1180014020fc0006407b85800847772700398d087c0025c08005950d4928801207449c006224e32000f4634b18003c08046c9028bc0803c082cdf500019880e403510000020808c9f000c2c8004,
  0x1ed5400b4061d74003a0801b4700f3c0802a12b8a400480b75dc000e08003970694c080a00801a4d009a808014084ed3d0001a8804296b50c000a080170f0084c08018a44810002a0812cf1001af4801408039eb02263c807c55e654008608007db01bfb08172047bd4007a080349701646880660800fa1003274802a089ed5f0000888010080623b00f25880780808963007788813e08001bb15dc4480fe554cb000a606a71c01d0090c34031208116e7001a80800c0802f450156f880220800a6f00ca148012152a000002080023302ded4803a7a5368001e08020770372248008080042d03b4d48046207ab0008a08002cf0980f480a20800061059e9880a824d78800ce080045d021a7c8004c207240036080008926e36880020807dad012adc80a60800b57001f68835c080214f0046f0801e08007ed04584480766f7308019408010a30056208124080ad5d0001f880620c976400b4,
  0x8003c700b6688054093288f000020808e042aa400bc08956402200815901001c148020cba7ac0046080010d04638080549adcb8001405c6b000160800de7006414800208000f10ae9808058080006d08001b1046b91003e030814005801bd8c00620801d95007ba0802e082678b00011480261869b800100800ae506db18805c080002f4b60e082e8685db0028ec5cee4004c0801ce117ae048036080050b18e970804291a2d4001408028f702906c800a02451000a8070ce000bc08016390972e8801e18707c0022080026b00edd8803075dd5800c608014b1005514808c08007513c986c809419758c0006080013d00eeb08006292ee4002016a21c0082080003b13a4608032080109d022a6c804c0808d7900093c805c08006231304d480c011979401fc354d140336045f78003e05612c0078066a04005827b8ec007e08005270321f0804a,
  0x10e160000a984c2400480800a9f0085bc80241e074400021af8f0003a08023dd00747c801e08002a100708080de08000c5080044f01aed5005aa4fdf0008a0800ceb0a9d94802a08027350443e880242f5f20002a107124000205c6f8004608277c100039c801e0e9c40000c18a9c8001a0810cb70044fc80fa0800425003c0080680486b00130bcefb000869620a4000c080cbff0005d48022080007108003a902f4d9015e2db684019208002f906c27880dc080033d02de1080260801cf30008ec802a08087c700113080669d80a4002808018c102ee6c80662fba580006080319100300c801e0800ac16c7500802a0c668400de5d6b70045208002392a47d480ca03c6d80062080008306dbdc801816f414001c0801fe7002de480200804717014774809a08005a7004458800e0ec1f4001008464bd0001ec800e0804eaf000ec0806c08000df4e90f8803c08006659410b08054,
  0x1f6b80034080006b0280b080a819518000440829de300020880300801bd90088d88016156e7c006601eae000621f45b4003a08040db05905881d00812b3f00041880a842272800b2081886b00063c80020800b514f73b0800ab5d7cc000c02a1ec001e5ba268000602dc9c001e08000714c7d60808408022b70019c884fa01e844003c182f5c001224b6d800520996cc00260802c41010418800c080af43001940801009ff600048080014b0123f0804253fe7400b60810d210012208118082c9210004b0808a02e3d400cc0c828c003e0c28b800040f90c0000e1a7f8c002e0800fd10a1cb8808608242b70000a4803002bc64001e080035f027560800adb2ff40054082a3ad0003e4800e0803fdd0009c880900f7d9800de2087d4007892483c0132090c2ef0000288366173e640078483ba400de,
  0x78e114001ecfc9700096046d5c000a01c890005a080024b8b734c8036043a70008c0a21280030900908003a08009070054248648080881b000624801a4d1b20005a0804b0700b7bc804201e6680012022214000404a2740002080259d007ca8805408ec155000010809c080017515d5b8807e081b9d70002bc80de0d56a0002a08005ab006afc801e255290000608013eb008f5c80700804c550011ac80080800a970ddedc805801a0c40014080082300472480065f1e90000ab9d5f4001a081e2bd000988801670a994004e0800ddb02e8608002d3da940010080029301266c800e24cd6000100832b67000180806008026290309c0804435e0d8004208002bd080044f0142050042033c10008208007cf010fd48032a3934804de080017b0a1acc800c08331c300032480320350b0002a049a5400942fbb54005008009590cf61c801e,
  0x19860c0002080067f0167d8800a06e94c00200203ec0048080dfd50001ac8060080202d01d164805a081dbbb0005f08028080aaef001e00802c05cb1800040800641786d2080aa7a93a401440d994c02f40803a15001a24816c0731c4003c0800a6f046fec803208001c1b20e988016080637100324c805ab8fb4800060af44c008c02ec8400a2089f20005a0800f670015dc801c0800223006e6481ac25a1f400ae0676c000a6059b2c001a0812b990001c08004837af8001e39576c002a08fef8000e04894c004c29b1ac026a04806002e4121618007c080047f0319e08002025f9c003008008c30079dc803003ff5c007002cea400c06c590400ae089ee4b000060803e0800053080018d114d4d007219970000ee8d2f1c003c0807507000d1480120806f530009d880500810b550002a88018090b4e70000588006,
  0x8071ad011d9480220803dab066a38807808005f398584880f8090eab700002880c008001c90304b8809419401000d247c55c017c01bddc00e808056b10004a480a2933c0000141b99f80088080155f00214880660ab54ed00000c800804df440048080125305135c803429a87c00080a252400664034a80072080f2db003964818c08018c1207194838e08055f301fb00804e08001390326348012080003b08000bf67ee41001411aff800220807159000894806e8539180006081f25f00062c802a3ab428004e08005b3005b54801c0802e370069fc800e0315e800300805ced006d888040081752b0000a8808a09d4e3b00000c82307859d40052080040f029070802408004b12623988014080074f0067c0800a18d74c00a4023cec01f208003052a3b0081740a5958003a098fc4000c093e301000024801808007b556ec74804818045c01a40800ad9588e64801e02e338004e,
  0xcedec001c08196ab00075c80c80b8e44002208005fb04c1a080420800c830b741480240800095080020915536500ae01c128002a08001df907e3c80da03757000700800cb303c2d0801e084e68b00003c801e08000a372b3e880b408004c1053d90800206e61400c6080016700c9e082d408e6c800240802e0d034530800c083b5a5000288801420e970000a080098501026c803826491400be0360f00006080103d00171c8032080700f0055c0802236d464000e0a32e000820800fb51e402c80a8080075100a44c803e0803ec500439081240276a8026c06a3300010080215f00645080c0072cf00002080065540bcac805e029c10001a2a685c001017d234006e01fd60000c089d8e90000b8808809c858000e781a8c00c0023b9c01b63186d000886355e00114080090701fc3880120808621006eac804e080035b040038800806f0880096,
  0x5c1b00024080b0cb0010d8805a2dad6c004208008e104ec5080180803b230025c0806a0510cc00120800047054c48804202e074001a08000e3080040f018b51005a02c4ac0022081b2db0004f8801e080008303a4c4801e246ba004ca084791d00008c80e4080444504406c80420805fa10032c0810c083ffa100004880200800a8b1a0ae8800601a4dc00762b8c90007a448ff40034029a84000201de90005808070750008a0809c8799d800540ae000001a19a96c000a0802b2705cda8808c08003014102a08070081e9730003c0805c0801597000b38801604d16c0132080069d01c36880f008001eb1bac3880487ea57800420335640048080013300d3a4801e08b1031000078808c0f7ee000d608018c701437c806e080059929b0d88286080065b11d7448032736dd8003408004ff0045c0803892b9f00084080c61300179880f0071138018008096cb000458807e,
  0x8087f70058a080460802f8303978c801e0812247000108801230ad94004808009fd02a84c801208033a10019808002094a3c009607ff10001c26d198003e054584009008018b9000aac801e0932c00048080085d00325080a0080094305edd080182d144000080801c2d17fc3080760788ac0066096a36500001880de035a3c001a080d169002828805408823d300002080ee18c12c007807b4d4005608009eb001e3881f6087ffc700003c80da767ea800640814f39003000800e08208a3000c8c812002eb940046d45f08002a03b34c003e080006708000719936e9002408000f1238c0080520801345005ebc80023227f800100805ed9000258804ed1ff7c00fe618220019608016c306996c80200801b3b00184c807215259002ec0800125042768803c08007f7002a00803c190ea80024080006d0224408006080008b01a6dc800e03a2e800a608051e300080481ee,
  0x8000ad0158ac8024375354000690d308005408010a319e900800e20a94c010c1fa16c005c02e6ac01d8113754006e99f4d800c60aad0400f07ea274004c1e0e1c003860e38c003a080004908002a50bf0a102a80af330002a08088a5001ccc80043e028c004a057e200028080305508a8108002083dec70000c4804c023064000c0801505016c2c800c5e9d94005018c94c00365ba57802a00fce68000a29e5b400ae395ef80030080023b1d16a880b4080033baefb40806c448c9800a82add5800244f8270000e08021b30599448052af3c5001107c3f10004808239110001a08012080065301c774800c88370c001e08006a300302880fa08009c70f81fc805408004a30834fc802a08047390009d880a43185b0003a08024bb033d14820608012bf0016d0813602817c02f6241ac8009c,
  0x800a390134d48058088c053000024800e058808002406d3a000700813e31000b40801e080283d00191480a8080002507d0f4802a15306001e229b04c000c08202390000d480122a56e0003421dcc8002c21fe20000a0800dc700660c8060080030506036c811c38b4b40052030cf0049e084c5a10002ac8008025c4c00360802aeb00ec988012461dd4000a080103d0012008002080036d271d9c8028080134f00a5fc8090080970f000edc80020462f8009a78bb8c011622eec8003408018f5241140801a08000899c1fe4807280b3d80006064ce4001e87352000660c0244005810280401164d5ee801248cded001d408005cb08c62880ec08000df027670806c0801091001508804e08038c90004c4810801c75c0082054618000e0ad324002e080008b0417f08146080246b018934801c08cbc950000548014080a5d30054dc8004,
  0x5bc548004e080d4590025148060049cd40024080035f128f04803e091808001e095e5b500001c805a3df8e8007e024134005e03aa10004408001f7008f488054080052746594082520800c775029ac8018a74724001c080103909c75c8012080061100c9308024082a7ff000888801a081e5150019648136080e56d000348832c08006ad655c908052b1c6540032080028700b138805e0806467006b04808604780000ee080041b99537c80f20800683aa8cc0806004d48000289eda5000020800b11001edc80ae81ffd00028080014b040980804a082e19f00007c80040801cb500b1548012080006dca1ac080ae05df3c005a059850007808026c906a44080380863f190001908036152dac04b608001d310e93880347e57900032a32ee40064080017b035ed4800c080285d0008f480180db99c000c080f08f0062ac8036097f08003808000d3069b18817e22539c00bc,
  0x805d55005d9080324b9b9c003a0819de100142880a808010850561488068c461f801840800f175442f084fe4fb78c00060800ad9016ab8800e0cb660b00000480062c446000640800059085488801e32b0bc002608008bf1581b080340800fb325444880240529e000660805fbd003a74802001e31c005a08000c10177e0807e3c7814007801b4f4001808058a90043ac804e2a1fd800be08003e50128c482a802818c01d20805aa9006cd8811c5deec0000a15dbcc00505f158c004e0800a990018108012082f5a5000224800608086c3001b408072086c63100012480f60801ce1009af0809408024670018488012080950500029480083a970c006a0801459001d4080240800737011d78826a0800be905a08480200808dd900085c80360805273011db8806408028bd00255082120801bd1000d2482ec080c91f000c9c806208155fb000cd0805a089b9ef0000dc801e08000ad028000800a08005651f30ec805a,
  0x176bcc0012570d28002208010a300698480420801c2b001c20802c429f08000a0807655013df4803c656d9c00607574ac000e08002a1024ca080420808b0d001cac8016097cb000506d8f50000ad6551c003808000b5085964819c08015c1002bd480b4087146500012c80361cc08000420800209080028706999d004a0817f830028e8801e07d374000a0800aab071088801a31d3b40094093c1e1000024812e08415010000a0807608000fb08001f301ac6502be08093c700061880440931aef000010804801a0e0005e0800b6f00252c80328665c0004c083e12900007880f20879dcf000044806a08027a70693f08164080115f005c4880f40818247000240800c080010708002b3091c0900080b35b80052154dac00180aea5c001e0801a3f08b7e8802c069c7000607cc0300060031330002808008714edc20804a66ccd4005e091f903000030816430959800180800c3101c5c88004,
  0x93601c00069c8858005a35076400401a7c6c004e0355f800440800419063010801e080039701e3ac801202e250000408003df00b3e8800c0fe6d000321cd00c006a0800ab5041898804a0b8bc3f00000480dc0892e6100006c82760415200086080011512f1cc806008001df00881c8012080337900cbf08046071604003208010f307b880804208048e5000a0c8204080a6250050a48256080024b294a388012056f7c001e08000bf014118803c182e500018083fd1f0000c080386cddb0004091f2f0015208003b90c3f4c801e0e639000be08002ab2d474c8008080038b06ffa4800a080a2130002d0804803edc000500801115002ae0802a08053e90035ec808a080006d080009d111e7900580800481068bc8802c0801d23007010804c0806593004a8880fe0801343137f6c84902eb38400b6080e52100049080180606a0001e08fc6c002e080e135007a888060080002b0ddbf8803e,
  0x8041ef00b5e4802808096c1002c7c803c0803551002ff4802408025e100102c805a20000055a8d30803202a29c005ec7c17000b0083eaaf00023080ea080122b006fc4801e044000007c381e2801a00aa6d8011e08080f500855c810408003a90089bc83e208000970872408006c112a400bc08145c9002bcc805e08019310bef8080064674840020080160f01af2c8016040f980008080058f02b138803c0801f490e8580808a080007f16070c802808005290031a4802c38954c0048082dddf0003c4804608006fb197da88012080076d1b5d9c801a083d8710001d0800a1cfa940002079d3800180b0ff77000008802e08000bf78227480660801feb05d72080f60811a3d0015fc8048082245d00047482c601e208003a0c2ae400de0809b59003d6880c808205390011088106080473501e264824008025cd044c348038a9ad4c000405e014000e02934800420801025072ba48022721110003e,
  0xb2cfc80026080b23f0001dc80180261f4006a3b3718001e0800bc3003bdc832c080120d001054803608083a7006db880c6080e6cb006974801602b8f000b40807a050016388236080134f0021ac81d408006df0786d480480800923020044800408235cf00027c80240684fc003c08002b3080044f00713500900800b1500141c8024311154003c0846205000474802608003a9029570805a60adcc00360802ce1005fb0800a080e01d001bfc804eaa47e000c8424690000a082534500021c807ab53bb8003a0800e9b00be8c801808001193c77f480120805a9d001740816a20b7240010092dbdd00003c80802bddd4002e023670003c0808065001ae8804408040310017f0807e05f64400040800f4700de8480f0080b2f90008c482a88535bc017808007c3002de482400d81a40074ac96e400120804e4f03844080181b5290002808079ab000540805aab55d4001408152bf0021f48048,
  0x8337db00015c815c0817e8b000414808a08010a33a0188814c2801b000062ad2a400420800de50010a0808812039000320560a400a008032f90069b4801ebf59500036062694001ecfc4f8007408088610037a080640800047159ca8802c08007271f588082ca023aec011408024cb003e0c803c8bced4002e080015d0716108018028740006008002dd0078008018080014b00b910800e708b3c0006080035508004690127e9009408928001520415b40160082d809000174803e37bfa0022c071a48001243f44c0002081cc250000a0801c080055127ca38800c09abf0007a0c408f300000480420b0bbbd00000883ca0800683011424801808000b50471cc80320803feb0003d080420818ded00202c800a083eb1f00004880240825f51000510812208008dd0d4a7c80d008006fb0069cc80960800017159840801421fab800340800a314f97708024080bac1000438805c0800655275590801c,
  0x8000133a1b00807c118db800e608029ed00098c803603ae70003c080198122c9d880285334a8000c0803aa50107708078080003b08000df1b6c01004808726bb00009080561d690c003408036070013ec8014027a9c0028080026b45d92c800e0800133cb6468800412ec40001e03aa94001a2446f000b4082add5000058802e08034ff000fb4804e08000b5080033b01b51101aa66f324001a0804cfd034e6881d827ae18025e0800b2d050acc802cd57f9c00160800259062b98803c08005fb46f200806c1c6e7800020ab8a400fa080011b60a35081700820647000bb08028081fde3000c0080120800ffb11eb6c802004e9dc0012325348005826ec080002080011b03049480360234e800240803ba7000730801208032cb0029b480540804dd7040b44804e0801039001bf883de0dfad4000a68a678002a154a94001e080098500220880140804e530022a080700800bb93566408096,
  0x2c09c00043713dc000e08002bd007690804208012d11b5e1c805a05bb38000a07c7c400300800fa72f5efc812c080905300f48c8032447b780034082c5870002a08062081500d0002848114085a71f00005c80100800ac102c814807e080d18008c0305c000040801db7096fd8801e0800f5b00c50487ca037fb8004608017d5004d6480542cb5cc0062080044500659080300c4fd00018080074f981d6080060be6ac006a100003533c90080381f1ad00058d6d16000240803eff009d388054080285b038790804a0964ca500001c8046080c3070057f0801e080341b00162c8024021e4c001e08003e51d2c50807e0800b470db474800e0a90e97000008800c0ca4e000161c2edc00080823383001234802208002ef005d6080240804f3f000ca88014085250001602a96c009ca6806c05a209ea98006c06eed000880807a9b0082e0802602675c008a,
  0x80380b0031408018083e785000250807206fecc00c6080298f0c512080c00d036000c40535080414033ab000200800e714f805080541ee1080024219dc0002408003f514cff8801622d16c000c08002771d8e0c8056129878000c0801f8500139080420265b40034071f34004a0271300030a90850031c080074f126e88800c081bcef0012c08018080f44b0048908024080378d0028c8804e0800b23025c14800e01dff0000c05bd18006008007570034a880180805fbd002bd8807c082b9c300057080322277f40142b1802800840c0660014c0f3208005a54f3dc004012bd84004808053b901c1c480c80802e37001ff4803c02aea40048d4931400ac0aa2d400e40804bbf00852c80b608011a51d2820811408000ad01dfd88288bf354800700ce29800a80af06800c008002410ad2c8800c2f5ce00026,
  0x6db68007206dc3c000c08001d300952481022142b80024a0cc90019808001af013940822e08077d50009ec837808006fd008d7480fc1f7b9c001c5754e400c008193e10001a4802a082c52d00015080140dae480016c77484001874b014002008000610eb0dc806408dc84004863a4dc00300850d4000e0801837002b7880221719b4003c08027d103dcec805c0641cc00480823df500011c8064080963b00045c800c08002f9007af4801e0800d2b0865f880b40ba1b00032394bac0094056db4001a082ef790000b08066b5de0c0076080102500a3f8843e08008210146dc809210fe280016030e3400f608001a31499a082e80800f7f00a2f0800809f740001229351c000c08060cd0005b4808208000b30d1880800c768af8003803f11800340b469000260a921400243c4e640010080073724dac4800e,
  0x80175d01dd8880d80800d3f00d658802223211c005a0802add01cc2080180801ab90da7308006080012508003cb017f4d00d2080098500aec080ec2ccac80108035518004608003a100ce9480780803437000eac803e2b7320000c3c4f28001004b0d800180807e91000af88038080c8ed002c08802208837a10000248006080a37300037880060803dc100051c803c0800295147234804e10564800423be1f400ba01faa004b00800e3b03ce4080b008000bf08001150353e100168c574c0024211644003e097f90000c097118004228c89400540816069000814804608012af014b20805c052c18006008da4ef0000288030080692f000238802804eaf8001e0835ebd000234805c0ac60c000c19b0dc002a080163900171880640ea2d0002c080037101db58800473f1d0001e047754000c080c551001584800e0ec80000060801f99004ec48010178914000e,
  0x800f47222fcc80720807133000e708026080359b0062cc8024089a8f7000034804812dedc000c762a1c000c08009e349a5e4807c0800443a0fc2c80960800095025f38803273fb1c00108194a4003208006d3002c3080720b050c000a5e0188002a08002591d6fdc80e486efbc003c7ebe74019208007f7139f20824608002d73e067c818c08e43403bc241654001e110f18001c51aa10002028b0d0004e02782c0010d111d40006080207708b338807408415c90000a0800c13bb98001eab129400102459c4002480996400082670c4002a0bd800000a080031d593f34800e080ecad00139080340d55e80002081ee230001dc80280264b400aa086cb7b0001c0842c08062ff002378805408002cf142040803a1175dc00320803c6b0143f8803a080021d013c2c801e080044500dae8800c08002e700c720806e0800a1f00595c807e,
  0x80283f01398c807417438c000a03f9a80012080c69700186c800608008cb005a18803008000f110ca2880b4083a1c3000330802035b7b0004e0b9cb4004c97aba4001a045ec800180802e3305cca8801e0d96cc009a0802875001f0880982c5aa8005408000bf04e730807005c4900296146d1400880397bc0020080016f26dfa4805a08010b1000dc0807602b59c00ea0800d79011880834e0a2b2a700000c80320801337058780802e080045d0bfed480120800d2153b50080120800dc722f34480120738a8001a082068d0006dc800647b828001c991bc0001a083b7610001fc802404298c002a5ad730002a0517cc00580802ec307197c80261653a00090022900001eab6d1c0060080b93b009e0c803a0800137080026500bcd10270b93d30035c08005d10177f8800a3df4040056103c78002a284ccc001c08009490134c4800c,
  0x800fad009100801c108b88005407872000bc9740c8000a485904002a08006fb005940802a08227b900039c800608005174c7ca080120800125244314803c17673c00024f09c0002a080059f24ae1c8028064b6c006608004190b6bb080080808a0b000a408076080125f1498448002080377502033082c8080111505f4c0820cd78ee8025c0802329000750800201a95c0036085f9bd000200801608002c50fdd7c802a068b800012c8517c003c047acc003c3cb1e4000c080006703ccfc80a81a5284004a0800b6501ea30805409e1019000008802808009f712ecb8800c1b71a000508ec240001e08191ff0002bc80120804973000f208042080035902ac9480dcc34fa40050293b9c01aa08143d700037082ca022b040006144bf000405aa590001e080034702210480601f962c0198151c8c01ee93ef080016080006d024ccc803c,
  0xa37c0004cd4ac18001e72e6dc00205848640004080009d08002f503561d00060800dfd00b298800c56010000320809a7f0044bc807615b8500120080395b072930816207284c006c08002bd0e8044800e2e05c80030083219b000478807e0663740052101d78026c08027a709bd208058543ff0007e08083b100089480d20e46f0009c080013308003df013a89003c0803b810100e0804e0809917010c2c800e1fbe38000a0fe2140026a5020800040800e6b00e0408044080327b00074880340816439000150803c332b08000808001af074b288066023c5400360804dfb037c10802808000d30800281015841000208014210013248018081023d0004cc805a14ea98003a04abd400a81502340084076ddc0206042e000264080025f0156988426080326b009d4c80400803ba500090c803808021b3073a0c802e08006f7625020801e08003b30781a4800801b2b4002a,
  0x13c5fc018c080518f03a9148018080064708006f70047dd00446abfbc00769f1d40006003ff0000f824dd9000d80804751021fa08084080075187ed5880300802beb000fe880906e48980078a6b428002e0800b9b1444748024080018d0d047c803c08003df00516c80320800f29139648814a39a66400600800481004a7480d2080001f0cf85082700806493019f90800a0800371136074806001b42c00b408050ed00056480960801e4d009948802a08a4d65000084801e080048b0338e8800c3ce580003609b538f00000c80900800517bd7bb4801e4e68e8007e08008cb0172bc806e08000b50237e0800404fbd800301e16f8003e735124002a08010251c5c38801c08c99b30000308024056f28005023f978003491bea0009603c5dc0048080f7a5000e1c800601f27800841f6e900002080064101a5dc80e209fe211000018800c0800709657cf080120817a3b00009c8086,
  0x802077001f40801c5b441802900802309003398802e0803b2106084c800e080549d00059084420826c4700006c801a4d1548001c080023900f300800c9e1a38001808dfd5f000048801208034d30245c4801a081e0e90017e080287ccad0003215d61c004c01a094008618be18000c08f458f000050800c0802615001a788010687f78001a0800509002e0c804c28fb540008388084001e080051b033e2080661499d40030035a94001e4208c800360c9baa30000048052081cac3000138809601b57c015805effc0130078aec025e080023b034410807a0803aa903e5e480344cdba4000c08000b3025dac803208a46930000588036082406500028c80100800a63003e7c80c84ac074007e08000670c9f4080c0080444b0013c080ba0fb86c00ac080007108000e302ab3500c207901000a6080084153361c8066080061f06a8a8802a2954ac005a08011c5015870826a,
  0x1fc5fc005009761c005e0af650005a08032a708c79c801a08000491dff38805a08d1d3700001480660811407005288802e031dac0002080d1d50004d8801c08085eb000390802aa7457c00120821ab70002b8802a0215ac003208714000040802d430124c8804e17c5ec0002c305f8002e08003c7011b5c80260800755013550800c08003a922f80880043def300012080941300354c80260805aa1000320804e0802755004054800a080008b078210813a0800f17008b34806608071e10002f0805808008cb04e9c080a808234cd0000f081561fc4040092051ce000060802597094ea480420800b3f005d70808202709c03aa05f4680022080128f006e04806008009eb04b7d480480800209143bec805408011f5007344804202956800c608e96ef000054800e080df3300085080dc17e3680050242a38005837bb58002c478fd000240808bdb0002a88018080233500b618809c,
  0x800ceb0019e0805c42575800b2028aac000608000f1080010d1832e900600531480006080179f0c5f94802c04d9ec002e08001b70214f8804a066ed4001c0806a7b00e46c8014080363706352c8006080c301000c288046080003d0afd7c8006a9d460002c0800529015548803c046f9005521cdf54002a08041cb001c28805201f56c0018080002f08000350e15c5001a38083000040803f0b029ef8803c1454d00050237ef001b00806ceb000230800cbc4ab8006a0e6754000c080013d02dfb4807208019ab00e0b88132080004f0350ac802c08029750104e4807c05f7cc001e039d9800360802593000c3c8044081626b0011e4800a0e3670000c0807ebb001cf88008080085100e85880520801087140afc8044080127308fee480640c6624000215431002be133a74056a127b4000580805c0f01ddf0804a144514002e8ea8e0001e6a60a4000c,
  0x64266000600fdfe0000e3847ac001c084a3890000b480720802c870ae318801e5395a4009c449904006e3139b80048483b08001e045784004202e6d8002e08000a302c9dc8014035efc001037ccec03d40803b0303e1ac84b4080448f000ad4806218b090000c23a63800240802a650b761080124be00c004c08472af0004d48018080285d0eddd480361e6b2800961194fc003e0803d97001df08058080507701b9c08032083e3fb0000d4802a08018f5242e48800a0800125080015d03669d00060800727004308802008000e908001d3015da9006408000671417e080240417d80038080121d02b658800608003fb04531c801601bdb0003c47a9d8000c08024b5003c60808c084a2a5000038801e01c0b40004080023b222c6c8038080520900cc7c804c080022311dce4811a08006f1017808801409d6a004cc0ee548014050cbe800180b0cbb7000008801c,
  0x80b75500675882c208173a700012c80cc0870e0100015c80120375d8002408014590017d0800ed96064003408020fb068f1c8018094344000c308874001e0206e8004a08034a5002b2480540dd60c0066066260009a086ca3300002480fe0800083030af0800408290800020bca61900000480240800581ce926c809a02872801fa04b3ac01804fd7a401780800517008994824808098dd0022e48030080302300098c806a080076d3eb680806605ad5c0030080a8d700569480421203300018080080f067c2080188a46b00060080183b0141f0808c3a09d80078025e38000c080026b4e16f0801808014bd2c642080040800859110718802038984800c090bb58014a29ef9c000a026190005a09042c003c0b93dc0182080027705eb40834e2b15ac00d00c85740080044f8400160800aed008628802407e5100018,
  0x801fd3004068800265480c00642e2bc400082fb1a400ac0803f5900df5c80e0081c73b00010c801c080457d0166148002080adf5001058804c080922f00d2f080360802c090013d4801203c0c0014089f540008a080134300d534801c08075a7001104806608045f502fc8881022a0714008c0805b0f013aa483f4b7b5ec000808011d10d203480e80c2d6c0032080acab000be0806c036f680042080089f0f1a7480b808001f300aa4c8014082c13d000074802a0800a3d0ed4b8802a081e84b000454802e080279d0036a880200233480004b35da0007808000e308004a9018ff10012080022302c8d480b4080046300579c803808026690037e48054080118100158c80100504840086034de0004608044f900033c80500f126400fa174b4000920800137080042500e4dd00cc028a2c0016068ec800aa080327700aabc804608909d70000a88036080175d29178c801abe7d38005408e0909000010809c,
  0x8047dd00107880600ba5c8003408017330934e0802c89c0980024c25d80005201c10400081cd734011a08070bb01aeb8819208001f30095fc816c378d14015e08017a501376080160800d0100909c800809ecbc002e123a0800180800175032238803e32e0c4001614d8d0003208011ef00181c801613b2a0000614e43400180800d210872f4804208027af0de120801e080024102a594800c108b34002067838c00641fc20c0024080033b00738c81743e02bc027202ea30005203cce4003604bc60001a08000c15f4e848016108840001e0c5ed4007a04fa3000280c48c004340ddb5800ee07ebdc001e5b86c0000e08018d10274cc80341352c400324c5788001e0e620c0004080108502f7fc801808000a30886ec80a208000b506ace0802c08b255b0000688066080195100314c80b2,
  0x8004c70048d8800e46186400220800647039348801a0800f7f5abecc802a0805f330036108030080a6b5000b30804802d6e001f208001c100e4c4811e080221b00084080146a032800464e56940008080e08f00750480106eb32c006e029080000401b978014c0821c53000ce08012082d6b900005c805208001bb0666a8801e086767b000024804a0800a211a7ce88252086427700020c8094523cbc00320802da9035a98804608012b3050e74806202318800602ad768000608051e301c4e4807c08050b70052d4801a036d30007008040db0153f0803c0800d1f0acfc88062080076103b6b4810c08044090011f4828e1fa5800060080001d08000595165410036b451fc000809ab77d000014801256caa0000608fecc0046080cdf7008e38812808000fb02f558808e080020b00b19c803e080b7c100a1208010080012504b780803c08052ff000e8881860ba14402120818ad9000118800c08012730934c0803c,
  0x40ce8002e8500bc00020800d3f0017988028080143b028578804a8a98e400180801b9d1f8bd480100386c400722cfa30004a08021e9001024803c08e087f00001c80888281a4003e080560b00b4c8815c080002f086c00803408021130e6d488032aebdac008a0800e6b0063a0800c15d8580076080004f09d794805c3d129c001c0800c5b00decc806008066e300462c800614c760000808002ef0800355012f510010080373f024ff0803c2424d8004428bfb00544033a68008a77b28400564287f800040804d0f001b6080380e6030003a08002570a1c04800c08002952bd034800e08007eb2661f8802408004bd06d780809416c15800e608011150011fc80dc0801f7500140480060800949006eb880060801f67011de480060800b030022b0801e0800259c691d480189a47e4003256a5200022080137b01b2f4807e08021f5001320800e0820b4f0001648046080122b0354188060,
  0x1446f000503a007000043ae4080036080b3a5000dbc80d208002a50265f8816e080bdcd007fa48042032898001e085bb4700003c800e03a6c000f0229460033a0387fc0036090f00001a0800191529fcc80185da85c002432ae9c0052db10b000302ce4d0006e971f44003608006cd00987880b80804bf1006738813208003ad0112a4805a08029d502c28080263b8804003c09df240016672b700006b7f3cc00260800ae5a3c678801e0c9101100000480601584940078081903d00019c805e2a135000200b54f00054148e68002e030e94004a0807883001d4880ae69a09400421060b8001c08083d7015960802a0356f4083a08006fb028c08800806f4b800282ac55800062dd0bc00540800b6f088b24802a3974700008198da0000634b62c005a01c120006c,
  0x5bc86800280be758002a6e8ecc0008119a0400d608023d5005dd8806e8d860c005a080e86900198880420800c0b0692bc803016a2b400820f900000b6026a5c035e0800eb74b8d7881040800df30ab7f0801c644268004a8a475c00c60801835001fd8806c080064108006bb003021003a6c9c6c000c036dbc0002215f500010030150001a083716500014c8042080b3cb001f18806408000534c0ef080200801271002830808a08bf47f00001481ec080bb610091f4800c0801a7b02bf94802e0800607008f70800e080a0df000fd4807c05c1b400067d45d0003c07ccf800367d628c007208000a306694881be05188c031c09cc3e700000c80900800065062e8c80ce75f0680030080041901e59880645ca57000261cfebc0064080048b38b9a48062d2c958008e0800a3d002e2c801e0d4b200014036cb800460808bfd00daac801e,
  0x8108b3000244806c496d8400280802eeb0005ac8020402d24003c0835a1f0000648046089543d00007880620800cb3036e54800a08004cf003810800c2107c800c21ae5f4010007cefc00022a8f30004e038b1c0054319394007c080015d9ce72482dc62648403020862f15000118802214ef2c013408038a7004d74801267a7c8001208000e3039c8c802808005810130a4801a0d9660004c0802a9709d2d880368d3c6c0014179d740058080831b0012cc82c62639680006143e3c004008006c5002c1c8006087a20005608002b300a57c8042082834500019080640803c7100232880440a72a0004c08009a900c768810808b1d9d0000a8800c0805d790023a0803e17bf94001c4c253400f801e0ec01f60819b3d00087081f2081c22500015c8014087435d00005c8048971b3400520800185012030800605d36c005c08c5231000014805a,
  0x30f2fc004c039dbc006659ff8801f208087c5000a5c802c080343700cf348028080024b4b6e348048dc1154000808009fd00476c804c0848a970003e480380816235000ca4802808008f52cd294804218000073930008062028d1400960801d9900cbf0809a08024b501fb3c80083f6f4c007208004cf004438806005e62801680e909800ac0802807002100806e080022d197e9c811a08018d119873082fe0800ae70084e480b608054370015388028111198000c4e3c60002c0fdee80040080b713000828800c10a1f0004e80d0b4001208056e7002fd080980ed0400066081bfd30000ac802809451b900000c809005697c002a0819cc30015908012080a0b5002004805605cae00054024c580310048f48002a094ca40024080862f000bf4805c082294500016c800c081c48d00190480be01d850012c08003f5006a98805a080fc01002b2c8006080444b0043088032,
  0x800ddb05226c8024047844005a0896d0001a0800fa315dcf4814e0800a631d0a00800e080145901ef94803603c77800283a4ad8003c0800d0f0a08908038080030562f6c080220805957006ccc80129585a80048077b38002a080018501f8cc8008080162500829c803420cc9400240754a4001439326c00be65f8b000c807850000ea0801f7b02341c80060800a317d6ae0801c761d180140083a5802160b6bc4020a08012290151b88040597fa8001e080014b712434814a041ad80032d64adc0034134bec006208d8ffb0000388034ade620005439f1c8001e145fec0006060bd0004825fce000660808bdb00644480120800095080010701e45100120800e1d473484801418b924001e08002c50c2df880229abc9c002c0800821052f04804c28b18c009c1caa840072080671301d1188060080cde7002aa880b6,
  0x504234003c0801a7b00984c804808045610087b48026080332b000e688054718e80001204946c00160800d8b17457080484ed560004208002d7080041b00585d00368d723000803130f001488f976003000802ff50025e083ea08ac45f00003c80f0cb7a8c0008080083305d97c8006080283f0d0910801208008f540fe4c800c12265c00220834f57000510807431a5e8003008014a100d7688012378f340066082390f000628800a4d0ab40024034e3c0014304ffc001808003131e7a2c800c0802a830084ac8022226968001403bda0000c08bc645000028800a088b27f00012c80620800fad1498108022ac8d44000c035d24002c080fd2b000d24808408a50c004e0800bc303f0b8802a0802cdb00862480300a05ec000a0800d2b7e5d3080fe01d24c007e2ebec800520800ac104f0ec8020081f0e7000a948642557690010e1376240004,
  0x800269080082900895900a80cb44800362f040c001409193db000044801c253cbc003c0800c410745a4807a0800377033200803a08009430183e481e82149640492182a2802280e86480028567408008a19acc4002c080629b00820c803a01c0980012080155f023d9c801a3c40c000600800a97491b00802a1c8dcc000c5c65c4006c0834f73000044801e080015b101c8080280801115001fb0802aa249d400060824c2b0000f080480801241002040801e080da8d000c3c80b408015250056c4800c0404dc00540333cc00a205485800cc0800df3488100806856d7100192080448f00295483606386b4026a080048b16a84880160810e8f0013a4804e080006d02835080780800883afefc0801a081efe500012480480800853003b9c805e0e67c0005a0982a4000e080065301e5908036080007102117c803a0b865000200277700046246fb40024,
  0x2046003c608059d100794480620800871001f70834608145cf00030c807208008a5008ee080ae59ef2c0018093bc4005039aafc003a08000710b0400803209be59300001480460258f0000e081317100149c801e2b2868000a080d5130066fc801808002690f1b3c8038080020908a47c801c0800329005a5480140800be9962614802e9831d8002c0509f0000609bb94000608039bb001c18806c080002b548000803c06e9980058137dd800b60801945006fc4874e080008b08000a74993b1003841c0600004080c18d007ba8808a080017b0eccac800e6bdf0800a60ab234002a0815d9d001458801a0cc70f300000480700807ce5000294800208002b300aa3080280801d3f0037e08044080020922c1f8805a86ff9c003a083d19300027080680801085001ba0800608054c5013414800a0801e95002280801422bea8002a08000fb1fa39c800a0800971138210800e080033b00f74c80881eecf4001e,
  0x80003d0800139bcab75002a080a4ad009370800a0acb6c000620a930001a096d44100001c80760800a3d4a77508012080004305df0c800202a6b8005a080f75100146c800ab5dd000006cf1a64003c06d8b4010a4059080030676b3800423f2d14002e0800683002628800e080266f0007f4802806dfbc0050031d5c004605e4d0002a0c4a7c06e0844f540058080e68f00147c8032130d98000c03c5f0001e082077d0001cc804e08003df00f3c8802a0801f85001e6480222de7600056975964005a52be80008a0257e40078028184003496daac00b6080263b000ab8800a0801e7101527c800696ebf8000c53bfb0003e043a5400120801ddb00d750800401ff38001208018ad00d6d4801e080008908000ad282a9900201e6fe800760832bc005001dad4004878d6340076d6bea00060,
  0x51334000a08332590001f8809008016a9001bd8802c1f4120013232d71c011e0800a811eea00806208024d9031924802e881460000cdaeb48004a080546100531480940874b8700017480960805047002fa080200922b2b000020809095108000ac08061f100043880de10628403b63df600003c083cf3b000238819808000c73442e880040807d59007050800e081f3e500011c80c027f04c001c821a6c001808008f9003024804e080215b1590f0803201f874003a0831ec10000488068129e7800120803fd3032adc802a7cf5700012091d0c001204293801001894c80186b6ea94000e0801a93094f60805208d7b2100003c8020be2494002e080074b004e60802c17a51800529395c401327f968004c40efb78015c0804f4900094080360800e870d7b1c8070abc30c00120802fdb020970800c45388800080915b80012,
  0x73118005a082d8400120800869005c60806601a39c00460808413000528801408009890202608016626bec000218179000820a8f1b700000c80320fcfb8005e08000e908001e701d64d00b4052e6c00b60e70b800340d293000440800aa901fb58802a072e3c002e08005d5080069d004339001e0a8b4f100000c808408a38f70000b4800e9250a8007e033004006694fa3002580829f4b0002c085b208033eb00094c801808004550073f48040432684002a0808357009948800c01a1c0000808c5f110000508046080161905157c802608007f700488880961b379c000a0813d470003a8800c080023904c680801815f99000448efb880010ce0808000c7f64d000180806c6500222080060adfac00a208002830336f0802a08008690023c480120803235037b7880060ea30c008c080246b000e2c800612f008000ab22504001208abea10000308002,
  0x1aa75000420800bb74710e4805a02cad8001847bb78003608000ef3529a48006080025900f39080920800b7b00841c80a808004c7005044805a35e38800340803209016f80823c08001a500e668801c04f8300002080064922a35c800c64916c007c080156500c99c800208060d9000488803a08000a308001df040d350050291fc400340826fdb0009248066081117900123080a2027714018e0808dd9000b50817a7340ec01260261500024041348000a1c4b5c006802563c002e080d259002328800806f268004608008ad95d00c80180882cdb0000548012080422f01c278805c080026501402080600211a003ba0962cc00be08005c913fef0800c091cbcf0000188018085bf330000a8801808012cd10cf68800208357d30000f4807c15329400c0080156b02448c802608006cd28e530815a0800b572d1fec827c0800c110b59148080065ecc00223831c0000602940c003e,
  0x60827408006c7dfc0030131b84000a06d3c8001a08008ad002b7c803008b8b5b000034806408001c1080025f023b5d001e080184902a33080300830d970000f080860802029071f74802e0812f2b000258801e8bbe4c00120800065080009d07e679004a06722c0024080035908004430065d5003608345b90007c08006080061f002b4c800c095eee100001480580803e8700057c8060ce8af4006807eb9c00340801af30044348020255aac020808f6f402f40802969016e3c840a0f5828000608beabf00003480c00d38ec00121267d8000a08004b10a722c800c08003c70560f4803284a9b8000a074cac001e103a88000227731c000c02b18c003606d210002a10d81c0004080041b06576c80180806c5f000ad480aebb39f8002a3f34bc008c08046f900364480543e755c02041c7da40240081066100391c80ac080993b0002048080096f64f0000148022,
  0x82738b00006c823c0257fc021c07bcec002240b4e002c6023f74004c01c44c001a3bc5b800dc02e950011641a4f400040801127002124800c23ab94001208000e30800277031c21008c058288001008004c71bf8e880060800925022bcc803c39ec4c0014080267b020c0c80ae26d8e00036024974004805089400242bc244000a4c0d8800a22a51540012080033d0113a08030d0e900000e080a72d00029c87685e2f94002e08001af07e858803c080032901b9c080246aa74800140801d3900e8d08076037434008c08011ab134974801608000a7015ea080361c34c4003808027ef0394f48030080f02f00121c8106560838000e08013af000c7480244fcc84001c080642b011e74800e080d9eb006f20802808004490f0c9080240800133025368801a080151135bce480280806d3f00027c80563f9f58007035c358001e,
  0xce13c027602470800384327180030c4bde800340800aab01ce308008080ab050097c0805a080899b00e1ec802208b9f800080ca058006408001df17ead0800e04e9ec0004087a101000024804808018eb13068c8086020830006408016e5089dd880a4080591b000560800c08010af00ad9880ae07066c00184fec2c002e0802eb7061020802c0812e270009c8801e030604000608221bd001000803a0206c40006084f62b00018080c8117a7000660800b89001acc80284817dc0062080065b0719b0802808024d703b340822a08008e91bed348172080108734e19882181c638801bc0809bdd00e860802e08000c1055be4803e08017f3007aa8807005e8d8001208179450000b4801e080055704f218806835b378001808016af2561a88010021168004219f014001408059f50008d48022080094f002f28801203d22400aa4aadc000e40969b4f0000288052,
  0x800c2f295b48802008069bb001978804e083af9f0002cc80245b8104000a075c3000560801a9300d3f48036080016101635880b409e83000e2080b867000f3c800c1a631c007a02dda00018a77bb000360800bcb370b5c80480800f170010348024348dac000c4b6f8c000c087a6cb0000a4802e08001b78b4ca0802a0801a6b12c60c800ccc617400140811015001c7c80280800dc700aa1c809008016f900159c8482081bce30019b88138080009d0bd8d8801e0955540046100045d014ee08068080031d00a15080e808006df153d80800208083e9000fd48016080004703885080500b04100018080f70900478080609e35c0005e08029110180e4800e08007eb001df881000802029025ab8805a0823a4002ca0a2fc0048080335b005b1c801063879c00360974400030082187d000120805a06747c000208028f7029548804c0801bd1085a70804a080033b017f2c81b418c66c0450,
  0x8014e707701480700800b930014f4800820b4fc002807d934000c08007c9014b8c80300814b8500096c801208002a5008b3880780800b1b0072d8808402c3a0002ac8424c0024128a5400200f5df4005255dee0004e08b92e7000024802a08eaccb00003080860808fd5004714804008004a312bf94819a8896d0043617ada400da08014bd0025108042062b94000a0804b6d016bd88012080011900d01480080812e4700132480b802acb4003608090af00ab48813a247dbc002a1da5e000820800cfb003aa480321f4908000a0811557001014806012b04c00489d40ac001a059660004c0e389800aa04212400280803e63022c74801421c59c000a08007570073f8803008011d1001d58805a92a3e400c637b3d80008ba20c800c008000c5017bd88040530808040408059e300215080942acb2800fc08030230119708114,
  0x80d20d0010d880345a4c20001e08001670c1f44802c12be64002e083b3c5000570802c03bd68003605fe94006008201a100009482640623540048ac138c0034081e2bf00114c80060808bf70050a0804801ec9000380da4e0045c03e7e800282c32c8001e08a4d950000548006a892100018038520001e348954001eac42380036558294009c0801e4907fdac8006545538001e0998040020083ce17000224800a5ff17800121f827c005a080035900a230803c1c8b580044133870007208bbc4300001c80c6b90e60003a0802ea30026f4805c08b2a402c421823c01f808007551049d4802437c69400340800eb91747ec805a0bb0f8001208001fd0071f4801429ac6400280800ceb151b24800e02b1e0003408116a10002288024dc20300002080d6af000194801208000a7041618802a,
  0x8068090107dc812e044d400022d19ab4002408000c708004bd049c8d0048080012518828c804e39b0e8000208002bd9684d4806008027d100334c80183f81ac00061f4458002a094468f000014804608001eb1f74a8803204018c0040080815f00869482c407b594008462c39404927f1f100102080082300516c801a0802d1f003698801802cac8000cba017000180800209008da08042036cbc000a0810a6f001a288006080017b00fb7c802c0dad14006c08059ed0006c4801008013070074c480185c364c00260648700018099bc00078080364d085e70805a468d1c0004a18aac003c0845125000054802003b95c008408021fb0048ec82680386f4016201d340009e0800125407144809a0804e05028bf081c808005cfbb4f40820a0809931010b3c8152067d18000c080e8370050b0801c1000025da1a38803c2718c0004a46933c0012,
  0x8d5eab000060802a08016d3083004802c0242b4007c09efec500000c801e08003ad015a808276080019105c78480ba08264a9000f6080140800281258ae880b20fba9c000c0800265080036d00ab6d002cc15c4400043e35d40032081e691000d2880067cb584000620fce0008a080013705654c807e0800d69013390805208016eb0a15a480140805c2f00058c801808005650745e480282e3c440158080c1cd00013c843e039ed800062fa314007c0802983014f948006063c18001408463f30000a0801e0829209000064805a080452b0293b0803a01c7340092080049d0058588046080753b002ed48030080316702091c800208201770008788082081929d00069c80a813e1bc001e8c0358003808005270217d88016080052f006c0c801e1800005080002bc98d01002608026cb0d769c8046d6069802a0080099b0e72e881ec450cf0026c49125801e60800f4f0a0dbc8006022960001e080064100b4a48004,
  0x80003b03ef0080a60805d190011dc8096055308000e08013bb0960ac803408b434003204e160000ccacd48000c5b2530008208004fd00dd9480440cd2d05000004802a093f70007e0c155c001c0801b05014ff4802008072e300150480540811d0d004514804c7ce4bc001e0fa320001e0805ca700281480780d2924001ed99d88001e080001d1e3e1c80840802aeb022734806602d79800240808351010860805a788a0c010e0800059054e7081b296924400ae047ed002fa01e60400540b41ac001008009496b466c803c0800313007f448014085065d000154802a0c06a0001208006798bc8c48022080063d0045a880540803e29000510807808019930278a0804216a7e4000808006bb030e8c801c7f713c00d418a6fc003007b9bc038e02d0f0003608013eb29784c801208018df002220800208075b900022c803a103bd80024,
  0x27a40009c0801d230433288028095268000c056be0003c194748001eb3b2fc003208039230020c8802e08004551ff13480020801e070289d8803c08004a91450f0803011c710004010ddf00024044f28002c0800985729b908010080042d1a18d0802c08000d3012c88800a0636e400480935dbb0000248024080a11b007c74802a0dfb18002a1cf0ec00540ed45c00387127fc007608002dd00642080d20800469080051500b21501920800ab5002d4881d0080010109cb6881380d4fa8004e0802c870371e480ae081a8ff0004708082580a040038245bcc007e08011c50bee20800421067800381027e8001c084e727000150803011d4b0009608bd940018072fe40006083658002ab82e7c0008088ab5900006480820800a9f316500800c0803d9103268880b40800c0796798080440802ea3002558809a05153400b008010fd00187485b2,
  0x53c47c003a08016c30073c880320648ac017e08019971c9cc88024886a1000a20833c4002c05fa4c00b4080ef4500318480180801669019a44807008003cb01a5a4809e02dc40002208003a900467480c608018b3192b70806615a9ec00380800419038dbc80ac0800f253948248008080094f0ad80c804c08079cf0001d480d82d918c00120804bdd000ea080980617b0008408004eb01a5a880b40800be9003ec081ea0cc8340164080050900dd6c80160801e9500b838823c08008c3001d00802e98acb4003c266e74007808214a9000114800c08000c501be7c80200801c2b04a234802a08073e5002470805a0802e5b0008b4802e08000650800503029b810078d62bd0000808057d1003c8080420800b9944f30c80580800b5701fefc800807655c011a9e4dd800460800f071092fc801e351cc00048080003b0500d0805616117400ae0253e80252240c7400a60806c73001b78853c,
  0x80092b002c8080160807f130004ec802a0800293061200809c0823ecf000c1880365c793c001e081b9910004e08212095dc6700001c808208aa423000018807e082e5470004bc80de0800821030fc0821013aca0015008003cb1a95808036037c7400063a2408009c0800a5702eb3080323e94640084048f74002a61def0003018d870002a08084af00244c800a08014450178388024096f000080080143b0080008018289090002a08a07c300004c8028022674009208002bd01a9c880c008043690023988030082302900020881081109c8007e5cc254008e080470500180084520800f1700cdc4800613f6900148081abe50000c080b008f2291000020805a0827e5300025c8028080100f2be54c80420802ec3007c6880780801271018108803206808400042857a4000c1b6264001e38b2d800f00809faf0032288120b31a6800b6080206501b97c801e08001f300cda0811a,
  0x801d35093eac86140a89a400460800125022c50801417c4e800061e652c004625b930003e10000ad227ccc8012080760300acd080180802fdb026c8080063dc5ac001204af50002a8abe84000a080014b027c1880361b438c00ba08037d50106088044353a80002408002ef267e6880100800f6b415de8800c08000830da4008024080266f035a1880964e965400b6080015d1faae0812408026ad003858814a96252c02545372cc0202080138b041868802a08016090054cc801208071c90007e0802622b794004e080014b06ae9880062191240058d65e9400120802c69045678802cbe070000e408004430326a881840800065080035506ecd10026096b90500002c80287c137c0002612f10003c72729800040811603004a7080561398a400b40800acfb5b40480181220cc002411362c003008001f700fa9c80042c945400780800e590060e48056,
  0x8017e1004a6c8016080003bd6b07880265e26640004080023b00ba84801a0819fd500011080700800f070040b0804841f1c0007a0bd5fc00bed472d0001e080f7e7002394815e3d3258024026e238000c540d40007e0802ff500a1d480520808e750001e080120804799004734803c080f551000144800e0ad798009c08005d1004df0803608005d50ef174814a081f1d7000f10822e080350905a26c80d601cc080012080033b34590c803003c47400120800065040500808cba46d8009a08005a72b7cf480020c3a90000408039dd0291d8805a04b78c002c0817cdd0008a480a6080035f080061f006d51005a079f14001ea612200090080cf55000840801e08002c5080030100e82d0020080818900e4dc80ee0d06c8003c08047e1000ed081880205a00012081ac5d0002ec802a085b63d000218801c1b7230004e066c240030080000d206fc4c01419fa6c002a036a88003a,
  0x15dd14003a0800511987828803808193bd000c98800a0abca2f00000c801a01c1c00054080429d004d38804808014bd03e3788036d3d864000a081738004a2ac17c003c097f34015609b69000e45db5a800d80912c800a808003e50ce2b8805a08012970238e482820800ffd035ab0821008003730a12d0806a082494000608009350027f0800608001df01692c802c465304003a080030535296880600801231007188800c08034bb005fa0801e01c674000c06293400065a7a40000c0801bf702488880320800137423de48004080031302933480f008008f525869c829a0205f800d208018070024cc803216d1e0003a41fd3c008608002ef1b12e0803008001993d7fc08030080013d034ca0804801cd9001fe071c1401e47c3d7c001a0dfa9800721e06c4004608000bf27ebc8800e080014b02e8f4802a9c7ef80052080277f000e648038,
  0x8016bd055c2c803c08246f70008048042138ee800e4080009d080011b196741001a08017a50f3c34800c08004a300805c8022080b2d3006b108018697e00000c080fb930007f8808408002690060608026080064d246cc4802209dfb0001808003550260a0800e35b2ac000a0801565001bf080240ff7980014080597b000680804c08b104f000018801e080b2a900633c806802b5640006082bb2b0003b0802808002e70ac380804a04636c002408000e308004430359d50072084cd99000040800ada67e400a2072678024608005ad08005cb005b8d0474c641dc02880564b400660800469007c0880260805a1300152c801e08a552f000050801e080009508002bd0182a50048080a2c5000aac80240800977004cc48042023a88000a59ca3c0026080163d000cc8800c086627700008080040834dfb0000a8801a90f5d4001e0a826800040800095426000801408000c508d758807e080009d04a6ec8040080345701aab4801e080259f04a160801a,
  0x8fea67000030803c08019b50649988020080170f03cc58803a08001510330e48066098418004a057e8c004c0420cc004e0804fa9009db08024080560b000648802608878f500001c80a808132050017848256080059f10c86080f0080027710b2408368080189b08b1f080d605fd9c00c203784000241117d800040557100032080aea7001024802a209518003a0800329080049d00a2fd000e08090310016d88058076ae8001215ce3400de08002bdb86c08805a0800aab00a53c801808167cb000f24800608010fd002508803e12ed4400961c8880002a082ec2b000a9c800a0800e35009f488008279cf800303856a800d2081b52f001c0c801e43b818002a0806cfd003e0c8012a478b00016228294002a080028d007a7080b00800b2d005d7084624cb43c02761805c000060802d710032ec80900810a33001bf4801c080094d0b9334800c0851ccb00039c80060a7c28005a,
  0xc3f6400940cee5c0042080609d002dd8809008004250cd818803e08012df0a585c800c01a8f40034027e94008c30c68c004002e494001408089d10045a4805e0838ec70002708008080079d04c40080d25a139c001c2cc19c00420800f43002be0804e02b74c00060800257113b38802408002d7343d10808a08000a764aa6c808a080006d02668880662f1e3400060803119001710807a08005ab03677c803c0541640016080035501963880920836f0d00052c81c809fae406480829a0d00092c803055e5ec003a0800bb91fda00803208122ab00086c802a080fb17000118800a0801e4d04e96c80020805c5101e9708016714ffc003c08052270052a48006080008301ba808036080119b2fbdac8038080134f019ce480ee0800067594f18800211a0bc00160801421001728802408128e100021080020804453008d04801806ac6c000a08001cd055a58803c0286b00060080011bd9b7508030,
  0x80463d0020b4802208f14990000308110080b477005f5080b4080aa590034a880f40803fbf000c60804208007eb109b5480980804c5500e324805a04ff1800c416f23000a418fd28011e0800ce5001dac809c08761ad0001148146bfebb800125b67cc005a08034f1002950802808000c143de80805a0802ce9004e548032082ca950001588034083400001808000294abe908008080931100fd4080420802b13099c2c835202959801fe089a3c0018156ccc003e0403f0000608001e7076624801208004eb3de2c0802a0801d3503e4f480280d974c00200800a63001c9c801c7e24e400620b2820005208042d3003cb4806808007ed3a445c804c08001b100b9dc81340ba265300000480b80825b9b0008dc804808005c90ceb5c80563625400084080022308005cb0144e900825e271403bc075014005a0802881002638804808068c5007aa88084598790004208b857f00001c80060801a050282a08006,
  0x8000a308009a90195d9003202488400040e3bbc0050080561500136c8016080001f102120806208048130006ac803006566c00340801cb70084848012080051b00da708018082dbe700024080800801ab9069a40805a0b9a1e70000048034082a41f000534803608032a700055880381b1558003008001d3bacc588012aa0ce4007c01d91c001a08005090098f880040802cb3028470800e0805419024fd48064779fdc000c080d1170001a4809808016af01c6cc80e81b7fa4000808ab50f00001c802e081825300013880a4083589d0000e080d0080f3d1003fc08030080033b451620807a01b4f4019c2ac1bc00de03b9b8028a08046a90004e4800658b808002a0800f170030a480c408013273a4b2c803c08008e90b874c80180b420400660805261001098800e060c140016080000b698340800e1fdc6c005405830c00420800d8b01179880420aaf14004008011630123b481860801ec7066c7880aa,
  0x744cc0044040bdc000c087634b00007c813c080094d005cc480a4a51f2402220818af700026883ae3cc7c400163b9580001206228c00801288b400520585480020080f781003698800a080dded0015e480600800d8724e9ac808434047c000c64077c00143c1ec4000a080019100a4288008088ec91000118801804130800401de0f8002a080098506da4c8036080210d075e5880a80582d8003208028510545bc802a08f54000100800ffd004560804410677800060268dc002e080010f0800427025cb1004e4885a4000e04e538008808003776fa4b88042b10bc4003008008f90028ec80300802353000b0480960800313013128800e0800bc30900a4801008044a101b3b480cc080326b01e9cc802608003d1006cf88070080380b022ab880500262580720029a980052080003b080012505337d000c08094090013bc80122db478002608012af01b034800a,
  0x223bd00010080f0bb004f50800c080762d0057a88050080b15b0005c8800a31a754004e08882ad000048801e265b0c004808004b1004d1c802a739c38008a5dbb1400a2038610002a086cdf70000248006080028d0653108036080042d0800683007855006c06ba9c0008086bcb300008c826a0800883005ea88060080013d015118806c0aee90005802904000180414f0002608285290007b4801608000ef01de68806c080006b02154080063ff6fc001808004277e581480780e0424003208041f3028d30820aa20fc4004c0c3d5c00300ab7bc002a08001bb2efef081b28c705c009408005c9129834808408018c700138c801e0803c71002100810409c9c63000008816208003fb02db74807008006bb0026ac80080c5524000a080170f0bbd7080d83b1d8000080806ee300c130801602b164006c1e5874000608007eb0029a0809c080348b0004f880a408061c7000620809a,
  0x8004090341d48034238bcc0008080007f01fb94801c01a73c0074081ab090001348018056b04000601c3c0001008017cb0212a0803e08059b1015574800a8866b0009608091ed0019a4812e147568007e0801efd01c99480dc08008bf001af48078109adc013a637030011e0800e0901629c8032092ef0000a080045d01aacc800808009fd084a9c80460b1de00122080bc230004f4805e080058f0161a083aa07e9dc000a0801b65017b38804807e0a80014080123704438080282a2cd00044080055d043aa8805802dfd8003c08001b1013980803205e1bc000ac8a6a800a4080015b02eac0808442807800187a0bb8001002bc380018080630d005ec8808c0806f0d002320812c4ffd7805be08016db00826c80600804e85003d24803c08000532816d48018090ef0100001c8018a9e52c002e080358d01294880547e0150002a0801b5902eb248026,
  0x8000c147abc4803008004a3005f64802a01c710004e0800a2100c33c804a08f075500002080360809da9001a0c802e080529300055880380800e4b0204b88052097640100000c8008081400b0000dc803008214ed00020c8024080217d005d0480a6080103f00b40080d208020330023648008bd589c007e024d3000fa0803a4b001614829a1d72e8002623f4440090080067f00272c8156aaaef00198186c2000f608029ab000a848004024954000c08010a516f704807208961000483562e00008081413d0008b0807808002f50cc86080ac0b04780066029e5c00300800f671a10e4807808008db00819c806208006550032188060080a80b0040b8801c080108501be70800208011fb006fac807602c1c0000608008510477e480246d706400b008002930596148034080016700af74802a08001b700d470800608003b90840e480c20803f0d048f40801c3e57580380025f7802a40802ed30036c08056,
  0xf93d402d619ad2000e4080103d028108806a080105120cbbc804a09b8359000010802a02150c00160c48300020320dd0001208034d3002d74804c9eee240060080046300795c801805cd9c0096124ea800661de50c007a08001a50910e880105fe8d8003807572800ee01ad6c01c814ea3400f0080091d002a5483b0157acc006608037a9003ad0804625836c000e045ba80040080dbf700058880020806fcd00dc24800406413400a2080cc2b000528800808034a5000a8880160800f950013ec801408021d70b741c80120800a93006af0802ac58834001e080045d02be8080540800a570ba9f880100800e57057a088062081342700121c82c208009a30187b084dc125a08001e021ecc005264fb1800ae080bcab00183c80420800d870038b88020080a6ab000418803cb72740002e023ebc004a243a90001c0800b5d0cc0d8802a,
  0x8009051fbc2482b2293f1000b60800af115cca48006080f0e900425880240800115034b10801e0804a5d0055c4806c02663c00c604295000300d1c50002408c3de7000038800608693230000dc801813800400420800443128ba880900805e75005338801c08008cb0223b0800c0823c2d0001f8804a0808c7b00430480600802bcd0099f480360805b8701c8f8803608005cb0c67fc801c18879c011c08006ad02540c802408b2f1f00001480340802b8d054d5c8044080298f09340480283267fc0080074abc0034120a5c002a0800223094c3880c003a758001209f33c001e0bcdd800960800e5d00c264800204e998003c530b3000b80813a8f0008a0800e084f6df00003480300819211000974805a080312d036bf0821c062db800700803209004c38805a080406700eea4809208020c30e698080a21e409c00a0080181d027f248026080135d0394f08036254134004c080315d00087c80b0,
  0x8dab8000a08000d3829704800e08003f105cf48802e03f4bc00440825b130000d480ea53bc10006008002a10dd7b080040800427439f38801e080016737695c80a81372d400363a27b00006080064d2e737c800c087fc8b00006c800c5a291c004e080363502be48801218dbfc001208038b70022508006080097710701c801e0804ab10449b8803808024fb120908801c08004d5003120803202bf0403ae23bd6002eec0146c000a0803d190375f0800c029088000ca13940001419d64800940801e95014790804e0800329409fd4803e056858002e36230400180800b9b00816c809e068dd000640d0458001e080151100b9dc805a08016e5004e48803202ef7c00d069141c004a01f340002408024b50032f880364dce54008a0f5258012a080819b00342c82280802b1300099c804e445068005608004fd009e3c805e0807e67016d1080de,
  0x855d800b05218b8001608003ad0082ec801e081d417000210802484cd68000e02831c006608025cf0062e08054080076d012f6880042307f000560284a4004c080166f01ee9480384d2d4400a2080142f0591b887ba08009e3001e3c8008476ee400422e0490000a59949c004e0800a6707c50080b01c12a000062eb55c0046081254b0002888036080041b05682c800e3beb8000520801d230ec844800608000a3036c9080080800053080020902c141002a08018a701093c801e290f900034041ef80012778b84001e08001e7007b4880988a7228001e05ba14006492a0fc0006026f58006008004075670788024080038b253e60808c084f080046080268f01638c806c01fb9c004a08eeb0015c080cff700110885d62e9864004e11839001020802ed3014bcc801608003fb009ea0802407114800060745ec001a,
  0x1a9bec003c069e1c002c0888b2300004c80460c76f8002a0dd0f4002c3d6fac001c43ef6c0134071f5c05dc0a2b55100001480ae080421900a47880122c3d5c00240808d0d000ea480348b63d4002002a8fc003a080130d005640802a08010c1289fa480140802615008bf4805208a302b0000608038080101f006310803c08000ef01efc8804008021dd1526b880121f182c00420801ef7000930800c853428002001ecc8000a3a074c007e038f28004a26cf9c0052125190000659a63c002a062a30003208000490c892c801c0284c4003003f0e400ba2174a0025e0800e1d006dec8090080112d07d70c840408007618889c480760a9dd000200806ff7004d9080600800115299a70801e080398301e5548022080025f00f270807e0804fcf00096c80144367440022021c4800140855ee30000408028082830000c,
  0x801bbf0ad5a4803803442c001e0866257000050800a7bb48400020809113005588802e080fa13000bdc806e75380000480686500052080b3110089ac803c08035410147b48062080028108008290070d1037c044a18019a081751300154c804e130448003404d520001e080312d00c81c802008068bd003ac4804008084470009cc801e080029345d1b8800611783400505d08bc0004080142f0ee59c8050050704004867442c00e8081523b000e0480ce7f6bb8008216b11400020822d6b0004108058039de0000e080bf930005748034122bec002c09af19b00001c801e0803c17000928811a08018d7001edc807608001b708003df0094c90572081410d000304804c5e6ee40068035774000a01c488001e0802831003eac800c0a942e700000c803809b26c00540aeebc006059e3cc003c4f252c004808021b300110c803c02aa7c00529f99d8005a,
  0x800089025a70803806fd600208080079d04cd10822e08005b325f6bc801a02038000940813dcf0001388032080909500119c800c080285d018374805ad7fff8015a080033d0125ac8066080d1d70013f880c6080071f28f5b480261c28f0000c1cd7e8001e07cc54003608003b303f5b080c608028df056dac804e29a8d800ac27ef10003813f520000c0b3c6800580801607000c188042253d94001e080269f056178801e080022300e8748018131a9c003c08006471137fc802c176414006a495528003805490804000816da1002178800e080041bac5a3484020800dc9002848800a08001eb1f27bc801806bb440002080022d0800665009411003008043eb003d10800a08002e708007f700636d001e080024b014100801a080009502ffec80100801945007f8c80740801a7b0023b4800a080010741181080120cfdec0066047f40001e10bfe400d40808c81000b44802e08005cf0097808042,
  0x81ed0003208065a1005e34800c07234c002408000c1033e14804e0807e9b0017f080060383b4007e0d33d8001808552a7000038809009e1e97000008800c0ecc20003408005ab6ca7b880322c0e3c009455062c00360801ff3000e40818e08016bd0043c48006081374b00015880061c9294003c08788ef000034806a080004f3080408036091cec00540800977002ed4805468d36c00020801a110fb20080d203cf4c01fc0a7502700000c82d247ffc00102737554001008000ad08000e9061f8d00240809e2d0026648074bc1434002808001c108003f10102fd0134407c44001e08001af594f5880640822ef5000510801874f5800008080012500d07081d808005034c50c080060e83a4001e08026830d20a88038080571f011218800a0833dbb000234804a080ac45000b60801e4179c4004008004a90e454c802002a0c400281bbb2c003602b9380162c16284002a,
  0x14ba04049e2d32e800200b50c5900000880880801b8300133880800800b3f001ca8800411a870000608001753d1c64801e09b088001a080c1bd00095c801e0806193005be8803c0804243007e80806c085232b0001d88030080179f01dee8803a0809ef900045c81325a8af0006008001e7042630804409f8980018170dc800480800cfb171c58803c0801c2b000df080820479f4001a1862a80070080089b4ec018805008007371152b880420809f6d00091c803c20d01c000a08001a500d2d880d40806ff100fc80802a08979d500007c82ce09015002e814e8c0003808c5c5f000050801e04699c002a988cc00006173ee4001026e6440006080060d1e71e8800c,
]

theorem S0 : RSFrame.seg 52999612000000 52999612998694 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004110414010504514014544144545100555554414515514515504045455414500544505114015555514551555554555554555555505515554555555555555554554545515555555555555555555154555555555551555545555555545555555515555555555555555555515555555555515555555555555555555555555155555555544555555555555555555555555555555545555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999611991808 0x0 D0 8074 = true := by decide +kernel

theorem F : RSFrame.finOK 52999612000000 52999613000000 52999612998694 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004110414010504514014544144545100555554414515514515504045455414500544505114015555514551555554555554555555505515554555555555555554554545515555555555555555555154555555555551555545555555545555555515555555555555555555515555555555515555555555555555555555555155555555544555555555555555555555555555555545555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999612 * 1000000 ≤ n → n < 52999613 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999612000000 52999611991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999612 <= b) (hhi : b < 52999613) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999612 52999613 RSData.cov b hb hlo hhi
