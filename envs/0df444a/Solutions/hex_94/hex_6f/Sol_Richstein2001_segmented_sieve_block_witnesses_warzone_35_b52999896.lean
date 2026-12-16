-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999896
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:05.68178+00:00
-- url     : https://prove2.me/submissions/7f1e1de9-3a82-4b9d-99a8-d8fc00e61aa7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999896. Every even n in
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
  0x80204704cac880b40803ec50607a081140815e39000d788496080035933033c80060408c0000c254fb8001812f3d8006208216070000d480120322d000280803bff021840807208004450ce0ac80189439ec001808009d900336c80660814e43000210801e08004250b76fc808092ca4c004208001a30192b080160c9d74002c0802923000c74801206fff8005a08aef950000ac803402805c01460801ef70ff6e080b808010f102667080420800df30032dc800c028e0c003e0803d2d04c768812c080076d0322c0804c080729b00a938800c52a430003008005030339f080360217440008083f0cd000074804670237800d47e5b00003008139510009e080760800aed0092f4803c1829dc00022ea768006c080043f193520803a71a99c002c184a24000a08000351d3e80808001c48000be2820e400020802d89000d00803c01b83800120800653005a649636,
  0x11be60004408063eb0061d8802e8c38bc00667b2910006c055a5803c2080c27b002b8481cc08001e7565b6c803c08109330003fc800cb78a6c000808017630f170c807233daf800ba113884003a037ad0005c025dc800160800125080064d01d545001407c88c00060820c09000308804c080022d08004fd00d1a1009e0807685000284803456349c002406a6bc008608005c9005a6880120801e07000a1c800a095018d0000308104080035b008de88124083af2100012083a817c910006e4b328c00180806c5f01b514801c08003137c190480020800a13d797388024080098f0157c080466d527c009e080bb3d000338827a0803541009a8c80260803bb700b2e8809a06b8bc002608003354031d880340800bf5002f70802c0800e9504b2c88070083d043000258805a080c77f0003fc803260000027caf92c02a07648c00100231fc004a06b138001e08899c004608087770006308014,
  0x801a87048e0480180baf840012080006d05070080264d9b6c00b4076afc004067419c001403ce84026a080019910e2f080281c5d80001208003cb0044ac804e080230301b5408024080493d016038802c35a260002e097e4ad00000c822a52ed700298181d4000da0800bcf287b3480700800bdd00d4ac80020802173001208803609a57c003408020a112f69c80966411a8007a2cc5ac000a080024b008d60807a0800fd3025e74803a080133700dfc880e6a6ba4c01cc16a04c0024082d34f000084801e080006b0277508048031740001e23328c001e45a3f800184d4f48002608030a3025394801208016b50027888096022eac00d010f65c004208018eb0703088026080d8550002ec80420801e2f056a58803c035f900004028458001408004070a92a080a002892000920804919001424818c06947c005e08003df01d1188024,
  0x803d21001fdc80d60825dcf0005e8800208001990091b4800a0495c0004846cef000420804789007ee4807e03a950026c08006fb015ff880dc0800a570164a08038080380b003890801e08002d70de314801608023ad001cf88050050a08000c034790001e04b184006a08013ed079e008134080832d002d9884a808000471d7888806e0804a410020bc806c0908240004080006d1a6dcc809602a5a00014045a48001208012b3256bec801e45c9c80076080102100114c8006028f2000b408013f32f43488072081126900048c82aeb0b018002408006170b3150809a08007c30535a4804a080345704ae188066034bac000c080b5a30040fc802e08002f516de98800c0802e010121b080300221700072080048b0602dc8206080042546f7808166080047f02ccdc800628dc880038080038f0086d8801e01f57c0030080b8af00079c800c08005950822bc805e1770180090080337f043cf8802a,
  0x919f03000038800402c310001a1015c400360802d1f04fed08010080166d0023d0803c08043ed011b0880960800e8f0396b48020765c140018081eebd000f1c8042875d98008ec324b4021e08038b70004408082080130d0f6c548074b6aae400ca0802ed3001bc0804808024d9006e1081dcb3675803540805f6300c1f0802408002d7005a08802a08007097a2b8c800c96416c00dc08229450001ec80844c94f4001e725d60001a08355b70006a48016d353c0002495a6a80042088f70d0000248054080174100483c80aa1ddf98004c08007db02c4608158221db000b4113b780060020f6800100cf378002c08032770008f0806a0805035002814804e067aa0002a08001c1cf042c8194c60acc007608003a901a5c8800808cefab000028803408015bb286bc080605a498000383898900006080015d02b55c80160395b8013808001335920388032,
  0x746c1800e208915fd00003c84404224740036bfa8a80438080016f00ad0880420800c411c85b4804cb851a40018080021d036c3c805c08f0fc00580675e4003808001df00833c800a175e90004208039bb000564800c08018d70014ac80061f59a800247d5d40001205f10c00420800773085038801a0f6cec00460801693003828803c114a20000802ddd0004e74a43c0022080009d080023904de51003c08003710061c8806e0816c0f0007b4806a08000c108001b112fe590084080008304ee408044080141b007cd8803a081b7c005652ddb800040801ab9028d108054080ba610001c880240828c6f0000608078067e90010e08001a302ef4483f8064e5c0018080193300f6dc802208001fd00a8308044451c58001c080260f045b10800c08030590028c88002083969700069481a2080085d00267080d208001cf5f4f2482660805ddd000b60800a0800d1f441e0480143a3a6c0036,
  0x80003d08005db084ef5018008000ef349fec80e611b3c0004686af6c00060800dd3003318800208000c125a27c80760812d7300016880ae022554009c4bddf400c60803f5f001e48808c0802fb3002500800602af5c00120801da500f170801008004d503099080500847a4d00007080ba0800d03180eec804208000c102f82880843c45d0001c0810a6f004038819a08026d503f37c83ac0800397b0e6a481d015db4c000a091338d000048800e0800b1b035bf4800608014cb0ba2308010080335b064b90800c0810777000a9880200cdaf800044b5010004a0800a7f03b31480fa0cf5b801880802c350005f880040e2d70000c08001c94c3308809008440bd00013880380ae5d8000cdbb93001200801fbb178450801eca8dfc00220800595029a308036082fda300051c80b00801181090bd4809a0802395029070803c0812c8f000498800e08002230d3a2480060345b0005208002d7007c74801808021c1068d0c80aa,
  0x80008908c73080440800455004f2880189d94d80046096054007e080169704cbf08072080094f0115ec8060027cfc004a180848000a080669b0176ac807e060f780002080023911095480284811c40012080067902253080b4080327b01891880743d9ac0004010a94000cc0800d0343d38880260800a61050f14809414307c0014083f8750000d480d2089e6b900006881cc4e40b00284180000797656880c40800095c03840801a41968400100801d210077c481c408564f70002a4803408001af04b72c800608003cb0a72b0804407961800840800581004f60801e08009050295cc8078b97bd40052080030500cc30801a1c3ec4000408006d934eeac80d208003d7003e108060242190000c0802cff08d2e8800c080562f000fc08026055b2c00a02536a40302081cebf000190801211ae6c0022023688005c0d01f000220801337000c9c80326377a8026e,
  0x247790007e4dd92c00882b128c001e032bc8003802771800180864ab30000b88030216e780058087b07900007885d008007cf005b98800208005990036ec800408009055ac5ac80083fbd74001c2993ac003e052d08000c3538300018081b6230003408040080acd9000840801a080392f037a5480280800bb9002eec807e08085db00054080aa02841400e41dfd0403be081aa2f000618803c0802bfd027e708012080022d009f0c81260800da30066c08062571d2c000a080035f011c888044080042700f5e0802a100149f00373c808a07b6c80006080032b00ac34802408062090006a4808a0d3910009a2e7814020a0802d6500e3b8801207b4a4003801e14c00cc08007c32a7a5c80ac0801183002e148032330b20033c08005cb24eea881a202439c0014296fe40028074964001201a3e800380825cb70004e880240800b6f679df080a0,
  0x3edc30001e1287fc00141aeeec004608005290394e082940828d5d000348822808024af04eac8802a03038400140295b400240802849000794802a08072d70040d081741449c80144080c9bf000d60803408001250156a8801e08001d3080021d07b8f500c804b6a40036080485b02bb80802e08001910c588c803201e140001846283000223920940036099120006c0805527000f7880300801a35001f988020080006d08000d35da4a9002203c1d400fe0800b7b06846880180ba6e80318079c78027c4878d00030036af0000404ac2800243ea96000020a08d9b00001480400800fd10088ec801e08058550053a080060801c8b0085d4803601b2e8000e5a991c00101ea02c005402bcbc005c0808aa3003a0c804608001a503d2c0814a0afc44008c0801591002abc80dc0802a4f00300c800c0800d3d009c84805a080e6bd003d50802a1c1afc0026,
  0x9790f900001881c8160c38004a0801c3d006d6c80640801c19154bb4830c080b5d500024c8012091dc79000030801a0affe4000c0800511136eec8012d510c0001808001d3041a70801e08e66c00600a33c400060800c5b61c168800604da94000c0801421000c7c801ed9bf38000c08000b308000df043f71002e080076d08e044809e2a74c8007e18317c00b80d45740066080002f08002e30f6cc1003c08016c3013e48800208086410007dc803acbfd900002155354002a035ac800cc080924701076082c2300c2400cc6cab6c02b80811e6f00023480e4080040900dadc80b60804aed0009a0803c5baa380024082a81500032080703d1100003e2a596c007e0811b31000898801606ef4c0074080640300188c801e0802f0500db08800c08001cf0b162080de08033b902db9c80303391f4003008142db00109480700806c8300623480141cef1c0036080156b16afb08010,
  0x18819c00240807d8d0004748008a48834002e1040e8008c0800eb11474d080781121c0001017d720001887def000720803afd0100bc801e08001750124b080d8061560002680e6b4000c4235bc004c0800d810d32fc801803e7e4006008002570084e4823c7bc61c036435181c00f0080006d0232bc80ea081d9e90000c08012080ff7f000f6c801e8190600024084c2ef0000d880686be288003a915744001408003772f69448162299ea80004080036d015ba0800224557c00e808003710047dc8042080671f000cd880023965d4001e08031f7004718805202715c00080c0d3c0016084df390000a8804201b5ac003808a28770000348096c75458002408005510abb808018d21f7000220800c77005094803c0806e45018d2c810e01fae802e8132b280014081d02f001a8080300800107056fe080581fa0d0018c,
  0x80028100d3708148080062b01a5e081b2262c0c01ae078de00116352894006a0800151590ca0801e080094d1f7724800608107800060ab48c004a163088002e094034100003c813aba1c28003a0802ea301f31480660c98b802f63e333c00120801c5503d4c880300a1b0b900000880460a0e540002021db8005e68a864007e080004310059080b60d0844004208012c1002c00803c0ab8a800b44ceb2001600268e0030e0801ec7001d5480fa0316b0001e1a397c001a1d7260005e3e21f4003008027730f495c808c01a20c01620740380040411af8002c085a733000290800c0800ec3001ee8810e16c2bc00720adb9830000088010080043f02b0c8801808028510007388060027cd800680800d0f10aa288168021c88000a0a0be4003e93b458001c080100336b8808024083db590000d8801e,
  0x8002810d3d9480c80801c4b0036a483dc08001250382d4808a082c75b0003788096472cbc005c080610f00382c802a097e06d000010802808005b31a78a08116093913b0000148034080b22d00147c800608000a3080026504b1810084080062f01fab880688512880054263000001e042c2c00547b358c0076080b0e90004b082000a14871000010800614ef3c001608077a70057a880480807f790002e8805c185f3000d201d66c001c01b9fc003859773c0072080013300ec80813208011f500406c839c08003ad00a934800a3bdbd00078080005308000a70ff06100060801b651442dc802a0800e4b435a808048d631d000120800f4f00b87480de04a1300002427004002e080156702c5b0800c46e97800020805c890044ec8148080974900027c80620813fbd00014080de080076d42522480482b270c0022080023b0d7b50800e05a32c006c77270c00040800ac12267648032db17b00030,
  0xa1c5dc002e0800c5f1c23d880600800da309f2b880ea01aa84001408011630381d4803008004b101bd6c803a080285d0028c88008081f6b50000888084080103f00136083d608001a31a352c80380800409023914800608089c3013aa88022084f9fd00015c806017f0dc01f2105b70002a0824340032080243d06746880363a0f1c000a51c6a800686ddd08000c09fbf1300001080300887f3d000130812a080a1b700038480446a096c00960802267041098801877cd58002e029484004a08004bd03ed5881500378280276150a6c009a248418004e080591b00182480900804c6100150c809c081fb7d0014dc8054080bbf90002ac802c02705c00ba080cbff0064c080040800f5900cac8801a0801d3915ef2480060801c45005618800c08016c302c0e080700800397008400845c0ea858000e083992300004c8006080252701c660800c1dd178002e82d244001404442c0040,
  0x8032150737e480b20802da10007208074149c78010e48b4dc01bc055784016208f25c30000208210080008302044081bc052fb800ba6042bc00820815e21000870800c0311b8004e0856db30000b4801826a86400240800071025044806e023ca800125158940066a694d80022022ddc0036179e98001808000e30baeb8800c08008ad0149a080600800139013920804e0805c05001ac480e6080305b01494882f804aaa8010408002e700bec0803408099290063d8802abc9b8c004e0811eed000d988018031968005013c9d800e20800ae7247a3482b208003f508004b1004471007208114f50027fc80080800337024794804e080b57300082080940806f65000498800e0825fa5000284801208039a1054718802808002510c9f18808a06717c004a08ee80006a08027b906e8bc8002200000760f83880042fa720008c0a8d419000008805a031e740064082c7b90002648374,
  0xea9e00046726e7c002c0370ac00540803cdd008f6c815cc7b53c03a623ff7000f00801d9514d4b082180802cad04df808112080fda90037a4801e0800a814b0720801208159c1002f648060080259700885c80180994bb700000c8044c00d3c00340d1dcc001207ff08002c735da00072081e691000e54800c2bf1ec001e08037450042b8801808004d5124d4880220c8f7c001a0803dc101634080181d2af000780800f6b0087e0815608038dd000b2c831808017bf02c134804c9e6034000609e820000e0a0694005e08004e10396a881c80841ff30000d882f4080001f112530804414bee8004e08277cf000104801c39339c00020800727003250805201ae5c002402dbc40006022d88002c037ba0007c08007cf0689b8808c0803263000470800c10af3800300800b150097d8801008006f73427c88048100008b0cd668800c080116900cdb08026,
  0x80544900ae44801c08001cf28869c803608009a3029fe8801208002e705da1480080801a2d002d648070080022300b37cc00c097434001e0801a1711655080e0de1210007c08232bd0002b8800c08086e90034e08026080281f067c4c805a0d7720003008023a702f800801c070f3800c208008bf004ec480120800dd3634a2080340803121002ef8803c0291c000440803a5b00f398801e4f8db400460800fa700fe10800c10b13800422cdcb40126080af9f0022c881641065400334042fa800020877855000154801e08010212773d880f4080007105685080300804807012270850608001c1908f5c8028082fec000c0827601000a8c80140a18483000014800a0800df305712080020802cb7011464800a080010f0138d88012080107b00d6ec803e0805a13005968803c4124b0004804c1e00010100001708000ad0a26c100207a0980006a0d383c000205a2a8010ea88b6c00280800269080034702d925000e,
  0x8002bd51dff8802c1f1ae0003c080ac45001448800a0772d4002a08000e5082140804a0812cf700290c8006040e2000400807195003ba08006023f6400023562300052080031301f08c80541407240056077ea801bc08000e30e2960806a0e1c3c004e1304d0004e138bac003e0801475005fd8809408001c12863b0816808064c900186085844429e8001204171c0022b753d000140801763002f48802e084dc2700003c80c2082ce87000128807219108c002808091670005f4803e080311902c768813e8f144c006609029000166c56f4002408085a3008dfc801a08013df0188d8800403288000920802773000be480223721c8001a0803c4f00700c804c08001d3d4e98c800c080020b4f776c803e08043eb0008d881780800c73001ab8817608036cd0007fc80d00805bfd009e94819a080733d001cb882dc0805aa10002b08046080931100050480140523840030,
  0x80493d0004ec808c08003df05a44c81ec0803be102d3c4816ea3f8080022080045d080089f003d8d00621800029249c80807819cdf000c057a1b0034884cb800030071660001c88cf38000c1db050007810b4e000360800517032964801280cb50000608bf8270000848024422784003ca5282c001e812178001403a82000280981f0003286817400b23e9e3804980d53d80068080de770010288012081ed6d00026c806c4f5184003402d1a4001237b780003e01c73c001e56ba08001c081fdf300165080180800779006960804e08000c53902c4803608102bf000288802c0810661000400804608007e10b033480a409288df00001c8052080050b0037f881080801039005238809203527c014e08b587d0000a880ec0806c97000220802e08008834164b48048080fbe3000144852e0802ab9017e9880c208020ef0030c4800689c3980088,
  0x1fa600088031bf000080800043042a0080462803ec001808128ff00020480562502c800ca0802a55000b04809e2ed5e80022081604b002484806e080fa210007d880d202615c00421e5d80003c08082bd003e78821c07dc90027c0801a3f0f1e3881de01a13c002a2140c8001818ae18002c021640000a08c2ec300005480440a19e21000014802808024b5011a6c81621d037000380d9ee0001c085bf0d0001f8800e0800aab03924480106d8c54000e08041b7000f10802808003290063c0813807509002904c7750001e0806b230078648072784870002e06264c0120141834000e08007db003b18837002731800b4dbe3d000620ac06c000a08014e70e2068804a41eff400220800737279ae0800c031b78004e086448700015c803206a948003c0800595199eb080540443a8011408d773b0000808016,
  0x5b971001380800b9993984080a40800fef5d7f88803408050450002d080127854e4003e054b50001208062fb000f5c8034020c4c004e080346900307880180803fd3004f08803808003f50091d88066057f44000a082cda1000258800808017bf03a56881b0449648012006daa80214080160900ed30812e0801e95010ba480b408004c701e98c803c58203401a208e53000121212840014080143300252480ac08196ab0001a4800e0801dd7068cf080640801345142c688032088b43300005c801e08029a1011cf88046080159b00c66c80300800527029e44805a0837180006080079d00fcb4802410a3f40074b3caa400340801693059e14833e0800097028eb88048080026b268f78800a08f0f4001a0801f0d000d708136975cfc023c0814ec70001fc801e0b4490002a107164006adc6ab8001401cac0004008000ef03d74080060a1874004833006c0002,
  0x91ba2001280b32f000540804e9b019478805828000030800067bfc1d9000e32f67400420800407009178800c7bc400001e0802a2f01926481480832cf90003848062080105100383082d0144310033009fe10f0000108042081cf400160801583052ec080060800565002934802407440c00a83a083c021c08000351db4f481aa0ca650003808863cf000020806008001eb4db2a08022080577700e10c8006080382104f830800e0802527013424801e8a2f4800422fdcbc00b4080395b007634800403a08c00542010e4005408013670e880c80482459c40014080c1030011a480467dff100038080013708004b101fcc101300800313008fa081dc0800509037e88801203ed9400240870a7d000044801e08025f900c7008004d1b248005408122270003908066029c6402060a98b800fc080038b057b8082a60beffc001608045e300049880141bcc20002218930c0036,
  0x8149e10000b8805808040bd004038802a01e45c00620802a6b00c53082802fdff004fa0dba3c010c080122901266c8084696a440030080295d001a3480560800119010f7080640800f4f013ed88006080f74f000b1c801a5d1b28005a46acbc0078bcffd4003005140c00340809fa300a4c4804e080c473000a208032179b4c000a0805d55000768800e08042970179ec802e028710001a0c034b7000004802216ba3800321af59c002826d8dc00140804e17004444805415a10c00820800aed0039f0810a08041bd02c224807e08066010039e083c0080bea90029208042080077913aaec80d6080c047000930829c3cf7d8001007c2d80054080007f08000d315d051000c2057b800240602700030080038b00bcd080f00800259072db080860601fc0088036dec000ca36a4c000217c9a80034c8d7b0005608089d10002bc8046027948000c,
  0x80773500171c8054080015b0155c4800e038ec000240811489000608802a080031331d06c80ac0800c0701731c80266c9d00005e603dd400060801ef7005118840e7386e400ce01c780001e40b5ec0072080003b08000bf050021000408046a9000678803065f928003c080013d080016707ff81008a0805189009ef4844408034a500407480989245ec004e291f08001e080c0ef003034801c0868fb7000204800e02ff18000c0802ccb0a72f0801008015bb09f33080200801345000e3080060e9794001e0800dd505d1a8801e081306900221c803696f3a0008e1d6ae400681c31d400be5133d8011001ec08010212da74001e0c40280004032a3000420a956f100000c802a15eb68007808011c503ef5880440835a4f0001008022080017501389c80062716b0010e113c4c001a0800bb9029e608012058474000a0800bb700238880aa0801c9900fcc4801e,
  0x8002cf08003e5011e61000a04145400243fe9f4001e080e159000618806e1119bc006409fbdc00361cfc3800ae0801505064524807e0800679aa06a0810a0800b4700f7e485f208000f154a188802a08003ad08005d500bd0d0018160554002a0824b65000e1080020801d87007bec80b4d40524007003e61c003c102aec001e0805d6d0219f080080863d930000408006080038f00d5a4801611c8f8001e080055109b58c805008002dd09a4fc808e080273500081080301d41b0003608045af0087fc802c0801039001fac801608003fd1aff40803c57424800729a2864008c08011690ff02c84ae0806b27006210802403b5f800068daac400060804339036c90800808ae66500008080ba0be73d3000004807208035e7014c688318080055d00a348807208002f9028a74802e08008f91dcec8802a01f44c00620804f670003208016253254009e0c6d18001c08000970ee500803c08705290000488042,
  0x226db0000a08f49c006008010b100dd04804e1ab740001a08186830018a48024080f319000eec875a9f1dd0003208004a30799548006080c6cb009fa0804208013d5044ca4809c0816e9b0013c48016032b98002a07fb54001270524000a808001af023af08036080085d00354c802c080166f02d9348070cffb3400480808ab500f57c802ad8232800ce0800f95065d4c802a08053ef0007188010686868000208017ff0b971c802a08001f70130008034225dc80080080017b01041880c408008bf06e010802c0808e6901016880880801f4b0acbd883561783f401de08008c302c4c0814c0801afb000ec8816e0809e3b00b27c800c7df5b40022046dd0001e0801021000e3480060804fbb00412880023e3d8c006408001fd027edc8020033d84005408845830000a480a2085735b000190805a0801ee30ad2dc8016080510701629080140b6a280016080013904776c801e8fb2c00050,
  0x80ee810002dc8036080197903b64080920800751612b848018042124002a0800bb7030ae8801e080454903f82c80721dc1c8004008000712013a8805608884210000ac80780800a1f0adecc8114080143b000bcc80220802e33000810801a1abe7c004e08005ab01cc60800c02f96800340800e590029a080440694d800400800fd104fbd8801408093950002f08004080090502fb3882e80243a8009808008290bce78800a0800061080006b219055007e057198001428000052d3710c06c0800b2d853d688052080015d035e4480d2080010f01a13085940a3ff8001e02624400361da3c000260817387002c24802807ba5c000e47d518004e08392b700005c801e0bba900042080766f0002248016080020b009600804414a448002e02322c00080800511040f64801e0800925004c70802a080b9030002d48018087a1d3000094805a09d40a10000088078111e4800a208020770cbd2c81a21583a00038,
  0x3a9b40004e080972b0001f48058053d9c00600804291019e6c80380800427015fa4800c08043bd046004803a0430f8003608d14b300002480080852ba9000044800c0803dc9008b6c801c2a55ec00065938e00126087f5830000cc8024db482403180800137013c2c8068080037310cc248088080152b08253c842c40ae7400d4080023b25aef480520800dbd38fe9880140802a970008f0801c03f8b80008132ad8000c131ff00036080067f0085c48018cc89ec0018081143d0004f4800c0802597002dc480ea080756b00026880280e14f800060802f270017c480500fd43c0046081a0ff001e308012080077300d7f4805a0807039000c48802008225c5001148805408f330002a0800d8b3e033c809a0ebf6800300565f800381f0048006628102c003c8c2c4c003a08045f7049c808056093f6400fa08019b5002d6080c60807c1900183c810a08024fb006440824a,
  0x804453004b54802c080138700980c801038ed94004e0df35000141cb09800f61f028c00220808ac1000fa8801a08d683b00002c800a1ae17000980800a7500208080ee2c349c00e0930cac01240730ec038ab40e8800140800c77076de08004040788001a08002e70c2fec801e82e808001c2ed61000240808119000be880062784cc002608040b702e6f081ea950d9c0144080062f10199480261ac7c8006605264c005a036008006c7c4750001c087d899000108804808002d70800407007b49002a24360c0102081e6370002d08002090b1ab00002c800608000ad02eb208028ac3650005c0b0018005a080d92500161c800a21f1b0053a03dcec0038a9f46c0006bed660004e03cc4c000a02edd0007e0800f950083c4803208344710000d081f87a86a0020a0804b1f01f694800408111e500192c8062,
  0x7f908004e080019113c23c856008082090059cc8010160d7c004a1c22d80022541d1c00780801993000a5c800c080059f17d864801a08005ad00a6b88016044ff400784906bc001401e97c0024352c54000a080357b0005e88066511b84002a08016f701ba68808408242e700042080180596d0007a032744001213856800364f9f54000a080015147f98880028113b401da0802c770009a082fa02326c045608002ef00c580805e24eed4000604c8d8004804ea0800120848a090000b4802c05c524002202e1e8003c0800161110e508042082626d0009cc803c271614007e047ec800620802141014264801809498c300002c801c34bf84001208003590086b8802c0821aff0001d0801029f55000a208004cd03c30c807233cd9800389131d8002a78b9a4000ab74290004e25191c0018,
  0x8001c9121450802808000efcde4808002044a74003a0328c8001e08000890911dc801a0a5608000c0800049080035b09178100485b7a50002402af9800ba39436c005a088638700008080126efc24000608000970180d0800c0802a89015ab8805808070ed0004f8801808001a5207ca8806e0807603008314801c08000b3080019902c22d00620805c7700ef80807c0800b8d001b188084080009504e78081220f796402d608017b90c5ad08168080029502c7408016080188f054054802a5ecec0005a080560f01d61c804a0623c80046080011b080014b00f87d018809bfffb000014813008a4423000084806e85b3e00046080016101f97480624f48300006114fbc00ae0800977001b68802401cd60000608037d500469c800a080420500120080303392a000240a25b8001e080163300decc806e5a164000401a0ac0004e0813bdf0001a481a6080085f002368800a02d9840008029b1c005e,
  0x80222500630c80ce083e5ff000298811208316f1000054801a10118001180806817004230801408002cf0f8ca8800a6d95b4000608972c7000078802a02b4c4000801ba6c001c3443f40014601834009008007610a9e9480a007670400420800bcb068be0816a0801e3d004bdc80f48b575c02760803d850003a8826c08006df002720808a0802dc500596c8118080340f00132c80503c368c005201f128004a08028070cc9c48082080fa25001d40801808ae8c300003080120806fb500128480124b01980038028e2800042b2f300014080113901dea88018027d48003c0802231033100800c08165f700038880d20810ba90002ec804632230800aa081649b0001fc80c49abd5c00140800ef900d0fc879c02e68c00421c5be80030d28da8001a13669c0022200a60000c48b0b800aa9e1ee400400801c0900ca74816e08004d50072788044,
  0x806415024cc4801242fef0000c08c50410000588016a508c400c6080073717a78080562b6cc4003c06562c000c080254b0332d4805e080015d05f8f8806e1d4d9c003026a6a4007008050d5000e64804a080035500d3a88016080125307d67c8050087c403000064805801cbb4008c08007b502de3c81300a68cc100000c81c208026b302a96080440800a7f006b0880220346ec0050081662b0010c48010082f14006c08474830004d4809c18d8cc008c07418c00a861685c012c0800d0f36acfc81061e931800269b1d640030080435704b8fc80c608004930054408034080035917644880300881a190000488024053eb0002c09e46800c401f5f0029c16719803f44583100024458508000803ca48000c08004810224c0801c265158002a0800e3b004fec801208020270340b0805a962ed4002008019db001f54805208001f30111a88042,
  0x133a94004e8681a00024080e70d00652880440ea490001c7256280122135d9400223f609000080f7fc0008808046330010b0802c28ffa800dc080017b30c720827601c71c038c081a9810001048126086529f000110819008f9683000030808a0800e9b02055c803e0800455005120807208012c10011cc805a08011f50bbfb8801608000530768548014af6cfc002208000ef0b14b0800e08021b30f877c80180804e3d01370c8096033c08003a0803d2d00099c800208000a3080021d048e01001c08002330b9c5880081a4ce80090082d39b0001d8801637df64005a080e8e10030188026080006d04601c800a116b98008c0547c0005a03388c003409a46e900000c80b04ed3c400dc02b6ec002a1de8d8004208009e3005acc8020080008b08004c102f7ed0238080022d0800359036b4d018008041bd03bf7c81c20802ff500a20082300808a35009be08060042fa0002a0802335068ac4800c,
  0x85150f0000f0803c080010d0cfeb8806e2ab534003408000d3080013901e205000208004630148f0811866cea0007421ea080016081c9750012b4807e0804d2f009990802a080060d00c68486e0080006108007cd031aed001247d688004c3ea0c0004205e2cc002602a950004008006230531f08020bb7630007808a679b000040805408001a350f588807c08007c90049e0801a080a1ed001ebc8004a92da4006e0804ec100c42880a21fd7dc004269f8c0004608100c10038f4802a0807d3b016aa080a20802ec3002ba4802638abb0002a082abff00098c8004339b4c003604ee88000c08e8721000030806c9d2e88010e45174c00840802501000f9c827e08025f701fe88829a01a65400f608006ad002408809c5dce6000d608010b10020dc80e03028f4000cd082fc009608049e70004108016080d20d00015c8026271168003c03458000460896b7500003c803c,
  0x339c8005a080646701b404853a4974a0002206b93400380598cc002208012410046f8805a080b95100341480782a333c001e0854f4d0000a880060277d4002419a4cc006204da10010c049188000204ca14002a0800397080240800ab8332c00140e76f4004624ac38006c188160002408b374300001880b60800493044ee481200dec44063c080abfb0080ec805a0c22000058459150007e080159104d55c8036080002f05d2e880080803127034be8800a025ecc006c5cefec000e5745b0008a1e8854000a718428000c17fb50005a081596b000684804208011ef0a8e28802008162a9000d4880165e0824000608009ad00e5e0803858567000220800427039924802a0805e2d000ca880080c957800100e1138000601cb9c0048080772101a39480b4cc48840080a7443c000a,
  0x814f950009e480200904b6700001c807c0803983001fec829aa85b5000e008054d100d370809608028ed00847c803c0931f4001819ae640046080039700b1f080440802a5506eac8801209fee40072080385f0013a0803c0801223003a18805808002e7045ee8802a080024b78eba4801a0800565559ed080be1e2eec007a4dd280005218c5ac002608174c5002170804002ea70004e0e2524001404e9a401b4034df4005c0800a1f00166c82260804f3f011b208120086c883000060825e06d7c4001a235550001c081acb70001f880361035b4003e0808fe1000590801c0ccbb8005c08039e5073660803008002e705a34081320812cbf00136c805e08007730071a0810208000bf080013320565d00500800cf17c930480345af0fc0062709130000450bf38006e080b76d002414800608252530000a08018080da0b0004d0805408000f1080027700f99900460803fd300039c81dc51281c007e,
  0x800c8936a01c80e4080023b03d75c809008bacd7000044804e083ad8d0000708088081c3ed000240803c10a7a8000608000ad08001c106d44d010a080085f034238834209c723d00001c801008008e1015c848036080084178565880440806053005ad08006075b7400160801337052008802c081a97b00038081c0080008901ce008060539ac0000c0800acf00a57880200834b770002d8806043d018008e0800ec3477d2c8030080085d2a39b4802a196158000e080044900d1cc805a098218001c0804ecd020eb08066080092301f83c80c2140b0001360800905010a4c81a04b491c00b4183494000a1331b8005a096d4402c00ba069f00000480e808015670cb82c8050083c4d900024480185fca14000a4c91d0002c1bd71800040800125088a70804e0807907000f3c804e6a06c800ae080108500d7ac8032066ec8006a08054190012b481c408664430000dc831665c9d0001808006f10124e08012,
  0x45ba0400a813465c00d88747e40588447d3c00947e8ebc00020801e3d14c15880100800e5d4c1058801e0846fe700003c803208067ab01bf58800ac028bc004a048a00002e08003fd0078b482244e219400d27b9b080040d8f70800b60800065093b44804609dd40001210b57c000c0893ca300002480540800ce30014948002080f8cb0004d88016a8df140056080011b14858082320828fc0098097050f00001c81c00800f5903431480b40800b6f00657c80141e157c00960800b470018108070731070001a028d8c007009328b900003c804e0816a5f0020a080180800c0703c3308008080037300a960802a02dd4c004e0801843028cd0801c051c180002080151f01868c80780800ddb024e14800c0802047050914804c080139f00aeb4824608024cd001ab8812008ddc4b00004880500850d050001288042020f74001e0800bb723ec78806408002e747a1208026,
  0x1e6c84000e08041cb004fd0803a0800b1109f48c8012188c88000c080011b1b66c080440400d800360527b40054080022d0244c4810003a734004e9eff28012e0802e79000874814808324f500027c80565e7a10005208aed010000b4802c08051c10021f4805413744400600801db3004d5c8018080013d023f2c8016074e50000e080100303680c801c0fef94001287e62800800a67d0d00000880340de990007808014d500db608242080e6810006ac80a008014990118d48254080332f04c334800a080179b009d20800e07d11c00161d8878006c0492c00248080e6e9000130817e0801d7d000a2c805a0800071095d00813e08085db003edc80020258800028080135d0e9a90802c0a7608b000008800c080020b0800593006f4100dc7031b8002c5b05b0005e428e740002080993b0003708028080006508000a7039c61003008026d500084080b608068870025e4800a01e3c0000e,
  0xc656c8031c081a7850006f08072270c9c003211d2c801a2032ab400321dac40007008056e7000ea080a21e06b4006e0811f630034c0810c0806869001fc8803e7722ec00100804ec100af8c802a08c07ff0000a880600cc6a8009830ab38003c0808f4b000f5080305e2f70005e08042190043d482542a8b64001008b92c001a09eb88003a034fec00060dcff800083f8288004ea2a594004002b20c007e08003290e12d080e40800089080032b055ea90122080062b0061ac8006080145900ad18807c080008b08000b528ec01003e03e8b4010c08083b1013dc481d63715c00040cb94c000120804e670015cc800c0805beb0035f48042ce9b80005c5089a8004e083fdc900036480ae463f90006608004634b7d74806a080657d00087082c63e991400540801f9701a224803c99d54c004c082882b0005dc80a208009590139f8804e,
  0x8026dd002ab4809e084ca29000080800a08172b70001bc822e08000a3016e90806e2abd7c006608255070003588030089ad57000028803a215cc4007a08001258e0760800a03bde4000808de8401aa0800287458348842c041c9000d801a1e000724abeac002408006a101388c800406468c000cd9293c0006035c2800300800599043c08803601dab400081c7c44009432ae34013a0810ab7003f5080880800d2101c8c0808c08185530001888172080a70f004cd4801a0802011003b90804e4a964400460805eaf0032e88030088152d00007880ae3503c4003c0854c4900005482a208002a114f0308142080006102727c80a20e02c800200a86c8001c067470008406d2a8000627a2cc000804acec00ea080988300164880520c62ac001208000c1080015b0e3b5100024e18ac0006086f2e90000a080721380a400220800b6f82aaa88068,
  0x80d67b001bc080840823053000168805c19378000101918e000240800b1525d058801e0813b8b001ac480865820b0001602763c007227e1c0014608058f9018b8c8064080143b09d6d480a808019ed00a0a4804a0fa5b8018650816c000a023a1801340730000070080009502112080380aa9f000a208009efb406a481b00801b590160cc818c080092b0612d4806a0814d370002a0800637c8b40020080991f000ae48024244694001615ac20001e01f46400121cb300000c080de97000168800c08003d708004090057f1002a17d42c004203e41800500801a7b003b38804e080b755006a34803c080144d000c74813c09e330d00000c802c33543402d401fca402ea0800d1f5f2e58800c080116f012020805a02321c0016080b26900030080023efd7c001c385df400120800083024360800c081eef900022880260806db7009e8480220d13e8001e,
  0x825c430000a08018081196b0000d0809602599c009c08065930041b4808a08026ad01f538805e08003ad0180b4806e0814e750002e080840800da300498880ee0800e59011c04805608001af82a710807c76255800a208005f315f18c80325b0370049808006ad453d00800a08000293791dc803608005fb004080801e4be3f400060801df90048a882d2343fcc006c235e74004e0803f59001120800a0803b2d003f54801e08533f3000210801a08018e512f77c80042da7c4001808009a928b4ec800c080002f08006070dc23d00b008004a301d6148004080050320f04c80620800a31003d6080100810159000600801e080eac50008dc803608001c107ab688048d7e4b8002c080045d4b21b083b8482100006e080016701a144800a081c5d100087080022bb16c0064081d6510017f480561a0818014408021d7004190801602d8f4000608001a5b80f38801808034f100ff48809c080065b04e390808c1e2b4800f0ba2728001c,
  0x50940c043201d9580068035918002a0800c610abcd48048080009704f90480120800955018fb080187cdae000060800d0f001d748022055ef0000808001c10b5d80800a1677e40026043ee0006652809401b40800d550076ec81263b502000260803ec50219948046080002f0f92b8806208022e513a954800c08000adc536a4802a08137c90000f8804808011d7292f8880b407dc600004488298000c0800053080008b416b810020180000dad974080060800ae5011adc8048080006113121c81480651b400020805a95000370803c08326cf000208808e08006850695f480200812dcf003d6c809408289cd00006c813e080059f1b9c48809608004fd0195b484bc08004e1079c2c81560801dd7002868801a0800035080011b71276d003a0800f47045d20801a08000ef77e9848036081a7ad00170080c4080144d1d5e788008148b08006603ef2c00040801c2b07d5d4800c080a3a5001af4803e0803b7b005600801c5741580014,
  0x80010d045880803a0804b3b000e0480065eb9000006080013d01b8dc801208042e3017df08036080063dc8835c806e932de8017a0806dc301606c80161e6c78000c08009a9021a508018080028d65c6a08066080026bd6d454803602af18001217bdac00b008003730bc524813608023d500a368805a0cb9040020081afa500015480482847dc04fe0803ee10129588028080f8470044e88176031cac0090512e040034080a34900c954801808017bf0138548030080dc3f00228c806004deec00182f102400620800de50037f0800408004450a7808804a041c84000602a1b8005e08003d7154aac8096576720005a0800517007cbc805a0801b83000948802408012b3066450807e32dd2c007805f85c00540803a2b001494801a08011c300ea388066080b46b0068e4808e021a8000384e40300012080f60b0019c4800a035748007236ad04016808abe75000054806c,
  0x2f1f4000a08099470002408228b3dd50000821dee00036084dc4008a0800611d8ee60805e080258100327c8074072b14009a080013d0b69588024080001d080003b0f29410008696070000c08011d10015b8806408007b50ce6d0808c778fa801ae08050fb0025bc81c408075bb00046482b80366f4005e4ce8b8004e4385dc00440803fcd000f9480180803c7101f2c480060239480040265a88001203087c000808041350005fc806a080038f0141c08006adf55c00500800fa1021a0c800448219c001e039750003ca80fa8001a6b308c00700d971c0048080136d0087e480a8026784006e080006108001af05576901fc82857000aa09a84404f808033cb00a214807869efe400600800a61183a04801e083af150005208048080689f000230805205e0bc00480802ae300098480060802e25007e908086d487d4002e0800e4b09ed188014,
  0x8018d10021f4806c0807255005f8c816c042ccc000e080062b00d8e880400800ae700a9f88006080c3070001d4801a03d378004c08010f1085d40801408038c500426880520800f4703522c802a080649f00afe0802c0800101080022d0263a900fa027ce400f00855f6f00009c818c0a7e4400ec0829137000334804803f10c00a6080480b00550880f60a8645d00000c802c82640c0070c9bd3c000e21ec980028b9aee800440800959020870803a10000290c5e2c80440c3f34005e08005a7050a18842e1d48ec00060811f4b000490801808000e5080015d23914100060800e6b002f0c8016080005908000c107a059004a0551fc019608028970018d883540829011000720810e2e9fbc003808496750000f4804c08008f5074fdc800e5e036000240801069001d48804205880400160823f800060945301000024800e1da7c0002a03651400281a76cc005a4262b800082c87480042,
  0x10116c006e0805f35002290802e084db0100008480240907ddd00003c800c33b0340032080e7fb0010d0800608000d301eb3c800a08028d9001170806e0800e1d00338c804cbffa24007e34a1c0007a7c6cfc00ca0806ceb000a988300065208007e0b4fe404802764ec001e080037100ac808054080014b00d2d8801e08aff9900002480060baf90001203369c001a5a036800120d09ac007e08007091491b8800c080010f0800115018101008a08106af0013fc800c030df400be02e9c8001e080044547b314804a2d7c28001208013ed00c1b4801e080063d20d418801c080041b08006cd007531005c02cde8003008001391b7088801e080232f01f66c80643cfec4041009736ab00001480f404f47c0024027b640002404d800028a1145000500557f000240803f0d000ea8801e0822dc000c0800481077efc803a080003d09af8081b203317c021c,
  0x38da8005008002dd013d1880121c33ac000621d8680036080025f03f0c4800c0806c73000ca48006161908001602cbd4000608000bf2806808078b0b11000320a3094000486d384005c08060bb025acc807c068d24003c0808f15003e4c80ce0c4420035a0c058400d80816c91000194801608001f30674d080a4ae6008005e08003e546497c80140805f5d00a7a48010130f5c0006080020902c8f8809e08007e10088dc8078964b4401120826b49000be8814c44f05000ba0820c7700076c80780800e17005dd480220810d81000a688042b23b6c002608000ad0a2658800a03948c001406fb5400c40800aa90060b480080835a3b00028c802851d62c00920816d3f000e90826215d6d401a6165bc00130595020015808ebd0000674e004003c0830c77000074804608107d1000360801808129d3000270800c080095904e22880c6,
  0x801fe1003e3c80d60946d7100001880fe37dd34004c080a31f001494801414584c00408b2174000c080708700a14c80d808162ef0000b48008080028d2a692c800613de480028081ae270001f8805a08011450027cc80060802a25000ac8804a3c3b3c00641692240008080f9e900028c804622abe000060ac0d4005c057db400a80801ba7039eec82c26450480342080637d006594802a08002e301a8b0807808001670765c0802608449bf00046c8018115874003c3dce04002e08003970790b0802007b25000845e17e800c008058ff00ebb8807208004bd00406c803c080addb001b4c802a08604d50001b8801e08090370001cc805808003294a6e5c802a0bb0f8003c8abc4000c80801093013b50805208005db0030b48044080a4270019b48118080214100675c81c40804799000f5c80d80803ffd0066f4811e08000593bfd60809c080093502767880aa08012373fde1481a80801ec70574148276,
  0x2039380084080443b001330811a62fecc0076029f1001561299b40108080366d031b0c806e029e58001012ab78018c0800aa92b9bc0807a03935c003a0534a8007a06a4ec000c080013301e914802e1d0b50000208600290000bc80480226cc00060beeb0001e0800685003994801e080060d1ade988090080058f01a878803638779c005e0800515007ef0803e3b27b403f028655c00300800125016f1c801e45698800f408012370015f080c2080030101c8148016080052f87438080180800647070110803203772400b267c9f8000607fcbc000c97a2d400180800db70041c4800e080705700d6a8803c180d60001008009ef096180809008169d3001da0800e0800853a94e64801c079a040068ce90ec004cb61e94005c080374900eb4c803a02ce98006893a538045c080010102b7f081ae083c53b00003c81d0,
  0x80007f08001af1251c1000c49f78800300292f8026408000a70271808024039378000e08000e303101c803c080db730043f480d20809715001100801e080358105c95c803606ae58004c0633c0005a080775f00420c800e0ae37000240880fc9000058803cb7fa30001860c8000018c27dd0002e080c6b300018c8056293938010e080558500e084847208021fb0008b8806c080008908002511a8291002004ac50001605bdac000e080913d000188800c0801421015c7080ee080708d000abc828a1814e00024080cb09000f68800621118c000a564ca8002c5a2aa0008806fdb0000c348558003c08003e505d30080420861307000114800e2223e0004c080091d001968800e01a01400580836dd9000384800808005cb04461480220805d31009c788012080120d001a7c801447d40c007c081623700101480f86bbe6400ee080240501aec8821608047290117fc801a,
  0x8002d73c7a54809a080729b001290803e07cfdc0036066e980042080189d08f0cc8054135a340028080048b00543c80781b633c00020800a7504cc48801c70452000180808bfd013530802ab057dc0006a450b0005c080043f1f52388102080a1a50006f4803cc7301c0432086fb4b000098819e1c1abc006a0805d670006a88086ae4fb40010080018d2cf064800608547f10000f08050079bd000400801181254cd0804e0800de7007f74801e08c4eb3000018803c4f6ec0002a035b1400385d23d400ac2ab8bc009c33ceac000293cc6800220801ac90899ac806208c511d000020804608218e30000848056adfdc8001e0802f8300fcc4803c2993b4003409d65c000c088d1ed000024809c0afbb4001803e4e4000802bd2c00f00802c5700274c8274080189b126e94801808024670751448302254c00008e07728c0012,
  0x6c4ac001e081092b001688803a11b6ec002a08d67cb00006080482e2b70002606156400340800209080022d014cad00080803f37001a14805208013f900fd3880420801eef0320648032080160710298080363b4c74002815a29c00ce01ffb8027a02cd5403aa780fe0000a080113911292c80a808001df09ae84801e61b840002a0809de7000ccc800209e75800288e7c58012c0829c0f000240811431c428000c08002834e4200805a520ac4001a08006d912ec7880060801edd00089c8082080191500217880262f87ec000608004ff004a5080280806efb001ce0801a4bfcf4001c21b24400140800eef00fa0c80060b21c0002409f4b8019604fd1c03b4616884008c13d4dc009c4ebf5c009a080b8670004e081ee143dec00600801945002ee4800608002870a5188806408010b10265b08078067e00000608052450179948008,
  0x85f81f00006c805608311cf0004d880160800047044e5c80a8080510b01ce6c802a2db5c8003c080586d00201081b8080175d082e808166081dabb00047480aa0a4420055208109930019cc80f68cedf0002a87c88c000a43e3d80018089fbdd000018806e0b0b04003c08092a1001e7480400a42bc300000c8002080285100532080700803ee1000a80801e5b0d1c0012080115f0db7e0805c080139f01e568801c1fea50001408000bf08000fb012ea900ca0702e400561274c8000408017d5007d40806c08003d733be6880120820029000c0c803608033ad015c18800c29e5c000120803f9100234c800c0800b8d09c45c8054080047f01e954800208049df00728880642d0e10005c081cabd000ce882080950b80140080015b23e0a88052080135700611480300801ba704656c829a0802cb70189308162159ef4001a08000b313c8b8803c1c81600070080009508001910a2e41006808009a311ee70803c0800af10034b8808a,
  0x2db00000a992634005a42d36800268e10d400821f6788000880dd58029808011a7001c08800c0803bff00099080f0046a7002220841d400620803be303e3088130080485900af388134080066512e26080ae0802eb70008248004296244000e084d94b0003e0803c080089f00a1a8804c311bb0003894046000a633a19400180801147007d04801228af4000083cc2b0001c5d65e80066080269f0588548012071748005aad6c1c000202fb7000b4080fbb100327881b005211803b403cbe0007c01cd28014008001331c5838801203dd5c005808193df000384800e15f958000602310400182f9cb4002e04a2e0004e08007eb00276c802008006d970f97c803426658c002601c250000a0800eed000f3c802a02f688003c1aa2d00030080002b4ba410800ccb5d28002a,
  0x8046250081688028080003d13c908800808006f1059018808408034af022090804c080baa3000438808c91c940059408014b701ff2881626a33ac005a5e612001000800971096660807819a9d0001805c8800002065014001e08019c716b7c080728897cc0046473bb00006365d0c00240800ab500dfd4802a080011908001371ac8c900200822bbf000098808808001a301eac8805408046a90153908006080122918c2ac80080c90c270000048088088e519000024801808469db0000cc8020080213512aa84801c08002ef01329c8284080ca8d000a4c85340806f1f00038c809c080015124269c803608023d50006f880f606a054007608004cf008a308092080062f28eadc801e418bd0001c817308000c0802b2705814080120814ac10023c480060801aad0461d0803e080004708008f5036a4d004e5c9c0800400800fd103d27880060831c850000cc8006080157f0055e080689b1710004808010fd235280805808012230092108068,
  0x1ca300002a580ad400ae0289f000180801faf000f20800608006bb18c39480883a535401020806f8f011a0081a010002a100d4c0837e03ee94000654204800fa08033a1010a4c80367986180042092e69f00000c8056475888007c0800329bd5850811c2c768800a209cd240034080098f0157ec809e080585d007c10800abae2bc00e6042a90002249e5340026080005908003c70a6f61006464a1d80002785bdc00103e81f4005c080052f952b4c8082081f2c10001388014083bbd30003d0803072be1000822d86c40098080364f00cf14829a08289cf000058853e080017f00b70c800808140530014ec805e080011508001a50140410084c33eb8000e080066510cea480040a0ae3500000c80063bde280086080118d001c4c803a5f6dd80078262fc80044084e44f0000b080100802659002130801808002651350c0803204cd8c0018118184002a,
  0x934240090080085f040154807e47da48004c080c3ad0026d080125717f400120801b25000f78806235b1d400e2080121d17ab4081d664875400601d716c0036080387d00105880b21e2d9c000208008e125f40080103733e0003608002cf24ed9c800e33a508003c0871c4500002080100264c0004213d3dc004e069a2000ae0803ab70005c4816a080013d00d27080ae2463bc00ca08000c5206e8080bc0a521800700802aeb0797e88050080120d00bf688064105540018808002810800443011511012008008db002ad080e808001070ba2a0809608000b30f329481c45f2b1c001c0802a6d0c6c6c806e08023ad001d78800a3202ec00063363a800180800e2115c2e88026043ae40004100001d0800061c07ecd000608013f300bfb8805acdcecc0116082cca5000478805e08030fb033b04802408002a115f1d48068080317f0004ac806a0800fd91ac5e0802a0f2b5c0026,
  0xeb810005204617c00f273bc28001e032dbc00120805f1100048880460801ef707a36480440f2f24000a08000a3020280801808009efa8d7d0802a0264b400860804bdf01ca9080be73b56400fc0896ac0014080bc5d00044c80ca081d75f0009c0828a084726f00003482740800e170f738c81440802d4d004ddc8072533b68001408053db0107f080540800bb719a8a880060c38ffb000004802e080ebab0004e080bc0803a4b00263880760824e090006cc800c080045d01095c801a080006508003770441d1002e080015d7b900c8024080448f001fa4805c0800bfb01694c803001a5f4003a08000a70d98c080060805e6900c8c480387e9d8400ae0809ded0034d88028060918002c0b044000d202d38c007011e824002c0803e29044d4c811e080d6e100016880cc48e670005a0f47ac019a080187d009598838a0800a990528dc803001d5f40004081cbaf0002348056080007f473000801e,
  0x4cc14001402f5fc00300b372c003403806400440800de50430e4800c0a0e2c001e31a2d8008e019fa4008a080903700346881860812adf0001d4839008068d700f234801e0d1cd0006008036050357f080800962397000010800a08037f30013bc8002080138700633880363947440036021080001e0800a97001eec8036080a1ad001228808a084ec95000104801ec25bc8000401db80001a08001cd2b082c803c08079b1002a948022120270003628c734002c08088f3011984806095fa4400d20801a0302f638800483526000740803fd300fe4880521133ac00800804067015254804806145401ba08006cd004590839802bae00316073fa40012080004708008e903ac51009008005cb00f450803c0800aab0dfd2880180373c8006808075e5011a28801c0800779005280804469122800480217780036b87c3c002e080368b06e0a08008,
  0x801f4b001044807e0eebc00006081c303001a7c80203e900c006008001fd08777c800c088f89d000064801608023d500aa1080260800f95205e2c80286c87fc00800800c4157abf48018080061108603c8046c8c4a8001e08351e50000fc803e08698230001a0800a03aca400120800233517f688044080035bb095a0804808013d9000c5080ca0d9adc004e1fec60024205611c044408029d7001f0c802e08000b508000c10babe901e206d36c009a080d68700120080260a9a440060053794005a080044f1e03408022080ad3f00581480380603d40016080036d0067208014041ca80084080d15d000710808e082de5300006c804208006070109508012080023b0079d4807e5e40d000180960c00002081e4f900010480227f6a8800120800277025974801e01ea98002a0269c4004a0800fb50033d080d201b22c01d808004a9030bc48206023e900046080081508009a9001d050018,
  0x166034000a08006b90092b880124edca4005608061f1000688805e0801795038fdc802c63c4e4002a08004fd17a260805e051fb4001a0802c57001a50801c7971480080b47aa80022080020b00cd5c8030080f0e30026c48038080a6cf00023c80f056605c001e0fd0d8002a2a047c004603adb8002c7f6e700544080bb9d0004c8808c0800061080014b048a91003c08079d9002618807e0bc982f000004801008043f10064d4801ab80d08001c1fc770007e08109c900033c8056bca598002808003b90dd0b8802602192c0028080095f041fc4807808183a9001bb480f00800c913a781480ae080020b0a21b0802008011470b0710801c6c1548003e051c1c001002cc040014080ac9d00562c80400b1dbc001a06964000180818c01001fd080780543a0082e023c24008e0802065005e38801808022e100c3a88008d59668001c080040f015630817a,
  0x8011c30157508056080392301e67c80a03861fc0036046a880054086d69f000090801a08002efa7f4bc8384080145906559c806c0e7364002a0850f030003b8802243e96c003c3f87240018080258103144c8012080026927ffd880028e5304010208005ab5ba59081680807db70166c083ae0b1ed4001e0803b1b00759880340351c0001808000b3080015b0231f1002a081fe5b000294807258e6180012083f8a7000084801e08b081b0000188012080172302ad14804e08009eb1fb5e8800c0500a0001e0a58ac005c08001af01790c802808200b30000cc801e0806bbf000c60802008016d90081208088080f72d001590804e31658400200a30fc000a0221a000180801d9f042ed080420800191012ad4820008032d100aa0c80e4cdf514005479dd1403e2082ae530000d880d808055790007988036163aac0194520e94003c0828aa10000ac80580801ea100198c804e01f4100002,
  0x208364002412d5dc004c9c4ac4007208004c707fb3080ae08044a5006b0480140358640010080263b0d359c800208002090095d880520abf94500000c8066080044500ad5880a808002e38d44b8803808020b9001da8802a09ec8c001e01e898001c591510009808c21c50000a0809608031c700c3dc800c0800d2108092480160800edb03f2d0801a08004a34f694c80520801223015c78803e0dcbdc0036738170011eb642c4012608b8ba100001880a208047fb00099c81d06af31c000408015b5001f8c80060808fb300bd9080d208111b300027c82b8048ef400c648aa100212077f54007e08004bd00ee30800608003df008c1480460809a8b0007088002634a3c0070080624b0002dc805008132cb00296c802e058bd800322349d4001ea7fc380004047f700026080383500052c808a6e8750000c48f95800a00a393800305045880054,
  0x80d65d002128809c08013af00ab40808e02876400f8080064700c9f481bc02f54c003026a26c003a080040700b478809808723fb00014880160836f7700009c81407a1824012c08069c500077c801c1684bc00023b7b7800040251d00042080063d2c8a34802434c4ac003c08000f101854c80aa18b398005808009fd08ff288336080064d081bdc809e080115f001a00800c0800fef141e78801e0fa604000a080007145b898802c08001c90c95c08022082965100009c803c0d529400c8237f340088b3b4ac02300c9e4b7000004813c080199300981c805039d8d4004608001cf080027704416100200669a0003a0b7f8400623a4a68004208320f300040480d608075d1000858803e0807aa50002448036080015b19b650802e0800dab1c72bc804a0800679273ce0801c09079f500001880423b4c0c001429dc94013c08064010017f4828a02c5d004b4048768004a,
  0x2f9f5800ea08001a308002bd03fccd000c084d90f0002348024080085900d854803e18005800240803b2101af0080540801b310035388060133c18002a080001f07f90480169c8d78014a09404402c40813f07001be4804408eaaf9000044835803239400626de500002e08611810000e48038246b8c0072081fcd5000530802a034ae40012052d98002a0ae95c00ea02c5900030421bb0004c01c39800c00800cb5786b58801e085d3f70000b4801e080042d0288c0808a08008e1003c84807e413df001e008007d3020f1080a4080307101ecc8804608082f901454480720805c290065e880d20802b27000dec80560353c80082080023905e94480140315ac002a06f6f80070694db800500a4302b00000882b208039dd000df480c608031ff0006b8809498f7300038023260001008014333c6540801eaec144001205a4e00018080433702cbb0805c,
  0x8002570209b883540801c4b0a56c080de0808eab0004d48018166c74001a358fa000880801fe1019d70803e0800161080061f01874d007e39273800280773880002080289f0022c4801208029c300ec2080640800515005f88800c08000fb01cd40803c48262800120814d0b00062480380801393001954805a08010513842008018bca2b000061d990c002408010f30090c4804008026c9000984800e08815170000e08006031da4005e080010701a7d8814c0bc9800174080068004209ec24009c080834100bbb4801ea660a0014a0810c4b00326c848c41cc0c000a4fd52000f603edfc000e070b380078880858004808c72c1000028800a08076df0022ec802ac2fc70003804ce80000c087ad25000028801c08007790123f0802417cc28001e080760300036c80180800923008c348036080d88f005a908096080058f002b8c8024038ea400c00800a81042c0c8012,
  0x8c9a38001201d02c001016d8ec00322f4cb0000403bce8000c033270000e08059bd0026bc806a16d6400096080139122626c8014024af400128b7fa800240800f6704dd808010080315d080520800e080b1a90016f480240801bd10010cc8016025a700030655d1001c403c09801968652fc024e0809f61000220804605a84c00860865b93000088801c080079d431250812e0804cf100119c803005c684003c0700e400180a5efc005e50f610004808000650493e0806e38eb2c0064963c3c000c9c9204000c1f73dc008c0803a2700e78c805a08000b5013c00802e081894004e0802beb001bd8803e08020690945d4807608077a7004260800c1800007c52998806e7a6714002a0819b970003f88048080007124da78809c08001cf02fe908046459ffc001808009072ed304849a0637a0000c0653180010,
  0x8002094685c0800a08027af07be1c803c080601100c4a480260804c93002398801e3f4034006002c314007e086dbc1000050806608034af000554801c0803ffd01caac802a4cf5d80020080480b005548802208000a708000c12ef17d005a01ea20000e08038570010dc800c6908bc006037ce040034082eee900036c800208012fd00400080043df9f800422a1c44005608001751552e880520800fd908d8f4800608056330056e880860801e8f00347c80a8dd49c4005a08017e9047ab8800c08002ab0cff50801003105000a42206d8000a6ca92c011a080e95100324084a40804f1900604883f00556680018080125f01444880120807f6d0002648008063e0c005a082e795000500802a18dbdc008208005810800761003d09001aad115400d8675614003605a2d80060378f58003c082467f000520801e42d2d4002208002e3147d20802c080095900a448804c0828d63000810805c,
  0x85705000580830a4f00036080ae0da2d400440801cb7005b5480deba2a400024101c7800ae0804f910003748016b487300042080033503681c804e01f05000183382200246081ae51001014805402e3440168022b9c00325343f80028080493d0029e88036080003b080007f15819d005089f63c002e080188f1af28081a408000a703d908813208006a100255c828a0800241206b4080060be0dc00220803b53006210800e080040902c5dc80423fa99000360af28c00d831aedc0018137b54001623a438005073b298000a0fd8cc005c3af21c008408002830108dc801e092378b00003880360224440004080035b01812c801210000290eb5f0806e0807ba9000f14800a08005030306608026b0b18c002a05ca800022080285b07050c805408010e7004b5480c80fff9400160801e890009d8818e20139402e00800bb70110ac839e,
  0x6e643c0062080abb900a180807e3d76440006071ea80058100002b5136d8803805fc380022080169f00acd480387b10f40012597280003c080bb6d005338802e228e4c0392080006d376408803402862000420800a610a161c80a419eaac014e08001cf125b68831a0800b23015704800610214800162d5154005a080671300d09880500800833003ef8800c27f46000060802d610015dc800c08253c700008c803004e98c000435184c002041c3fc002e08003fd0039a8800e1eb50c000a369ac8003c89b5f00050020830006408c82c70000188096080f18d001344826c01e0c4006a120b1001ee082598700016c8004073404001e0802d6506a89080c2019f6c000608008a50c5f20801806de1000e4081308019808002dd080030500989901002770380012d72cd400141f5d04001c07a01c0032,
  0x80055d012a68801408035b7001a20801c080b821001578801291bd74002a080006b1831b08020080ae8b00047080d2086ddd10001e4801c086f75b00002481dc3ec64401ba6b5ff8006608005930b625c827612e130004e0802921008a8480800239e4001e62925800340800841001b30800812eae0000605bd5c00240800c770042a480180eaf1c001e0c1ea0004608012370019d4841a080152b0035a0801e080085100591c8014088a31f0000a4803002ec9c004e080a223001b80801e0800aa90d181c801c056304001a0800167db6bc8801808005cb0885588028909be800140964d0005e080011b0a03bc80ec5d262402200803a510045cc83bc744094002208001c12119e0808c080016f080022d0722790024090339300004080220800dab32c7cc802008039ef0026a4801e080010f0cef80804c79b468007808004ff003b888018080170901e10880180801dd70012d88020080004f1d9a98800a,
  0x8029750018fc80260725c8003c0918a4500001080460865e630000e4801a0802513071a508010081dd7700009080781001a0001430e218005a2bb4cc007e080015100d6d880a208072170005e480d008009f7004614806c080184d00231c801407d044005a0803dc10146b08006103edc000a080132d00111080300803ad5001830803808000f1068000807c029ad800d2584c1c00d40801f75006014804010d0ac008c0902dcf00001c80220801837017a608008080042d08004bd0036b1000a187374002005467400e40ac60c00360de778001808007790043b880ba08009e3818b9c80960604d802a60c802c0028557b14002032683c0036080acf1000c708208a5efa00014b01c5800480525f80004080025f1e7e608092080026508005bf007ef5000422e294004208000490e6730803c08002cf012a9881803321780134080159b001250811437cd480010,
  0x80017f08001c9036fc1006608012df001be4803e249ff8004e080044589dfdc805e08003d70077a0800e080329f00359c80484571bc001e04959800ee02726400660824fbb00087080782558a0005408015411354f88032aceefc00b289f250015005dbd0000c08015bb03031880440a4bd0074808004ff1a47e08060080cac3005b20802c0435c8000a089a2fd00006c800807bfac0048083b0030000bc804c0803f3700501c80060800fa1110370800e57f73400420804a2304073080b402a638001007c7b800261abf3c001008cf0400680c08740016080107b002ee080200a6ba0004e0800a3d86a68c80221f77c0005408005b31d24b88038089e48000a021774001e080017f08005cb00a9f90030a074d8002a080684500276c801a8ed230008a0804fa500261483ee082b3c3000a808006087a7bb00003c803608001a300d0c8801803de4804f2,
  0x2a2bc007c08041cb0508ec819a0814dcb00079086541212f800a805dcc80022415404001a080004f031d80800a0d8fcc006e0803a31000d7080160801e4f03885c805c30f7c400a0054ce400264272e0008803a17000380800c777784608010080875b00258080029fbccc00120803d7501d1c8801608016a90c7734805a5abf88003008009fd028c08803c01b120001204ef3c003e0aa000008e08183d900015c818c080463901ce9c82664de700004c089959f000018866c01ff500044108628000a085f2bb00003c8032080136d0b5f90801e0803119031574801c02535c000208018b9006ce8806c080075700364080062b687c0012080358d019b10800660169400340818e1d00021c80020802629006a88807608101ab00030c80141f4474000c080b8a5000304802a046e28006c08034e1008540802e068dfc007208001f708004250141010060,
  0x801e4d000bcc800a332ac000d408010f1099538800c08007cd03ec8080100800cb933fea0806e08039a70210d4807608008cb167928808408004930177f0801e05814c00481c1f7c00d237d760000811b610003a0469440038080bc45003ab480060915a0004e08005db07e56c80c427b40c00e068ae5400900813b11001844803a08243b3000438801e080359b0193d4806615b8200030080009504b3c080120812f3100033c803608001e706f8d0805c35e588002e04f1dc000eb04e80041410913803ae028c6c0012241ac8002a29e21c001c08007cd1abc8c809c04d4fc0006080032b0070f8800c08022f7001470800208cc46900007c804c08003012b5e94804e0800a6f01e888800c043620000e01a77c00040800cbb5ed6f4801a089405d000088810c15bbb0001e0800427080065500750d0012081112b0000f080180800bcb048ea0803c0bb7280086,
  0x8013df0090048070080010700f744811a225fa80164080038b058c3080d603f92402ea0802c9f00c7f08034082c851000bb8801203caec000e080059f183fe880520858e4005a0801733018630801e6ea69c00861a7608000608021f1000cf480300e5d2c00660816bb90000b0801e0be78dd000004809608cdc800289edd6800140caff00010ca1610004a0297440082080116f1f89d881d0080011b09960880481c72a8007206f99400cc0800d21001b7481c60a5e40010a08002cf0144a480ba600ff8000a1a8b9c001808002650201cc800c08000ad08f3f480b60801e6d002a708096080094300208c809608008dd002df88088052158004a080045504de24801c08126590008ac800c08019a90a890c800c8eaebc00ea16108803a80802e2d0017b8c00601a3c40002080ab11000548813288d014009c8137dc02e0052e540014,
  0x2945d8001c02904000146098480018080d247000548804e084fe6d000034803a2def88001408016e5185bf080361f6ff400b40809a9d006d7c804c52bf0c0026080af6d004748801008094630003a88030080002b06e1a88024080296f008df081a608006650a0a3c80ca08065fb002bb0808008003ad056d10810c0801d53018dc880960ea5040318b6097c002608029470515f0803408018070019c88044080154300ec608016080006d07731c817a0802c69003d8081ce08005cb004d9480300801d990092648038080010f01bb9c801808022630026bc8024081ad050004b48006a73e10003c08edc8000408043cf0009308056080060735f80480a8050b0c001e08002650cfc98807008123d30008e880260e3af4005208043b5018858804e08001f300d5b4807ad71ab800c6080184300ec14801608013bb0012c0802c080032b0ade48810004c06800de08002590098f4808007bcdc001e0801c55010c708102,
  0x80009504da5080601342900010080103f03033080e008050710024b080420800265009dc481da08018f50013788048dc9088002a100013d015634801603655800503b6248008a05e0b400100800823001ecc800cdb063c001808119530000fc806008157e500030c803e3c15b00028086de910001208140080026906a42084980886c4b00007081dad22cfc0006082ab03000350806a1086e400060800029080002f05a2d100182c78a0005001e380000a0802a9d0094bc803c081f7ad0000cc804201b5d0000e0800509003914802e080128f2894e8802008000f1121e2880100800971005178804218b844002c01a17c00360d51d000ee0803e29000dd4802c08e9f8700001c8022034ed80036037fec00f608004cf00468083b6080089ba8824c84f68b6158000c080c829005370806c082466d00049880840800d2d00c7b08012088d50500006c80060807033000c008008064f70003c,
  0x800d3d00262c802e0803a5b00042080420695940042080021d2015e8802a08397c004e080035b367248802a0800269080028301aa850008086af73000064803a08084230035d0801e080a387001fbc80020800f95111e30807201d71c000608008ef22c220800477377800b408000610512108036052f74000c30ad7c002c4616fc0072177bb000480804681036a6080b8080064100df5080245012e80002080144d0b536c80120800f432f7b00807c0886c7b00004880606d44a8002a06110400bc027efc001c081c289001c748194080038b02747c801c06336c00360769c8006e0801a5113c2ec80b808005110036fc802408005db007b5480300802cff001524801205da20006201e374002a080022d151af880e80818b350026b884d408005cf003c30802c08011d10013b880062b93cc002a5f52f80046585da40002db2bd800b20808e63001cd4801e042798005c,
  0x8012d1112ee0807012c78000020805b1f0041bc800c5b33ac003a078ab000ec08008c31bb428802a07772c01020803d4301afc08096dd79ec00040809215002cdc801408ba14003c187d44001c08001c1d8f75c80c60f41b80194080003b11aa00800c276358004c08030ef0042908030080399b001cb0801e082bc0900027c80b408003130078248420086cdc0044080010f02122480120800653006fe080640800175041e38804e9ee94400f0080468d014754803608011f51313d0802aafb3b400ba1127b800024daf3400300547cc0048636394002a080085f05d7608006080167500427c804e0800397b9fc78803c080aec5000b8080cab9580c029c091ffb1000044802a080016774e460800c1f5d48000a080129713995c80260800a8b1c06888016080ecf5004194805c0242a4001038f0f4063e1f4d38000408009f772b760800c08044f90385f88026,
  0x80ae9b00482c806a5ebe5800b411aea000b0080281f04dbc086a8228d90002835d7e0009c08000c11a48e880780c48d8002a080047f086064802408013ed005b44809608027ef002610801a1b00a400be080011975c000800e0801da500100c80ac08090c500d41c803e080b22d001790802e0801b31071574800e129ea8003087b6a8007c8034c00012081c9af0000fc80440809fe5000f64802a08002d714ad4080100800025217fe080540803a63021eb88060041448005a08016330019bc80020805afb00050080160803cb5000a2c806e0392780064080035b01d490802008104e7000a70806a08013f30017ac80ae02cac0024c0801b2302ac48804408002a52c6d2080160801b4f00126c8006d08708000e080017f080023301c75d00a60801c8b012600800e08003a900e0fc801e0804e0500869880d00b8c6801e201b84402881682e401540349a4001e58e7b000c0080a585000c908038,
  0x2d27a40006083a8a30007308052488ff400140802851000acc807008005770fd68c80421dcd60001e080008308000c5175c15002608005db023768801008211df00100880120801c0901257c801201a8b0005c6c54e80012b0f6bc000a08038d7016f80807a0801ec70016548088288d5c03ec080c6970007b4803a5f433001800800065273570800e0802e6f009c1c804208000e508d4308024126d58002aa423cc002e08000d308007e101339900480804253037578802a034e6c01d4080003b42f2ac8062027368002a0833e630004c48064080035500468c806e120c5000ac9e96280128080277f0005a880400800053041ef88014636d00001008003050061e08038146ff00042080195b155504802a1034f8002a050b4c001c1e3f3c000808012cd000c4480760822ced00063080b0080257301a990803c0800449003988800608370670000dc8046080133737c2608054080010f08cf58800e,
  0x1debe400260e06f0000404f1b8001208001eb08001f30895a50012baaa4000080803bb700049080160807c310003fc8072080059300ca2080568e5bd4001c080028d04683c805c08026150087dc80220800517b507408212080041b03c14c804c08020c3007fbc809e035b48004c08019a3038670802403d7e8000808181f70000988096039784000c080009d01d18c801219a5d00162080059f04204c830008132f10002e48016081d9ff00138081280800827170d708070080009d0d8f908050a4443000300801471012290802e087fe4001402b14400a8d7ac8c001608090b90006f0803c02617800129d2e4c00809541c40028acd604003c1051bc000c08024f7053064808a0800107dbf2408048618d500104b26778005809c798014c08010871749208226020034023c08094a50006d481720800d81057d9881d00823a430000e8805a17306c0024,
  0x80184304cbe4801808046d502cc348080436054006c08004090910b4800a08001b734f80080129eea4c00021f4d98000408006850025b080f613b474005405ac24004a07b08800280801a3f002898802a099ad4004e08186cb000138820006b64801d402bf400360088ed4d00010081c20fcd8400e2069b8800060800ed50cf3e48006080006108000c734eea1002a04df64003001ff2c00c009a545700000c805a0900399000018803c08000c5234e40803208005272c8c1c80120835ce70007a88036072d4c0028080002b080008b0c174d00680806647000394802e080154332571080060800d8d2ef2fc8048080d86700044480020803d1f00c4f080540f6f28015426f82000e00803d33001ee08204080017501679881263266ec0228ac4bdc000a7191a8005a0806f8f01241480cc0e9cac01ce1c63800176076d14001008032cb0052bc8008080f0ad00694c8004,
  0x31e5e400f00802803011d94800c0fdc6400d008a3c6700002480c894d7140142067f980026062ce40250080011b9f7af480ae0806c29018e1080301bfab0001a080397d00487480640f17dc001e080101f0634c8802c01d480002808006171a75d08014081ecb30005d8808209b4fc011008abac1000074800a33d5300024080091d021e58802608001c10800313044825000c0d5a84003c6f91f40084053e7c004e080955d003458808408083e7004a00834e085b11b00011c836c2d76c400d823ba5400be062160003008002d700f900802a08002ab061c74800c390c84006008017ff005a24802408014e312fb04801802a9b4000e080027700a2408012080626500125c802808003dfa3c08c801e0801e2b02c7908020080b17f0025f0804e0831bc001c08030710101ac8024080364d01560c801e991158004a08120e90001ac804206262000a00822600042,
  0x800e87104744803a1326d8005601db1c001e122770004e468f14001608006bb007d88805a08967c00860822c43000db8802207080c002091cb9400ee08133010002e8804e0a10f40096541e60003208005f302a364801808007c37236dc80187135e4005a08243f700008880d23c2d7c007035a87c0048ac016404ac8a0cbc037c2003dc00540802e97008b8c80080728fc00241b83bc000a08002510b3130800e0356fc000a080037101a34080626a99c40004030f3c002608189b3000298801c01d0100072021aec00d80ae2f400a4080075541c8cc800608017b303bb78805e530ab400960241e0009008013f31a9b80801e080015d2985fc807a08003732d9f1080f008000c5025f308072080061701336481980800b7b3ed0f4804c080064d09cbac8180080132701517480442a803c0034080062f023c4c8038,
  0x37afc40032bbaa40007208d6d9500001c80060803e57002150807819ac20005e08050ed025dac801e0800d0f03a128808008001cd025418800c0804dd7006490819808002cf080032b01b9e1008a0345a403cc85fcdc00162c00e800240813ecb0031808018080164500d2308008057440004e8e334c006ab89830002c080130716a2e882642e243000a808040f90006a08070080026b2fb980803c0805b9700d548800c083a8eb000090801e04ebac00ba1fa1c000980853f9b000050805215b0dc001208018c11270c8801e0efb14003608509a5000060802408007c30060188032321644008439fa7c004646de2000320801af3060fc480427d92880004087d2ff0000308012675d2c001e0816c490008708066080e8e10003b4804808337c00505d89cc005a0805e270157a0807601b27c0318672f9c04040804db1008984803a080090705ce68806e,
  0x8004096563b88014080149f002fc081540bd9d802f00ad453500000883dc08207cd0001808008045a10001e0800935513d1c801e080078b0344688028169f6800022494ac001c0805dad00047480320800d555fdf988016080483d0003e480440800d8506ece4802a0881469000100801608096a90039b480ae15fcd80138080012500f25880de3391bc00b0476434003c0803bff00382480900803a13004234808a0806e9f001540805211a90c001e05a3600030099c0000025b47f400822748a8001208018fd02646c805008673cd000064804e4d12a800469ef78400c008001cf1c463485360415600054089a4dd0000e8803c0fa40000e23a640402ca7b6cd800326be844001653f8680026844744002a0800b65006388805a1d950c007608001cf5071388002080065302650c800408aac9300002480262c7280001c08004a301c1888012,
  0x20bae801b608457ab0000fc819204b348000201f2bc00280801efd000aec804808078d900086480080801b9101cbac800c307d4400420800d8d17f0488012110974000663da98009485c59000023fc61c000605f960001c08015b51fce7880060800a1f0025a4800608006f79c0db08026080042700577c803c02450c00400369e4001a036b4800420800a39031814801c081d18f00027c808c2c1d6c058e0830f830006288030080004908000536f462900520597e40068080370701cc4c82c802da14000e21098800040e6760001808004fd0185d0806e66064c003003613c005e0800e3504ab08806817e5980004080089f03a2608014083366500006880160801e4f00711c800e2ad8d0006a080ac9d0066cc80140807a9f000d54805e0801cf9005328800c0800b574309e080480cf2d00008080112d2d26c0801c080035f0168488066080004308000e31bbebd002a,
  0x8086b700db94806a22de80000208002693cb6bc801805a7fc00180801a030e01c480240b1c1400280bb9d400360801d89069318811408016a91c56908006080041b175fd4803008002ef1994c4801a080206902e2b080a808000fb809000801c08017ff0a7b98802a37a8a4005608006f72acec880480d9558000a0807597006b94800c036fb400c00801d5d0076bc83260e18c002ee08031670335a48162080010d021b2080540c360800240206b0001070a4900098080010712a760801c0252d80026082569f000e44801608002f90168f08054d87e48019808071d1017d78800c08009a900f6c08012069c84008401a73c00180802fdd000534803208012793c2f0080420803835068a1c807201bda8006026a4b8000a080047f01437c806008034130257c480b4239a9c00360800035080008b0bf3710054100006b198f788150085ff770000a883aa33649c02040805aef0003048052,
  0x9b8c000040801583001c0880c2081af9b000c34800a0800d130364e0800c080004905f118801408c5a0001c0801b9100c528801808120f5002028803c0806011002100809608001b70de09c807408017b30ac39c8028080357b03b3dc80a201ee880072089813500006c804e01b22800420c300c0018020064000c082e66f00045c802c08004cf01e3448208bb5b0400e61030780214c2d03000180803bf50031808146082cc4d00017c80040800305080038f01d6c50014084774100029c802e08045d9000f78812008020c303da58814c08051a3000eb080047246f80018047358000e0800985005944801c08080a5004bb48026080cfd1000b4880061c2704005828bd4400f20809f530036b88006033dc4008450aa84004c08004c10c6b1c801808008e1003a2c82d20803d7300aad882ec1d4b40001a0800bcb2044ac80ae037df00010081411f0005108038272960011e080006704dbd48188,
  0x80107b06857480320800eb127a010800a026cdc0066080c2770012f08032082dd03000b14801e0818bd50011b0801c0800ed1680808802a05871c01460516e8001055bd080060083a80700007881880803001009e0881660319d4046e08b26000800800b150036e0806635bd540004091df400020800e71001ce8802a0804c3300031c80100987cc004208016e5000bd0803010c830004208aae1b000084803cbc790c001a3ca040001e08013c3013fac8022088e6f90000c0800201a6bc007602ca30006808000b3080010d23788100600868d9d0000408024ad28f80060034558004e5fc29400160802be70bbad0806e080064902ca74801c9e34fc006e080078b0e6200805e0c14dc005c45328403d2780008002e79d064002001c2dc01982069240144050c0c01d4307eec0018081244b00064c8072080102b002858800c,
  0x1c7cb400b4080015b0177bc80120801475010568800a082bac90000b48002889940000c032fd80012731674000a1a50b000b6080089f01caa4809a081ac1d00099082c003425000582fca60003ea7f18c0100080055d04ff5c83da08001a51bb9b080be08002690082ec80a402db74005a0801525002888802e1ddeac0006080006b080007f0359d1000e0809031000ac4805a080062300614080100800dc9006360801402b8680016081068b000264804e081d47100069080685f3ce00060080060d3732a0800a080098f14ab04802008040f700064c8010115b3c0074080046930d10c800642fb08006408012970035708762538824008c589cc4001c081cd830000848024312444002c0ee63c00c0080066505ad84803a08004190134588024105a800030080854f00d620803e0b252c000a48b73000c23ab1cc000c080624100dd5480300803c89000b5c8070,
  0x806f850017e48006760718004208000fb08001610bb595002a0388d000ee08150f70026ac80320802a6d013d308022089ebc00060800b9300d020803c4301e80032080036d0d046c8084080006d50612c802482926400340803383034fbc8044a7200400840801ad500a514800a080004908002ab04f039004419d1e0007e08426890000bc804e36bae800160800e272f18dc8032080c133003ec880180801c8d00b9d8803c08013f916c93080900804adb00db7080de76876c001003294c000808054c500034c801602e0680036075aec00500830479000284801245fef8002408002650b8be0810e0802b3d0016b483ea560f900316082a2890005648072080016f014520801e08003d102a2ac80180973f5300002480240484ec004e0800d4f003270806205bacc000a08001250800265029a19005a08675f500012c80122d02a0005608020c3053ec4801205e210000a0a6f14000c12ea9c0080,
  0x8000ad0d3b6c803017fcf4000205eb28007673b024001a061f280010023f280014054290007601e84c02d20594200022080132d069b1c801e08000b308001e701ff210024080d1570035e88008147ba800480224480028050988000c2997f000482d8c4000740800095137e7881a416d0500172a7da14001808000e90800283033e35008c0805dc700ea1c80240803d03059a74804608001b1054e7080661a29ec000218cc40003008005a70bc1e0807e01b5b4003608015050ca8e8804e080052911353c804859413c020e08c85000ae027774006c081413700030c800c1911cc001a0803139000f108028b495a000d86efa3001209cb610020a0800c1113bad4832a0801c8b1daf188024080008b01b6c08026bb45e4001e06b43800460d00ec000e08260b90007f0801e031a6c00300466f40030,
  0x2111e8002a08013d5094584801e0800eef00a758806205ce84005402ce7c001e08000d3014810800c08005f30bfa38800a1b9fe40012080b1bf003f0080425ea0f4008c0807d3900f0748070080486d0008ac803e0800841bb04a8806010094800600841779000178801c0340b001ce0806d250024b4801a02e180010c74e8d8036c22e9900008535b8000100800827029ca0800c0244c8006e1335bc000c082c041000094801607d8f80024196c20003e1deae40006080187f007748801e01e3f400ac07b71400fe0801c33006878809c085e08700005081d40808d2300e8788016080026b022d9480260800dab00125080e251cc24001e086962b000030804e08009fd00bf4c805608038e30097e880340369c0004a08000ef206404801e08023dd004db0814408003e5023f4881f80817263000748812446cdd002847d4e18000a082cb31000054800c,
  0x8019a3004c6c8024bcb18401bab6b9f800d20806d7f0004748282020d60000208003773dcf948028069edc001a0800239080023b087b19001c08008e1179d60800e081103b001714808a0652700012082a03d00007c81f805f9fc027608001370800805011dd1012a5d9d8c008c08052db00080c801205536000960809f3b006d94801665fce8001208007f700309c805a08005091e4530802430f108005a19fb9c00540277bc00209f478c0054079e4400128e2640004c08000efcbf808803c08011c306d2f08180080004f1ed710800c06b71800140ec570000407bbe80014080070900554080460806a070011f480920800a751e317080240801e0b025198800c05dcd00028bd84600182070bdc009608116dd00043083720cc574025255b3e801c808004d50068d8803408024b50070b08024080402b003cd8804208004250195cc8024080003508000d30787bd008a,
  0x802615029928803606924c006025bffc00140a114d500001482e60807d8d0002b880f0113da8003e2d0764003aa07f28002a05c19c0038082588f00008c803c082cf7d00044c807608002d706b55081d6037d5400a208032090028a080300801105006bc080c40800fb3012ac880da052034002a080004708001c10f9171001034fcb0001808103990007208042431fac0098080094311a0ac800c043a2c002405d0d4001c0442a400060800cfb01e2e880fe08011d70041d4827008013af00352480480800397014b4c809603247000a0082deef0001b080ce080100f07cccc8082080015d106530800e080034701adac8058080acc000c0802bcd000894800608000ad08001bb0e3b2100300fb940001a080009508001af334bad03fa67681800f615fdd4008c02572c000a08001250800427017a01000e168a84001c0800eb729cdcc800e5a0470008817c280001ede12b40020,
  0xde25000c40fe0b8004a081ccc70016dc81000800da3011d5481b20800ed5550210834623a834004808001cf05acfc8042080080f064d1080020800859505b04805e0aa970004a08005ab2e5cdc8016080009708001c11844d1006208008dd03704c80221c8408023a4a703c002008001f700e8b480400800ec30f97bc80328698d0004c0801e2b016488804e04f4f4013229cf28001a080009d03cea4807e0469d8000401a0a0000e154f1c001e08287510007e880060805897002cfc80220800ab5009a68802a080c46f000dd4829408001b7019f8c80149cf89c00540ca69400720696580054116da0011a63637c0198194e04001c02f9f4006e08195170000c8801e080dccf0001548072d8b8d8018c0805827000550807008008c3002010807e081235b001f14803c0fb0940014208f34002208014b70021f0802009c07000600823f930002308064,
  0x8000a305910c8126263178018008027ef003eb880321e466c003c6a745c004c236ae40002af4ba0001208012b9013d74806003139c001008f5d400aa07b3b8000a100001791e18c8020095ddc000a08010030037208050138640002a070b04005e0800d8507845081589c1e800006081413d0001848018081e4070017e480280804807022a3480420828b250005d0802a91800c002608004ff1ca83081120800595dda11483f008003710fd5fc83389e4f34003c080682d002d7c80880800853067674800ccce9f4000801b56c005207c0980002081f7590003dc801c603864003008029e30168b4806808018b3007a8c801c08004bd010b8480c61cd47800620800e4b1f1d44801808d1db900001c80962680e8001208997c700008c800a08007610070808014080721700df48801c16fc20001e0803541000cb480680800685022c94802a0f724000a8,
  0x82029f0001a48018043ee40050655024004e080067f31f4c8800c8e114000400801f39002ac0803808116db001910802e080cd9f00029480726d9230004e0b11a400307ef75c0012080015b0574b08020590c90002a027ba4004e080386f0008c0805a1d4674001c2de79c00600a236b700000c802408534f1000294804a0808405001138804e038ecc008e0802f4100d50080742683880154080618700735086de1ad4a4001408004191eead4805e0802b6d00a4d08032079eac001e080a715000e5080120ed544000408033350243e4800e08001bb013ec8800608075bb00098c804008013ff0034ec805a0822d6b0005888014a61680000a0802cef05868c805408034d30130d4801a081f5000ca080118d02790c80a2084804f000468801e19acac00de08001999f7740806e0b39bc00300800925011344806698fae8004608012df0042b484e84f32ec007c,
  0x1a88840038027c74000a12064800661c032c00a85fe20c001a082b855000158801e08009f70063a480c6090daad00004080fa1a088c001e081e557000630809808098c9001420803006380000a8080025706d8d080fa1dbe9c06e4060bac002ccb4ee4000a0492a8000208006bb019d0c8028080d55f0016448036045d98006e0801ab9053284804e08002f5080e908028020400004202b0140056083589100017080128b912c000c08007eb016d8480100835a6d000564806201b1f000cc08001a5080022d0851f9008a0800709082d0c803003b264001011283c003210bce0009601a03c0010080044300614480120800071085ad0805c6ee268005a2bc384003c032dd40054138a54001c02931c003e0803191002bf081d40801efd007678804e02894c06a608029650182a0800c080004f5bca2880060801fd305139c803c,
  0x23b8c004426dae400660816f9d000158806052ab48000c875300003a08007ed044bec802a08009d9003e8880120813429001dc48012080026b00813080780800943010b00806808e7943000010800a082626300009c80500800a7fd7361480b20801b2f04e7c8801e08008db0659dc80505c2c7c009a03eda80006604adc000e9f7520001008002591898408072164eec005a6a14a8001443cc000046080315d0005c480bc08012c10279f4802a7a02e800dc08a1479000090806005c6700044047f08007c080002908b8908006043464000608002390b16d8803075367800600805989001b18804a080134300245c812ac21c30031e64193402b20801ca3002b5080180842ae70000c08042080028100afec8038080fbc50009d4802e79b3f000620803be10004dc80c00233fc005408007c9006244803003e54c001205d70000480ac010000a,
  0x801cb50066c480100803e0900084c80020e094800180800d210109b8806a43c7f400081906b40078052f9c001e08405e9000268800a0802203001a6480aa1e9bc0004c3fbc8800540ffa800036080568f009fe480626c9fd0001808263ff000260800408011692ee138806e08008210065d4807c080032939a35c82780800fa102f72c8046080363701c2d880124ae26c00aa080042d011ff084260558a4001e08034450044f88024080201b00c080803c20f3c8000c080015d080028700ed7101988b40c000400802383001140801402c9d800220800a1f0a4d0c802008006d300b504805469e594001008010b10010a4806e08063710171b0800c03a628003a080016701d04c803c0800b2d019b548030080815300036c804210000590cb44880300bc6b8000608008531db19480cc0800c4100351c80660cdd58004e0a8d14027e0800e3b029ea0803a057414055a080e68f001b6880a6,
  0x622efc002a222588000e080094d00359c802e082788300039080300800043080029303d231001a08005519ebae4808e08007c30182408080336ac000060800e2701636c88c408005930a9ebc8006097d2000180a5e900046251cc4006008024cb00270c80180801391004fa48006047b380050080b14d000c888012dce94c002e0be098000c08312eb0000f080360414e40012082a0e30004208074080a0bd00206880ba08018d9003d94801c080046920dd74801208001b71bc768800c6ae9f00012089305900003c805c732944001208010c9006ef0800a0aa85c010808048e500158480360806d730057c0804a1b8b4c000a01a5380074080c839000310818a526b3c001a0d9f18001005d43800a80801c33000f4880a2080033500fe348050081183d00179c818c02149400e8080056519e0b4807803cf9c0080047f2c01cc1ebd9c04ce113c58003e,
  0x8009a31658b88006100006d31aa9c803208308cb000988800a9bb8240062911890008408001a5080036d00c699001c0803383009810805c0e70b80172080954b00030c8110080188f0073ac812c081609f0002a480fc3aceac02d00807385005c0c8132556ea0013603df2c006c041454001e0800edb0142e0800c080001d08fef8800c0808c5301389080380801d1b000880800a080095f01b72c80247d47ec00360835a770005588068080d82f0005d881ce04a42c001cabce04001a080197900a2e08034554448003603fd440018632214007e111ea0001a08267e50001048030bddcac00400814495000eac82d208bafc5000088826a0800f070068e480100570b400b037a7ec002e080002b127ed880a808005270c178881940801cf30b3900804e08001a300e27c812608029830007e8800a02589c006c0ef3f400061c1460001804dd9000500804067001eb0800a,
  0x816a75000f9480a00811b63000174806cddfacc000208016af001538800c02a5c0003a2c205c00066b13c0005008007eb00502080280804e9b0011108068080e39f00068080060807a0f0015ac82160800f3162582881e608058f1002c8c82408fc3e4035a08006070cd718800c07a870002e080156b01c23c8014089b0c0096080064d01d380800a0b7b4c0020020014002a0808f4b006178802808002f5034d58803616d61c000c08001190160bc800c5d5a3c0006020ca00036be3ac4001208133790000f0803008053b9011d3080060801b310034ec8096136db800eadc0044002c08003a9031e74808e0806b930107d08074027ad8012008003fd25cc58850207cbb4002a080332f0010508030239f10001e08005150260ac8014080164500f49c80820804ee9000528804808000ef0800595024199006258339c00160805deb0012a8806e27e2e40006080384704d84080c4,
  0x8027170f74e4801c08002cf04a40c80120800e1d0213c080509f27a000e2098e96b00000c815c18dadc00ce0803b890006e880220800745002a3c8008080153d001b1c805a08025ab00cd0080700803805000a20814a0806f4d00243c8350091ae57000014800a080983b00043880328e3b2c001842d124000401a66400720806c730004f88024176d90003c0800d8105c838807408001bb018a3080100821f530000f0807202c5a40068038794002a0801b47017c788066080094f00277c807e080002b0f04c080880800b1b012630801e309bdc000e0803a03003208801e08023a700caac803c0804dcf0002fc801014682c00443103b4004208003352fa77885a6081276d00056c822c0801fb5007b0c8020085c4e9000044800a022c80003cd153c8005608a6c8700004c803409391ef00003c80207b71bc00d2077030002808019a301adc0804e08003a108352c8036080036d6146e8801e08032cb001bb48044,
  0x83423500006c8012080017b0247508008080658d000c808046080010d0c8eec806c5c7a8c004208006559dcde880140874f410001108024031768001611a7bc005608009ef09313080ba01a6740088409fd400661005000200055900015008190c10000a081560845ecb0001fc80780808c5d001214819201e760004c080003b0614b8c0300edc18000608052bb002154807e0801ee30286e0800c028788001eb61504000804c4b400c608002e70098b080a051579000540803ebd00e23880420809af7006204800c080071f007e548018088118b000024801208008cb0240d8800c0800c257a52c0801a089298f000064800a05a258009008010932e615880c81c07a8047a0804fcf00eeac80581af484000c02987400360800209022620801a01a5f4009a08043a500472880260b97b0d00000480667377e000400254a000500800233d30a00805e52017c0014,
  0x8004c17c97b48036080241901a0f08058073920001e0c6ccc000c1d0d5400320800ad9071fa8801c3ad970005641e5ac00663b5448007c143640002402ff58002a3b52fc00c60800f53003a9880aa080102124bc9c805ed3cd880090360138002a14696400c20475d003a008007d3299430801202ea04009008012b326de34815807d9d4002802badc00741140dc0046080d2e3004ab88036081c8d900020480f00805e9f000894800c080041bd734e4808474966400140c31eb10000048096a80f68008a0800493048ae4803002270c000a08011d1106d1080200c3230006605261c012c12730404fc080018501e204816a08af200064080004305e218804a084c3a5000344801008005b3004b3c80360296e8003808000fb080010f00ff2900f420532000727ddef4001409b2cc000639dc78000a,
  0x80061101ca38801c080bc330004b080aa026b9c001e08000c5080033b03afc1001e1a854c00180815767000214804c0818d45000d5c803c069384003e0af2c8006608b18a1000074802427838c001e08acefb000028803a0dd19c0018080024b080059300a3bd000c08040db00090c804a08008bd00eaf8806046b868001c03a290000c158dd800c2dd5c24009a0801867001aa0825e08086e900df74803e08325610002088004081070f0016e08026080083f103f0c80700ebecc001a0341c00022080029500611480c6b03af0000208174550015c480040802ff500108c805c8909a40004320b1400b42000007b04d2cc01a08da0db000028812a0800359285d4480201e6f7c007008d4e3900006c803e1c49d80028080178d006c188008031468007e0801e250792ec80540834dbd00085487620800d21003c70803a031f74000808059bd00055c80060800577003440800608003b3263324803c,
  0x8053fb001794800e08004d5258760801c08017950380b880b6a6492c0012080016104ad08803c080eb3f003020802808037d50474f08012182034001a0800abd009aa880d808052a5005de880280800ffb0052f8805439441000680805623009f808046083b6cb000234810a0800ddb091b208472080028108003ad009b3500200807fb5000274803a045258003808061c90049888066ba6a1c00c07ef71c026e9635d000140800d03088118801c1750b000240801877001638801e0800b1100564c80b6080558501f72080724f4a14007e080065bb7db80801608007610097d480129986d00012080163d27636c803608002e3006a20807a64717c00220800463090dc88002070e04005808000b50b622c802044cb04000a08001150169e08002080312d036e5480827bef28008cc8c140002418a1a80054022a90076c080115f0013988012080085d0dc17c81340a5a540040080094d02f4e48032,
  0x801b5501ca908028047d00000820cc9000460906a0f00003c801e082d937000078803208038c500060480340812dd5001df48056083575b00029085980ba1800020087559500004080820802e1f001434801e071a00005608012af00496480602e3da400ae08056f303014882bc080c3bf0015c0802409726df000018801e080235100078c8012089f0ef0000188014080c3130002f0805a2d559c003c05e97c00ac1701540074251f0c00220a29c0001a08016af0019dc80160805a3b01f7a0800c378198002408000e908000f1023281003225d3fc002a9b8bf80076658e840026080071f0233f08046080078b0164ac802c02834c005808003d70677dc8068023aec00fa64948801346c97f0003a0f9bdc02ac081970f0001448042080067f0e9e808032080044f024f2c801c01e35400425db3a00062080163905a5cc83161a0d9000980f78400022,
  0x80468b000ae0803808f8069000050800c0818d9d000868804603719400326aaea80006081424300065c803608000e301fa3080a8080014b6ea82083ac080044f0092b8807208010a319371c801808001b70d932c8050affe8c005e08000950bf3b880b608002f901361c836475cc2400c0081374d00033c80260801d9f000c2880100800b3f023508800c084b6710001e0804e080022d02e4f480180ac01400260817f090000c8805a08028db001b94800c1d4bd4008e0803d0d001e60802c0804aed001348801608000e901746c80206b71fc00160800871042f30800ecf03c400d6c3d578013808202670004688104080028310ddb084e00804c4b0009d0823208001a327318c801a08272650000c8803cae772000b206641400540800445042864803866557c000c080201d07059480120a14b8002a08071ef000514801c03c9cc00063861300030080155f001530803c05cc2800122926ec0002,
  0x7833b8000c0800a7f0d27c080062bede4013003b67c0078d10e2c01460806fe9004258802a080021d08002a5008d05000a0810237000690803c08008f5019c088198080089b01c788808c080dac9000fd081a8080029500cba080080356b0003008008513eb010800602b5bc002418fc2c00188f782c0150080319f00125c810629ab40006c10aec8018e089d1b300002c81ce08007eb00d1b0800a5623a4003eb7d66000465cb4c400147bf914001208002e3021818800a085707f00003c801208002877a5b90800c34df28003e72adec0274080384104bec48228d9233c008c08001fd080022304de95004c4c4364001e01daa80032080010d080048101022d005207a85000a441475801a40844e8d000040829a080064d004574800430a1dc00060801615039be880480800071041688803c08012b300279080122de2a400300804ac3001adc80020800be915c2788004,
  0x804bad008ce08004125508001e0323c4005a0805b1f0002b8804e086701900003c80980808f23002e2480e8472c5c02120801b65001aa8802e08005c991d46c8020084ed7b0000d480fc0810a75000664853808003e544d66c802a08008ef0f17108074054e38000a08002f5039b94801e0372d8001e0800d8501fa4c800608011470119d0802408001191eb928806e058a5c00361e0a4000540c0a1800be05279400140cd6b39000004800608026270016e8803a5838cc00320720700010080074f0257d0801a069d6c00a808d1f690000448010080387d00a704829008084e30063bc8036b9e7c0004c06625802b8080d42f00052880c60219cc035488d0c4000208003470e6900800a037b9c0050062f14004e080166d0fc850801e098954001681589800500398d80006080026b0240ac8048846a0c001c01ff8c001e14e2a80020,
  0x8009f5009c84804a080050900acc0801e08162a9001294804609c07ad000018800c0800f530bd4e080d208000f10136a4806008007e100873c802a0800bf5001788805c0800ab50017908004090d3800142aff400022080241701113c807489906c01ba0803d850319208158386a7000a0080031d02ba10812601b3540114080214f003294806e638d2000060800e9b00bf548082022dd000481ea440007a0af68400f407dcac02480dbd9c008e032fe800863fe1ec005e080011b0800241055291004e08021b3003ffc802601cf280034080376100e6a0803c08a949500007881040801d95000e60800c06fc08002a1b928c004208b5b00120d4f750034036c63000a812a560001401cd98002208000c708001d3066b7d007408064430022e4802e08000e3034c508108080033d0800829006961001a07656400726dad680060121fe8003001b7a80024,
  0x1eb2800802ac9980034080044508005d500594100062fe9d4003613f6f8000694e4d4003ec461c0000a080184d03602480020800b9b0a0468804202999c006604fe9800220b991c0036080467f028038801808001cf0dbcd881142beab0017c044288002404f490000a080040956c01c811608038ff02767080520956ac001a0800239012bd8800408004c703c2108056080006d03d2d4819223b120002a60fdb400e2100001308000430fb38900e60fbcfc0054080a2d100ac24801c08001e7080063d012fb5001208010c9008c2880a808018f500b14881140801c33067a4081040801a6b0046a8813208030df007634801c08004cf00d7048146031e50005404bd8800040800a85022aa080065ee27c003e026ae8001e0976e40028b2b72c029c08096ef0004b482f2080137b3d6a1080aa35d7540006022030000c08096650043a8807803cb68003a,
  0x801b31050bbc805c02be34005427986c005a08008e905f0d8805e0833ffb0003b4809e080011b08001b70c3f51009a01fbcc01a00800463029eb4816c1afdcc01ca700ed000e408035c3001ce880360801529001ab4804c0803229009aec8068231b5c010e3011a800960387dc0004378cfc006e39d5f8007c080089b8f97f080120de7ec006e08aa70004608000350cc7a4802a0802a6502d93080a208971bd00011481080885d8f000024801424d64c007208003ad07d6f0840c08ea979000048814a08e0d4004a08007c913d39080160831edd00009c80304312d400560802903000b38808459cf90008e081c343000174800c08003ad01e08480860800233036b3081780814f39000660806e08024df01abfc803001be3c00e44e06ec000408000971015a480c608efbdf0000488044080006108000f10dc641008a0800cb97e964480480801b59091c6c805808003cb8c217c80e00802c3501cc9c8442,
  0x80383500e898803832d1e8001006a9c8000c0801db7007c20807e08030d10005ac806608b3f8003c66ed60006e0801ecb0f8584813e5c3f6804d40800d011d41a0806a08009e3c9c87c801e084bcaf0000f08078080010d4642e08050081ee090017c0828e27a354001e08000e911292880107a0b98001e0803095000f3c801e080003b04cd1080300800e59044b508014b54858004cc16c500062080baaf00082c802e15f2d00002080040f0047548034080009508001f31dec45000c08139870002c4807208002e702c238800608026d5007e3c80540a2f0c0006371ad8003808003d755f898801808013270026188040080003d0800107801ac900d808009efa2caf883ce0800419006c6480dc081b01f0009e483b05b4f2c000a08058030005d0803e08007130130ac804204321000460800511213aa4803c05330400ae04e7b0008c79f61800406194e8006e0a624c000a436cf80036,
  0x8000b393e3c48224927b54014408089fb00077c80280252e400620804c8d001ea08072080b11d0006bc807e08005f310acc0800c08006c500d238808a080236b0010cc8048080e567001b04801c0802c5700396c8002279998004608006df37e4ec801e1456800060188dc000200847b6100028080962703bc002a021100001002eb60002408118ed003f18801a28517c0022080028d0294608036080026577369480203ad3ec00963b80a8007c0802b3301b87081320d9bfc002a60bd18054e123f7c00b208f7a8019408011d1059090803401ab3800060cecac005445b91c000808223af0000c480a81e4d6c000c0804f8100784480308c909c00340805afd000ccc800c06dbe4004a080d4830004a8802a08027a701d3e48028019f14005a08004a90b24d0800829e400002a7e9cbc00281a8f7400140800e872016ec8076,
  0x8443f50000a8806002d318002401d4000030131b20002008002b3597920823408023630216c880045fe2f0001e021e4c007808064090103a4800c0481440036025d40001e2a500400064bf1f8001423b070007c23233800180801855043bd88012081ec7300083480ea0800061080008334047100eaa813ec011c04eb54031202df8000de0813bb300058c80e408250870000c480ba080018d014a68807c08018c10029108042311d9c00121573080002080a3a90029b4805e14f0e800422476140008080189d000d6c800a080006703fa80801e080010101209c8008080016f1439bc807008e81d700006c806c08045af00d0d480126df8d800320ec5ac0006080577d010918804e0ceca400d202e8c800c4080049dda2f2080240800bfb35fbc8801208ae66d000024801a0800b9920a280844808d7ad1000030809608034a5037a3480065fb248005a,
  0x2af060013a080125301261480120800d69005a2887505c4148019808002598c7b988022080220900c78c80420802c170924f0801e1e3c3c00960807e67001068802601c4840004089116b0000fc801a08004690d7c00801008000250f00608006080006b3234e4800808002b302e26480041b4134003892605400400802c3902580c803e4c451001aa08092a100026c802ac12a48001008001c1304f38803c080031d0905d0803604cc2c003c080ba53000dec804819db5c00541919f4002408006851891d48014080ece9002a4c801c77ff7c0012bafa68000231adac00163fac3800182ff44800960801bef014694808c0800dd30016248004080a9eb00375c8704080049300650c804c080013701d28c801408183a90002fc801e08144670002c8808a080ff9d00011c805a065cb000068e6e64001e1448d8001008001cd918708803c0bf010001472a5b800d0,
  0x800a7f9c78b4803608035d5046458801e24a0440032080060d206fd8803408008ef116a6080240800c890017e8804ec35d5401e208001eb080028307c629020a02b90c001031bc9c005062e91c004c0800bb747763c8008082123f000874801e0800b6f01f9c08010077fa0005689aadc00760805bfd02467880063a0e0c001808001eb022224800c19c16400741b407c008e08038470009f080560861fa900002c811a47621001ae0800ef94a048482880802ba5000c3c803e080146f35e558806408001c1033ae08030080071f00a5c08006080042d4bfb6480c60ba2b800a808000f1080033b08e879000e0801df500223c803608005db00bb1081120805c7702468480b0080a7ab001e4c80042c0c340002574c400090a166e00022418914001a0805149000b98805aa3a04400661e8408001c080b051004d10800e08cef2f00002c802a0ad6800090025220008e02100c0012,
  0x800ac10798bc802a0800b2d01838083f0080098f005b608022080554f0107c48014080179b00201480160c0f48003208115570026ec800606b4b8001c0801ba7031aa0806e081c463000194808e19f2a8001408092ad00d84080ee0aaacc007a080005302dcd0803c080016103a6d880220833c9500006c807408005991dd97c801c0800a850092ac802c07c864003403d9d400ae08003970db2e88006080025f2088e480300806d2b003474800c1457ac007e080335b04ada8821e0857bc02aa08040a9007ba881022b031401283f29e4001e0ceee800d2080297500154c804011e80c0002155dd000f4031cc8003e6d6eec005a0704680004080410b007b90800608000a7080025103ad7d00c20817e3700020080242f50a8001e08006a10798ec8016145e9000060591cc0060084630d00027c80180a77cc0036080010f080011b43cff9021802bad802fe3a4cac0054,
  0xb5a480198087ed4b00005880244a7e30003424eb680110028c2800244432600004081a35d00088880623985b400341fcf4400020802b8d000bd88028125ec8001402d1d00040b43f30003c08018d7081528800c08000e50187e0802c0800bc3004a9880760800ddb0042fc8038568ba402701e9a340060080017f00ab1c80a008007cf00be5c800618780000428e86cc00360804f2500045080a8080ae050002408486079b6c0186029ec8003c08003df004470800c08011a12ba8988020080037700ac4880942ccbb0003808000f1050240800c0804109050ed8805e0ecdfc0050080a28b001e2c801e080081508d9708022080037103e2a4800208018850a5ed88054080018d029a2080605e07e0004608010a50ba48c80e401b17400c808068b100747480e204d9580092933a64001c04548c0014080014b144b9c8024081c4ab000cac80cc,
  0x8103f900366083ae080f93b0002f4800c0811fff00471c801209ffed30000188060077b9800a4080085f007d80802e35004c005a061b9000a2080136d00e0c4800e030190001e08d7a4f000044803609f518005a01c3fc0022083cbd50001b08038080725500020080a6080040f377bec828e0808dd300f0a8807408008a5006670801202626c00480c456400125f62b800b401d45001ec029828035a01d494001e080b5ed000998804c08005150269108002099503d000014800c0de31c004808004fd0058c4802e04d7d8002a086b4400120800d21378cf0801e02a9cc0018187344006008011c5013a4c804a0800b030098b080183391a000a20803f650044d4807c161574004408090c500055c800a4478b8002008003590090288076080260510dbec824c08011f500279c80960801b730f81d881a6022a5400a008158c3000174819a21f9b80138,
  0xe0c2c02e6337bf0008a1176b4020c0817627002654809a06a9b0005a1b3dec00060800dfd006b1080260800bcf00e9148006080293f002bb8805e0f6ec4001a0800c8901cdc88064080044f040fe0800e0803b39002f9c8012080204d0217a080220801b550032c480440a1c140012080118325021080340801345009228804e08031db00210c8080080808f0004fc803c0800a6f034a5480cc190a6c00f60254b000d6036e94000c08013bb0045e480120806887000828802408001d308002ab0261c10074080023300c93886b41a3fb0002231c1c40050088a0c002eb85ab0005c2d22b8006408000f1080026901113100328462ec0088083fc830001748018052b240030108b64002a0831d800606a120800c0c2a94800140221f000300800cb5001d908016c570240032080021d2adf00800c02610800887523b8003e0800017268aa4829e,
  0x9cf8b4000a1efc480032a61fd4003608000c1080068302c1f900de08001df09f4fc808202c53800e008002dd02f21880f6443cfc00640800ceb00120c80180568d40086af74e800526630b400720800611094da08006080a099000f3c808401c1ac003802aeec000c08003a95df64c80220803e1d006b40801a080044900e074804e0f8fb000600809c7f0003d081bc0800985216e38847a080b53f00089c804c6710c4004a0804d510363c8802e02db040014887b240016477438000c08001150f9450800e0803f5f05650c808e0df728000c0800989055800808a1afcac00c229dcf80006092eb400460800b1b550d70802604e9ec007008000e913527c802a08004551520d0806608a40c3000024803608012b5007158802a08002ab86c25c803c0800377397b3c8012080032b0b9568803c0803e410242d080140808bd50017c88036080321d003d6481c0080223907ad3c8140,
  0x5984801360816505000144800607ce3000240838d2f000198802cab2b90002e08133d900017480aa08004bd305780824a05337c014c080023b120404803a08001bb0324608012080486d01d304801a0802e39002998801c080017508002d7014fd1001e080bc1d006d5c805a08084a90006608030080100308bb008014080006107f558804609b7e40110080052f0652c48372415ee8004608207d100054c807e01af400098082b14b00007080101143f0003c4f55e8003217a2840028080206501530c803808039a7012d3c807e0801d6301682881a208194690017dc801808015bb0ebefc810a023b7000280800f4f178800801a055684002808025cf0581f4806e24292000287d8230003808024d910022080221ca4b400960800b3f027450802c0800ed12f07c880426bcaa400d2080296f0068f080d60800115080028709e81503fc08012b90097d4800e0cc55000a0080030105c370801401fa080066,
  0x8019990109bc82640802ccb00b3c4825208000a705cca08024784d5800620805d310286248040c37644000c0800a93af10c4800e2af86000480800c8305a5508090115a900024080f04f001dd8803008025430708e880a2139f34013e0478b8000c01e5500036080006b080018d0290b500180313540004080fc01000d44800204cf88001c109530003808008414b51a0809a085965d000084801a03fc8800700808ef7005118808c08010a300208082520818ee90000ac84aa08000a30aac38800c44e7b0003a0805c29006bac802403acbc004208005f30800815003571000208007551b43648046080022d15e5e08012287e2c001e080004f1b9cc0800c8e95d80038a749980028080004908000b519c3f9002a11f9f4003c08005d5003444802a03b118008a08005bf034bfc8008080063d3c79dc804608359b9000138802c0803c6501934080c622f36c02e80bd3c37000004800a0c44700044,
  0x2c70fc00240696cc001e52a76000987351d00042080ef6b00121480040879b4005a081027900117080240800ceb0df42880744d38000082070a7c03d20da44800320808405001894801608000df01ccf8800e0801afb003eec805476a31400060801fe1002c08804008d55800300803c6b039648802a08009550327cc80a80372e4005a08009e31a61c080480800dc90023d0800824bda00046080059301c6ec832007bd54010e08298801240800f5301f7d08002185f44004208007270b55b880280802fb3000618802c23b0c001980800bc30c0fb0803a085231f0000b4805c0802cb300059c801c7b73d4002085f70c001202f288005e68fb74001239eda8006c0821487000a5080080800685004700803c17406800a00807b4f00487880320d43540034814764005a08000a708001673e98390026da09b400400800805186da482b8,
  0x6ecc000d0a918200020087ca69000020802e080d5f50020dc8006b192b8003208016150071e4804c080729b001e3c80320801a031b38988028bb8d98005408002e300f120800e0801ab10eb31c804208000a708b580804608044170010bc82061fe6280010312e58010408011a537f9c082aa019e2400b6088273900010082680530d0008408000890800355062fe900369ac1340012340548009801c23800300bc03800a0097af59000018803008019c71b334880020813e8f003cf4802408001cdc912ac806008009a34f3fb4805e72bca0006e080edf50015ac8006081b679001c28801808c85b1000058802e08007eb0020f4801e0771300054080385f029f8880d42229a0013e08085cd006ca480c0080042512956c823411e6ac0046080062b0118b080121e3c2402f40800a3119d9f481a60800101047158800c035b40001e258674002803c3b40012080009708000ef1023910036,
  0x800c5b0177608056080003537ddf48052080033b3d2b7080fc03643800ce08045050007e4823208027af0db348831e080050300c86480440801843134a94804846387c001e080049d0b53888048069e680012048f4400760800dc7003a3880900804bf1000318808a080062b00a5b4803e034ce8001c080003512c000804adc7cbc0030046d9c00480808d79000484806c08038e100047c801008009c70d2b4c80321e8420001008000f10800115383701001e127164001808071150003cc80541349dc009279a87802b2086463900007480a20800239137720803a772d7c007416e814005e080006d080051702dee9003602f6f4004808057e500126c81940801223000c5c82fa12f89000ee0b59bc00b08895c400040800161080019107d4e50006080009520952080320540a40028080138b00b9ac8044080041900dd44801c081c30f0001a4801e5c3cd0004e0800107024b4c802a097e000020,
  0x81581d0000d0824008399af000590802e08000df270b34803201db100028158be0002408005770f142880aa08056830002e4818a08028ed002610804408005934e96088052a002b4001808000490a56b480666188e800a40800071034cc080404d604000062da56c00140d340c001004608c000c51b004000c0ce37c002c09e7ac00160800287088f6880260803fd30083fc802a0800463004b288018a73b78009c0800871231c708064cd1478000e08012cd045364801e0800b6f006fd08438075b60043261e37c00160d37700020026db0010e043cb4003a08004c1009240800c080136700c1f880060d1544000634fb300024080bbb1000bb8801e08002e70b6f1c80485cac6c00020403b800040801d63000810800c2e4a78001408029750b60308004aef468003c0868c6900003080542dacc8000e2c9e640106,
  0x801a6b15737c81f20803ab70129e084f20c841830000048004080b0e900510c800614ce9800060801e070010a480f02b08cc00c00814f45000bdc80326d6b580046082b9310005c480140407fc002ecc3ac8001483c560002a08005a70060a48054080044502758c801c080142f1ffbfc808a0800905018df880c001d3e8034a0809feb0003dc80540801eef0010248052080877f00e8f880145efab0003c01a4c8000a0802b6f002364803c080024b00837c801402ffbc009608003e5042928c12001b57802d43d6e3000ba086616d000024802a75ac3800543151e0003c081fd5f0006a88008080042500aef8805a0800cfb001ae48058080025106ed84800e0499880046093e1c0044126bbc002404a66c002403e36c007603b748000c087e1d3000030801a2f77540058080134900cda48098080008b080010f0a71d5048a080024b00acc8800c082b6db0004508080,
  0x9610ec007e0800d4f02c3e881da2d79bc01a0080a59d001a3c818001dc2400340b4c6c0066ad8740001405ab3800dc08045bb028c20818802b45000c408000c70235c880200800e1d049f58801e080560f000a84801001c13401b80248bc00541a9d940042080139f000ef0803408001b71a092880300800755004968801801ff380042c0d05c013a02e2a00550080085d296100803e08642a9000094803a0830a2b000330800608f173300006c8014080862f001a448004080002b080011505fc05000c080040f00450c803c08002a101c56c81a01a903c00301405940130080009573584c8062080006d039f80800a08000adc7b0b48032080049304d008802a0803167000d7c80420802fcf0019d0802a080005947c9bc80f4080059942360c8032b78b10001c0803bc3000dc8801208007eb08dfcc804808d702f000024808a08014d5003390800803b08000645812c8003808001bb14cf388042,
  0x25d5d00012064574003a023d480066080204700219c8020092f0af00001c80060885400078080043f774bb08030080dcd3000c1080180807e43010640800c0804b77009db8801c080f0bb004ad0800c0229680092080fd401260803e090008a881326801dc0288c5075c03240808803001574800c0801645019d3c804602aee8002c0503f000a0a86090003e15ac34017a080548f01d2008006080d49300142c801c9579e40048080244d007254803608004a345b040803c0503b80020080011b023258805e0859b2500027c808a183c18001e026b44001a0a16780042023e54000a08000ad041d30801e080358f00b4fc805a534fc0001e1e8cf400b0080022308003fd00ff65002808010c9003e1c81c2078ff00026ae8204000605d298007c0800af155c380800c08015290034f8802a08003df0fdecc801a072620001e3c757400a0,
  0x80561700d150804c080bfa10020e88038226438016008b01e30000188492080782b00c5c4802a08020ab00a710800e0346dc00ea55d5a000340edca800060802267074d9c8002080229f03aa1880420802c93013a5c8034bd22d40002aba8e8002a08028f700ddb48076092da8010a0bc7a4005e08021c10067f880a8b04ac8005c1c0760004e03271c00282dec04002634b53800f40800167080038f01da01002a0da76c00243a3a7c006222d7e0002429e958002408077810002308028d742400002997dbc004247d058003408141550002d0800e0c085c001811be6400605f09b4004c080041b0830f4801208000a308000c52e2b290438623e9803c601b7d4008a8925480026080013306f8ec806c084a48300029c8010080067f0b98bc807e4775e80008080092b009b9880044a40600042d821840056,
  0x8008210057e0801808057a9004a50803c0812b990005f881fe059d7c0322080149900bdd8802a08028c102c2d4809603c678001aac381400100397d4000846ea0c003008003590252c4800c03602c00423135c800240802ccf000b30802209bd9c0020080a4f300e524800c08007bb016eac8016080940900457880188ad848004204938c010a0800071868300802203498c00b068513c02f808049d301278c80c6d48b6002280803067000a50833c0c6858005c19d7a0004e04384c00067db198002203fe34000608002d7080038b009ac9000886cb1800240fbf30000c1557e8001e01c5d400283121bc0026061820005e32d95400020800cb91924a080360801ab9034f7c801802e8dc008a0c3cd0001c02e72800182f95f800560801ff3000a348036080545300ab1081420800119080044501356d01ee,
  0x27df2c00d206a758005a01c824000828a80c00180801a510066dc80240801c8d006e1480120804bf7012da8807c0804d59001cb0802a09f804001a4e1ee8003c08000c1457a90805a6a3204004e0606a00186aacf8c00ba062720013c2ce818006808039af03b8888046081f1410001ec81f408027ef03b5dc808a0828ae7000130804c08043b5027f788336080013d0800509011e2d005a08010af008598803058c128003c08002e702b500801801a73000300800d550a7850804a4257bc00541199fc009607635800280800f31022698800e08002ef02347c802a0800bfb001378808a084209d00004c801e080035f009878806c3822a0002a0c25b40042080028700dd4880fa47d03c025808080950033e48042096a200044080467f00e068801208d0a4700008c801e08005150363f88004080ae9d00045080380d37c000661d29940016a4b1880014,
  0x2a1928016c08002ef006e4080021315dc002ac9da68007822f05801b4080271700a890803cbc01a8001a08002813650848012047140002425eb98002a08007dbd7cd14801c0809b35007b548024068eec00140dda3400720800b1102fc1880e20800c831e2f7c809c08013430d32fc8018080064d01f50c801a0806e3b0031d880122a7db400160801ff3083568804a08049b5000754810c080026900defc805008d77e300002c81320800e2111a298830408002bd108e7081fe0870fb500003c819208016d9004590806e17f82400120803f0b000550801e081e07f000b5480a0080422f000c6c80321fde7000480800aed004820802a53698c00a004434c004e0804d95000b10803e0887e0f00002c80040801ce100c02480200803a670006f480a84a08ac00e808002cf00d6ec81c43dc3e4000a0804eaf0003f0802a082c74008a6acb78003c02979001ce4bdd9400e4,
  0xa1e6c0002408225770014c880b408013c30abe50803612b35c004c0809b9300030c80180b29d40030080013702dedc80420804d1b01a358801e0829d7700087c80560801eef0c70f081c012d7d0025408019b5075248802808148ff000108803e07f60c002808000b308000dfb28055000e14e390007c831e5801380cf0a8002a1cbd7400081889cc00700805f7700048c8138080b303000f6c822202b110008a0802cff00195c800c08001f70094d480a408020b1035ca480305ea1040006080092f71c57080b408014e7002018806408006d3004140802a08e0d0100003c805c083d82b00023c807014e62c0008048c6400240800cb5185264800cb747ec0046081fce7000078811a080008b15362483b408001c100b34c800e085d2650001a080180800b7b001d3080ba77523400100801d210130ec8080088fd3500001c8004107cf400780a7be8b00000c8056080006105e98880ae07eddc00a2,
  0x5f21c024c0800151080016f1ada7d013816c31c003a0819a0b000378801e080edc5000144801a75f298004c0800199540c9080a4085c05f000128800a7bdf8c006c08b6d4001e190a40005a3abbc400380802285064c34802e0800b0300cb408042080696b0010a48030080c56f00177c801a0832dd10000988046081d00f00042c800e04b100001808002ab7bd97080120804417001d748004cf94d400d80b5d4c0012056550001e080577700320480fc08008cb07029c80ae08133810006c0801401fca801003eb09801ce07163401380a3c74001408c954005e48d008006808386c50005d880b408022ed000ad081b40b9b08026c080323500319080a627bc3400140801867001024801c087ca99000024801a0802b55098590802a0802c77011224802808003e501cf5c809e080036d004af08192a90a7401a404e3a4002817109c00de08004b10043c8805c,
  0x81802b00164081480548d000e001efd000dc08000c708003f501654900120813537000114802a23f0400044080016f1cea48800c0d21a000a60801ee30017ac8032080156700f37080400f8a9000060807b35004254804e093e880056080032900ced4801c4a100c00d8080035b020b44800c080535d000564802608003fb0800623003951001e4e304400d2a2b59001d808003a90560408098080a759006a3082a603acdc00820800aab48f6c0809808018eb0b1d9081680807a5700524080840806e89001058801808225530001d880529a81d4000e090b08000408008f50761408006080135705c3f480e415f714001e081b08b000630809e08006fb06aff4805a080006d02954080ac13543800120800623003c3c800c08004c1daa0548060047eec0036080038bda3e808098034270000408006b90144488038b1afd8010c0801e1707b540805008082b100062080a60801faf008cac802c90f1cc04a4,
  0x80236b007be0800a74361c000e080025900e9308060080085108cdb08028859c2000620800101b9afec80120d2c08001c03d5c000980800d3f14f0f080ae0802da1000b3c84d2089e8fd0000308042080045500f87c806c01eedc001e080090701d7d8807469a3f000787edde000061416c4004c2c2194000807d6fc005a0801d2304bd5880840809247000550802810000251bf120801e353874021e0e7a88012a080551b000474807808007270024cc80145e4ad40078080058f2d9de4801e0a68b000de08000a70b7f8c806408006fb075ce4801e0815511000150803c1e3be800503bca280042789124000a08008230092a08060d723e0004e504ef4000208057ef000380808a080103900872c800c4c760c007e080006d1de5988016080287500228c808a08174eb0007f8815e081d06b000f1481a20800029b0b3f880e07266080280080039700ba78808c,
  0x8003fb1289d0803626673c0164088a6e500010c802406dde4000c1e9afc0088097e2400de0805fd5002c10801808353a500066080e6080c1db008254828622d32800e003e7e801a2080158300165c80060943ee7000018800ebbbe0c006009c7cc00a2080062f00377880220800649070c8c80120801d7505595080c835636001203d6120008a1a8c840066106d0000342ad818000c080017f0800233082981005a081ba0f00011480261c61800160080011b07a3408044083a18f000218803429f25001940823cf50001d8800a34a0f4004a2f900000a2087f65100002c8006081e84b0007d080780265c000fa13a4fc00e40806b57000354820c080029300c1dc8160d573a4006c66c834010e4ed99800560801bd109bb6480100805aef009aa4803802128c00a208127bb0039688262192da401380800cb30149348026080279b003f08800c,
  0x8044fb003aa480060802a55000ed080380393a000660858c0900013c800a100018507758080f2080286102ad9480b4239b4c0006080b989004858802208001378909c4803608032ed0008888014080644f000430806a0808ba300078c811408310c70005648066ccded8010212c7bc0084085be4004808001c9b5d814801a89b2280036037f34042008c2f35000014801e2106100022080248500d074809e08004eb004e5080069429040016045858006e092d967000014801205e658000a01f974008402a684035044b0e4001e126b60002a03eecc00120801003034928807043d4d8007201a97c0038080061f9411648124080013d3a3164804820550c000608011c501f3b0803c066fa80032050b04000405646c008a06b268001408007db009c1080160471fc0030080bc99000d8c80fc59871c001806a74c0006,
  0x5745fc005c0801b83005c5c80d808213cb0001048288086c04f000164827a207db001e204b2a4004e08040b7025070804c080014b54fe28800c08000892c4c0080660800d8101cb54804e08113bd00016881ecba1140001e46cc2c004808005ad00fe1c8026722858002e09b904003e0804b6d00cad080460804e53000384807808c2d0500003c80a408000b3219a04801e08282e500017080420801e950811b4800c1f3c240078084f92100037480b402548c01420800b8d2960e8822a03341c00223c09c00020029f8000060801087001cac804808151c30001348010080050b0821ac807a080045d025fd0802a0297ec0370055dc4003e08000f101f060809c08003a1004f88803408001d300dc80803e09ce24000408058d3001134801e5be6c0002aa6bef4000c08327d700051c806c0800083080055101f20d006e3cf0a0007208032b300230c80400800cf100135c83026b93f801ae,
  0x9f774000c080669b0003fc804a0667e800180a9348000a08000c504569c806e080065b1647f882f8024df800360800e870042e4801a081f69d000098802e0605340018613a7c006803b4a400780813c69001544809620ea20001605a9fc003c41468400240517d40012080078d0023d0802404da780062a2776c00580807b0100155480140803af300382c8028081147100486c8008080094385c90c81000a60d0b00000c811c55163c038a23c8c00360080157f005300813c12604800ba080059506c0848008080ce2100154c80280e115c003608090df001ed8805a02328c001a08037ab005ce08016031b3c00b4c99474000208071210007b88048080fa0d001228801c09ed000002a2afac001c1e860400120800ffb1cb06080141074f80030080dda100056880400803b23042a9880380801f49000d28808e036dbc0048,
  0x80fc79000a8c822a0745a80046081abcf00027c808608002a10093e0800c080346900fc08801e0800f670310c4800c08002d706f4e4802408008bf00524c80404487dc006c90881400300c4b3c0002606fd000b8766200006e080ab5b001ba48114080370302892481bc01c0b4009a12ed30004a07d2540070080bcf3007a6480120d71d800c608021f10dd52c80c008163d90003548032080144d1fccb880f03f866800e20808d230014ac813215a140016e08000c71b9a2c80300d67ac003208003d7080050b00f5e10018081cafb0000b0813608000b501e51c80bc05b43c00220409c8002c2da7500066080738d00058c81a407e874025001ca9400740fb68c002a15b300000a066c2400bcddd404003c20df1c001008023f900258c8054,
]

theorem S0 : RSFrame.seg 52999896000000 52999896997354 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110410044540455514545140510505114105514141051414514554511144155145045555145151145145155555555145555555555545555515551555555555555555545155554555555555155555555555555555555555555545555555515555555555555555555545555555555545155555555555545555555555555555555155555115555555555555555555555555555555155555555545545555555555555555555555555545555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999895991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52999896000000 52999897000000 52999896997354 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110410044540455514545140510505114105514141051414514554511144155145045555145151145145155555555145555555555545555515551555555555555555545155554555555555155555555555555555555555555545555555515555555555555555555545555555555545155555555555545555555555555555555155555115555555555555555555555555555555155555555545545555555555555555555555555545555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999896 * 1000000 ≤ n → n < 52999897 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999896000000 52999895991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999896 <= b) (hhi : b < 52999897) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999896 52999897 RSData.cov b hb hlo hhi
