-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999689
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:17.229331+00:00
-- url     : https://prove2.me/submissions/491b1e5c-e872-4233-b004-fa81dec3c2cf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999689. Every even n in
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
  0x80050300d1d4800a01b84000180ac7d0000e023d64006a0804541007920800e0878455000194813c686acc00360895fe900006080121a7d2c00300a82c4006808168dd0001ac81060270c0003097686006de08010910921e4801e0413e800025cad9c002a03b630000a08002770f612c800601f770004a080636d001094801e02b3600006080563f0006a4800c080c013001814800c20be2c00a80b24d4005208001cd0463b080140800199177a88804c0800eed0011d08018080302900120080125a4bcc004808314770002ac801a036f38006608000ad080028d05011d003a0c019800200809d010010888024081842b00031080b40801e2b0069b8801e080132d000d3c805208010e74ddbb880020800ffd127c54805a01d270004654d2cc008c281dd4002a112958003681b0bc000677002000100800dcd0012c08078ae7590162c,
  0x1c624002869b694001e08002dd0540d8801e08005bf3dfdc4810e08025cf02940080260800e87005374846e080540d035948800c080fa510005c08064080118d01f75880ba559e8400620805873008b4080d21acb5402700800ed101801c80061cf670004008250eb000450800808000b508003d7015d61007005d9c00030060ae0000e0815d25001cf48010072894002a3aa5b0001a08163750000ac804c0a7b1eb00000c804e0800923005ad8803859f378008e080006d085d0480c6451e9000200800eb10ccb50801c080b08700b3e8802a08000bf080041b03de3d001815eb5c0062d0d1100010a542f002b8081f0002ae1b5e04012452f02c00bc387afc000a0800a974892708066082ef0300045c80b6080155f0058d8801e233794012c080011506cde4818c080b5a30020e4801202e958007c084c23d0000308006080f661001aac800e4023c800061a6b1c0024,
  0x319470007213bc54002404cecc0018082a76300060c80260800097019208802a1438ac00060801127000ec880fc08bb6210000508046080035905399480660802a5f010f98803c080017b18d4a0807e080080f7bb85c80cc080081547c754806e0800cb50076f0816608001eb02ecd4800e0800c110015c8802208036ad0284ac800c1c785c0068078b0c00420804aef001978821a080260b006aec80060801837029268802601ebfc006a08006470040f8802a080092f20f5bc846a0800641002ad081740a6c78006a36e664000208009a300c2b0800408f57e50000488050080005308cf18800a080135720202c80320802275001150800a08003ad9fd8cc80d804338c006209336801aac0644c004034c9a4000e20345800420250dc0162080bb6100281080be0219cc001e16e91800440804a030153108048087520002e0800ce30538d4800614551800740800d2d0281908096,
  0x800e8f154638801276749c006c080a2130010148054082cce3000054801e080018d07a0b880dadc3174010208007bb74ce6081540e158803ea38465400aa031f100058a0dd60005a0803cdf000f84802c081539b001b74800a0800e5900330080660800097026b2c801802829c005c080c019000424805e515c10006c0800d79001c08800808649f3000028800c4e9190000c7fd6f80004097710000c0dc1b800080833593000088805e08000950395dc812e0800c89810190829401dc080028271db8003802bd180004080157f088440801ac1323400120806317000518802808022870154f8807879978800200800355080045d004c1904aa0800647d8f6348040083d9210000fc8066080004708003f50897d901040440c0000c103a98007008010f3131d78801e1cf6d4005a080002b07f1588014400a90001e0802a55002e348010160a1c000c0800d87004f2c8006,
  0x1a740007c08008150044b8801e0804f91002a9c8024080056512587481080b475c011cacf36c001208b808000a080198100486c8018c2edac001a039ee0000401b708003692d534000e0800407559730804e0805107018394800a080440b006360801e3b85e4003608040670004088012080052700ec4c802a0800011080016123100100742e227800a2086d35700005c80100803a5b02beb481c8080011508002a1022add018e08002690262e883ae0800119080047f02656d001c0800161083de4804e1cad18000c0333c000600802773002a00800e080335b006a34801203fac0000a50baf4003608020890077408056080003b63fc7c822802a6dc00f60805bfd0184b8801808007c3003d58800a08018850084548030080004908000e90c27cd0054d82cf400e0023a1c001e111230005401a6d8007085cf98000e08075fb00200c804c082760100027c803208194a70010308006080008302bbec8016,
  0x82ec2d00024c80180800a490b0bec80384cd02c002e0803a790128a0809c324fd8004408010f31f9ea080ca080009d080033b019b55004404f29400240800833012acc804e1a1860009442a9c8007a0804be900136481420801c0000803be3002ee63be840006057658000c08121c10007d0800c440918006c0801d87015a4080461254e400c80800139140e9c807008040f9007efc801208001af080068500ae6100a40833c800300802653000ba8802ac54dcc00ae0800a6304a97881120804c7f00153c801a041470006419e168000c0800d030a389080501be1d0005a1000049a453e4814a080624b001298802808098410019c8803c0801aa718d9e0800c08606eb0000a8805608071150043c481da08001b101be788138080006762957881800801e95002e788010089571100001880303b0c5802f011bbb800a8080a7ed002b88803a080170902c22c800c0808c5d0008dc8012080080f005b68802c,
  0x80a3e700016c80460854b990001f8808c03bc60007c01d02800660802c2f03c384829c0801ec100730c802e081352b000b88829408000df072c608230080443f000980807e0815e51000104802208039950020408008b29e70003a086602f00003c801407b3f400366ae9e800100227b8002c01b5f000363a31140004c16ddc00a2080561502617880e60ba91c0226193da000ae2e6c1400fe0800377008d888028047778004e0418d4000804dc5c0022084364f0000d880fcb30fd0007405b56800545177c0000a04890c00620800de705102880280803a03000918806006c018005008030ef0098688066083e35300035c80d21f9c5801ae08033cb0035ac80c80467e4006408023b101523480b60cedb800a208025f7000ae4822622ac5802e80ffb580018087ed4b0000a8801e54e184001a08ff380046,
  0x5fde7400240791140022819f1800200800337152e18809a0a08cc004a0f6e8002280801297002c50815c080283f00fd2881c868ddb800640800a99003ba0802a9219cc00540804a23001f5c819495b4cc000c0801aff0056cc8046839c58006c2e878000380800e0942dbd0807c085e9450000d8805c615da0004008007b500fc6080bc0811bdf0014988016080186700291c80143aa234000a0802635095a0080a80800d0004408007bb002af88046080006708001010afbcd003007f76400867897100076520fbc00480e324403140d314401620b01b8018408af9310000c080120459fc00900800b9b0178ec8026d24e50005a0481e402a608da149000050803a0809e4700c72c80200803d9700896c800a080078b0109c8803c08055070004b08044273268001008054610005588036081d575000774802c0286b40052080032b1d62e0806e,
  0x80074f00db40800a08058d30080dc807408010fd057b5c803c3f37fc000457282c00600816dc5001194800c79f16400c608005bf87ee2080e4080d1d7000228805c036ce0002a080b5af001fc480f608006cd225e60811e080108709039c800811f97400a20989d75000010811e082529b00047480a4082115700055c8036080120d125f608048080049ddc807080340922c800300eb66800aaaa530c001c08017ff001e5480420801dc50be5a880740800515002e908130100009711fd90804483aa7800460a0494001e080009d08003ad091da10026b933cc001c9dae5c00480804c73001eb4861a81417800340800a930015f08008027ee0006408010af002b0880140828acb000290800688a22400160a0578000805e20800c40806a690022e0803c080035b20428880a8085cf51000108801e3d8b0400260824b6b000230800c0800abd00b8b880121ce9a40064080c3b5000294805c,
  0x8001cd0e8594802808017d51c2564800e08013570013a0804608004bd003e7c80380a909c008e081d93f000d0880243cedc0000c1dbc0800020802bf902f41c80100800bb7006f848050080083f011984801e08282970001888010052a2800560800a3d00364c8030080041b11a4e4806acfff4802840802c410148a080344567f8000c0801e95028c2086c0080033b0b14e080720802bf302fbbc8008034dcc001e077e30000c085651f000038801c081a1070002a0802608010af008444800a08000e901b6c0801208016690009fc802c0807861000724802a03a3f0001e0800ae5004ff480460801181010f08804a0800989712174807c187fec00440709f4006603e6f8011e080163d000e0482a20837c3900005880c40e5140010a2ccb5400361dedc00066c765dc0028697d64008403506402000b5cf4029a08487090002a8801c08009ad00ecd08036080548f0005348002,
  0x8264050004f0805e3100bc00140812d5100031480643229ec000608170ab00079881040801faf081f50800a08003b300423c80320801b470096e8800602ad6c00c441742c0104080063d00c9f483062432b0001c4701780012097eb400720801f8501da90801acc275c00720801e4d04b7188028080a6ab000858807e080025900c51c8096028320010203f5c400ae080a061002280803808029ed008450800c260138006c0ee2e00066080135d02cfec80640800025105d748020080017b3f4a54806c08007e1cbfe1c80700bd99c0032308050064026b5f0003808004e100e440805e08080f5001134801408033ad045694808a0806e77000208803c080e1430043d08012080043f0040cc800a08000b308001911efeb9000661428c000803271400822e5a980080873e08001c0c30c0003808040610044308004080babf000228805c080007192b2b0803408009350033d8818e,
  0x9704c01b00b8b4a100000483c61000061080008304a30900702861b8000808002c5011a58804608014d5013efc800e0ee0d0001c0800377058a58802408008e1a41270803808004cd080055d003b01004c0c62280084080169f22d6a0801a0804285018e3c8028083e7cb0000e48024019f2c0042081886b0002d0806208137b900295c803608000fb0709a081720985d5f0000248066080431f012ff0812204244c01aa0800419003b38807008236a7000768800c08034c900462080060210fc00440814ed50000c4801e08012410051108042039a84055e0808eab0027d0802a087eb2900008c80340f79ec0042080014b0f3ab0800c09c4c80030a1200801380fdae80014080035508007450058c100040800259076f388014049ff00010021930000e0801ead01eb848036080f9310011d8801001d2c800064f923c000e0802ccf0801e0800a49ecb4006808027c1001f1c80ca0264a8030e08021b304e2a4807e,
  0x8e6105000028802808000bf0142f8805a08058d500b7fc8012080023b0067e08096042e7c00183e6fdc003c04434c0002081ef800282237b800185336b8002a09ca2c000c08007730d092c80260c1570005a08001854214cc8028080010f032424805a0f5028003c0785a0003208007cf0079f480e404d9e404000a5b3400e60818dcf00021884367c16040020086abf500005c802e08003e5072d20803ec4c6c40022082860000608ae31d00003c80b6080074f131378803c0823147000310800a080092305079c80140e4c440028080010f050a84801208003df024900802c080103d010048800441a4e000069c4914003810070c00360800a3da964c88004080e6bd00057080c00213900048276360008a0801fe101a5a480141913ec009408002930c4efc82f408019b502519480741e0c1c009408790c00140801c4f1475748054,
  0x2a8810009c210cb8003c64fd00000608006cd0b0a7c805408006df00b5fc80a0080538100258c8030d2698400420203e800660803a87003084802a0800b89245058804815fcd8009c080005308001851188c103560f50fc00061fed4802ca628094000a08003590a5720801a03cdfc000a027d080012080475d00df748090080128f25f50c802404d5a40002080436904b208801c080083f0416108056082943b0000ec80240802e9d00161c8004080002b11e10480120800b5d0ea69080420213e40002cf8528000a02808c00b40803c2903429c8014032c440058060204009008eee3b00002480621baa30001622620c006208004cf01cc00800a0808ab5001be48018080235900474c801e080fcfb0001808032082650f000764807e080078b0231e0803689564c004613bdf80006371e8c00480800ffd0082d4801408045490050bc800a100001d8fe0b08044,
  0x80359b02043080a837f500010854f570008008005db8bb670806c08002a50805e880586cf4380042080003b056244804a0801ff3025ff0807c194b38006008100ab000d0882a808021970015588040080035b016d88826403bd0000420801bd1097f2c80141a56e4004e080055d2d7a688006444734012c082934d000494805a1191200030080328d0034c0804e9544940048091873b00003480ac47808c0072067d2800540a31d001200800fd907e9f0801e25964400b4a7547c00020493d8001208387b30001f48022bc34600008082f8cf00025080dc0a0a88002608004c7007a4480b808003d700dca4815e6d8f2001b6086edaf00005c83280892bcd00003c806822c37c0022080011b02db7080d402a5f8000408cf0f7000060802c08047ed0218c8801008b355d000018801202d05400420808f2d0042008018025f50009e05164401f2,
  0x8018d70129d080181a4380006c081342d003bc8800a02c97c000c0801d3f02087480683dacec00100870105000114800e0806bbd001af080160808bff00d76480120802d710638a0803c080099b0248b8801e367e9c003608000591443008012023514000e081ba4b0005c0806a20bb9c0002cc15980058d0261800aa080bed900454c8120085788d00013484b608007cd181358805808070870030d8800c740070003608040c009057c78c003208000ef32a08080a80804c2d00b9f080460811d4f0001a4803608064ab00037880303e6988006c080000b080007f9d8001002a0801499001ddc809c080632f003c5480960406980054080018d042ba0803207a68c00a608007090323d080cc08007371805288014463f900006275f2c0022246a20004836f3f000a80801459049b00800824ac70007808005b3042e0080820802f0b008c64804e01ab2000e00981e00028,
  0x5349b000a6090dec018019865404b008002bd138bdc8048dce36c000c139464001401acbc000c0805a770010c4801c08ffe95000024800808001610800185012995006c70ba54005a0809d610014a880fa18138c00143dcf3c000c080041935fd2c8012093bb00018b558e00066080030109367c808877840402a2066a000010080056518696080023f662c005a0800dc700701880460802659007a7c80560800e9b0026f0807c728e0800600800cf7001488802c11c260017e329784023458b7ec000e080025900dd20804e080580300166c8028485e2c002033ca240064080020b12ff6c80080803e330011e4804608008a53ab330806e08b3177000014827a08005d57cda00823008000e53e68a080060718540054084bc5500005c808808127c002a05e428007e080188500cec480745b4e54004c0800aab005eec81948bd9e4029a,
  0xb13e0009a132f0c000c0800bf5004404801e3aa8f800620811179002894808e5c9b9800080800cb9001b3880300913e45000028803a5cf1e40042025d10010804b54000e00803e290072808060084f4870000408006390acc008208002ab2b28d0802408180d70016f8805a06a19400a4080283f0e1a7c804223caf8022808079b1005738851658148c00220800f5910ddd88020cc43180022082255300018c801201a280004831a37000ae03723c000202c330004608000e91bf6fc806e0806c83001a188018080094d001d1880541e9430005208012b90272f4800208000710c87888010020c2800240800dff0225c0803c0806fb5006ee880380800cc700a528801ca412a0000c0a3908001e08625090001a4808a0819c39001cc8802c0e0b6000520a87440062080058138b0b8814208011a50073a4807460c32c01060800fef005b808038,
  0x435cd0008a080519701d95c80782f13f4003008e2ad700002c801e081e7ed001670800c080003b3fad68804608001912599148050041dd400840806d4f01b26c8030080067f00689c81ea034ad000c2047f0c010e080269f041d10803a0637d4002631993000220800d3f1596e4806c08edd43000054802a080001f08000d30b8141004460d4a8005204dd9c00da29ae600120a8796003f413b228002001b758007cc3b10000140edb18001806e7c800b2080001f5ae39480d4081da95000494800c6e1a24004208008cb00b900801608006d301824c803008097d300030c801e080368f0316c8806e643264002208a694300001880264706d4002808072170015e480620806fe9000de8807c08020b900b64081d4080236b037098812e0489dc035a080289f000a4880d0080563900043880620801aad001c2480fa065610005c081c4bd001bf8805e0808a6d002afc800e,
  0x853d0d000030821208008530b838480341f467c018ea96978006a1b4aac0012080010d080019100fdb1002008d8f001260814f57001a24839a0811d3100375080300806443000ab08048080001708000a7528d21003207d79400360f8e100006081d27b000ab480c091e314012a1792b0002c0800a99565088806c0ac3c0002e0800b99001fbc80c208019a9009f20803408000b30bca188074080152b029d10804608075d9000b04801808005511cd484801a045a60016008001510138608230684680001c080438d0016f881880800dff77034881605dc5b800e40800827687d50802a9cb2a40050026a8c0012080835d003c08800c080034708003fd011c81004ec06a7c002a08010e70437f081c60800959003654800c0667ec005008000e30208dc801e0800b2d029b30802a08001f7080033b03c575003008062db0002e4809a0801dd7036af882ac52d49001680802849003f0080060803d2d000504804208026b30035708020,
  0x2120300018040c60005a361f340024089c75b00002c81300849c6d000144801a0800da301ac5080b22142cc00b004af8c036a080368b01831880921db4cc0096080008b06fcf880b8080fbe3000f18801e080036d01056c801e0801d9f001ec08006023d9c000278b1d0001e080119b003854801e0800773002dc88040080425301bf78801e08092d5000b4c8006020df0003e0806629001e44802e08fd7800d2085cd13000054812208118e50000d081b4502e7800ae0b3b740024080009508000ef05487d00323d54400040045e40000c025ff800440801c3d00962080240243f80042080060d0229fc805408016e118602c83e208000250cb658811410674000240fa2a8004469607000184898c0001cb4b29800720801e490119dc80260f6d580048031f58009a46beac00020800035471e9080340801db70200288020092a1f9000038807c,
  0x8044a503af5c802a3635b80012080358100173480540802813002214803608000dfb836808002247c3c002801ad9c0020080010f01012c80160246c0001a09268230000148058acf4ac001a0800745307dd8800a0e6e8c00060912a800180802e1901789880744fa0b00096a1110c004008199190002348024025044006e08108d900032080661cdccc00940804ac3011a6c80e48c8be4006827896c08145279ac001e2ca6f0005c0813d15000c88804808011d70511d880c6080571f0049dc800c0800eef00437c803608010fd2f8a488004083794500027080020800b4703899c801c0800935161bbc80020611f0002e08024c510269c8008080503500a054801e209828000c084feef000050801c564018001a14ec9c001c080028109dc14801a0814da3000428804c08002950f8ee08006080041b98d6cc802008016bd00b43480282ff034003e140308003c,
  0x8015f7001f5c800e080151100407880240810e490001a0804c0801297001f3880380800779004768806c08009f799a18080ac080069d1aeb18860640e6e400d2081136b000678803005d228000808008cb033a5880180806e890082d88028937ff8006608121210025ec802c01f6840006bd96c8000608021dd0b9e9c804608007b5048e408008081e0f7000790805a0665a4006408006cd00291c80860b9c9801680817d49000178804e6e25bc003408001071eeb5c802002210c0006085a98000406cf00001402e9e80024080017b0171b0801e08003c7050b7c803a04a5e00042029e5c00380800c0b00d28c802a1ed1a800de76c95405d0053ddc011a0320180022046ddc0054082991b00015c80a8080125f0a28dc803c0801247010194802a28b000000c08c748003c08008e9001fb080740804eaf03d8888034199260002621e0440064,
  0x645c8001c08000fb5be900803e0805cd100292c800c087ceb50000c4800c0817b3900014c809c04f54c001808016f7095bac8094080eec9000114800c0805a29000c848140191d2c00420807f5b002b4881180317b8019212e3340038080074500e8fc810e08015831f80c8802e03d17c004478cd6c00d8082eac005e3f31380002050a7c00240809ea100dcb4807608199f30000c0805c081d8a5000b68813e037b9400ea0816c03000608812a03fc3c0012080006508000f10620410002080586d01ccb480ca08028d900118880080801f67017818800c0803c0103310080300affa0002a0805e21007f04806a080b65f0004688234bbb690000608012bf00d35c81c42359c400460800f43096a50806608000c155cd04810e080034702554880bc08013f318b9b0801808001511425a08006090ffc10000148064080056501edd480180801e4d0078e480120803215000b2880620801ba703b3bc800419443c0054,
  0x800191ce63bc80a608027af0022c88018ae71b8002a080015b01b9cc804808005cbd6a6ac811a08046250003f080300809ba70058b080602c2650001e02c5d4001a080015d56c50080780426100022080160f0a317c800c0310ec009e04c02800042e0cb000b60808db500046c80227b2f4000c008008f50021c0802a74c9f4001442cd4c009c080009508000c506e14d005a163fe80024080a5350030d0804004ed5001760801e71007204841a0820e7900065080640801639003dc88030090ee800980800de570eaa8800c080007f080035902f7810004088d6bb000108805c0800049080005903cdc1001205768c0054087388b0001c4802e0808d85008448800c08027d100078080b408001a5008fe880180800d03001a8882c0976fd8015a0801115002c948006080085f08be48800c084064f0001b0804e209bbc003004b504001822fa1c007e0805f350013c8804a02eb8c002830bd9c0026,
  0x8991f70000488050050408000c01a5c000220632640032080658f01ae4880060802683000ae4800693b48000ae080099b12c4048006080955f000208801208004a902f4c480840801b9d0351ec8030220504002408aa62300003482ec08f0a0d00002481d62e1740001c0800137069168809e121ab400660801a3f221c80805208005e701a85c81aa0800d2d00a7b880a23cbd24000208005c900914080b287164400264643b000d80800409080080500482100600801fe102bde0805e08001f702610c80680800b5d00db04800c0801a93000f6480120800755002e28801008006fb0b9358801e080fdeb00026480083578e400464ae620000608147310008f480860f8c0800100805dc1029b68804a08005ab0304fc81f20f7c1002be0801bbf000bec815c081e2f500196481860813d002083139e000122825ac000c084aa350001a480140e0114002808000c708006f101f20d002c6ee9e40018,
  0x25d780048081a2a30000e880840a7480002e080103d1cffd4802c085b97500019c801c086bf1b00009c801e4f6cc8003808024f50011c881142607400004021df800980bdf3800340801367066420804e111534005c02386c017e08079d9009bd080861c765c02da080016f3192908176068fbc0352080276d0d4e80803e02071c00040801e070a9104801a09962800180430b8003c081695b0000e0800c3d6fa8001c0802531000ab0801e43da9c00720800ae70037b08002419f6c0010080025702646c80660a944000080b3150000a08000f108001510bb8b5004452f534011808000e36c09b4818c0580140366080023b0147008096081da670005948006100007f1eca0880080806db701fd08801802ec2800063fda3c0036082ae8f00007080828ba904022809516c01801ece3400de080006b0f2d0080200812b570003408064,
  0x4388400180801bd11bf63c80564070d8004e08005fb03218c802a080083f019c4880120f239c00c40803653005184802c0800aab001db480060803f3d0582f8808ea00d340068082835d0000948010080529301b2c480f81eae3400ba80318801f0082bc0d0007f881262438dc015e9fd73000ee080040f03264c80f803e1d40018090688b00004c8004080220f04e15c800e02d8f00010142b90007e04ee3401820808021000550810c0801b31002fe8801a080856d00fac4804c1a32a40032060ec80036148684002e08000ad0396c0800e02d004002e0d79880026021ed400c0080281f018b3c805e080076d03dbc080da086d3eb0001dc801c08043270263f48012a96590002a08110d700021c803007a784039e01d2c00108080047f0fc470811e7f04c40018086e2e500018c808602c248002e080064d00f1bc80d8196ecc010a,
  0xb50b40022296898003c08011d1006cf080562e813400544f0b34001208006a301dc1882649025f0002e37d7e4000c08092ad0031ec80720800e8700d6f8806008009851c04588014080094900dbb080349a6a5800128c5dac0018080161b03dd94831408071c30020d4804c080092b01365c803c0800dc70026dc800e0362c00066080031d58312c8010080934300030c80662aaab80050042b3800a034d83800420800d01825c9c80c00800d2d0b3b1480680836451000724802408001df2380fc800408009f7507dec800e0802831001a0881260807b3b01051480dc9fbdb403080801d63071eac80180802fdd00133c80100802c2f00078c809220ba600040081f9e50002a08018084d2eb000330805a105ce4014a08045e303bd188080080495500039880760800c079b00f4806e0801459002aa08088080a7c90007b0826a08120e9000594801402a9ac006c08003fd008ffc8066900e900016,
  0x80394d0080ac80200838b8d0001ac80ac8d39cc037801fac40026080004f080015d051a41008a083dc5500016c801e2d58f0000c080002508000c523ceb900520802f2700fdec803c541a04006608077ad004b90844a7738a4004e0801ae313d940800eb7feec0022a90860003c462498001a080e38300040c80420b77f0005a08001bb080059300b9150012257828003609823400a012252c003269b9a8015002a0b8001008a95ad000048800808032d1011608801c0800223053ac08050080ad050006e081020810123001f6c81e6080089f0504d08492080023384ef6c800a09e1c9f000018801e0d1a54001a08019fd02bb88809a0809ef9009f54807202e23000183d5420001a1789fc004648fd2000aa15907c0006041ec0001c08007c3003af880300236b8008408065c50026a0801e08bc3e900002480c008211a5000624802425c9d40002681e180006,
  0x34d660033c080463d04a7f880060795ec009a080008901b04880240800fa303b8e080de521304005427e964003006734400380800e4b0ebd748016957540006808006fb6017f082d60800445003afc801601f1e8003e080360702021c80240806f53006c5c806608036bb011c988010083fa450003d880180871173000198815c1bf3000096a8726c0008080022d289c6c801e08058550031788028080001f08001af09f6d90038080017f34cbe880040802285124a408072497a540212080138107518880fa080232f13938c801e097e45f00001880240807beb0042c080d4169018005804db6800429f1dc40294081466b00017481260b96700020081d70b000b90806c0815adf0000f880464126bc00020821ab50002a880940800a7b1b9420802009c86000180800905028930803a08220090000fc80140a944400240adbfc004808009f70047cc80b2080017f00d068805607e94c004c,
  0x105e1400220882d47000030800608036e900792c80324e4a800030077020004c5e1bc800381a0978006602c6d4001e694eb0006c8f0098000c5b8860008808052430009908146817c7c0102080a5fb00b48080dc0a4fb8006608018370656c481ee0800fbb02a8e0803c080c38300030881269ff4e40232081a3bd00022881280800a61016a088058080096b019d28805a5727fc005c080015d15a84c804608011e701c200800eaaf6ec001014d44400080830cfb00086c802a0806fa3000460808e0801159003b9482e401f81c000a0ba58800500802e5700587880660e41cc007215ac5800fa080128f08b17c8050080071f01067c802a0801c8101b530800a218f04009608001a3015f90801403a1d8003a14d0e401927e4b90002001da70000a082ca050001d480128d6eb800320800527833f74804608000bf2a00a88194,
  0x80085d07f620802c082aedd00056880240800f2532d200802202afcc004e080e4a90016e0800c36bc28000627603c003c08002dd011a6c803038157c00200272cc01660253f8002a051e64017a08005d50154b0802c15a3a801320b4f3400b88b2e4c01b0081228f0009b480cc0393fc005408005fb7a2cd480f679582800a20827e6900029480184330d4001a080132d39dff0800c0a9f2e500000880a203541400960804bd900ca78803c3bbbb001aa09143f500001480ac08006df06c72c801a287db000181a30e0003a92c64c001409c5851000014805e08004c1004f68821608001a300df2c825e01cfe00008080adc300077080288d2f40000208043ed0012ec803009213400d808012df028db4801098e3bc004a08075770062c880d8080003d0afad8805e15da1c01743b4ffc003008001b1016c44816802415c0020,
  0xb9314004208038e1000db8804c0800955007da0800c080015b221f58801a084df400fa08006bb0276608006080658d000b34806c0800c7700228c808c0801fff00103c8028080f0e30007a48006080100f023d7880fc0537f0060801cd8002200800b99001440802408760d5000048808c0801cb700f76080122369a400167e5bb000122d0804003e0b5f100018064fc0007c080061f2e8e288030082e12f000078800c080747b000cf080140800b8d002888800a0801615043be4801a08b54890000208064829188000e080110b037634800a085579b000048804e080cc5900164480121493b8007e080035909ff0c8012692448018e0807aa500042482940907ced00001483f6080025700a29880ea0815d9d0005cc802208042b502c340805a11712c003c07080c00327d9b90003c48326800827d1a14000601eee80024041ee00008081616900053080461f7d3c0012,
  0x800a67448b4480046569c40008080d8f5002074801c079dc401b81a516c001c032f34000208030df000eb0801c25ff68000c081a1c500096080260d6cb4000a05094000500ad96000e81754d000540805815000558827e08003d1357404819208009710025e881120800191092814800c046f140036736da00050081888300034080101abda0002c08002b301ee9880300807d9f0136188096154ffc013208ef75b00003880dc08027ef00e82080025bce44003a08000470800067230b9900069e50bc0026081357f001370803a0800dc900f03c803e4b90a00046080c7bd00033c80e402c6640440080041933bc4480c00802f7500233c8004027f6c00500802173005644804c0800727742f5c803c0800059080006b74e44d00d404907c0136068340007e08069df00096c805040f2bc004809aeac001e0801c3d02519880042266b0000608001335cf0948044,
  0x1ed72800122e551c002a083ad470001e080cc1523880104080026b02f4808198266db000ca081880b00054c80f6080041b00ab90801208baf55000024801899324c00440800f0b00332c803a080041903ca80803e08375c004e080202900bdb880540801e8f00ea40804e0804d8301ecbc8028080010f01287c80ae080021d00a2d880440db19002c80460e002d80afd900006052264005e08010f3004938800806ede8001625dc04007e0800ac1b71530801449b41800043436800002054cbc006c521c44001005718c00848e5c9c0054054714004e7de90800147f81f0004634a13c004403550c00a2080446f015448806a096039d00000c81da4db47002d8080010703ef80833c0211180016085533f0001a48036091a6c100003080d20800cb9001fec803608021c1004b60800e1b14ec00420802f810023c0802a,
  0x80013d0c6c60806c080229100bef880300801dc5001f68800e080b1b30005d4815a080010f060798806c976980001e20e9ec00480b0c340002024250006c0800727104ed880d008164fb0000d8806e0a8184004833db8c007226e388002806c6a8001a08182710006f480c61972e800d8a9be4800100811317000168800c0c38d000305bf950002003e510000a3738fc04ecd5ab84000618ad2800b6080091d0027c480121b0bc800cc042790001008000e9016fb0833008005950104d080cc0eae580056676544003608095b70038008036052754001e0800b23044c188058080058148b1d88008080033508006fd004e29000608e1b40046080017f05b2008024080e40b00016880f20804243001574803a08000bf019e60801e01f2fc0032080217d0f6a408012080f731002ffc807816b43c03ea19b608002208203810012cc807e,
  0x807169011df080084caa2001420d44cc003608004070d9830803208004ff08a47c803a037128000201f624005e08003d1038358808c08014b710e6808090081e7610009a08088080067f011b50802008322d900023080360809d0100056c8040080246b02ad4480240802b2701731c80c8080e78900029c8010dd9d0c087212edb8001008690d10001f880062a587400261029b00012054ca400221922e8001e080032902e53c803608000ad08000d3a380c1003e6d7b94003a523ad00024173a48002c08081b30013d080189dd90000a0060840007a0972b5b00001c805401a4c4000a0ba7b000147ac19800040cc720000622e4ec002c051dfc00280986b5d00000c80240800b1b0081b480500c53851000004805208015cd000d2082e2298a1c032605f1b0007210d6d400160800151058980800ec278fc007e08000ef0c69588004,
  0x80189b14b9008030081c58b000da080160800ddb008a8480a801e75c00722c904000c60800ce3001eb480e4113c7c045051e40c01be0278900028028080000208dd1d7000014803608df98b0000708004080207705dd08802c0802ba503ca90800c080456101b4e88088417558003e08140590003f480120800b7b2bb718807601ce9c007e05e20000620470d40060080187702500c805e1baec001100800257009f20808a299f6c0030080021d01606c800a080bd0d00700880c857186801ea08a24570000b480200c29bc001607cff8002c29e990002808006170962a0802a355494006e106f30005e05244c003c080c03b009684809602aa500074023cf8040e217d8c00d818d6c4004208001190dfd1880168b0bfc000c0ceeec007203ad10003c0800841369018801e86d5f4000608008210060f08060,
  0x9371fb000024802641f99000120c17b4003408000ef148cec80620807901000640801c0cd1580050080055d491e78804007a268030c080086948ea3080f22f80e400fa080a4630069d88054085462b000030803e080675b00367480b808033d3005f34812c0800943099e64800602e680000ec459c40006126ad8002845f858011608083dd001f4c80acb7447c000c081205f0000fc804411a56c001e0801a2d0a6748800c080d177001870803a08002dd41dcb481400cdec4001c0800bcf42f03c80c20ec120055c234e2800740800427013240806608053ef0052f4800c08013270ee424803608001a3080064d009a7100100800259009690806c08006410044888084381c300026261fdc000ccd45840058271b0c003c080033d010e548008c048c4008208002b3010950818e0813e91002854800a0802d4d01692080cc08000fb080019903c019003e0803afd0007ac8004080037107c6d48002,
  0x8003d106484080064b10ac0058dc479c00200800a1f0cecb480040b37240014080089b1dc614801e080390100294880cc5e16c00034793b18001e084401500020480962440b0002608000e94de894801208001995e33008052046e3c005a0801b59139de88116080136900f6f480480803a51003eb4801c08107ef000744801e080094d0027d880960b8a4c00320802185000a2881ec0800d8701cc7080160bde7c005403a89c028e7492e000080255d00082080c3ef00819c801201b7c8001e088ed150000e48036080022d080028300dbc1027608060bf005f4c801e080047f003a38802007c2f80004194550000c081b6010002588002080229f09737c806604ade8006048f2380160080009503ad88834408006d9007d20801e01fafc0028080240503b154800602d4c8005008004ebc40bb88054080a351008b008160024cc0003e0809fe500895c802e08071ef00d3f88006,
  0x1b6b4003c0800101017f7c80080801c8b0b5f7c80166f3de000260803aa900058c801608d1ed5000048801408072e301b38080a6075294007a080f80b0026c0805808010250f5d90807a080142f153fec807608009430051308054080082134ca5880ce09cd6c01ce094ed000a802308000223ba2c400080e2414007608872e70000c08014021b1800f60801777010dcc81123e5c680074080377f04b5e080c6b1bdac0106080028d0800419010729016408007d304dbc0800c080132d0c55888052658224002c080094d046774800c0807c31004cf48070083c9f5000084803c6757ec0024080988300636c80a414626c021a0803eff009ee880de1754dc024c08000250cd2e4801256fa00007a080016706efb4801e12151000a80e6d8000ac0800e21001ba8801208006850026c480500803daf00124c804c080045d2da2fc80623ee62800de08298f300056c827013c7cc0096,
  0x80dff30002b0806a08033ad0073d48054d3f704001e0800977007db8806208c4740016089a19300001880840801d230353a0803818000119117708064080281f0157988032081352f0018c4801e2667b80046080076d020ea4802cabc0f4002408007c3018ac4800a08011050047b8831a080438b0029448198141514001c080085d002454801808ac6c00680225f400a61052a001ac2efa98025808039fb009868804206a4cc004c08009490347dc80060800727364890806c031188001e7e9a2c00ea080030154bce8804ebf9244003208066e300b018805e048f54002404e00c00080802221000b24801e0800d690029c88216080227f018fdc80b20a1dd8020614c5c4004808003cb032014801c1b7d4c006008640810000cc800e0813dc5001178800c08019310168a0804008007130175e0802c08011ef014558807c6b59b0007a552a7c0088084a5610000b482dc,
  0x2c36800720801b6507690c801608001010219788060178d88000c080061701a430803008ceb0003c08011f50aa9888068083168d000218800408000133c9e40805608415c10001ac807808002b309e77c8006181438006401ee10005a0800e170048e4805408031ed0009b4874c0802467001d0c8006141f5001a402678800220801f0f071d0c808a080085f00fff0803002925000b01368b0005a95ab54002807cdac0026080043f25dc60802a1fd56c0006083a9ab0001408052080e3fb004a1c806c080154300189c8012213a20000e08008292afbb4800a08016b5056370808a08004cd0092f4800809de14007c0dc02c00b608042b5000458806a870dd402fc08101270038bc80426039e80160077ef8002a08113b70002c480500800e710c0c4480220821553000ba0804266924c001808002e3080051700d2e500680ce1dc019067236c0198080011b0d320c803e,
  0x87384f0000b0802a077204001c08379430000e480486d464c007a081c4db000160805808000494eac50802c0801b83055be8815c0801ff300142080ca08024cb00992480c208062ff00041880600eec8800402d0fa80066080180700d6ec80ae088454500012084ac080033700c23881360800a7502e0a4802a08003a100ee38802602560c00169569d0001a9b320c004001b8f400140801c130f7414800a1c9ce0001406f268006a050de4003c1d430c0020082183f000334801c080ac4500b40c803212f530007e08a69f90000c4800a080024b2d5e80814a08003cb10fee48050080016f08003d702e035003a0800fe902e2d8805c1ce02000ba061a6c006610922001ec0800fad00290880a0089598010a0748c4022e5e0f480004080033702bb9080a8947a00001e30a32c009e3494980196c148d4003808093ef001b448028080364f029b448062,
  0x49ad0003e41801c00be08000b308000df014ce900081d3ea8000620c6d400400808333008754808408003ad10cd948222c76d70037402fa88001e12f0ec00280d2bdc004e0f990000060a832400240801e2b018b9480329195f8000408022e1036fc08006088790d0000e48078163164001e0906453000018800ec4150400cc11babc00060804b4900423880a20804b0b0006048106080c1330001c8817c0801a7d00130080de0b849c002e0800f0736aa88802a0800517011a84801a29cf600090080013d14504080160b9fac005a0810a7b0026a082fc360d1801f00825def000228803808011e700188880120378440126080035f00c9f8802e080f8350001148096080065b0166e08006206d240024080132700209480122502a800480a0cf800301f11780024034110000608006df0047f4804e01c1e8002c0806f650034108060,
  0x8013f900206880100aa568006603a3a40122dd745800460800557025d6480660d5d8000500800bb902752081020800907074a04838854e36400062727c0005c0801cb705eec88012080082741001480400800c0b00e37c804408001c108001f301f76d002e080008b0de78080b60801a350175848264131284013659aa200020249760001c0805323001398804408002bd080068500b361002208211c70001148012082498b00019880d808009a3030c1880380800a85086e788040dde968000e084046900005c806608000b30e57f0802801cda00032083f6850000ac8088081ad5f000d5c81880a4e6401b4077ff400aa08021dd001ca080a61e951c000608005a70160f881ce84f48c008004bd0c0126089f8bf00002082ca0816f1300012480100801e8901e2048038080035bc3431c801c13bc2400381297ac00460800925464b08801e0800cb5006eac801808003b36c52ec800e0800c950048408028,
  0x8bb80d000018809808074e7001978858008007b5348be8800c0c819000020824f7f0003f4801e080af7f002630802a0804291021d0c802e0810f19000780814a08008bd04f9d480080924ac00661cbf10004e0802ac50005ec80720816a23000ad0802808000670389408026046dd4000c0802ec102b3fc802808003ad004cd4801a080033700654880101f3188002608032ad049654805a03426800160809aeb004ecc80780929697000024800605ea100134021578026801a718013408007f7c92d70801608017231a7a8c8026c73bb8005808000710d1178806202e594004201f7000306080245f000afc80a63b0058005a1e333c007e0470b800200801d7100cf98805808005cf04828880180989e80042080dd0f001a04803008010c1000d8c8020082f47f000334800a08003371766a0800808014e3001cd080222f856c005c082e4fb0005d4800a08288af000480806e092594004e,
  0x313f28004608002bd00f4bc830608000df0800167022411026c65d6680046080002f0872ac80060800c5f0197a0800608064f900108c80740d816c00461e14a0002c070bb80024080006708009ad025e4100540615680006080cd63004ed48018080e339001da480101cae440020b1af840030080770500053c801608000c165781080848797c800380814cd100039880de0805a11000ae48312343b38037e04d53c00160808c81002a90800694a19c001201c8c000385f8c30004c0801d7d007c38804401f3d00018a81180001008007091a082080360bdd74004408005c9019eec812401a3f401341812440012080015d080022d01db59004c025500004408000df01b17880529206c400c604999800082e8448001c08001e7015600803c0800f5b0210188054133560004801fe3000421ee8bc00020810fa3000608804208048790053548046,
  0x12b084001e080128f0080b0808203ff540048080dfd500053480300806c7d00978c800808002bd0172b4803c08000bf08001510667c5002a0802f45008360800c08283b5000d5880ae082328d00014c80d606abc00042606a7400140b18e400ca0800d3d57b70080320800be103e5e4809008012df0bdc34807e466b800054836e78006a08007b5004c2c802a028a1000da08013eb00175c805ea51140020c08000c1080028706140900060805aef00098c8046cb33d00038100003d3f016080d036168000a208116030007bc801e080020b08002330564010036202fd4001a13a1a000a81c8a7000420800e35104d1c8012080d4e70018c880ee99c0b402302def2400940803635000d2c800e0981f800060331c400a208062ad000c58804605c9f4008c2fb2640012084eb0f000070802e080018500c93c822a08997c9000020811e08004d5013c74801808023270d6a7c80c20513500024,
  0x7309e4002208001a3139440801e09524dd00002482540802141002d4c839408000d3351e94801a08072d700050081180800dab006db0807a6f2bf4004e0804ed7018ec0800a04527c002c143c84004c0e7aa400720c769802123948a4004c08070e5017a0c800c425b5c006208161fb0008c0801c08000bf19ada88014080334703326080160803ec5000834800e578c780076080def5001b84801a01aa98002a08271c90005148084083046d0001ac8078080422300173c800c35261c0064782154002418000117d9b14803208005653279e0800a08002e7021e1c80e4084f45900036c829a08006070139b0833c74773802a07a0c5800380800ad9009bc88012156944002ac36b30003608203db000124802208006df0093c0802c080016700b2d8801c047a90002c08001b708001fd06f779004c08000657ad3c08020138a00001208060f502722c80540802a8b00055c806c0802d8900109c8078,
  0x7271b4002208011153911b882a80429b80036080356f00634482f420f9bc000a681660000e3ce714000a08000e308005db01b6310008080481d00eba0805e080b477001b3c80065f2e1800c208028030e06fc81326d37b000040803217002448801808166a3001d2880208360a80022638604000e3123f8000402aed00042086381b000084800e049eb0007008001f303e91080560818a7b00132480041f815c006c02447401b6080a04f000708814c08000e50800137027d0102560804d1b0033cc82e235aff0008c0800a3d002278809a798bac012201a200002408022bd0060f8802e09e184000608012d1089490803e080d4630005748030080048127c34c8078080585501b65c80e81ea95c001413c69c000c08015b50011cc800a292c2000380800c8907cb508046080116f08eb0c8026080d04f001678802825e948002c25aef0006a080137b0116f4808c,
  0x803a13018dec804e28000036c098080300800d690155a080540800d2b28b85880480801b3102383881a4c832e00080080475d01316081684afff00340080008908001cf01b871001a6cbeac004618e430006e0805c5100161c807608027b303ece8800c0802e2501fb308032080352d0008d4808e04c8f000120802593057b34815c080115f007c5c803601daa800980a0a40700000880222b646400c015aa7c0066081b3950001088012080010708002090c62dd00080803b5f0043b4802a08000ef01a86080820515f4000e0bac80005a052a8400780807973008ca4806a2703a80012031b6c01921b06c00014080c5090001b88048c7344800580801bd70bb4b8801e080109d02529c82d206d68800340800a7510c950800808535c300010080160800d8d039804803201f0d0000608005bf01f48c8018022b4c00120850a8f000110800c0801297000c68807817c12800243d52c00072,
  0x2d5c7c000c1000029ab1d648008a845f400460801f1b006c608074089e6e9000038806408eb07500003082a80802f110026e084b6081a2f30000dc800408004ff003b04807286eab800180800049080009717ecc9000609b5c7100000c80242123040042080003b08000616edfc1002a0810c330018cc803c080052700858c802040e9dc006a08014590f32a08044509cc800060802a6500127480363baca0001008931550000c080366d1c4c001a0800a571a85a0804608003cb006114804a080decd000580809a0805d0b0009cc80660800223089880803207b424004c0800025080003d0685ed006208dc147000040804c08000c105eea881520800ab524b9fc80ac08ac5400800808551000ca480ba08147830014a8849202d3dc0174080089b01bf94801e0808d9100b59080d008020b1004950804a042c8c001c1e35ac00080807f1900b564806a05e3e000326517f40046081b4cd0001b0800626145c00480803199055c74803c,
  0x80030500edcc80240801a510548f480060270900018089df51000060803c08524c3000318800e080357d0065bc805808018d90039e4803208000430aaf78810213eacc002e01b9780030084953b0000d8800c08318010002a0802609bc9c000a08184c90027c080120818901001d4c8008080ebed001f248016080bf4d0010e080a2080035fab2c94802651ef50009adc8cfc00263d0ab0004e08001b7016184828e67d6c8000408051f50109b085840804d0f023bb88028052968000e05dd3400420800161d6ec2880220a0725f00000c801408b28c5000034801008007e1015c84801e08058a9000690801e08032f30031ec800e09cf91f00000880e470ed70001c07fb4800360889740024c22cd4003e364238003008d0b800b81cf9380054c6b130002a0800fd30071ac808c4727b40066080076d01c7d8801648f75c000e0800d3d007b508004afbfd800ba,
  0x8009230159e4800c145e3c001e080101f007518801208014b70753fc801a0803aa9007340803408009a3006c488080080d4c5000638806a216f6c00500801871044434800409e2ca500000c800e082529b000bc0803a34605c00620e9828006a0800a9f0089ac80087d737400661cd1e80054047510000a08012d10230c4803ead732001200387e0004c0800ed51061b8801809b754f000018877c0805701011aa0800a080020900e34c80680800a3115b95c809a0807b35001de8806c3354f0001e083c9b30001a480bc08070f900287c800c08001f30800455023745000a08006d96d47f0807a0803b7b00ffbc801e21946000104df880002c0808d37002668803408018e50066c0802c9f4738007008031c70065b880120801a35149a84802cc5a07c01240760bc0122080017f879580810e3f74fc01bc0801f7b0055348052080bc45001338803208430390003ac82580800985062a5c82461036880082,
  0x8030c703d434804438d664001e0800095080009d4902c9004e0805cf9000814811201d6580006080524500072c80060800119084000804235154c002008018d701003c81060773100018082e2590003008014029a08001608045130006548048081c6370001d4800c0824d0d00015c803c08011f5004dc480bc085d84100003480e402950402e208002c500515884f2202174001c17ad1400246aa28c005a0800b5db2d670803e080030105f17c80160800bb9007d88804e025224003c0807f8d00029480120210f0005408001e70fd5a880383175e8000a2e2d74002c4fc19c00060801231007400800608060cd00043c802e0802f2901a0b8800c329b80001208002930142bc8008080038b05516c802a02b77800160815b890002ac80440801a3f002f44804004395c00d2080473900156080540804bd900235880f20804c7903f674846008009350025bc84e2080040f02d55080480801b55125180800a,
  0x7b15a0003401f848005a37e1a4001a09b2d00004314208001408468310001a0806a0805a17001284807a0904f1100003881424a75c4023a356820033edb84c4001c781074001220e1580084150f00005a0711b4002475b97c002c87839c0012061328015c1169b0008e031344000c02133c001a01d09801120828b4004e330d38004801dec8000202ede4002408091330058fc803608088190099a0801823d37000cc08115570013e880a8080b0870070a882a0ca3148002817f028001e080055d7096d480120800bb7006a68807a080c9bf006b8480d0080042712e09480c20d76c000100800139105720851e0853d11000154801808000830382cc801e08008e9004148800a080a87d0006e4801839366c00241d115c000643cce0000e080083f022fb4802e08065e30009d88066,
  0x80157d1b408c805432708400261d88280052080099b001a34805a080017f19650080120805ae50003fc8054732eac01680800175023acc80360800ffb002958807205187c00080800751032f8c803408000fb0dd3dc8038080463300103c800c08e0d77000014800acff300001802e89000120803a6d0171cc806c03663c0086045cf80036083ddc01ce436ac00052080056502283c8852080028308008db007cf900081960b8000408e3e0001e0a2b7f100000c8026095a5800a008002cf080042700a309000202f71c0040080025700aaf480024672100004081c145000108804402d980001604829400600801b2f002db4801208001af01fbf0800e08012cd002dd4807e0800a39006698802e1f11b4006c080223101c86c8044cec32c003008058b5004a84801e0916000016023c94014c08014d5065e5480c00a45040040080e97b0027b4800608005bf0eee908008,
  0x23d54001405054c00640800e0907404c80421e244801e60f25d400c60800269016110802a02e68c000601d010006e7c400c007835e7ec000c0807577005a948006080224b04ac8080c008005cb003700810807ecd001fe17e8d403282d60fc003e0801f9d000c68804e081756d0000d4804c297e04001a063bc000100802c2f01fc20805a0c15fc004e03303001760eb45c017a080015b2f35f080226a7454000815d094002e0868b970000c0802408042dd000468804e08011c3001224801a0800665240cf88006049574003007ad0400d0080151f2b0c148066041e500008080085d008fc080580800683004f5080a208000a7482394815217069801b01d3738016808051df000398813840ca38004608045c701fb84803e0fb080001c0811f39000a68801a080024b17d1c480100931eeb00000c804208007b50057308012,
  0x3e65c040645e688002608a12670000948016080035b080071f005371003c0237a80026080565f00bbc480be08021a100381080501c52b000105b02f000089c69a00070038dc0002c08013ed073738801e01e31c00340801e890caddc802c0802a13001684801c79a37c001a080008b02a980800408011d7042d0880f208008bf01b824809c080526100033481c608781001d6200aac00880802fd10107ac804e2bdc8800060b09f40036c8e500007a0802fe700952482ee10a59000180800151074600804c0803f0b0008e8804e02cd9c00020c09b80048924f8800780b17c87000008809c080144d03b090803608fb7c006a080b2ff004110802a2d731400181eba6c006c080264b00a584801e47e3380084080006d0776d0811c164ac801740802d61001630802a19826c005a096298002e095d9c007e0801003006510808a,
  0x806ff100a824800e083eb2d000068801c080070959754080145872a8004008010bb006948800e080044312ee9c80d8646204003c0b1e44006c0c903190000048058676434003e080690b023ab080c00800bcb2a98f082e232491401f2080017f4ba89880820800e7102fd3c802611e28800220801f9916fc5c80489523a4001e19528800a84795080206083fe810000dc80c0080510b00253c80460616e0005a080028304530c805a080dc61002b3880300802aeb000bb8805c07b920001c080010107dc58800e6b5994000a0800c0ba14648805408001b70cf090800608013930033b480120800ec30361e08008080a75700055080187a06e0002e080980b0029f4801e093198001e080005908000df06faa5002a24ded8000c090ea000da085ca290000ac804e0250d00070600b100044080881b0006b8805208000fb048f9c80f00c921c012e0877180130947358007a,
  0x5760240012080e1970027c080440800049080009509d28900129be48c0034080224b0859bc800c0802c2304211480140a231c0034861ffc0060080029319ab2c803c0a6914003c3b38140036080995300079880260800035072124803a08022750007f8806208014b7076f9c80640801433000d2c800e0803215000e8080340836d5b0001f8806008009234d71c8800208001390800409031605002e4825f80014024d7000540824db70000b88030080006105c0a88054080ab7300cca0801002a30000365727b40042359670003c07bd680020db1b5800fa36887401560e872800800807ef7004eb88046653f3400320807e43000a88801c08014211ce7b0808a08002c500627c8312086b0800cc115ec0001a0800347445bf4805a08002230800313029c69009c0802a6d0019a081fc096f18007a0801c19098b34805403b33c004c6fe0dc001e6bbae8000e08d21e100001c8004,
  0x80006710e104800456f1b4004208000e3039f308086081e5270000ec80be080708d000858801425a560003a0802e2506522c801208007e100697880c60804087012f9c80543f92dc001a080ed37000260803408018b908b21880320d1d4400ae0800f0d0052d880462d2dcc00121bd90800921350d4001e08301e10000588016b03fc4001e0ac440014c08001f700c92886d608370e50006b48066080280d0d1190801a080582b0008d48022667f0800ae91c1c4003e0862a0d0000a08048041b10000a0cd58400300ec61c001858374c004208046c7000708808c4db1b0001c218988003217dbec006608016150043a8801e08001c945dfe48016080041b3bb740802008038d505cf0080cc0a5fa8300000880840d46200066750d9400643dd82c00620844b8007008057b500496882cc0b8cf00510861cb0002e080038b09ad948018,
  0x81080500012080301b210000320869e0f000104803a01fbd80006080073701049480444eb584000a02ec8000f0083437f0002a080742bf1980022080df370005348014080064d1330ac80a201d708002208059f3005cf48020082ddaf00010480b2087d40700006080200800511002da081661408ec026c0800e0923ef64807c3db1ec03bc0800a1301df44802e080f0ad000270801e0811b810002648008080027705f59c806008004fd0420d4806a54dd10005408000e541f268804a4ca624002a21fb00007c080224f00073880020831117000064800c1de1cc004c05349c00f202d19000160800df30050ac807a0b161000d808322730000a0802a080a11b002e4c805208002f50068e8800602342400321ce1e8003a0812efb0001ec80c20800e57009340818606a8bc030c085691500013c82260801ec7001f50804e080005905319c803008015430446ac8020117524003c,
  0x800c31017fd4801608000b501d40080020ec9cc0022270e28000c080095900942080480303f0004408000df011a0880c0080010d0510f8803c080c2930060708102092734014408043cf000b8c802892d69c000615835803502896b801300800fd301102881b8080335b01e3c8804605163c004e080107b002490802008055a9000d3080300800f5b3989b08028080221b0b202080140800737004e98801c327fc0003e0276dc008408000c107f21480de327980004e05092c011e0b3028001e06c39c000c08ec74003c05a5dc005c080130d3241ac84440800f7f03d2948060080164529c3cc80461ad8d0008008964ed00007080ac0801025044778808c08083d70118a0813e08006172ea264809a08045f7000bd08006bb12ec002a088e8610000f0805008da639000050801c0e1c7800180803085093408800c05c4f000929c4564000a082c011000ac8800c,
  0x8077e900870c800cbcdcfc0050080015d01561c8012080277300e810801e08085a90045d48040482d9c00b46d602c000201f26800c408040f7008ac0802a6a86fc005008001a5152ca48028344bd4001e080021d63e64080c608001675750948284080663b000c2c82e208000e501041881de1f03ec001801a7b4004439ea44000a08014d50281a08044088e8c70000c8807008032f308eab88062080134f0045c48022080223100d71080800292f00010223b9001a023fbf00072032704002e2471d000182a5e20000c341598001208005ab2e758c803e093148001206b20c0022080035500a68080202269c000c435de28009e040c9c016c08027e3000f24801e08016bd002778827e3c5f1402c4095354000433caec014c08055390005248022080575f00b7008050058f6000a60800a99007a64802601ece8004e,
  0x33647c000add2020005408002833431e8801a2c5b14001c0e98d400360424e0007e080079f0177548048080234500d94480b68bbd1805f8080edbb0044e88018080058109307880320802225081c14800603e4b80070080048b0119e880240801091001ad0807256b8540104080011927ba04812c080448f00808c800a309618002a9af2840042080068571700080120809c5f004b0c8002867658005a0801c3d01363c8054acb85c00043a2fe400140c025bf0000048112080067909dde8802a0248640012086b5c900003080600800cb50068708020bd3c1000cc08016db0036e8803a0807673007fd4829c03a4e4003a0800b150f3eb8858822840800380800c0703e0f8800c08314bf0000e0800a02d71400f00800de717be24805c0803929005ad4800a087634b000060804a154354002e0805d55000990800608005b30137f4801e1c2438002c2aba500022,
  0x8000a3072ac4802a086a25f000070801e94463c001008001cf2169b48014083111d00088c80903df76c0060087b66700007c806440134c004a6a42f0002a1244d4001e03dca00006048634001611e2d8003e1a263400b8080976f0002f480420820ec9000138801e04d934009008038a700054c8050080036d0cd2a4801608001191f0ef0807808001f303a3e0800e0803a51002824808208000e902628080088d403002d6080017f014dbc83a2080008986d680800c0807211000578800466eee000f80802aeb00dc10801c6bce9800c80c8fc8002a59aa04002a0c7000001e0803c530041748022028f800048080000b08000bf9d03510050080d7a70005f080161233fc001e05a4c8006c08000970800347032cd1003c38f478001808b4409000018801a0824b690002bc80340804549015084801208000e90709688048080052f00577880de08000a323b884806e0800d0f00d2808006,
  0xc278c0090a3836400a2080af13003ec080060805b670265848018030fec000a01e63000f6080a03300f3fc8090080ecc90002f480540800025080008b27c60d0500853ae4015608051a70037f08064a5bdd8001e0803b03000a8c800877ee34003c08019b5042bd48010031d64001e080470f000cd880180804fdb001308802a075d14000e61c05800040801e6d003a8080380801d1b004df08018080169f0010a080100afd40007408087b300093880342f17b0001225a97c000e0801345011c3081000804771028b90817c0846ccf0001b8803c08005c9217dc0801829a0100030082a0b90007908016724704003001f7940056080022d0074f8802e025794004203a9f800860569e401720808a79000d3880680800bdd02a998814e0b24f402760a5bd00020024490003c0b315c5000008804620d324031e0827fa90007b08008080eed5000140801e,
  0x9c7d6c00102bca340012084ca1b0001b0806e1a9bc4000a085152d0000608066080782b00078c801e0e37a8002608001fd05a5fc80240806e7b0054d48028083ed11000204805c08096a1001dec800465562c006e0220e800ae01bf8c004008002f905459482181457fc014e0800f0b23553080200816699000110801c0675d8001208016250185c480020a49300016082d4f900006c80c808b693f0000bc807634ee8805e4082e1230000a080280802ce1007ad080c84dcb00002a0899f4f00001c800608020ab01a9e080160c600c001e080035f00f7f8805c01a9800034080c65900019880320f5ad400280801945000d44804e01b8e8017a02a1d40044087f7c000a0810ec1000dc8802a08006fb0c8ab4801205ff40000c08054d10007088032364304005e392658003093be68002a08006f700531c80c2b47c30002a96a5dc006c,
  0xcb917000c07c89700060a2cd1000180800aa9007600806a0709bc00180801a2f025464800207218800060361dc001e1f121000280800eed009f60803e5201bc001c28503c005408002ab016bcc804a09767000ac0348780096080177706183c803e0805d1901b9d0812a0844ec90000b4824e0278800136080007107182c80b40803299003e9480c802074c00700204fc02e208000c5b680c88048080071f01f8a88012080166d0061448026083e39500018880640a57b00002061a44003640fdc00040082d7bd0000c080320801e4f0025648010057504001a69b5b800540806f2f000260804008011fb005d60812e02d88400541368c4002408052730003d4803608013af0036f880224693d40290ce6cb4021004f594026221f4e000960d7874001a0800425102c8080460234b4003802ccbc0018,
  0x1643cc04b608381830000f882b814639800463473340030080d493002c7c80140bf62400120800a3100bdb0802a08007cf0463c480167cc7d000ae3334bc001e044ce8003e1ba7740016080119b1573b0802608021fb0026d4800406270c00240bcb740014caeacc007008083ed00521480060814345000c60801e051bdc001e080006109cf7880420802e1f0013d48006080033d0227b88036080063d01a99480a8083319300005480d210000ef010878810a9d42dc00ae080061f0c642880b21505f4013e08038d500c6a8801408001396ae58080280805623003a5080020801cf903fc14801c08001b1008d3c802c0806b59018d04801608001256a92f08108371b2001820f1ef4024408013ed0ecfdc8182080ebc1002f308022080617900bc7c80440be77a5000004801e9726b80190a8c768002620e57c01a208007f70845b88018081c513001a288032080836500023c808a,
  0x802a550005c880220800de70035dc8014200f5c001003d64400860800b030196c080401245c000a40848b510000688064032670013808096a900b1c080360859a170000fc807e0805a1f00fdf8805608410c003684f04000060800b3f002864800a0831463000960805008005d10800647002f81007208063e901c2f481f00800acf11f72480446a1cfc0084080b2fd000d3480ee0815cd70021f0827c0be60802e2080bd190028d48032081a177000f10800c081d48003a0800b4701b66c803808644d10000a48036080aa1700270880761b0a4400260887f8f00011080ba0ba19c004008018b30059dc801408517df00034480061c17f800c40805e750018608002087f4a1000074804e08002bd080067f0053c1001c080955f000468801e08025b10676bc805608001cf0521e0803688522c002a1d0060000c1418680024024d0000285678100024055d5800380805123000398810809e3480102,
  0x1851d4009a08007db00871880600804bad000468800e087a52700002c80240800829007cac80841d70a4005e2d1b000008080096b0a0f70812c0867847000238806a0800083080013902325d00180ada6c001e05ec38005608008ef01286c800c08085f900049c801c1ed014002c08071e100106c804608eea8003c08000ef0a8f0081520972ac002a02edf8049c02a450025a7967440028083367d0000fc8018080003d08000c704971d0048086014500003c8044d5f83c001e39842800220eb1c4011637b248008e081cc8b000534801e20cb800006080591700be44802c080017b01138480062afb500024698378004603f05400600803565025ecc800e3acba0002e08030a300a44c80440b4bfc002e080028300cd20806808011d1005090816e7a866c009002839405d408329b700012c801e309b7000300800a678f9eb0800eae5294004e,
  0x8007370082d0800a0800b51003a2c800608045c701bdb0803c0803ed7001638804e03132c009cd8996c006e0800551002c68800cccb4b000de02fe340070080a2d7007bcc806c080db25005ff48008084ac9b0002bc802208546bf000108801a080092f00dbc4801802776c0036080fe69000128809c0800d030190c080dc0669d801bc080521b01aaf080a40801d23034ac88222080011511c3cc80aca99c1400ae086755b00021080140b423b500000880602de30800280d996800c801bc3801d40800a99253ea08006080017501c024800a0800241012cc08012080016f00a1648026c66fb000d0085d7000200800e7d429b9080debca4cc005802d21c000c30d1f4001e08082d5000f90806008000a708000fb01a2b100a4091ec8008e0801e170d086c81da080ea19006fa8836608006df249a7480020abec8001e66bda4000cb877dc000a08005151a1a20803c081d9b30000a88146,
  0x80a475001d1c80e00806bbf00023c800a08053f30004c8803608366770000fc801a0ea6f8000c0800151021f708018080dc93002cc080240adf98000ca82b6000063cf7dc00a0052f8c0020707524031e080006d078ae883f4083eb210000f0801484f41800480e44b80016080244d0356dc80ea04ad48005c77d1c0001c09585cd000018803808025bd0042588190080064d1eefb8807209894cd00000c803808007c31a621c800608007e11cd3d8802a08081df0009a4801c080c4b7000744801e0824e65000690812c0800af1542388802a081848d00017480263daab8001208061090005ec801814a1fc0010080098502d39c800e0801597007358807008063d9004278802c02d430003c080b8bd000178805e08002930081fc80c0080074b009f3c814a091a181000018805408002ab007560800208002cf3730fc801c08000c70a20b4809208035a10004c0807e3389d40244080090700fa1483c2080cf9b0001e88024,
  0x4e0c0000c0afab8005023aff8001008002d700a9988006080038b030eac80da053068024a080010d0e852480a2296df00108b3e140032a01ec8401020357d801640e03e000648e1f28003e01f2ac005408018b90072448004080187702c6348096035b800060080b0cb002340800e151b44002a08040db0203f080364ed40c00540804e530020748066b23db000340802b4f004bd881d6080242900398c8012080020b00b8d8801c08024af057f0080384ec85001020812d25001114810601f980043e080317f00279c81f208037ab02b6e0801808004e1136a70803008000fb0185108014080085f0115a88076b75d0c000608050d5001890801e085fefd00006c801a8ec60000580800fad0321f080061861bc000e0801763005428802a02321c002a08001250b1880806c4695880004082a197000060804a0800fd1038c54803cb7a844004c,
  0x800d2101d4e08010080004908001cf0df081004408029a700a9b8802a080275f00068c80240807e7d0005b48012080cde5000a8880041d3910001419292800d20de6dc00242a92b40006bf4bb000300dafb0007608172bb00012c80ea0803a6701fcb080140800c07001738804c3345f0009811c500006408052270391388002b2237c00300802fb3049f0481d408003cb0bcb2482700803e2f0005ec82a4080279b01b06c827e76061800220d7a240008190dd4001626ca180024080008b08000ef5901c1001a04081400041222a4008408005990057e480623c78f8003c08018430020c080161c05fc0008080a1fb000bd480040809a130005ac806e0800151041920800a08331c9000354801e1362f000320388b4001608006831149c0802c027a78001693d6a40026412ed00034b634d8005009fb7800de08007790b45848030343a3c0046,
  0x8b471b0000408312175a24016e08001150388c08018080493703fc7080a0080184d002c708018072c60000c02806800060afadc00660e7b70003e3c8564003c08002a5005c5c8040288744001e02d900010e0a917c00560802777006ad8800a0800b23224904801466bc0c00b20802867015198808c0802875005180808e08002956022a480c2080b1d30061a084bc08000a7080023b05115901ae086878f0000b480b60800dc908de6080d0053700000e16249c001e0800b29047218801c08022e10012f0803015c5700002088a22100001c802a05d80800b808469e50000488098086e1df000118805207a55c001e0800089080015b328de900060362ac001401d1c4002a1641d001720806415021714801807c41c0036030bd001fa2123e4001cc4fc8c045c6b456400901f2e4c002a071bc800740820257001630800a10a7fc009e,
  0x800ddb012404802e0800eb10167a080260800059080016f09749d00760625980018ac56a800080d6af800342d68400056083414000a08002ef0800511009d810018867390004e080062b6a7244801a080098f003280825c317fe8011408041090046e080aa080560b000eb48034080481d0086c4807803e88c00140800d2d003bec805a0814c2d000398803a081c441001c748020080268300107c808e08630ad000048800208bd38300001c800614fac8000c080210d0008e08052bdcbf4001e0801d87001ec0801ebba2d4052e05c238006c08026590144f0800eb9c0b401de08446802640805f9900063080060801f7b00af4480660812dd5004218806808068c500495880221a0cf40002407540004608023090259a48008080518f00f2ec8042080028d50216080180f0ef000183a36400034394cc800140b3090001808003b305710080220801345000dbc827e08092e700c94080c0,
  0x882a3b00012080140800fa710cd78833a08021490018e480203594a4002a0802b4b00c23080060833bc00360800a1f05819880e40a84d00012021814005ac0002800400800bfb25948880800802033013e9881fe8c0c44018a080019961a928804208001370a143c805a080d45f000a50801208032d10015b4804208087470003d88060080011915ac988026080020b101b4c801801cfe4002407fd6c003408003df7aa1d480ea080671f001ea880187731d8008c68ee20000c083ba802442dec400170080368b000860809a6f672c0002028448004e50caa4001c03ee2c013e08160730004f880020803d0300aab4807c5a6f9c013e0c2820015e32dc94001208000bf0800455035481008e0800251039eac815e1367d800d0030d6800020836a6900040480160800acf0023b8806e08018550024d4805a088888b000058814a080f42100577c81b601f44801e6,
  0x808003000a28803a08084110020c4804893b6c400207f033400100b28e400060827c830000d8807e08002ab435abc804e0804409001470802062d3b000644863180116b31a04006a0911e27000048817c080015d02e2b080780293c000540800185184838852236e02c01020c99500054bbe508000a0729e40012080775900507080600805afb000d50803208002570929d4802e080032b08003df004d710050082a96b00025080100802a89003570804808001671084e080f00237c000208ec00000240800065444508800a165c9c002c0a6904008261c96800360811a5500024c80663a9170004e02f5ec00f0080189d279b64811c11f9e4026808005d1bef02c81560800a751503608174619488001e48273c0012087168002c041cc0001e080017502c8cc8028a07c7c000e083d87d000608803601daac00240d274c0022,
  0x8000e9080010f013179007c08000a30dbae0801408002830164a880363ac9f400100802a8b002ebc805a080015d00b4a8800809d208007808977db0000388030027538000c257fc000be0803e090116c4803c01adb4000c082c6fb00005480360637c80032d5469c00060392c80054080006704753080540800a75010c788012086adb1000064837e16511800ae1c2af4005e1582b001920807c0700062480440801b4103001c804c08095170009e480503c00ac0006080585d01efe08022080150501283480066e50b0004e7ebc94002608004c103e28880220831c2100018c8006607278000e08001df165a84809a095774500001882d2081f5230005b4846c0802e8509f8f48024080065b00a0d48018151164002001e02c000606443800a80807dd500c99880906180e8009607dc84004c0805b4b0008048048084f4ad0000b4802c080028d012e8c8024280000568ebc48096,
  0x804289004f8c8020087200d00006480820806ef3002f5880780271c80002080f2930051c480660b14480190082af970000d880300801d9500409880621aeeec001c09fd3a700000c8002021778006606937c00342408f4040a0808da7002510808e01fa7c008a0800d0f016d40802019b400001e0800e090c1b74801605f658007a08013f303a1fc8004ddb89c000e08003d1037a8080e2080015b08002590179650140075d9c008208000c106c3d8806008d13800563758fc001c084f4270002f48006040158005003c658000a2869bc003808009591cd39c8012028340002e080179f02232c80360800aab0095588024225e10001a0800a6705b1bc81189a3a94003e08009c71faa50801e082cd230000a48148080008908002ef02bd7d0336028f080026080909b003a34803c0800ab521aebc800c07e2e4008e0800427028b60806002efe002ca01a9ac001a,
  0x73bb400540800af303d65c8026080055d026c7880b418d0d004e40801d8900d3c880f00806ccb014d1880021cc30400045674a400020802773006928801c080220303f780804a080f06b0003f4801ec8c39000103d335000381bbe600028080e0030076508038080017b00fe60801208006df005a1c806a081c835000228801e080024b3f35dc808c01c7440226147348008c02497000720874ab900004c801608001a3019e60804e080009d0f848480b0020c3c01c263a72004d80818bad0023d080380800c5b2062008016385d1c000650fc2800380917c80018080e53f002c18800a37b1ec000e080899b0009588012d4dadc0012080121f008ef0802a08000293e62b4801c087d6b7000024803e0808a4f000488800a0807853000384806e179dc800d22d3c64000401c7c4005a080096b64be58813402fdd000c01976b00088080330700b2208012,
  0x3d018001c081a2f300180081fa9057ac00362ea7a0000c080020b045da8801c08011470015308096080026904019480320822400252124a8c0078c5c2e401c805a91c02760800209009df080100611d000120800f590f0ad4800802b3cc008e5e3ec0001208021f50038f4808419f7ac002a1b444000060803f3b056b44804e08001370fec88801e080010f03a62c807a08f2771000028800a080b0ed00099c801408001eb03037c804006dc8c00b0087c8a900008c8064081497d00369c80cc297c54000620d960002018062000a02786a0010a08017770c4e34841e01b75000e408054c50016088026054d64001608004e1025cb0804a08003b3003f8c80060804d050032f08004849708001425f28000d0a027e0008003b7e000460336e4019e16e40800720800a670017dc805a0de4800014080038b075e988046,
  0x800f594fe350806c1c26c8002a08030ef0007848004171c24003219d8e800106fec28001e0833ac0072b617980032080059902b1a4806a08000671e3e408006086a57900003c8026020fc8001808013bb064d08812a08009710205bc80320800119aab180801c081870d0018488036081d701001794830e085cdad000040804c20e2480044b4fa60001e08c234003c29ae9c000c080692900887c803a08027b90d7a6080660801d8706ae3c80d4020efc028c0801a2d01d9dc8266040748000a080035b1ebd6c800c40ac7c003208005d10043a880363a0d240060045e0c0004be854c003c0800f290030b480121d0958005a032db4003208125990027d0802e08a0de1000024817405f604003e7fb4f0001e03f794000c06ce540060081801700017c804008ba7c004e081660001a0800f430e792c806a024e5800b0,
  0x8016970dd2c080b2795ffc0156038e50015208029110009a483ca08048130012788014023390005403caa8002e0800119010fbc804208003f1414d988008106fe8003c080bf0b0001c0801006c360000c080008b08001c1126499001408000df06de20802a0806ae10052f48132080181300113881c808001e707d8a8804e0839b050000a4800a65ffe8001a08016130016dc804608bfc8002a080109302673c800219d530003c02390800d80b6e11d00000880048296e0006c08b30800b4080050bd06ce080e00800445008e608010080299b005a00801408199f3000208804853088800b4a6f160000a0807e05003abc80486205ec03f2020e280022080059507446c8024133a7c00180801cb518fd74800e08013670cba8080881794f00020080038f013d308184080009708000c13800e9017602b7a4002402569c008208004cfc07530821218c04400100801b410b79cc806e,
  0x801e8902ef748038284e94002808558fb0000fc80ce080150b0015e88058086dc7f0000a880963aae74005c04e7ac00c4080229d003b4c82000800427008984801e08001b1ab0ac080104b792000200f13600238583d700050025e70001e5db14c00cc08043af04ca8c80de0850d130002c080184d57f0002e08165c70003248006051798002a0805d5b025f8c80381af76400040800b650030e4809e081e7690000a0851408028ed003318801208000f10139ec8006080068500c408802c031690000c85aa980102080d171000cc4805e080001111f65880600800b51437c58802a08043250017ac800e5668580010080011b116b3880720832b7f00036c801a080008908003a104fb51006c59c938001808011d7002578802408002d7011aa0813008000130be200807832d270001a081309100028c809c06bbc400240e7e14004808261cd0001dc8066080729b00220080460802719009a5c801a,
  0x80118d000de8805409087b5000010809a11ea640018080144d19610480780846eb90002dc800808000bf568b8c802a18b36800280804e79011928805ca1b01000760a6c4400f60800f29002a788132080395b00e70c80ea080006519b7808006082cd9b0007a4806c0c4fec01c2062ec801ca0490ac008208011ef00438080808fca80007c10972800b6070e14004e080015100c380809428cff800a269b0dc001a080013d00b7a0800604562c004c0809e5f0024cc805c085a98f000044808a0801cb502bed080640800c610017e880b45346c002a85535700094080817f001008800e080065b00a28c806a081d311001a88801408866dd0000d080223d0df400080800347080059f005e4d00a829553400160800fa301932083ea9ce8a401aa0c85f800560804bbf0007c48006b73e00001208183d900097c8016080045d221af0805042c2f0003666b0140058,
  0x2487000cc03c498000e0801c810144ac802a032858001e0dfbbc004204f678003a080042552b38480f608009ef001818837e08048ef02bfa4807207d6e80014080035b01a1a0802a487f0c00040808bf7001c14800208000533c35c0801816825000c60806817000d1c82bc04cf4400f81958fc00f078e77c001c0827587000d7480360801f3904a98880140801a6b003b50802a07124c000608a0c0f00005080820863b8d0001a48014085474300017c800c080010708003370344750060027c8c00ac05b4640090080184300aecc80626d5130003c081f2770002d880460800be10126fc80c60800265034440812003d38002840a7302900000883fa8b3044002608008e9002978800c2171e0000a085d7c002608023350038c0802806a050002c0803c9701143880ac080005902f34080b00820c21000e60801e07d5b4000c154f7c007608005db0058208014,
  0x80244305d5208030055900003408000ad08000c5037ed90020063b08004c081d7730000c081dc1008e803c4080011b0145808006926ba4000e0281c8003410f7700186080163900d3a481264eebf800ae0faefc0032087bda5000038800c1b184000120800ae71441fc802e080db6b005c4080120805f5d00033c80328b557800ca259f8c001808002ef491f7c801403737c001608003fd0126608020080009708003fb025d21000a0800fbb0d0734805c3abebc0006083dffd0000c880be08071e10004ec822808fbbc002a2f6dd8028408e7e004321e8044000c34ec64001208019ed076f408016195ef400ae08008cb0162a8800208001997fafbc8046080002b26f9588012438534004a08001370b5cf0801008013372e22d080180801c3d0f7c2080800d84a000120803b8900241480341000017080013d1972ed00d4080d2f10003c4800a08013810892f8802a08000670800083048385005a,
  0x80036d35fd9c80422e8d50000e01b584008e08016190011e880b0080010f05f5288520080480b0005588026083b34d00017c80163f4e00003e02e0e4001c080661d008f1c800c08022870056c480a8080628d0062f4800842dbdc00220800d130e81d0801402d518000408001f7080044500a7a10068023ef000c6d1c11c006608001b106f5c8801c20000050800011c91801409832e87000ba08015c132dae4801674d150014402ff880026309dcc00160651f000084473a0007e08003fb09c04480280800c9d004a1c84700800ed11d2a4482d4080260b00216c801408711d70001b480161dad08005a02b41c0026081192f0003c8802a0a98bc00220a93e0008a0827257000f24806e083de67000070801e06b914002e08bceab000048805008004bd00b6488016080008907487480180800ffb042bc4804a08004810165c8801e4c5b740052085abb100007880f258c2c40012,
  0x71508000608017b9000d2c806c080cde70037a480600800b6500141c80c857a0b4001007b564006c08000ad01824c802460a71c002a0818aa30000f0801403ce3800360800f47001db4801e0780e0003a0cb4b400960834de70000c08008071c5000400807ba10108908044087891d000088803a5313e400a2085878300003080a82de6a0000c08001f708fcb8801421346000482683d0003008016f7000b3080a80829ba90006e08094575c2803b002192800240868b4900011083840800653020ca880047d82c0000c08015b50057d8801a087fdc005e0800751002718801e083f455000054801808001750b580c80062e794000240816087001e78801808003cb003af880600803e65005e38803e080013d01369480a2080b1110006088102080002908001fd11b9250150032464001e0832d7d0005388052771fb4004e2787a800180800fa10075788044350c50008e,
  0x85a0f100003c80a4ba3dfc002e086a600032080006b06688c8082b00ce8002c025a60013008026cb002a00803601d25c00443d89ac006c080035f0bdcd4800a0800373080040f00d1a1000c1fabf8003c080136d012ed0803608046390004d4801e332298001e0535440012052488003c0800db76c5130806e2d6334004e0804e1901cc28810e080161900835482f80800061133ecc80d47468f400120f08c00082080017b78cd8c83ec08d08c00040800fad00138c803c0801c5500a70480067815a8005a080055104f11c802c080018508001c1043ff5007e50c75000c408003df016c3880aa080b5af001b94800cccce54000a08135f5000768801e627234002a239e0800ec031ba0003002528000ba1f4d44013c08028bd005064802c054e2c004208030b907b548808a0e622400b826d4d4005a883980036e1bb3540256,
  0x71a348000208003296aab1c801c019e6c00600800e5700c054803008000c71c0374801a1cbfe8002a89e75c007203c4a0025608005f3684fcc803008052c3001a04806c02c064000e13cd20000c0800fa7310738817aaf3f1c00060263a8000a08166af000fcc8024688a4c00380800a633700dc801c08008bf10e5c481e008011c5002d9c803c08016070026f482a23c473800ba080006b07bba48048080045502993c800c0fccdc001e0805341002770801e035d8c001009b833300000c8020080c59f000adc80fa0376e0006e08008ad02acec809a04cf5000560800f954a697482320adf4000305c2920000c080214f003e888014035560004808019cf0054d0807c080173300493880560801c8b1967a48018081e1cd00086c8028d11e04000e2de450001c0b49d801e2081c0e1000ee481fe080d4f500021882b807c8e80004080247d07f560804e,
  0x75ebf000040800e3506dc98806e083ebeb0000ac802436655c004c1e85bc000e75c910000a080187f009bac802404fbe4001a04844000843c3e980390021118007c08000970a2660820a5454fc00aa0806317003688805e0b031c013408002f50075ac811808036af0052748030080024b88c05c806c0802a2f003abc8002080189b00a348800a08952b10000b4801e08001af02dbb8804a11baec00360f2798003c08004a901f520800a0836dab000234801808007b5245afc801a0cf5d800040801d5d00cf60806e080387d005054806a08019490cd9508218081cf3d000080801e0b3b040054081ad590000ec826e08005ab00c6c08320130880002a0820af100050c800a178d58004431b0500070080dbcd0018f080386dce40003608008e102cd3480302a42ac008e08029ed01dfe880240805d4f001110801e0800b5d00dbcc801a1c2ca000100800251c20880806c,
  0x5be034012008d89c008208012bf04f218808a0563dc006039ad4c00302b1a3c001a08013f31a48f080289c1c8000d402d668000c0800b7b006340800a08003e5037734801e08044650040508006083501d00045c80420416a00018080683f00b37080b611df1400c60809203003d7880042381d000501dafd0003008000fb080061101a3b1000a080008308000dfcc4df5007884a92c0012080412101a9e8802a080fe8f0004ec80c008016330100bc8264c7977c0006080016700d0208020093f9fd000020801208324cb0000dc804648a5300044083e4dd0000988016080014b4fac7c82a00801b31000e34802a1131a8007e0801345000fb4835022127c0016080009503f2a08044221d08002e08000e30553ec801a08072f5005cf8800ca01870005a338e1c0096975dd0006c203708000a11961c003608693b5000048803008062210023888008345b48006c,
  0x80d2b300031880661ecad40038a0efc4005e080595d021db0809e10bbb4009608097a500021880f008006238a82b88114080011b01cf40800408001390187c8800cab88e000aa4d318c003c0569fc006a0801d89008e8080c80a7cb00126080017f080052f022325058208182ed0008e0806a08000c504293c803c0258b4005440434c001289b668001e0d790400320783b8004c0b93100020080009d08000a73aceb10094b410f8000608009f700dcec8030080810501305c804887363c004a35417800a01eda28021c0d4be000140803623004d988004040b900026052d3c008407751c00340805215001e6c80240802c35021a5c803c9b8d04002608036d101700880340a5780005008a146d0000a08076691f7400143bd0ec002e080001d08001eb180f9100e00737900052080059f4ea3a48116087a0f5000160841406f358001e,
  0x80a37b007164800c0800ab50025bc806e152e58003a0d8e94007a08056890033e080300801af3133640801e03bf2c023a539e70016c66ea78001e0b0b2c008003497c000a08005b30830b8804a049b3401b404d454019468703401a290e100002a503db4000e0805deb005ed080100811baf0001b080b407dce800d20800ce5061164808c2a21ec00781685a400540801459003f2c804801a64400160800eef0027188006080094d359c64800e080881f000fb080280800265080038f007681003007eea0005008003f5004880826a39103c00de08001fd06ed70801c1c89d8000c080120d0b7a20802a01c1ac004208271c90006a880c00622c8053408004e1232b60801e73caac00240803437000444804a033e18000a0800d2b86d084800c080152917cff4806e080025100e0c0806a069b04002c610624003c01d08c003a,
  0x9d7ac007a41ccc0006a4ec99c002c0800dc900368c80880202ec0242269b0004c808048a1038350809c0365f80156042f2c00460800581002d00800c080422f0003788006629bbc003c0f7cbc00380eb2d4005808011c300bf94800c080020b0b094c803608001cd2bbe40802a01da24004808003730377ac801a0800d4f2dafe8802e0a174b300000c80fe3c78b0000c0800067080016f04724900de6250b4002a0837ffd0000988004155ca000c00824a4b0001e080180263700012aede2400b4080001f70701c8062080096b004a60807608002b31a487c81da0277800024081f951000fa8802a0c6444003c080047f010d4c82e82355e401ac08061ff00109480780806d250031848096043c1800480800a1f373f78801c08001df3210608008025c10002808000432d6900801408051070005c880280801ea10037c880261e18d4000443fcbc009c,
  0x9b2c8011408000bf0c7d40801447fe88000402949000840800083031308800e2b8a24004e3caf10024c5295b80012080008b080022d0538ad000a08002a1009900802a08000df05a8348050080061f0143fc804008024b50d30bc8012062b68000c08ad579000090801e08021f5000d2c80065e9ea8001804ce48001405f4500076082442100069c801e0802a8900df38800808006cd003c2880040959ee90000308030080015d011310800202fda400400838cdd00027c802a705738000e038fbc002208031c7000a9880680800287cd90b884fc07d4f003e0089a61f00005080541dbfe8006a0800083105dec80fc0801f9d00e79c801e080cd3d0002a0802a0800047039474800e6507b0000c0806d80022080082300696c802608003c7080064d005129000616400c0018a25f3c0016357660005608014210044fc802208031ff0014d08080058eb000700800137051030804e,
  0x48b5c00be01cdb802a02533c8000208a40400040800779301fbc804a0606c8003087e76800409dd08800080803c29009878805203f8ac007e3501d8005c04d980006008004810073c080a2094aa6100001481de1aae400128023cf0002808856000300800cb50132c0800864f55000643786d8006cb6a9f001b00828bfd000c3080140809301000988803c08c0df3000050801208170bf0001ac8006286a60008801d5b000fe5834cc00d67a5e78017c037f7000900800eb70165b080240804d95000b48801608990400d41037fc00fa0800a670ed6008014080166f041d58800c08004cdb75ec08042c6208c004608002bd017d90801e0a3f5c008c09accc003408000b310dcdc802a080206300a0e08018619a70003808029d7036e00862a08012530f8fb4808e080146b005610802c08017b300f3388028,
  0x8000a3080e1881c01b415800960800047080015b4cf6bd0116263530005a0801127009f3480ba0806ff70014a8801208013ff080d6480a6c85b7800c2088f0b900002c83fa02328000c276ea6400460252f00068087cb7f00016080040800c7315b718803e080058130a274802475899c00520396f0006008000e52035b0802abf868c006608008cb11f310800c03a788001a08001d300e204805a084370f0000508018d7cc200226586e3c0012080151f02583080263bb58c0078a24a2c007007ee3400aa08011a7148cc08102046d0c00b4080819b00139c80820800557197a30801208028d50dd94c8054080f77900255c809e080146f01493880361e4c6401500801d7b00d26480e4058754010008f844006c0803bf5001584801a466f5800720814f5d0005d4802e081b9d7000a3880a20811ecd0001a4806808033a100250480400800059080010f0424d500ce08004258c763881aa,
  0x4c5c000245e73e8006e08002c503b2c4816ed99940007608019c722bb4c800208000c5017dd0802213f94400180790ec005a2701f8002002cfc80054082055500074083760800139123114808a08043f101bcc0807e0801253003954802a080f9370002d08068197360014408002333259588100080d1710003a8804e0800cf734eb04800807eff4001647574000502c3020001008000bf08001151b390100d208035a1085ddc803608017ff23e7d0829c0803341070328802808001af028a2880020c9ba4001e191f08008e01c89c002c0801c8102edcc802407fc0c0036080088301a500808802595000c808007b545e1a083ca09b97c001e0807039000c90803c0fb508002618e9d40016aa1660004e081b9470001bc80d808001c908739c8024080a5dd0006848038ad13bc007608422c3000210801e01b264002a0800239171420804e204ec4000e,
  0x8001250cd4048030085cfed00003c812e2e88900064026718020608ad7c02580d5fd401361c728000261f29740064080028162490c801e18ca5000186d7a00006c01fe78000220177c00888c30f40302080033d006910802408010510020d8805a1506f4001c0800ce500c8f4801e0801aa7007920803e082918b0000a4800a080062300261080260545d4002403f22400341893cc002ca0b67400040801e49018e4c80146e186c03d8080dabd00014c8010080028d0064448006052d7000240862c2100007882e408003a19097a0803c056d38001608001f7012e34807419bd6c00060803e2902a2c8803a08009890342e4800cb6640c00560804dc900041080700801511002430800208007790688ac80dc08038c507677c801808098f500105c800c082ca890000b480142000005851d4480160579a800387d4d1800ea0802c35000fa4800a,
  0x89482f0000e4800e08013ed0dd20080a0083af870000c08098080042d00677081fc0800c953049c8810e080591b000dec815eb2594000c00832d3d0008c0800408023dd09937880600805f57001f688036080b58700078c804a01c35800340806d31005550832a088a7c00bcd5a8d4003460eb2c000c6bb7c40062080006508000e9029e01002a0d958c002808008f9001a64802008037f30076048036031df0002e0891a5d00002480080801b050172c48006080011b02808880400800161026e98801408008e1005c90826208006c5053c1c83f80289f4009c3a87c400226d0b60002c08016a90025d8801e0a39cc008208002590102a88038079598000c087f1b90001408022a1727c00260801633012290804208079af002c3c806a9128b800f60802f4d00e13c8072110568000e08003710588ec806608180cb001d60805a08004070094ac80be7c2db0003c0737580050d97b780016,
  0x100df4000e1d35d8001c042270000205299c000608038410014c080a603d854001a3b704000120812d6f001684801808000a301666c801c0803a2701cd04806cb996c40068032fe400a202943800ea123a3c00ba079100003a0923f1f000024803e7379f000280801163025ec0801815e0d0006e0800f0732460480480f1d7400225a07e0013e080033b004b24806008066b500b58c801e17bae800e0080085f0149a8803c080179f0024108520080802100b670803808001152b8b80805e70c29c000e3411c8001616cac4022a08001f714858880d00802333000678801e08669d90000cc801a084f22f0000588054080402100c59081200800cc70020308018034f0000180c5d7000040262f8001e096f29b00000c80328408f80006084b6cb0000d4802a080243d089a08800408002330450c0805a080055708fb5c8036021ae00042,
  0xc2c84003a080491f01f09880260800089080016f08e10d005e0228f00030080715d002070800c070158006c0800f950e5440809c3f87d8000e08052c3015bec800c080235100160c8294081f9a9000284859413d4dc0028024984004e24aab800500808ed3000668803cc267800016191124005a0800a7b05b3208006758fac0048045024003c0800c5b21186c803079d034001408073c9000b8c8010082e043000084800601a65800a468d4100004080115902a07880900534d8001a17b0cc00040800a9700618c804208007f7114378803e042eb4004e04369000840800e7d14ddb8802a08238fd00034c802a080cdf700016080880806a6900069080800801e070141108040022d10010408005d502afb881ae08cfb77000054802a080007f080017b0e10d9007e08011a51d793c82060828b8f000070831c1f5bb8001e02b164008a5537e800ba08009fd0b40e48078,
  0x80206303a80c807461a984004e08481450000408028080016f05c8b0800865d9200004080004f08000fbaa4a090012064854008a080094f764ee0801208002ab24ff6c8140080629b005c2482e808002cf00fed4805248a8a8001e08021f10008048024080010d08006df017afd001e0845ead000078803c4e7f50003c0801525076ae8807a32b6fc020402fc3c01e601a390001008002cf01fef0804808003b30211208008481bb000040801da50707e8807e045984015ec646700016038a0c001e080035b7a7b588006d1cba400420803d79000b28804282f3d40032080007f08000a3054dd100180a8e000006080556700e27c803403df7400440805e7501ad4c801e02a9b8005208024410d1724801208000290800089744001004e0f6e040068080141b012cf480ca23d30001c203cef400c24b2ca800220801b5500162c8044082f20700008c8064080028d078b7c801e0813a8000e,
  0x40db3c005e080313900aea880200801069057b48800408001cd01c560801a21523c01060218a000d808003296685b08236031c34004650e338001e08000b50846cc8024045bdc00261b34a80168080018500f95884ba06456c00020800065035020800c080082905abf8801ca60d100030088fb670000308042080134300327c801208024b50018788042326fdc000608025f70b041880248967f000680835ebb000520803c0801ebb000b48801001a478000c08004a335a09080da080051503d6e4805a080021d083158802a0803f5f000b5c847a08000a7182c0081b003ff20003a080307100cdbc802a08002dd05a078803c0802c87006360804401fa0800341010d0003203d2ac00220800a5793d818800618699c004e50a7e0001e0800223062e8c801e0801ead000a68803802cd680130080028307033880ba02ed94001aa4399000528ddf440024,
  0x80204707a730801808137c9003d20803c01d6580038676e68003c080002908000498a2cc10006080049d00599c80ca080b4950043e080c65d7bcc039008041e70243e483980801c3301d654804c097d6af00000c805c053fd40030082ba8100023c804808018e5002c248034748dc4001a0800dff1016d8805404b5c000d20802f05004034806607d470003a080468100ab248026a96370000a0803cf7000744801201aef8007208c78e3000024800604abf80014024ec000420828c7f0002cc83dc02151c00260296a8002808000e308000f10210490072082293d0001ec802401bef400e04eb40401aa021db802560811bf1000144805401eda4001a029f60000608002cf00737c807c0802ae300135c804808324a9000294802a08007db00649880120801a110d12a48018080011b080057700ff8500621d4320004221cf5c00040803067005544802608069650006688054080303b091520801e,
  0x91e41c00c40801efd031c2c800e0429b00028026dc00012055be4005a020ce800500802a5503c338800a080724008a0801e4908cfa081e208000b308001c116301d0370083db910000548038938a94000c19a03c008a0800977002f20805a208cb4002408a1dc004c0648fc004a06c328001c0800607046080805c080031d00fd88800a080214906daf4800608005fb03e7d880620800c9d5ed9b480040554dc00a259bea8001e56b9d4003c080789500c174804e633ac80048054138005408008ef07f0b0802c18e3d803e48fc17004140253a800420818b590008b4802a261650005a02326c00480801a2f02cda4802a01a468001c08f7fd9000060800c08231d300100880322896ac00462dc9d8001211c61c005a020f40001207dd84005a4299d800183dcc9800ae01ae440006,
  0x8178af00030c80024c9d78007e08004250484c4802202bb18006e0805fcf002d5c809c01a51c002286f61000bc21513800dc08003474455c08044080788300a3a8814a0800f4f02300c8360030f740066080067907a2b881a208939400b607e9f800100804531029ec8800c0808f230004508024082a335000108802c1bed5000f6080e34d0001ac800a31ff50000c08028510aa6b8802046ed4800760800bf5010464802a12c4f8000611078400785bb44400aa9b89e80028081f6ab0002e8803c0801633046b6080720803b590078cc8008080065b00e09c810c081d14001e09388800b405e77001fe080076104d0348024080019100ba24809e080139d00bbf0806c080023300d8b880580a68480098080010f054f88801e0882d4002a080020b07d6d880b41e5300006c0973ef1000028817e0800e5d00a1c481ce0972f000680f8ec00006,
  0x8001cf0158f480320b66e93000008801e5c11b4003c40535c006617ef58008a0801bd102800c84620837f85000050803618fc140010080011508001e704ff7500da081aa37001030801818ab8000c6081bef30002e4801c5212bc00240833c5900015c80060805e57027c1880088961680046333d14003c0802bbd0018cc811a3575a000300800c2f02e74081ec08000ad50d4f880203465b8000a28647c002608000df08001d301a609000c427f900030088e7e3000050810808005170050c0804e081133b000a54802e0800fef023058801809500c100001880200532b800040802e5b001ad08150085a40900003080ea6ea8dc01ce08000670783c0821c08023c90082c881b2b0e5ac0018080efc500626c809a08030c7001d408060082026700018080f608005930384248032080068501861080240a3b88002a0a7794004831124c00100800fbb4bd32c80de08002bd01567880327ec074001c,
  0x801a3f000d50801a032c9c000a3f3d68001408a06e7000020805e4f998c00f00849ae100008480fc3375840066315300000808002930fd9d08058080002b086ac0801a080e449000c64801856a0d400400800fb508bb9c800808002f90800527011abd00840801c7302370480068317e80036be183c00941901f4019e0801b2f00592880440802b27012be0809611529400160805e6900b1d880060800aed0a896c80261a3770002e15de3c014601b14803ae08000ef03565480060f5a20009608029ab0045f480a20804c150018b0819e08013eb2331ac80cc0801a11135fa4800408ba6bf00002480080803b0300c4cc80b208000c502d2a08006055764001208f42d700003080662b7214005a0328b0003008100490001b0800c035e380018080036dd9d178803c0801343021f30800c080006b080022d03ce890012124ee400320801fe11532f0801008010934473308060080669b0095108012,
  0x1b4334003051a75c00401a15dc0006384618005ac7248c0008100002f1d23cc800a026b80000272d184005208028f703f9d8808a39b19c0138080316d04335c80a8080169300aa64800208005d1005300803a08000fb13b99c80080825dcf0009bc803c242834005e080236302b99883b49a092002a284a9e4004e080632f00340080300801541047360800c030fb800100541680006a9e50400321663480064080048b0081f0806819c360006602641c001e08011270f4a38804808281c300026880a80800e6b001928805ed3715400aa7a6af8001c020430001e0801393376494800cd20ffc007208007d30f32e8800608008e915b73c801a1aeb68005408002e303e470804e317b340070436824002c080096b01b05c810e094cf0f000020802a0800b990d9bd48130b853fc035a080cfa900064882d2b2184c0022,
  0x6e349c009c083fce300003c803e2d9860020e0955fe900000c8006080124109f7f8803201fd54001c376e0c000c080014b031fd481021f3a4000e408027d101b468853608016bd003ba48054080e7df0001848034080119b05b28480540800a491e2874800605fd48008c0807efb00041080220c8ae4003608007ed097080803e08000c504fd6c803c03398c0004b08134005a073110000e08055e7000fd4802a0800eb9009e2080040803e11002d188044080ac270076108070035190000e70850c004628bd9800140333a00018081d20100095080ba9ace4c0018080008908000b51cb23d00c408b695f00002481820f4040024c18540802fe08097d90005f4800291c0a800482232980042080085101bc1c8088081fbaf0001d4801240596000260966c1f0000148034080032b0052d480020803a2b016678804237de6c00540800095407a8c801e08a3e43000040813e,
  0x800c6114ece0811cd97fc8027a080630d0089c4824608000c1026c2880b4080003b678900804e088c12b0001148036080010f010cc88038034768003618a10c003c7816c40024c7a4a4005408162a9000e54801c0800c070149c480b6080762100ff10802a4b9b540022080042d0193c8805c86b3c0000c08004e104a28880a01cdf88000c05e3b0011c0e790804da6e828c028c080189b00cfcc803e064630006424d78800241476c0004a020ee4000a0658f80008320e7800782826680070250a280038a7edd8004608163070001a4802008024d90017b4802808034d3000504803c08000ad080029302cacd0008c4e71c00120800167080025903260100242720380030243c58001e08032f9026864801c06138c000c0ba684000c0d17b400260800b3fbfefe880100800ab500d008805abfd74400420802cb700a590801e,
  0x2847c0030084fd6300003c8090aec77400c81795cc0018318acc00283afecc00140801d090148b4802aa676380052d1affc002a08004251061a0800e072ee4000a1b37b0006008030d7000b70804a0d68f4005208029650066a88098472fa800f6080020b06eef4803410000112d297c802c083d6db00019c809410f2e4003c50721c0098059d5c00b408263d70002fc86a20801ef703a760801e080040900b924800c08000e9080028703c61d000a0951bd3000018800608077b90050dc8036285c00000608014a1006c0c801201ddf000aa0802f2900065c80040802ea3030f6c801ab0fd4000068d09ec005826310c005c080127d014dc4806a320b6800d4080001f0d7b70801008017092aad10801e0800283046254800e04f8380006080663100af4c8070061d6400aa080aee9000c5880f40800aab004a7080e608000c508003cb02608d0096023d28004c,
  0x4e67d400260807be9004498823e080086901dd24835c37bb54006421c48c009608008dd09ec108056080b1d300afb4809a0801a691437908032080417b00b03c8196094200000c193c080020087319b00003880363020e4001608067ab0002d080180d45e0004a080ae9d00019c800a0807a230086b8802a0800f7f007bfc80d4ae51f4010c08030fd001e3c8050456e9c001660d2a8005001cec8003007acd8005a08005f30d186c80521e3f00027808006bb85bd9080d814abe0021a0800e4b1cb87c80b61408c000b4080002b166228800a08028750401dc804e080219700265880360811471001e24807a08027a700227880120fc05c00b208120f5000b408032080c3a700049c8016080166f237bd0806208003c7004f4c800a0807991000ca8803c0800a1390f06080360805ba300780c800608003fd0154c881100ea3b8006602b9b4003c71976401aa028af006a6,
  0x80402b0132c88024080008b02b100807e08003a104648480300cd45c00280800c77001764808433c0240036080392f0046e080180800eb10eb6508032080718700c0048088080451300c09c807a08006fd008278803c9182f0005a09bfb400300d6d74002a08002410293d8802808016c303cbb88014080026905b4f0807c08000e90854288030040de800080eec7800840de8800012081980b0000dc8018102c1c04ba36e41803aa374b0c002e0801cb5007368801a0800e9525b4ac8012081cf850013d0811e084108100006c8018082258900087c803e0b2238001008003a902ef68800c0800a97282150802008017cb07985080100801a030581108014083eb6d0002a880ae238564007e080017f048850803c08010f11bc99880660803215000cdc807eb2d110008e028e24001e024b58000c08005cf098700801204fc2c00020204f8000c0800c25013ac080784649300076,
  0x800355030f38805e1dc0c4012c08001fd0190bc8138080016101235480300807a15005274818cd7d504003608000b508000d30344a1001a042bfc00b8082ec1300060c801809195c005608a3a47000020809608001371051c481cc09705c00200841c1500008c804805d8ec0012080139d00237880a208fb49d00001c8070080f2f90002f4803c0c138c00b0bae2e400300800119045b248042294958008208004430131348062080327509aac082a61fed84001c0dd33400020802921011968802a6acc34002a9e4b900010080002f5b707080b63411dc0058080030100a1048048080037768439c80420815e39000e40800c10c728000e0386740010080074f1587cc8086080011969c460806a13752c00440a4ef4010e4d0d98014e080590300048c84ce0804d41016f5080320705a40076080e17f000960802a2f3dcc00fc50e8fc001e080015d08003b30127690008,
  0x8246410000cc801a08007e11465d082b80803599002f2081fe020e9401620806607008f60803657b9a401b6a852280016080134f049164804808156c700098480ae033ff000180816df3000180800c0be9980018096e28001810000ad12f498801208493c10003fc802031b0340028080009d08001390abb4d006202a2b0014e080098900267c804a04d2a000226c441c001a0814d31001358800a0800bcb49ed44814602dd8800d8080017b080020904e869067c08116b90049208008080a5290001f0802808001371860c080180253b0000636f5dc001e08000e3080015d027be9002001f6a8000a0263f4000c40f55400122993e8002603593c002408007797e96dc801208023ad04388080761ddc9c00200bf74c006a080194508538080420e7a740182033748000a08001c91b2a9c802c08026530343c4805e38f07000d20400d4000e0886d7d0000d08084,
  0x2d4a7000201220f0005a77e46c001c0815a91000e34801405b35400420801bf717d988801c0d9e00001a080051514e17480b408005770040cc808e081ead30000788276080199300300c803e0805bf101292080300801aad01b0808018080028308003b30141d1001c548808001a1c282c004c1abd4c022a0c1f880022125e140020080052903c7348082080078b4ef7b0802603338c0030080bc2300051481261c247800ee0803b03000f8481ac08ac15d00008c80480800e5d04ed64801c13fac4001206fdf80024080102b0035d080fe0800b1b0015348096080079f677c488172bd71ac01fa08039bf036f70801c080394d0072a8805c0800a1f004de08018080175d002dd0803c02151801420807d8f000ec4808408188c50007d480b008010b101cc94800c2bd2ac00760801c45159ee88048080dd9b000528803c054d8000021017dc014a080247d0007b88100134bc80072,
  0x3946c002a080049309fac08012080bc8f0013948046080146f0f4890809e08048cd00fba480d007ade400aa08083cb0041e080280803cf703f81080b408f2f802de0a7c0c000608009e307186080100809f89000540800e080ba610009f4800c0826ba9000064800c080017b0779ec80e81d648400444d4b8400420800751c7050880480800dd500eb2880a00af488004e080125f0145d4800e0805623002ed0800a26193c021c080a0db0016d483320800065bcd220800a0800a9300b694808a08001190113e8801a08010a5094e7c8012080219701e26080460981cb500000c817008a33370000648084bc67ac00160822a1d0000c0804a0801741005ca480ae0247f0015a242844002401fa940054080d2c70018e480cecd12d0000613298c0016111258000c08001d3051840800eb856f4000c5a85fc003a4ff06800420800cb300342c80d220757004e008f0d00150,
  0x670e00066236d240044c272a400ba0a183f9000008800a08000650800269049a4d001223ef20012e08006df142f0c80e4080b7ef00352c8160080c37f00033c80ec08003013b21e4805808011050171b4808c0803b2100bbfc800a080ea7d006eb8807808047ed00a87880243ce1300086085a6fb00002c836a030330005c063788002e085a00700029480120824b0f00022880200a1d3802140da130003006bfd0001e080046316b5ac802609732800527416fc0068080138106a7a480cc048ebc00900800a612b4e1c827608015970068508052080634301b75c808c0647ec00a80a2d34005201b1e00006af5bf4000e260128000a0800b650016a4801208001f79a3b008078a984b0017408007eb025b78818c03309001f408ffbad000028807c091cb00078080118d003e40802408001fd0073c8804e080de0b00732c80020800977001888809a2987c40008,
  0x310cd8002e0802ff9031a1c805a08027ef003be880545902800006080095500687c8228080122b002b5c831a081fd003be083e6ff00018c801408012290015148010080085911d44480f208bda80034080c0b500a92080923757c4000408040eb000aec8044080296f008084800c0801241021d24801e080431f004ef88088031d28002a9335dc001208016cf02cdf080200800e5d22a0b08022080035902f754802c08075d1000a84804808024290283ac8012dcbc400054536368002409b270006a02a74400180ad0f400cc093e4c00e6aee76800161e0c540026080038f0f0fd080a216eba40168345b6c00a008059f50044c4825e08000711519e08140081a02d0000a08034099c4800140800b570738b080240800029a6b26880d60800f6b33d35c80f8095bdc00a85668fc01da080c8cf0016b88046080575f0008c480481d9b5c001208006490048188024,
  0x1de1ec004608004fd0825f0800eadd8bc03a002913c03c8194ac4016008012bf00126c802440b4a40014034a540022081fd3b0000908024080016102e098800e03dafc004c08017f3000bac8002080ddbf002cb08030033410000a0322ec008c0820593000134801059aa5c00902fd02400920677c00010080001f31fce0802c3537c8004208951c0028080011b080061101494d001208006bb019830809008041cb001fb0800208032b300074c84920801c9900447882b2541b5c014a0a21f65000010808a08087a1002e3480300802a4f00355c80040390b40024080080fc1893c80300814e610000e4800c080006b3e11ec807808003cb00a62c800c0a64fd100000c801408167b30010fc8064080260b006f8480380801d4101328c803418b49c006c915e9400320806d7f011618802a0674bc0052b04090004e08190090009248012080042d587c70800e01aca4001e,
  0x754f4007c04eec4000802cc6c00060b001db000008800aaf6ecc002a08007eb00d8908036081d53900134480561b8fc80028080dc750052f880300f9eb8003e1ff0040016083faf90000c0808408d2fbf00001880380818da50002a8800a05c36400306f25ec002a01f68001b8080b3ed0018b0856805ff4000260efdac008ea5c9a8005643fdb4003402e674004802a78c001e080037701a508807e0c1d7c00720868ee5000198800608479d100003c80120802abb00b1d8802008011e7001a68803085a0380042660b6c0022080067f0aa88080365994840030080067912f8f4801e6ccd98007808012470151088044180500002a080010f986bc4802a080429d000e78804808001cd080033700833900460800b11223494804404addc001c081f07f0019148002038548003c08003fb15f800803c0afcb801a208623a700003c8014,
  0x80060709a644800e0c7f780030ddf8d8004635b86c009e08005110068808096082badb00020c80ba4a162001780801aa70156308578214d0000c60903c400040f52ec0026082bc57000aa0803c08008510761d88004080ecbf0007e0804408009f7001c188030a2e5b8000c080683f004ee08046044874010e296b680092089f54000c3b4034003c025f94003a2605b000420800a9f5f9f04802408014e70034bc8012080275f037c20804a08002d70800647005bfd003a2dee980044080049d0755508004081423d001d28808cdab370004e0df96c003a0800dbd004c20826c25b8c8002208b15ff0000248104080116f00177484e001b79c016229d098000a080db4300014480066588a8003008007e11745b8800c86556000360800e570017f48006022b780008080063d940bf8808208039eb006924801a080011508001a3011321008a08001916fd06c8030,
  0x63f88000c079240002a0800c915cfc54803608024cd0eff80800c080034704350880360761fc00c60800e21004450801605a714001a01e73000b8080402b011220817a5185a400621800013183a5880180acd36d0000088088020e680062080febd0001848024094180900003480460800d8d2ef2f08012080003d0aebc48048080508300110480c21c974800881afa480018549f18000c0800065080006d4c1581007a6e1dac003001ccb40090665b3c00182cb8140520080159b0ec4b4800225cf7804a4151a300004080d62d0066788008081868000a0849add00027c8024083dbdd000054801812e0340020080c3b50092e480220800f9508e248805004223800040801fd301f38080440487d80096080ac150010f48058081911700041480540800d4f04c68c801a3a39c0001608004ff485544804e080032b0800709006ca900320bc054000408066e30010448024,
  0x57e8b0003008002dd064ef08434031b980004080445900036080244772880008386f68007e081d04d00013c809a08000c508000df0351a9000608007c300d7ac801ac147e8000408003df01d4908020080fdf300163080161d553c00b60ad7321000008803c0804a81000680801808022bd12ca70807002a030006608157490000e4813408408fb000104855e021280012c080026b0078988018585e18000433cf90006c080037308006070057a9003c4eeb200072080154900165c802c4838a4006003d8bc01120804aef00048080b6080041904a7f4803453b29c00123230e8006c1cb3f0004a472d3c00240abdcc000cb05b1c00a007281c003e08007c300220080103c6ba00006080183b02b5e4803608115f10002e880cc087efa70000308056080316d0049b480900802b4b00083c801608001cd00b62882a6080059501e41481140788c402be080520900034880c8,
  0x273cc010a08096c100686880a6159eac002c0804cf102ea6c80a044c3dc00c0080011b00e0c480140800301017c3c805a2b35b800b40803509006e0080c0087cd5f000080800c085db350001288072093cbf10000348078080020b07b8148010054edc0050080050900f7fc802e0f54d8002a082532b00081c80560800d8d3f4598802201dc94012008233d50000b4819e08080150013f8827e087862500004480286bf31c00ce0234d000a0033b7000180826599000060803c0815d8500037880442ca920001e1290bc0078083fba70003d4803008006df6be94c80a246be50003c0800e090017488214080049d1b36308084023448001207d5d4001a080092f33029080363ba01c001e080299b0021f880660803c17005f74803c081b4d50003148036082cb80052461e8c00081225f401ceaedcd801ea2b3cd40002aa3a5000100a107000c0,
  0x2fc040000c080384701e708800808035bd01aa28800a21e214015e08090e9007988802e046d6401ac65260c02800800251009a8c808c5757dc0292080002b07c12880540803f5905acf0801e08006f72efadc803814003c0040080075500e97c802c13249c00160803e81015180800808066cd005b70803401ab0800120802a970015fc80180b5764005a080007f08000a314700100c60803a130083f48014080018d9ee72480a8084bf3b00004c802a08783df000028805e117d8c0068080088324e5e4819e08b4cef00002083a808001c900fbf0805204f5240012080319903e988800609a23c00141508e400182b2d1c002a7fe8b0017a083df4002e08304930009c08030030ea0005a08169e100015c8024080199700815481500c7a0401140800b9919503c82b4080026b00e4dc806423bc74002009493c00364ebfc000640800d03003df880aab603e400f4,
  0x1b1680114356f4001da080796900e91c80fe08000595a1bb0817e11dbdc013208002e30089d0836e02ca94000608002b308f6f8803a080429700399c801a114b60002e464d84000826e75c00580804dc90006cc80028339800078b0f33000644b67080066669f8400500800d8502ec54807c080052900381c802a0800a311d5a10800e74d36400d2081212100085080ea08005bf05b7748088082542900071480300828aa10002ac80020808b910008f8802807c09800920850c57000104824409186f700003c804a081461500096885a610960401085c534c001869e864002e08000fb05a9f08008496280002e0daa24000e0801b37000f8880280803059030e88800608016e10022bc803e69b090003a14d0cc000ccc1d340030c22adc002c080235910e13c805208001671c7418801e020cdc00ae17bd7000420802add0024b48036,
  0x80b39300128885aa080a673003fb480f60d83d8000809cb680040528fd800020809f8f001a148024023d3400541fb3440022d4bc8000020b980c00301e17e40034080041b014c94804a5066e0003c080058f0228c880120802c81000eb4804c03d8fc001402a6f4003408013ed03654c8012106cc8003c0800e4b0033c0805c1bcf38003c0a7d50005a331b5c000408031c706ef7c80c805ceb400a802727407aa02af20000408013370563e88020080018d06afb8800408007270021f080d804ede0003008003d111a3c0802406fc78002607963c001218cab80138d65e7800c00252b8000408000bf080015b08dd5100200803e1d019af08046b58bdc000e060098003a71accc009220947000360697340010071ea4002424fb4c0018abe3c40018080cea50009e480ba,
  0x4b75000120813ba900168c8006080038b004800808602e28c0082080f94f000150800608023a70ba09c800e8618180070073b7800b00800a8b08af98800a07d154000e04e658004c0803fe901284080120e343c000e08128000340907f410000488018080ca8d004ab880067bafa4001808002cf0094a4802a03d518001e08000c7011e2c802a08399bf0003d8806c08136bd0000f0804e0804e1900086480c02c4bc4000208000e30105b080f69545e40372086b000208594930006c080016f00d57880a409f7bbb00001080280800089218880807eb41cbc0002084ca4b0002808028080349100b8b080363d89b400240364d4002a0800bfb694878804e383d6c00aa080078b11fa5880f4086b9ff000030816e08022ed019bcc802608080ab0011d8801ece2454003c08d1fc0042080ae4f0001f0804008002d708005cf00639100200c71f0002a080489b003db4802a,
  0x806f8f0041f4804a01f858001e0800257139154802e08000e9273bd080200801609006b30805a0dcc940012ba4a680022c9621c00241cb8dc00063ee5600008080786d000a90804e08018071236bc82280801a7d01454c800aaabc500038059aa0010008005bf00c36084b808027a7003a308100021030000c0a4da8000c08009fd0f1d40809626ba940056468788000c066a30002208a74f1000024800e9ab4300004071898004e08042e3003cb4803e0803dab0088d080ac022488004208000290800049076855009e080f69b000478809a039c84006203cdc0000a0801ddb0e07cc80080800c2f019b94801008001cd03f42c8036082bef1000150802c176158018c30ef2001800d59a0028802a49003723786f4006a051648001408ff90002808000d3017760806008039af003060805608000e308004bd0131b5000a0360600018,
  0x80343700248c8006b4aad800120bebac0030289e3400120805afd013f408082092d0c00ba1707d801527aee4c003408002ab086f34808c2c3bdc008a0802e570005b082f8080cce9000420806c0216d8004a1dd53c006008eec6100001482740802519010f5c818008039ef02163c80240288b4000e0801565006a88802a06d06c003a08736bb00006080260a756c0022825330006812b800000a095bec0036080535d00468080242b5528010a08002230629cc8012897d00001e080023301b11c807e08000ad0550e88028206dd8002ca35ce0000c02fc98006a08040df00666c81e2025e5000ac08056e700aa8881320800bcf0803f482240292dc037e080468103bf30800a081de850009848038b6af8c00100852187000114804e080166d00dfb08006081259f000144800201a360002a9cc364001008002bd009c9c8078,
  0x7244c002a081c735000238801c080586d02c4f08024080555b006828802a080050b15435c801e0801a7d0efbc8803608256ff000174800e0c62b0002e047f1c00561285b8009a14bc2c03cec37b58014a080b0e1007964806a08001df094b90806e11dd24003c05720c00049bc574000608084230028f8804e08026c300066c80740212bc00040461dc003c080047f5e81ec801e19d1780026080453101381c800a080025f034788800c0275d0003e1d7c740010081830b0026ac802c0dd944017210bb28006e028f34007608001d30984f080b67649fc002808000b3278a54830c1f26e4028a08025b109b6a8809408000830800455028bc1003e3fb60c000a026d300012076014003c0809737003e4c8014268804005a041008006c080364d01b9e080522461140060080157f003edc802ab4223800aa08013f302227c8030,
  0x81fbeb000414802c0800bc308b904804c080cb0500537c811a080028d00796880b6080163d22f9c4845c74c90c00068deb5800a6080004f07182c80841257fc017007c13c0084082d77500013c800a080033d01efa880ba6ca3d400de10000350cdb1880c2420344003661be1800100863413000048803016fd8800080804a230004d8807879ca480004565ec00042080011b09ba3c803c08014cb00aadc8018740afc005003967c00d2080174100275081ea19a3c40024080002908001b10a0e9d003c080346d003624805a080090533f018801816567800500841c4d00009880040835f2d0006308072080e5a300143482006b659401a8ae860400aa25dcc8000a02cafc004a01df00001e028f54000a1271d0014a7b489c016e0a20c0000208016e50090ec80540800c0b00190c8102080076d135cb082f40807e71001eb8802e3b133c0008,
  0x80940900b684848a08006a30967f8805a16ad3c00680800b89006044802408c95f500001480721a492800120fc7e4003c31eed40016044fd00096043104005008382f900019c800a0402f0009e0371fc011802979c009625b7f8000c0800a7f3a3b6080120804bb300153c802401c2fc000c02763c001e0a28a0004e0acbe2f00000c80680800359091234813208007511675f08114052798024c05317003a80808003000200806008091db0019c0806c080016f018a48806627c77c00040a7a84001a01c720008808000e908002330519f10012439e0c002a0c3e8800360807243002dfc80120935280030080007f059808804e01cadc00c812847c00c40ec46c0134080059902e9cc804c11fe4400a26a2cf0002c080670300491880ba0803121001bbc805239ca80000603afbc0042021f900072,
  0x800133012cc8807601b2dc00f208039ef04779882be08039a10085dc804c0b50d4000c0801b91043e54801851e4b40012030108001a0d0ed4004808c7dab00001482080802029005604805008002e30161d4805408001f315df04805808001b137a28c802a0802795026cb880ea082c3bf0002f4807e0800aab1d041880ce10ba1c00180800bdd2e8a94803c5ea624005823b5e400d808007570d590c800e08155dd00060880a0094cf801ec01f800009008009a9005d6081740800851130c6880200814111000c3880700803a79023ef8804e08010f1002034807a8c0ae800760803d9100bebc81c20808dad001458801a0801e2f0033dc800c031b8c004061b12c001408cb479000034802e08003d708ad68809e080038fd78b448006052340004c080325901a4788008081f7cb00086880c00831b310006688054080cbc30003d0802e080154300c9548014081e2290012ac801e08000590ac850801e080044f003aac815c,
  0x8004a3003e10807e08121750001bc80800930ff900002c818627f7a8054c080076102b01080a601b6b400720c79e0000e26a3bc003a080094903e6708050080004308000b5040ab100283d9aa0000c01bfd8001e3a64040048080017b17ba948006780e1000125427cc00b008006b9030b6c8046080378d0211e081da1fc0740002035c78001808eb88003c08007f7017a808040054300001e080877100039c801a0808fad012c1080047a4768007a0800f7f0028b481d41a0ca400220804ac3012c48807a0a7a040222087a3e9000050801208150f7000ecc801608003e50302a080680802e030a0bb0809a48abe4010a6b21080198080eef1000da88016080dc9f00057c803c0800dc902ffc48056083c4730005c880d608008f502610c8108775aac004a08003df00e75880060800d7900bc5480240806bef000d2480460800f25014ef8807e032d8401200805fbd000e348002,
  0x8c6e9b00009080080800593003740801c100000b0800101683b99008c0804c790113f0803a081921100018c80d802cacc00246c41ac002a0c633000240800035061e7880b60800e870b5874800a0f38b8006c08032a7017730803608593e10001d4800801ef64000c0886f0300002c80300800b9b0046b4800a0803217000618800c083d1e70001b080380800649010100800a2f751c00ba0610380006068d6c0036159300003c0d5168002645550c022608002b3080036d00cab103fe13e554002244ed1000e0080039700e7b08030080546d000b9080460800aa98de42480121e6a2000200805ca70231e08018044e900022080018d01422c800c80c3ac004e02f0e800020826fb30003ac800408009f704b5f4805011d1ac0022081b8cb000a98800208001910800241020fbd003013d9bc005e080289f009408800808000c5099458804012b5080006080172300f834802c0331c40022,
  0x8008dd0774e8801c0800f31001a70804208014e3048f3c813a1572f8021c2bb1c00004080010101b10884da09f58ad00000c80240800137016a9480025a086800340801bf70d0bf0806e0286e4006cba0364002408005570e9b6c801e0804e910380988040080040f007488803c9fbee000060801a3f007f5c8066080903700043880c805fa280048080058100b5d8802408050a10051a0805e080180700b2a4803208404770001c0803c02ff38004e1039fc002a0818bad0000f880640802fe700d350801e8cc6dc00240856f1b00015c80c80803cc70046fc801e0345400016086b15f00003c802c1087b4001c0814d410003b4817a08043e7001d10803e08001e7014dbc807005f79c00244279bc004847181c001a3ae20800f608019ed02ca7c8120229e8c015c0f10cc042c01f1cc019e080d5f50005908010044b500006047214005408065a5003fe48006,
  0x802bf900788480d408009c0262044f2800620804d1b00075480100802b4f000fe4800e080e1c1004bf8802e425fac002a08000c701e9d8803e0ef6e400f0129f8c015a03a99800fe466b7403d6020130003801c700001c036438002c0448f0002a0800805008a64801c66e484002408008152349cc802a0800c5f849e28805a0813ad700012c80266cf0c800820800dfd7bfb7c80ec060224007e52b070008a082d6d700009481241b984c00840802c77000b34802013693400768fd1200062080135d00436c81246195fc0314080406d005c6c80ca2ac5b800a80804c4b001ba8806803a58800040800e7d5cb950802a0800b931a2c148072039b2800cc0805ddd000de08078080922f003f30801ac3541c001e0800f535a46c0805a080016100e03cc0241be41400b20f6120001a080013d02a16c80060800a75057620803c,
  0x88959300005080cc080115f001648805a08007cf0a7b6480940800137026ae480780ec1240030084a8e100012c828405b11401f801d50c00ba5cd5e00082080dded000864806008000650fe0c4800eaa57c00010080ca4b0001e080320ba07c007c2d64a4001e0801feb013a288056080279d0030ac8046080002b1bd05080120800151055f5c807a0800d870042b8812a08007550093cc80ea08000ef02e05080260807bfd001234801c080006b08001015f540500423dd298001a0a1d3750000148036d5be18007c08007e10094508018080004304e9c0802602b78c007c5e6c74001a0802fcf0349b8802a081124010659014802ae0aaf3c03000802d65012e5c800608000476fb2008024080015d0c357880400801b230032e8802408002ab080031d008f71002a080023308003d100b88d00140805fa1001f948024d0736c002e516ed00018080275308eb60800608003f1003b1c805a03ee2000389e27300016,
  0x21b04003c0817e37000684801208063710034808714d458d801a008001cf06d568800a9f4374002008006f1010c0c801608f40750000188012080062b0125ac800e02468800280800e95087c4880544412a00048711330000e04954400180800d8d0086fc805a0981a7500001080041508280014080975d0004a0808408002dd06f57880722f4994004203aa5000247aca88003a083ec350000cc808608135cd000ba8804e08001a30800209023b7d0046080004f0f12c080c61f35e400020a40b0001808000f1080016700ff81001208423050000a480de080026b01b86080640803e6301c8a88414080050b00ec708084080078b08007b5003049006c0801051004590800e080037701c16c8012082ea03000190807c03d9980044080a87d0026f0803c080408700569880600e08b80042080ac390022848072080143331a41080720817b4f000be4801e080021d0800509007f1101ae08081b3005ed4808a08003f104452080aa4bf1f4001e,
  0x11f940008c01b418000412ff60004a7056dc00ae877cf000a6080127300a6ec805c081c4410000dc805e5810d000180c63c000060804f2d01afdc80b008e6ccf0000148058080152b00a50c802c0800acf0057ec80482292a400462402d0001a08004fd29073484800800edb00cf8c804c0be0440290040fb401d4080082704f154805808468530000b480181227fc0036080756b0016508018081213f0008a080420803b23025af4800e08004c713468080343db8e8000e08664f3000044800a082cecd000858803e08029030109b480180800f251b4124802e0bfd6000180800373c20f70806c1b1e18002a09300c001408015f7004a3c801cae834c001208001610b6d008036081f3cf000b1c80a40410ec002a08001b1010e288022166d1c001a74ba80001608112e500045c801eca85b80048080afcf0036a880b407dd60001a080038f007ef480e8,
  0x80002f0800481073b69001e080443b04400c801c03d50c00240801a6901a934806e0800175087890801e21eec40040085fa790000fc8014ce596c0036089c0000100206a0001a0828c37000dcc8022081bbb70001c8802498d4e00018619cb0002c2a7288002a08c7cb7000034802e08042970004388020080059f735d28800a07a334004222d9d0001a0843d8300013480720eb568000412fff0010a057d84005e1f61a00008080c09b000190811808078590005a081b808a137d00005080585cab4000782c4810005609add4066608020ef0d8f088024080151708cd1080248814880010796008000c08077e90003308048080266f00570080140800af10024288054080298300503080166eb824009035214c004e080025708002e302db59005c08001b166d970807850836000300801d1b181f408010bf9d60009c6613f80074080028129180080a0,
  0x645c68009c28b550003c19227800040805045035850801e344d3c001e0801615006858804826f688001e03cbf4006ed084f0001c08001c9058f388002080021d08002590132a5007008001fd490554801e080048b05e7888032080577d022db48012024a9000222b368c0056081733300014080840808c7b003238812c1c5260047e080107900cb0480e4757e0c00fc08000df28935c80e402c40c00ea08007e1072738806c080013d1ec4b080080fcda0000a03f69c00120fd248000c08000c127fc908032025cc4002a02e918004808001330800185030cb90022885294000c6adc04006e20c470004e3e2304002e0941b80080023ee80012083688100044c80040778d40014bf05940072cd40e0008801a7f0072605cde40168080137b00320480d808007270024cc801474ac5c00360809e53008ef08024,
  0x801ad70226e8802a570d3c00363af8f8002408048f700064080287323f0008008009554a5fd0802806ff60003208781fd00002c80060b7910001809280001000800265476a0080780800d017b38708014514888003608004c70084ac8004080109d2878748024035274005a0737e802cc0820bc10003a084180faa7000d82b140000140804b0d0015888048030cc8004e080edc500046480280801b7f00354c803c04a37c00680469cc003c0c064c00760294f0000e01efd40054080891b00650c800c0800067080009525c9ad005a0801763000fa08028080c9eb001d108008080963d000340801e034ffc007e16c888002e05265c003608000b534c2c08024080139d05c328800e07760c005e08136c900012080a20801d9f0304bc82ba08006535357a881120800ed10022bc837a0801391003cd081b62285bc00cabbf3b0005a080089b006444801a,
  0x801c8100576c80540d2a5c000e,
]

theorem S0 : RSFrame.seg 52999689000000 52999689997834 0x410400000110500114000514504100514554154455115145145554515155555145155555545115555155515105545545155555545515554555555555555545515545555555555555555554555555155555155555545545555545555555555555555555555155555545555545555155555555555555555545555555555555555555555555555155555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555545555555555555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999688991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52999689000000 52999690000000 52999689997834 0x410400000110500114000514504100514554154455115145145554515155555145155555545115555155515105545545155555545515554555555555555545515545555555555555555554555555155555155555545545555545555555555555555555555155555545555545555155555555555555555545555555555555555555555555555155555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555545555555555555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999689 * 1000000 ≤ n → n < 52999690 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999689000000 52999688991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999689 <= b) (hhi : b < 52999690) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999689 52999690 RSData.cov b hb hlo hhi
