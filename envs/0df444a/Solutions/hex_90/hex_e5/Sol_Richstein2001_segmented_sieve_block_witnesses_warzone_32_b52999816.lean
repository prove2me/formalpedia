-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999816
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:11.462763+00:00
-- url     : https://prove2.me/submissions/d050aaf0-c2e5-4899-af7f-624622845007

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999816. Every even n in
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
  0x80059508c7dc8004080022d00bdfc80145f52d4006c08008cb2fcdbc800cc7648c0058075e04001808001752235fc80060800c5b0145c8808ab8416c002a045060001808005b301887086140804223001798826208d5f4002a0803daf0085b08014d713c8002a08002231c30b480240803e2900085c8058080028d0126fc80380780bc0028080cb1700060c80c6394350008a737364000c0ac106100000c800608022b7000978800e080bf8d0007b4804836538c002805ba1c002605d5b0005a08002ef02857c80880801a110e8e848042bcb0f8001ebb0614001e080070900ce1080060801253322e54800e95b468001208000c1063bcc802e08004939c95b88066b447f4000803dfe4002a06eb18003c08451790000a0803c0800c6d3c65188066080101f09fdac802e080030100f180800616babc000808003130342dc805261f5c0002c982c881638,
  0x811baf0001088006080045d015edc808c08004cf060b6c80d2acb11000be02bd04005a2241600002080310906d6e483161f6fb001640b0ea910000088040080251900307883b6082288300020c80300b3434001299daf8000a04104c00020803299000fa0801c0802897008508800e0809df10008448048080560f01015480422203a8008e083a06900071480560802e5b03b2f0803402b548003c1b23d0004e09363c0002080715d00113080280389a0005405d8e800540813b110026108090c18330009c080115900526880b608028c10096dc806608002810cb80080c4080bf710003d8847408c7717000090803808011d73fa9a08040081fdf90008a080420858f870002c4800e080022d06640080540800269ac796881660801c99006dec80120230b800060d1814000ed81840004c0804801000d38801a7d5b2c000c0808c39008e5480060801c270018d08064082188019a,
  0x804e53015d20805008000b5025040808e080312d003354833e02efb800480817807000a88802a08051a10002d481660807f430002b880240820add000210804a0802d4900093480660800e570fff7080ea0801d63000b6c8226088618900015080c0043170012609b76bb00000c80620805b9700772080161ca274003872bcbc00460800551012138800808133bb000158802e7c0ecc0018080259f004224808c027584009c080064149aeb4804608001d3099900806e0c9fdc02080bcf04021212cd90003008071cb0030d08088c89b8000020841eeb0003ac80700801ae30044c482420805aa30005c8821008009e302a728805e080899b00b55c8002080022d06def88042062fd400820296d0000204357c00ee08081c700cd50800201b914002826f43c000868a934001608010f300f0c0803850a670000c0989be3000028800a5eddb4005a0804799006630805008000f12041d0807c,
  0x80386500655c800a15f4200096082b26b000c54800e0800a49001e38801c081d0bd0005a08018041d300062234f5c000a0bac7802dc080014b021d20841608000c50196cc803a9064800048081f34b0004b08014508f4800a221f25c0066d17118002e6b2254005a08024f5077e98800e48c18400a80800d810a00fc80b40850a010000ac80161799880062080373f000d7c802808009ad482904801e045258003c083ed0100042080740804e67018908800c08003d10051e0801806a570007635589c05f018e44c003a0f2fd0002cb82218005e080006d5b6f7481680da1540002ddff1800821ce9540104080266902fc9c8048044434001608061570222c0801a08003a130774480220804e37003e8880ae08001fd025fa4800208000a301b9688028025968009808001011eadc8800c080078b0e2b1080103cef100048082c4970000608060,
  0x901dc0034080065b9842f480b60800175080052901657100040823dfd0002b8808c1b8c500028086b7a3000060803608002dd39fcb480620826dbf000f508064060a6800440800443012a60802e3e721c001808010b103c45c80427dc610002c29d1e8000c7c3c6000a20804c7300217c826a08a243900002880300803605000c688016567bc4008ad4cb08000e080f82d000e6c80b208000a717509884a6080240500e86c809608127df0001908090073b100022db7bb40006081e7ed0000c0801e08006a118a8cc809608106450007c8801808004c100d428802a08008c3010a7c806e2545b800b408005a704ed9080040800f0b0089e88012083021100008480020800d4f005620823e082c09b000174800e0f10a8005a0803d2100e0cc801c03f35400140800e1d00751c806406c4bc0008065654002403377c000403ee74000208019330c54b880347ee8e000020bd41c0054,
  0x62e7ec004e08003c700454080a20806c730013c48028366834008a080009d080043f01a2f90018030918012c0801069161670800605d81c000617599800240810b2f000a5080320800f6b0028dc802243d3880080039ec800664a640400180800ef900188c80160800a49030a20801208004930035648072121e78000c19164000320801bef01145c802208007bbc7c75880a40841525000110801c0800989001f68800c0ffc000078050310000808001c1041f008172082503300102c842608038c5008c108030080166f0011d0809e084ea3f00007480ca0da8e002de26eafc001808d227700001c801808005f30879948024108fac000a265f680002083460d0001cc807049040400080412940022043230007e10ee4c004a0c992000120810843000bd4803c080160f00b2648042080099b007840813c08009d913bd38826a451e0c01e201bbb00006,
  0x811f8d001e44800601a69800368c70c40076081bc710000f080140804fd9021c2880044485c000240800199080048b01411900cc20bc200018080038b64083080022dc13400360805cdd0055c080182582f000106fa4d000120997ec000208004fd0f19e88018080d76b0006c880420805d6d004c9c803c71428c0018082fc4b0003f4806608005510d8d6080a814c090007208100f1001594813edd65d002f8080022d00e88082f0ca62e002740fead80032080804002808000b308001c9025b85003c755ae40026c1c840002a2842cc004e276110007ea1a22c00181304b4007c080021d06954c8026080040700b360801c334458001808057b5008da8802a111f2400727bf540003e09f7f4000a0800647005550802a0801e8f069ccc802a9772980042080335f00047480cc08035d501a0ac800e08018df002db0827c0800a2102baa8843e,
  0x802fc3000a1480300800029080007110803d000e080191b014030802a080238300389c8112039678043280c5bc006c1b2664001e0800283574a40802c08003c704aa98802e082e0010003fc8002080154905ace8806a08013ed03840c83120804d41006f308036080269f08e8248002aebaa0000c1f3bf800420800aa90dddbc802a083334f000410803c0818e87000578801808042dd00738880ba4ae4e400464b6798000e0800371010c4c80060800329005aa0800c1fbe7800600800dfd015c28800c1e3070000a65f3c4003c08010fd010b6c80207fc7ec00de081a945000458801e04fdec00060d49e00012b2fec400041db0ec001e08057130006a88026117ed4002a025df8010c0438000026080094f01c0c481540811be700014484c889715c02640809bcb000804806c0803b7b00d5e480320800bcf086738804208007d300e764800c01a504003a08013ff2635f8804a,
  0x80077970a08c8040080010702e04480602b338c006814897c005e0939c13000018833003628800382b4cc8007608ab94001a08aae2b000038809a082d9f5000054809608007ed0b4e58812e08000a7a40224805497ea4c03580800dff0013448036024e58003e5c649400304388740064080024b080037301f9ed0014080150b0016cc800a2b279800060800e576c03fc801208163150012788026097a947000014803c77117c00480cd5c39000004800c103e0400721c1098000a02543400660803457001338806e07ac74005e0800b890060f080b01d1910021a080021d007a0483020800ceb00e318803c21c560002e08000df03c684817631872801180f3918005c810a10005808006530063c080021963c4010808002f503775c800a37f038003c44e020000608005950106bc8032081d7f7001810802a652ef4001c381ef4003c,
  0x803d9702eb24801a08018710032a8802408000bf08002b3016991000409115800121fcc74008c01ca2c00c051af6c00b208000e903277880ce0803bad0005a48100080009d034f2c834e08003d10a5e108140038ef0008408000bf0c1b988060080038f01a9088052d93884005a080095909afb08026087ac870000c4801e0aaf18500000880460cf564000e08002f90779e0801e07edf4000a080260f0972f0802a0cbfdc0012080a81d0003d8803253354c000608007db026488800a0801337003384801e2c8ea8004ada73bc01fc080746b0006cc809608007bb4538a0808601b9c401320867b4300005081c603b37c022208001bb08002a500b5e10078080179f000c30802c08004e101ae48802208a4a40068080037108003d70055850066100a78001e4e6ff40036124f9000c42a2d18002c0800b0300257080480d7aa00034082159b0000d8802a08046df0047648044a3c904000c,
  0xb9d78000608257bd0002ac8042080f93b003b88800c08018b300ba60803c08004e1126be8810a0b7db85000004806a020040005408002e3006228801a2a229400305723a4001008003df2dd98c807a0867577000230801208009850411ac803618f220015c0801c1900129880840804ce10003a08030150f40000c6adde80030080033583cdb88052080161500285c800619c638000c0801d35017e80805c09d89f300000881b002d298052c0921729000030802c088148002808ce6800141ac9c000160829f6500093c80720801aad001dd0800c08009a3007f08803206d3e400520800f4f000f30804808008db07e48080120801085002c94803c080534b000d2c8012080110500294080c808059e3023f5080b801ac4000900b4ba00006075d5c005a0ea36000080810967000130802405f2e80036080019100df6c802808001cd143ae48008080098f008c148030080636d00037c8028,
  0x82250700108880400800a7b25b2e88002080007f01f2a4802802e5b4001e080132d036eb8805a489aec007e22bd9800d2080fef3000384813a080cd570006b0810c040ed8003ec147f40006100bd0008e01cbb4002a080b8750002a080260656fc006aaeda40003802e0d00040073110037a1228e400a608ea97900003081320202ec0116080095f2a578080840496d8001c1b92400042024ce40044080257300182c81d2649950002c038588001ccd41000032080067900422c8106080a3b7000330803c031968000c01c800004e08026ef000894803c09ea56500000c807412c09400180807b8b00133c8012cc9bb00030080148d05b9d08004080023b06e0588104080013709c74080160fbe4402c003ae1400ac0800be10014dc822e20802000aa0800cbb0157dc820e08010a5006a50804a0800b2900212c800a,
  0x801c4b00f9108004086d18008c080036d005c50806408097c30056588024080052f010e0080080848f6d000430804608008c30f0f6c8072081a23f000180802a080decd00018c8042080003b080004f081df9005408011a5008100809c076638001408000e544246080045361d8003c0800427018a2080300800f9500174082ae08037a300624480f60213280076a0aa9c004e08017c901e6908036944d84001a4da170003614b334004001ffbc0032072a0000100800f59039ae0807e080045d07c1648032477e80002a0800fe9053d648016528c00002408008bd00205880da973acc001652fe18016a02a9dc007e04b3880024169fc000ba68cdc40022080055d132a9880e408001fd007a4080a20837ce500063c80121824480006080c2e3000204804a04b2780028093408002444b9e0003202ce7c0294081956b0000ac8234080214f11b58c8132,
  0x80fc61000120800608012af0341ac80023fd69000480801091058d80807808127070011f081020801bd902434480763683a0015c081eea700085884f224cc840042083668900078080540805f350059b880300800a31001788806e01ebb400420802047003328803c08129fb0045e080160814c390000b48002060610002408012410f0da8803408003df0740408270080abdd000720801e0b72ac003808011270298c48036080306706e6488004080060700594080140804aef004b88800c080098913f8808018079ed000220800ae7002de4806808000ef08002d706cf4500300b3704002a081c739001328801c080194924f27080aa5bc17400ae0838cb90004a0817a0805b67008aa482c43ba3bc00b208009f70051c0803c08002a500568880360802a890026c4802a3e4738000e0237640010a85a6c003c0800313036c8481800800095051d44801e02ce08003241906c001e04c318025208000a7080032909c9f50012,
  0x8044230142e48004080349104fc5c812c026f0400080811645002f848024080167500389c8022080010f08001f701b54100060b5d1c005c082376b0001f4809001dda40004081cded001cec81a086000c017808002c5230eec80c6080474d0118388014cb5850003c08330e300054880f006c0380132031a6c001e0801c27002368809a08002332dc9b48032c2cda00034080668b005b6880a808004690a990880244fa3a00018080101f02f4f08054080cb09001728800c0b2350006c0800b9b01f9f8806e19304c002e0802e930271e080200801e3d00172080760805cdd0013d480c808001fd00e8048052d40d0000660801d9500186c80922715d0034c080597500b868810a08b993500001c81ea184e90000eddff24000c0808c5d002edc802402678c00ae4b15f800fa08000c504005c80060800c830045d8801e01c1c4000c0800301005bd4802408000ef0105fc803e0807dbf0003208040,
  0x803c430011a8808408002f501d780800a06240c001e0df1d0009649faf40002080b6ef009a00801c0800a7f4e5e38800c0732900078597240004a080a17d00583c806a0800f310056e8813236e12404dc08003d107ee54800610d470008408015653319d880300800a61009448801c080011b03b190803e08007cf176204804608000ef083fb882640800199035640801a195b6c000c08ece1b00006480040812f77000114803808054b301bae4800401b0b4000e0a7197f000008801e0a603c006408289990002f480d2d6f7d000021ab5bc0082080010f02fe68800e08005e723225c804c080560f0038f4802a08009ad0082e0851c08010c115f79880545811c00006080420701d9348014087ab4008a08001cf01901880180808e750003c88012097ff40036110068005a01e7c4004c0800cf70337d48008080016f00dce480cc082d5990002248276082aca3000598803a20d8340014,
  0x8012fd0031fc806042ab44009408069b5013c14808408078a100029480ae7eb46002400801a2f02c6a08018b6541000121d8bb400660801843002280802c08190f3000c98805206c00c001e0801a6904c338826c0800d1f01fc70802808007c30041a083b4335bc8000608026f500e85c805603a700001e71ff0c000a08039910188d0802008082090141d0800c051f08002208f064002a0804e8b0012c0800e084589f00028c805408003130113d48004080003b413de4800201b1d00096b55c94012c086dfa9000044803a08bba4d00001880320725bc006c0801a2d0c6d5480f0b00cfc039608032d1000a9080060800e9b024d7c80280801f1b00c78c80540d356c002a080227f03fb8880da14815c001808136f900346480302eca5c007008020470292748030080637f016a1c800208005d5034f7080340801ab11c09388086087512d000074820e08015f7002040817c6ce5480060,
  0x8002839c21b48074080045507880c83ca0db678005a11e89c000802683c0054080032b00d5748076080008b10cc50803c0801537002238800c080033d0d86c080240807e2900163880360800d8500cce4800203074800640800101389f40802604c7bc003008162d90003ac8328080028701223481580804db300074c8058080aabf0059c4802608000bf5dfab880240802a970411b0802e25920c0002080378d001930802e08042850059648002080007f080016106f131003608938db0000a480305075b4004608030850012a8800c08138c70007e080ec0801003002eb8801c333ed00218ab352002c4028aa800460843e40008080f79d00017c80760800de50099f0802409ba180030a5fb2800ba10092c002a08004eb2dae6080300800035080044f05c701028e080031d6583ec8098ab2e4c00ae080a26b007cb880660801a11001234800a08005d5005a78803e082f94001292b6e8001608008c3078bc48020,
  0xdcadd80032020d2c00948c253c00d8a7abf400200802d1f012fac80b20d174800d408008ef001c70800c0861a270000988006080232f00077c80060801f9d006a60801c08010a50025c8809608872390000e4806c08002a50259a4806c080051b00345c80f0080004708d714803c08156a70000cc8038080150b001bf483dc0802441009b4c818c11de94000c08000e9038e8c800e08051470016c0801002fee0002acdbd8c001a0800943594118801014c958008008003a90292b8802a0588740102ddf620005a0801f91001e1c801208028bd0939b880660800649017e04801008000590307bc800c25344c003c2d39e401a42f295c02d8222dac001804867c004c01e594001809eeee700000c803c5a441c001a0811e3d0027d0805a081684d00050c80240803d3f00052480060813d510024688012055d140006080509f0010a88060388bc80084080db670018508106,
  0x8b1b0f000064802a24fcf8000a2dd19400300802a6b000f3c80180800fa700174c805608004250800445010659003a0fcd44007808002ef020acc8072071c70000c08c79c3000018807e0805a7f0003fc800c026ed400420a75e0003615798c00060800a8b06f528800273a08c000408043b500336c801e080243d0f2820805601a644001603de48003e06ebdc002e0800de7033810803202a88c002203343800f002eea8003617940c005684bd7000ba0800061041384808e08000a708000c702718100060801543007b248056d68428076808034910102e8801c086608b00024080560807b2b018e248018025ebc000a0801733143a90802c080028d0ae238803c080010700fb008006068af40072082e9210000d0800634651c00a2080002b062d408004080030100d6c8801a082112700094c800a08000a30285f080782e4280000e11b76c00100214440036,
  0x577f20003e083a42f0000bc803c02ff1400060822b9d0000a0801201f75400040be34400a81502ac0030080013901995c808c363a4c001008032ad00095481040650d4003c1209ac00900204dc000c0800cf100fb54805e080179b03811880e008100070018b88004080c2d5001050818668943c01f4081ae8d00140c84360890d000a208004d50233dc802a1f0b780018061b780020b27258001c0801ba700e910801825ca40000889a710001e021fd40004080011971694c80540826dfb000e04801e02cb08002c0803103007d30804c080058f220de8804a08000d308001cd16df4500123673600018083361d000110828e0800599002da480160800623098d78804a0804b3100b86c841a08873a900002082ca08041cb0027a480d60803d6f0007e0803051810000180875e2d00009080360802983000ccc803e0b69180028021c78004e0207540020,
  0x802417003cc480300b8ea8f000004804608033c1010740800c9a330800180db40800cc06e16000e4080000d173568800803b098000c07a350002a0becbfd000004805808007cf2b9c74813812ed0c0198136104002603e180003c0800b5d01bcf8802a393ba4005808002ab00b0c48002080051b03520080660800abd004334806a080351d056160811408016bd0908b88120080118300199883e60baacc014a03e5a8005408000976acc10801e79de3c001e0401d80028af360800363c03b4003216b56800340800a9f0044708188080b377000ca0803a0800175080017f02d12d0030105e94007a080004708004eb07262900b4080052f2e2bb080361eb5240024624a6c008208000fb1c9878800e080107b0293a4800422bccc0036992148002a107694001e4c0ed800ec08023b1082000801804171000a001bdb0029408020ab00166882c4,
  0x800a13077ffc802801c6a400c20a2582f000010810e08003a9009034800a080058f08fd008062051acc001608639cb00009080300801fe1110df0800e080281300acdc8058080491901a94c808c171a6c000c18ca1c011476959406ca0be278000c09e520002a08000c502d23480060800043095e8080320230540022080051b7f5438802a080079f013cd48054045b7c000e08061390056c0801c080307d001ab880080800eef1ffb2880b40828ca90002b080280b13c000ba6631bc009e01e9d00048081c6bb0017808006080049d0ec6e48072665f90001c08003371f4ec8801e01de2c0002081415b001048805e08003fb00a65c801ed20ae0001e082d8090001ec80320802c39001d8081ce0800089d4617480540dd43400600c6994042c08018ad007e8c80220848c67000120800c0203e8001808001a508006d900979900360828df500033c80120825fa5000168807808002bd0291a88176,
  0x4893400a203fce00028055770000864cfc0004c080066501edc8801e097a4eb00000c800208000494a23d880340806b59001800804808001af04e990801206a7dc001ecfe97000420fc1a402de0801051006d708016080d6c30030e4806c0a98240048c9f8340024080003b08000c54f1c950036080234502ede8801e301c440014080052900a31c80ee0808dad001548802a086ba9700002482760802cff000af8804a080f209000b6c8048080042d00e3bc801c0805ae500042c805c0f4c540066a0ea480028a0c75800f0080232700754880d4080b91b0007f080b4159638006008002e7080045500845900040800a99017e20807e084586900003c802a080100f029d908038311c200136155b14038064f31c002408239a50010f4800a0840003000078800e0464bc001e08002410980c08072955a8c008e0800065080010f4da6c1003c08aee3f00007880201000119025fd8803a55e5c40008,
  0x8001a308003770192a50010080230304a37c800e6a3a90000c0805d19002ea880300803c97017fc8800a06b70c007a0624b000760282540026082261b0005c88004199770000e28a9140070080016f0f59c4802647c6a800040800d8d0573c0800208087c5000d1c8006036f10004e5f551c0072080179b005890803434c848004408003b3015c40809607af2400fc08005cb007cac848c08ab16d00002c80049a560c001a08005112972088010080183505443880ec04c270001c0806c3500184880900800989376f38801a0bf77db00000482ac0b1514000694f7e0004c0800de506bad8807e08070a5006c0c801e080007f0d7550801e08005ad5002448048080055d3ea69c801e0801f9d000c48803c099db000060801ec702d9b480182d027c006008053e90066fc80023d7cf0001e0a12840004080158304263c8050080631d00cb8c8010403a9400960800821271320803e,
  0x81f98b0007ec808c0a9774002e08004a306076880300800eb70ce32880080aee48007208130af00248c801e01b2a800283767280044087ebb90000d0807808081df00080080be08dfded000024835a039f300036047b74002c3f638c000c22b974005408a6f9d00001c803608035bf0036e0802433a8c8001c08070c3000c60800808002873bfe70805a0800e2f00251c80664820f0003a7e9b04004e01aac0002a080184d00102c800e10000e32c459080600803f5f011cb080d20239ec003a08007eb003e28800c022560003e080051501352c8006056a580042081406f000f4c8030024e54000c0801159000f94803608002a18aa7b0808806c7e0006c73f1280008082991b00011880280ca5a800a2232254071a0800a8b00ba9080c6081a6a100009c808408000df382d04805c16dbc4000a0a01d0002401d65800aa18d0cc0054,
  0x806157022ca480441ba76c00f0080badd00099480a0bd90e4006008005a7008574808608076df0014e080180816e41000130806621c464001006785400fe08002e3040a0880a6a8618c005c0801b3b001ad4802e08225310006a8816208140650000fc81320f24c003860824ee900058c80545e549c006a08001e700b928800c080721701002080382be1f0002e0801a1706a404806277b3d0001e0819def000fac801c0d2b04009e080009d1e5ea080fc2078a8012408002c5116b2081100808e7900e980804e0247b4004208009e302d02080a6080010701040480143ecec400640d944c000608007b5005e38804e080470f023934802408076550017f480126b7d5000480800e5703f180800e08a5ed10000ac80040c048c00300847a6b000384808c23233c0162080025f012260822c859a580414150120003c080194901d928800e034694008430f5fc001c,
  0x20a64003c20b984010608005cf00c0a8816a081b9530002cc80e208000c5080010d0145e1008604f69c003446bdd400080813e7d00038c8016123510027c0800aab02e518825808018770246a882160c405c001808700c0038080139338b264806c18b45c00662dcb780004100006108000b302c07100b008369d1000130801c08499b100019880080800ec3000fc8803008004b12b6a9880102ff5c800920fc5bc003459b19400020800833080092f001f590424083247100093080122042640042066168005008174010016d880221f2b1c001e0807f19000df8805c1781b000767987bc0056081e38000408000e572b0d0807808002651026008078080383300eeb080620800d4f01223c8048b0efcc00063b3f50000c0800f17004358805a01bfbc0004145e3c00800bfddc00dc0807c810028bc801a46de10003c0804451001228802208004cf0a392c8030,
  0x364014003c0801e710024b480320800b99793fb8804c0800089080018d01d401001808005573be7d0800602c034000c0761c400126b9c880050080099b3d4e788010080075502b5788056167bb40016080b8eb000150803c08937a9000048801a026ca4008207a4c000960801597017ea480021879f00078080892300032080120adc54003c0803307000c7c805a08089b30003d08036bbbf8c003a18000295d7f5081040514280070080026903c198830caea230050c4c3328000408064390008108018080172700432080329eb6f40010026574000c08000712b82348026081878d0007488088030f1800085370b80042085554f00007c800408045050012b4802006fd3c00f0032b64000a36e62800360873847000054804a7004a8001e0712ac001203ffe8002a027e440006080040756eb288064b1b3d0003e08002ab028424806c,
  0x7ce6c001415e5ac008802c19c00184e69cc004408021d7003854803a1c5a38004208009350576b48060080ca9f00594c8026080011908001b700d89900be080281300251480540800aed02d624827803484c01e404c584015e8d2b70000405a318000c080f02b0052508038327f800078080084117cd70805808262000781fc41000840809ded0007f8804a0268fc0030456f9400b40800d0f002494819208009773cec38804208047cb013b148016081eadb0006a880380804ea1001438807c2a78f000080800175009c40807006c120005a081cab3000c848060080010d01c71c8054d667c400060804031016db8801822ddd801281c2bd80022b4177c04ac08259d3000c64800a080395b0079c88072a189ec00440800443342e5c80760440d00050080e3510005b0800c08098050001b88028db4db8004e142a0400486dc0a40084,
  0x806bdb002d3c808c7415e401860803bd70080988112039a1400aa029960005a08000ad08006ad01b46d005808140090001bc80aa36ad38053e54e634002602bba0001c090ee8008a0b493c0014080efad00286c8054102a24002ade1d500040875c1000183033c0007e6484a4008c19b52400220774a8001e5c031c006c08000bf030d2c82840551bc0024bac994005e0859f9b0001f8810a08004c106bb3480b28bacd0007408565c9000038806008028f7010a6880e40437e000cc34ff48001c0803fbf012cf08350080038b00c65080400800ed100ced080060805243003e4c80920803b5f04cdc0804c08001c141a7088044ac5820000a02ccdc009607d5e0000c080344500976880a2080082341ebe4802407a7fc011008000a7029f2c8172059ad800fe080014b01a984803608782230000d0805a0368540040,
  0x8120a900103480460269700044080686b000e38801c080142f0052b0806e0800527043f3c8208b4408c00d88e449c0014080009d02ce9c8040080510b01479c81560618000482031c8400180801e2b19e404802a04fa38003002ac980022b0d504001a080856f0030a08046080040f00a47c802408069f700023480180800b23210c0c80380ca0240042021db8014414f3e000240811813002828801605a4bc0218206aa400fa43f8d80024081f55f00084080064ca6940072080048b060ff08014882038001808018a704f0e88046080425b0268748024080096b0ddb5c8240027bdc028e0801f75027ca88038071a98006409f8d0003c030048002c08015b5003c8080400800551024c008036b8d21400ba1b2760001aa44e74004608428270002a080141357e8002408000c5016030802a41bc5400960847129000110803a,
  0x801e1302fdcc803208176810029f080f602045c00b40808d2300ed3485c408008c3d6ad44816808002c57e32a4801c085eeb900005480426065880008a64558004208211b7000364800416508400300835e630006cc803e0970251000010803c080120d012ff880060803f7d001bdc80040a9f13b00000c801297d100003208014710019b480c00840de7000044815675961000287fcb600030163ec0002408007f7011598800c08009f7040920805a08a3cc000808113510001ac80a00800c7367ce54800611f19003aa1019bc01c00807fcf000e4c80f8086c46d00005c81bc40051c000a08014750e370080300800aed2684a0800c6b9598001e03e154003208071c900b6688012085f4c70000648096149588003c0800355d647a0803a080a2230017c4803e08032ed001270814a03302c0046026430001e08001df024e64803e390128007006aff8001e076b840080,
  0x847ef900041480bc080048b085454800a0b7d50001e7ffeb4000c02f8440026080017f02f3b0800a03495c00120801ba70036d880144411f000700fcb1000420abd14000c38688c006c08011e70ad52c800e081752b001d00800601b2140004058c2c00420fc8e800360800b8900267c82c4080172704e44481341f03e4008408009250018748250038bec0224ab2ee4001602caf0003c1bf708006e0ca9340064060c6c0014ac5154004c14efbc002c01dfd4000c0804339009cd4801009ed54005408004bd12ee148038080f595000604802a08000610291c880060801f0f00782c805a079a780054020a10005a080327b084f64803a08ce77300007880300801cb7000b5880f004ff08000204066400460800c1101876880209aba5800e4318fd0003a080034708d5dc80d80800bb70a368c80cc,
  0x80062b09a70081aa09f1e37000014808236ba78004a081dcb7000c5c80880800e35098f1c802609b5e8007804784800ac64b090002c08083b90050a8806a08000830b601c80b601eaa8008a06c8cc00fa1d52900054106e48006271b8ec002478c7ac00100801af321a68c802408001193f3234804a0279e000e208012b90014dc805008001fd0800337007545001e042680005a27cf7c015402f79c044a2abc70008c08000f10e8258807e080044f00a09c807606fd5000480800017080002f12b401009e08034bb000484809401d934006e08006f706dc40805e1703dc007804d16c021802fecc004e08000896805488046080063d4233248038080076100d89480040800d0100204c808c151a0c0036080134911e3c0806408bb86b00001880ce08026c3058984809c0a83d4040e0800aed012f28800c02b730007c080245f024dc8803c08008690097808042,
  0x83363700038480020800a974a1610800669703c00520800013080006b371b8101b80800c9168b910802a08010f10a8e8480d8080016f080035900d43d0016080040922f560805a08012712bcb5480a402713400d00800a6f00260480fc0782ac017a08c5f7700001881ec112c8000360375cc002c0325e4001008007510066b4800208049d3016aa880483d3d1800460b48f4006e08027550fcfe0802a20f25400d0197e140056071e00000c9dc94800b8263118009c080139d0cabc080aa5b877c012a080017f1208e8820001a7e8003a05bbcc0042080f8b3000120802c01e8d800520330540026658d4801560811651000334809408002e380961c802c15701c022c0325bc003208002ef05c9b0801808001a50e4ec08052084647700008480ae08000c5080032b08c7c100b404ae68002c0802fc3001e80804215aabc0046062af0001a03c124001e,
  0x140204004209186f7000050804e02252c00040873e71000024804e080539f000a50806e08000470b3204803c188c24062e0800ae516a6a080609410a0001a08017b3036a84802e080903b0013b0800c09b46b50000188002081732d0007548018080d9730064348042080059f004fc0807808025cf0181708274080586d00ae488080080010d00fa7880760803e3300077480140803335058004801008184f90016a480303da19c00120800ad915aef0800201acb4004608000c5080085d0172e10032024e6c00344e6d5c00da0887955000020800a02793c00240800c771777a480060e3b6800da06916c04800e26040060081eae5000eec80700803841013f5c803c081c39d0004d480e408024410c3b04801e08018e51b4f68803c08008c3b310f08044080acd9001a78802ac3b2ac001203f830000c41750801d80802aeb00175880060807d4d014d9c8006aee91000a4030448003408000b308000c73c76210096,
  0x8004a300b01c802a4c5510001e080071368e95c801a08a93450000a08004030b58001808002ab1765f880a208020c5058854804e0800a6303a488804a2d3914006084f43401a4080030100a1ec8004080050b165f9c8006032658005c08019c706b8a0803408007092540e8801208003d7067ee48014080509f000ba48030268724004016401c002008008590065bc803a080bacb0009a88080024dd80040273e880090080059f00dd58809608005a70ad45484b0b1e9c402520809fc1004698804e08005990b0ff48002c961b8000c67c43000100801459028410803e020dec002a08017cb033aa080605fc4e00016080d89100081c80aa1e946000ee08001b1080040701091500ae08136b10002b8800e080029500848c80242a27c400360800cb5003d28802e080b4c100b814802c081576d000a24801e0aa484f000008802a0809b6f004934801808000b5080011933e0a500100808f830014dc814a080098f010b30800e,
  0x8015d7006960805608000e3648274809a080024b0800287015841000208000e9080035903cdfd000a0801ce105b158804e13b4140254081bfa9000d4c80cc845c8c0070080122b000fb4801805273400560af55000187f8e2000421f007c007007521c006c17901c00c80833e6b0004c480a00800097039594811c0842a4b00005c82ec08005c903b4e48032090d357000020803008000b5037a00801c080008b0284b8803c08006d90c82b0816e03b51400620803001006010811408000df70463881788994d80116086276500012480161ea740001a07a8b4003a0805a0d022818806e080547100d8ec804008004cf506a6c804e02b3e0001412d2e80034050d3000e608194210000d4843e081fcdb000238807c0802173088cb080d40803fcd0068688004080025f0a52a0807a09b7cbb00001480346c0b34004e080028d3017b880f801c56800cc08005cf004de082640800e5906a948801c07a820001e,
  0x1dfd3c00560425f800420801a2f023a94801e08027b30024088042081fc4002208000490c411080540800d8b001b7880320942fa900001c803c7216b40078028d2c007e0800ad9001e40804601f77c00621ea610000608067810003c4804218e120001c0d456800260cd8ac001e080382100da20808e0800101020ab48074037814017208016f90020e881aace1f0c008005eedc0024080cdd90006dc80060964999000010804c085a709000078806273e14c01ea0800c2f071fa080480807fb50002d08002080151f00835c807e08007b5015d90800408094130014e8807a080187101fe7483ee023988006254eb64000608017e9001208805e2f4ad4003c08045530003e4802a0803c5b000960800208020ab00593c80160800fd31a70908026583f0c004608003b35c0ec881c40800ed101ed1082800369f0018e080c857001f1c800a08059e30004e08008080266505a9b08058,
  0x80021d06af5481da68905002040d71b803040cccc0002a0704c400360800029241200801e0800059276c54806e27a958001e0800ce50013b481260800679b811a080428858840052080033700eda8801e081f2d7000834801408138b3000f648030081bd7b00012480040e3b1400262f206000280806989004650801208068710008dc807205bf0801e608040430231b481a60800305008110807008000110db45080200800257007a50801e0b83a3100000481f208006fd0305f084562360b4000c0ba5e2900000480640c5844003208000c10a688080100e196000140800949051dd8802a5d0b14004208035990324e0800a30288c000c08000e50800167046885001455ec2c003408000ad029b8c804e074bf800362712fc00180ad1b4001a261ba80022054ce40042736c5000900801b250113d0824001e81001aa08003b308006d9008dcd0390080507100342c803c,
  0x80411500101880160800be90472a4806299e96803a696167401bc0892c3b000024804811637c00300819cc300015c80c2c5b790002a08401b700019c81b608001cf096850824a22e7a4000e05746000a80e1f5000341ece28003008e968000805d878005a08035e7000afc800408026b3059fdc80020803577066c6880640943b0002c08005776c23f88004080b14d000c90802a08030a900051c8104029f3c007e02cc68049655898400740804c73032a64812402519400668fc1f000680800f43022e80801e080442904412c80ca0801db31acd90805408005ab01a7d8800e0802b3d019954800a131b08000601adb400da01f2f8003a082b105000924801208009ef0ce280803c079a58002c08002e70218308082882e7c020a0849a330000488008080017b0850a880480800c9d848cc8801e02e8dc0024a48634004e026ed8002a,
  0x800281005d38808208005f33d34f4800c0800683003dbc801a081e2a1000938801608003730166ec8050080025f00f43c83700800b8d01214481a608009a91195008054dbbae800343f5bb0035c080085f0b4a2880fc0381400060080005308001331b7781000a08e5540024aa7624001e08042230004f880380801fb50249c8806c06d0a000280802773000e70802a0801f0f002c4c8036080446f001cb080140b5e0a900000880101000047109de8803e01b32c00241f26ac000a07c35000960804f63001f8c80e00b8359d0000048508084475900003c804e097458001809043800020f2054001015b09400da0a727000d807e560001808234cd0000d081e408011f5002538801ec79c2c007e1adff0008c08474d900006880b40804679009cb080240800cf1001918800a08009f5cb70fc80120233d0000c02ae8800240804111000870803e080068302706480100299ac003e,
  0x61bd00048080006108001df18e201001808049ab000490801801a66000b401dab800549a043001b40904dcb00004884740800ffb096fc08180b09c4000020804c670085e480180c7e05b000004803408002331145f4800809e89c007c0801499000cb4807a0f1fa800040800d1302f82080980800eb1478b50801208032ed007d6c8004d9de440012080005908003e505b0e1000c0800d1f00397880080800f0d001388802a0f4f6c000608f0e7d0000588036d7908400fc3c1b4c0154080006513a9c4835608002b31659a081140807a05000418800abedc4c000616aaa8004840c038009809f6b80010080011b193638830008084e3004098805a08049690004d4800c08000ef0b3844800208010bb050b78801e08019ab0050cc802a080052f0119c88036080031d03dad480b447ff740090b86484000c022ec400107f128c000e2cdc500058080035906e22080140800edb0029a88078,
  0x4bb2800845413800042094e6c0072080004765d828805a8a51840018080038f44a324812e097882b000028800408013270521d0808c146be8007e02df8c00f0b21344002a03b6a8001608003fd17f67c8032798c38002434c01000460800a9732fd0c80200adfcc001608000b51188a88014035350008a0d90c4003a08003cb008fe8827008001eb01cc98826a0824de10011f48006081245b00094880966692dc01c20367c8018c067f800014610178003a8d65c4011608068ef01ec5880480491a8006c080cf5f001310803007357000240ae41df00000880420803ed70029a48034083fcd900009c802a1b520800500802333000e7880060800a7500715c800c0e1df40012080014b01d380807c0615d8001a08009fd08a05c80640806db1002ae480f002b41c00a40269fc00e20807439013560800208006d907beb48006,
  0x1ed478000c085778500005080b408033a305e2b8800c62fff00010041d300032a17cbc0010039fcc000629568000147eef780070517f68008c08007f7089ba081d421342802f80837d03000168809008005e700b8c8803805ccd80018b542b8004c08102230000f080440804d6500f24880641c332000360801cb5002a9c80480ed084001208029d5001200801e01a8bc000208005ab01fc4080b20803aa5049e5480a8102f84011622652000c00429a000a8080074b017d70802208018d702468480260800c312a4b80808272bb2c00500800f4f02059480be080089f01c3e0803e2abdd4012a08000e501a130800c08020ff00073880060800f59002574803c08023c5130a348014086646900009480340800af125b96c80bc080079f00bbc4800c053084028c40a0dc001e16d5800200065380014e08e43730000248014d6e34c009a,
  0x8cf379000024801e0800dc70047e880140800dcd24c4c08030080059f067ee08070080083f018000806c0b8ed80014a52500003c09fb18007e035b04002a0568d80048082be65000a88829a088d14001603d068004e060684003601b240000c01ad480042086e21f00003c80140803e1d0265ac80120c851802be3498ec0252cac1d80006080092f002b0c800c2f715400520696f0007208010f300d2548056761da00010060540004808017f5010a10802608003a12f9b6c800a076110003240e4e40040080e1c10041f4803c0a759bf00000c801408001cf9e439480880bf34c003c080020b0800481022165004808002a531001481c8080220f0130a4826c3359cc00460801efd002640804208016090035c4804e08061e100a560800c05a768008a06c24c00924c4b7000c41189c80224080249b04660080340bbf980068,
  0x4c33c8001a0800b29002134801c0802221001adc80140808bd5000d9c802e1edde8000eb9898400fc33ae8c02761a47a800d20802627001e148282080a7650001a0801c08000a30364988030570bb801221c7594023208008a50023a080080801069008950800451c5b80006084afb10000cc801408032e900089c80a0852024008c039d540036181c10002815e1c000440811b2100093880be085519300003c800c72bafc002405a5ac001e080259f0379e080c00800949403620802c07c8b80028081317b00046880ea080b10700384c80b00800d0f007de4812a08003d707425082048a00780048a9b9d80414383130000e0aedcc000621dc180010080033d017ef8803002be48000611fab4001a080016101c8b8801e02ddfc001e0807f5b002f308036080c02f002d94800608022250013d880840801ac9009b308010554c700006,
  0x100006745f78880180800815009e688078080ff2b000f5880240817f35000290809408004d500376880e608000ef08003a903976d00de10ab000310032a6000420a1b740008080099b001e34800c9dd8c40010080797300029480260832a0b000328801e0800b2301de9480243325540010080015d8272ec80501234b400821d53800048197190000808003f500a820807008027ef07a400816808335f5000330806c040218022a2133ac003a0802a7300e67080060800b8daa0754802a08002e7005cd0800819dea0005208553970000b4817008017c920defc83c40801db3011334814008030df002a5c804e1d2298001637329c00080c7ccc00460805273006bd08014020f08005408000d308001250fbb610028083d90013e080d8e900032480080788d400ac5de8a4007838cf9400140eb304000a53d600003e0800e7d043294803c089a9850000d480040801aa701d8d48006,
  0x5fa98400181c9e240014080062301b2b480100800ae7003c9c80420808c990088e0800e0802c6908798c80240802351008ad48004080229f010584806208000b50668308006080115900d2d48004080172305448c801e0802a4f001da0800c080850900a8788090080253d00fdf8800e0961fff00001c80ac082c53100032480c609c1e0f00001881346000002bdc130c0522f2b9c006008003c72d61a4800c0801ca300e7548002676480000c0812adb00026880040805ba3011a6081c224aa4c0474055e3c000c0fec04000e0800089080013d7084410018080696501af30803608019a30adbac8042080597b0054e0800a18bf34000608001a350f5808038bf4cd0014e08040b1001404825e080169f003f488050080266900a2f880180abe080012080282104043c801e284b58001c05cfd0001e087f2a300003c80320800aed019ff0803608085cd0008748042080017f01f7c0800a080070900272480080807a65007e34803c108e9c0006,
  0x80187111ec3480160800551155dc08006d468ec000e0807225001a48801c08026b3007260805a081de850008ac802a0804bdd000ee8800208005d179998481da9429a002fe0e6484029002f8dc01660831cc90004088066085c8df0000b48020d0e7ac008419895c001c08001a33975b4801408004b124a0fc80760800ec368edb8800c08003130138c080980802383007930800a08002690060e4801202bed80044205a30003c08017f5006428816028cfc8005a0800b03001524802008012cd011704805e5c0ce8003c02a15000501a4950011e08011ef003a2c800e080003d080009503f7e9002e08000f160fe7c803008035e70006b480140800acf151c04811408433c10004b483128e1d9803960850c7d0000448048085e18900004c802e56b71000120801cf30028a4800c08003470106bc80302cdedc002a08005b31fa040806c0381d8010432ada0006608148d500026c803408035ef002d9c8048,
  0x802cef00bd24804e0842a000b0085e1fb000200801e08018b900cfec8046080051b00670880420800d0f0e0e5c80180821cc100036c80300682ec00440310240022080244302e008808c01c4c000280841c510003f0803c64dbc800380801537003778806408006c5003840800808001af1788d0802a0800ae703684480721f28980018081b8cb0012588022080be7f006474801a01e35000880800f4d0023408012080048bbef4dc804408005fb01070c805208000590d5f90825a7b36ec00f60836e3f0001908396080395b000b0c805e0801a6b0008b8804e0800737043134806c794ebc002a0268e000c83fb33000b22eb48c002a080002510cdb8802008151550035688034080151f0314d0806808ac5310000208100080028308006830098a100180800d4f00345080141f304800060800f4700b00c806a080a29100caf880020f64ac004623788800441829f000b80800a7f086b208012073ecc0008,
  0x8c5668002020990800480801e2b0067a880040949833000030803e0803b81000d0c8016080071f0a9c9880d4081136b002980813c01a928005a05beb4001e0800d8b0044e88012084f40b00006c801402f434011a080041b00552880460f030c0188080107b0084a4812007f1fc0282080115f3000888192024c8c005808017c9001a6480420800511b74f20804808001252e0b30800e6ec464001e867da8005e080136700357c80027d29b8000a020ae400660802f4b0030a88024080014b1aefb0806613a7cc003622a4d8004e071ea4001a2c8ca8007002a3780030080bce10005b8802c080555100d8108064027d3800622f600c001801d624000a8cd5a000242decb800fe08031b100442c80460800f3101dbb080560800427080051b00b8c5008e785bf8002a0801f4b036ce4876a65cc20008a063e5c001cd2a344000c,
  0x8004c102b1f08046080032b00621c800c08001a3010554803009ebd4003e26741000040800e710042488006b7d4dc001408c566900001480285910b4003c08042f1006dec8014080986b00017c804608ab37300007880180801a2100661880aa422ecc00100800167018984802a0800053080028d276c0100080eed90009a082d48b00024c81bc1f7c0400f2080c6dd001ea0805a2473f400840800175017524804c097686d00000c80241a2a94005a080204d05d3f080381e3160005a08000c10c9644805408013f900b7c480040223a4009208262c100014880400802353013908803e08001fd08008c3009de5010e751c00023208020c5000ef480b66473b0006a3eaabc008608565f1000070801808004690054a08016080662901935c801816953c00420765c0001202412c053608053ff003730802852d9a0007a07ab1c00582f532c00440802f7d014f3c802806db3c001e,
  0x80002b08c460c17c080881f011a0882f2202c440102080149f0bad80801a0809cd7001b5c806408010a501367480c81d23f400400800e6b2c424c80020811299001010805adb854c00120802b27003718800a048054003c080f7eb005874806602244000cc17ecc80006080071f016fa48078190f2c00960b62800056ba3e840036081cf8d0006388024080337301d560809a080dea1000e64809c08002c5132cfc80a408cfcc01cc09fe6400a804580401560722e800120554f4005c3d6dcc000603d9f000547c1908003c080063d06e8d0827608010a301f4d4806cafdcec00102633dc00020803eff000578803c083e893000050800a44f034000c0801ea10073a4802a0952e9700003080b00868bd9000190800a111a5c010e080481d0178e0800808104b30026f0801809c8e0005a4f6c4c00965be2c002a00800f6b006b0082e8,
  0x80100300faf08004080a1b70001f8802637c1bc003c0812f490013cc815408003290126cc819808002dd01566c80120840639000048803808018d90c70288024027a10005a080ce8f003cdc803008014b711d194800c2649a40022081e1f3000840806e6b6a74003008017a5004cc480160804df9015e58804e0805f3b01b204802017c284003c3285640006080125f00c2d880780806c7d006dd8800405c400002c254bb807e60801e25004fc4804808009f741c03c8016284460003011244000380814d550001708016ab7a34000cbece24004e08004e10b2110802a051abc001a0ad0d8001808005d100d628800603455c004628d2e0003e0807be9000c1c802a080a8b50026b0803c09be681000008800a08035bf000c3c802494f0ec0078080010f5b3b9c80ea027cd8005c11fb00007c05fce8006e080124703dae480840a2e95b00001481f8080bd4f006584806a,
  0x304a10001206156c0078080009704b4ec802c081cce70005bc805a080003d3df570806408004090da92880182ac798022244c13c00f8080017f014da4803c0803a2b000ae480c60840f7f00014086cc08002412f7308808a0801ebb00086c80046022ec00300bcf34000208006650502488010038118005408008cb017760800204840c001c02e8e40012080003b080004f374881000e080265300307c800a08a870001208007513f44ac8066033f600006080badd00029480120800e7d27b0d0808c0800f25189158808408005e7031510811a08011e72d4f5480280800a3d0068f4802004633c01123e69e8003c080138700ed9080365aac14005a080059f1c17f080c007491000aa59af2c002808bd7c00180801025003924807e6ecac00050080a987005720822c08028670208c8833e03bbdc00400e1ef4005480c7b4004a365930001e0806065024a4c8012,
  0x8003df00828080ec020a38011e08000d3032b8c800802c764045c08052970003c4822c15c774000e23845000040f4c98014a13773c000208003e55be0d0803606e8b4000c13603c001c0803bad0014f4808435b4ac00480801bf7007b6c8026082ae210005508028443d6000840820b5b0003188008080137b00615880220800e4b004b0c80060a0b1800540800f9501587080740309580036367dcc003c080378d01ef4480c4032ab4005030320c0048080568300259c807e08088a500079080660800d2b001ff482ce02c74804ca3d70cc001001b06c00c00fed8400380802e5b02333c80160808447002e6880020328e400820808c39000210803c0e13d8000808000b505c378801c080285d02ead08002080058f0365ec8004976b6c00bc2d7b04008a01bd7800040873c0f0001508012c71784001a1275e80004,
  0x80a83b0031a48092080139f010d908042080267b002bac80e808008c39d116c80bc092938f00001481fe0801b6b0085e882e617232c005a080109300fe588078039e58009c08002510103e0804808293c5000e108036074b5c0036080017b0553388092080093503de5c801e0a99117000008802297a46c007808006cd176cdc80140681ec00460802b3d00b190801408009710802188052080266f03780c800802e31c003c04d39c0018080136700173c8016771600003208031a9001b4c83a20800ce3003008831e0804297000574804e0801d53000c8081240cc91801521259bc003c21ba4c00460809d55000a50802608011f5001204802a0807a5900073080cc042ae8002e91e54c00180801945000b94807e08075b501b210803008008514bad1080060805c2f00bde480180802b27007284805008000df08001a508455500663c9ad80004080089b043a40806e254efc005e58fa58002410a8200030,
  0xb9e50002c6765f800a208042850006ac80060803581009f88805406e480029209d0ec0014080044901abdc826824519c017c2de644002a080306703f818803a078ad4005c080300d05c65c805408027d100187c8010064adc003cb0f4b40018404244004e08019a31648e08042080008901ef848054c6e34c028208011d10e0af0807e5d3a2c00020d9390001208002812c225c80180800da31bace4807208002a5008b288052050c94019208026530009f082dc0267d800a80803103057c78805601b7540010091fd4005019112c004608040a9002e50800808058c100116080b20c501c000808039bf0006ac802a08047990114b880840800089058630800608101bd000a6c803c0800f1735278480184e2e3c00160f39f0020c0807e610006f8801e0d7a740034b3f6dc0032040c90001c344808009205a34c0040,
  0x94530100000c8014529bdc013c08014a1015654802631f888070e08083d7009ab480220828097000108800805787800840437800076080035f06e58c802a1f584001047ff388003c08010210013c08010080037700912080480bfc7000780804ccd000d20800c0802629002b688044025a80003408005fb0027a880060581dc003e081dad700041080160d57a400080f1a2c003c08032f300251c800a084e85f000078800e0b85ac004c21753c009008029ab000684807820ee0c018208001fd01f400c6226ba7ec002608005150298d0801e1087ac004c0800a970040bc80120803fbf001ae8800c16caa000120801e3d000bdc80440800b1100350c807208000d3013310803c080028700a8c8800a080cf550033fc800e038af8001603ec4c003c08080d70032dc80660d5ac8009202ae5c0096acb17801248a89a0001464a3980094,
  0x8026cb001a3c8010080338308373c80e00909a3f00003483ee114a3800020811dad0000dc80b43a6ed40022246a38001a28f65400048e3fbc0026023b60001c08009d91f91b8806ebc5d54001e2954f000301297f0002408ff3800f40802af10072c081560800833001cd4814008ef249000064801c0307a4007a08005992925988004080f9a900066080240613c80026080560b00ca3c80220801eef0050e8803e08041e7000484809c08002330076ac807008a5fd9000054801e080036d004ed8808c162860019808008830426d081a4082ff9300039880f402fc40017ca38368001e0800355080035900890d003a1a8ff8001a0e254c000a1a5ad000141858b8003c084c165000170805e0c03cc001208006b90022b0806c08cbb81000018800c080006d17d72080300802f11000600801a261104004c080368b01cee480200800527222fdc802e080e903005868805a,
  0x2d8b4004206047800be080023ba3931480304629b40024080be5b00513c803c01eb64008077fd5c00be0802363002e50826c01a218001602f9c4001ad568a8000c01f3a00006074b3c000c0800b8900ac6c810808007791b6a9480180801433015d64802804c17c0066080240b002760800c0812d730001c8800c0800a21002d3080fe03301c008208d51003622479ac001893168400220800ae500577880200d098800220917dc007e08002d73c10f8801e26ae7c01a40801ef7005ed482d60801607021a9880d4323860000c0bbbf800060800aed0216c4805e0801511001f80802c02de08001628d37c001208000e5022bd8806e028c9c00540803517008c74802808075910009e480020805035000d008060081963d000140834008003b9080051100edc100568138bc0022055890012008059ed000e10801408002a517acc8802a,
  0x3877b00128080cd3f00490081b452048801da080aee5000c84800e0806aa3002c98842a080017b02c7fc800608002e7070db88024080263f00186080080800083062f50801e9101d40010091ac4000815615400d0080141b0209f480a40805a3b00955480240380540004080043f00c00c800e04c5d0000c0731180036c1751c00c4080c9d90004ec801808091bb0014948012080041b00405080620c3794001e034670003a08011d12789dc822a5bbe780174080cd93001640817a0800b65008d5c81e608005d102408083600871d5b000040804e0800b6f30daa4807808005e70d9f6c8004080183700c564803212d558003a0800a93792bf4800c08015c5000a4480123deb88000c08000ef0a0200800608008e90199ec805c080a4ad001b0480120804159007d788046038ff4000c08015f7049794800c08006bb01e5f480e40bd60c04f2889a7000380800757014fc0804608102f50052ec8014,
  0x804d27013998807a1bb59c000a0699f0002008000ad0798d080ea0800d0381dd9c81368fe890010e20834400de8613480048081a6c9000138801e1c7a84005c080044f5130dc80468347380014023ba00028849570002408022310270d8803e080103f00425c800c08043c702a06480540800f6b047f0c80fc04bf1400c00397cc007e1fd708004801ca48063a0803ed700e58c816407b1c400160641a000120474b4002c03f51400ee0803e810011e8801e10d214001227508800200800191189848802e11ca3c0048313bfc00361c79d0000608224770005dc801408002f90f580c804e01d680003402b818000e175384000409b4fc00020801e17002030809a33366c001e0811905004980803c080007112a9c880241df4c000448535c8003c080163d0047c0809008051f5007a608028,
  0x2d158010e0cb1ac002e080019100a560813e0808dcb000c54844a08219790000f08002080753d007b4c8010082c50900011480060800c5b086ee080442268080012029aa400120801f390010d0801808000fb080017b1443e1000a3d2f54002610414001da2e0264004c0807baf0008ac803c080fbe30043448044059ec4003c0c482c000c01a6bc006c0800e2f1a09fc80060800c07003500806c156f3803464c5144005008065ad00125c80280811fcf000bf48032080073700db38801c2045d0001e0800097078c5481320e75d000ae0800ef903da1c802c03296c001c0c01d4001208921af0000608002080013714b48c801e8d96e0002a02830400b40809b8d00635c810208001193f75a0804608000a30800509026e45001424253400180474f40024083589100008c801c080004f0337ec801a0800551274c48804608010c903eed4809208098c90003e8840009ade80150,
  0xb5faf40090109f74008c08003cb07c30480060800cf12679888022080877100cb7c800e080044925617880700800305004a8880203389d800280a2ca8000c2f02e0003208009ad005e04807e0800137080020b00bcc1001608001fd77a774801408055670032e4800608012fd07e0a08036080e983001f4c801208001330280f0805a4d76dc009a0de5b801c808003c7006c48813810000532b53788026080007f533324847e0810c3d0001e081ce080009d08008ef0178bd00320800305005f20800a096ecd300000c802602f6c0000c091905700003880280206b800020810823001b04807e08013271fa338800c1955c0002e0d90ec00380803259000b8480129a97b0000608463c100007c8004043584000c080155f001a94806001b51c046488a35c000a2f5158003208000710420dc800a25b33000240800e9b018fd8804e3f543c006002f67c002637e9a0000c0b1bdf30000088018,
  0x8006f10454008022321c2400b0080092b12e2648016100001139db90801819620000380801c4f0037f0801c0ee78800060800cf1093e4c804e08201550002108008902ea00076099fb40020081fc1900008c8012051f1000480802635028b40805408008c30028d8806c0800617085e4080160467ac02940e274c019a08002e3069e08809a6418d401ee08225bb0000688132080643901c8ac80f40c834c00e41355c40066c70a28000c0800679820710800808014331653e080100355800014085522500006880180806f9d0003b8803c080094f005e70800618c1cc000406dc74002a08001cf0105d8801a081342d00044c809a0355e0001205a2ac0078a11534002608018fd001b8080b41095c800480f3c58006a01a10c002c0e6c5c000a0800c110179e880061a286c0398070e8c03d60802ec3009f608140305020000a,
  0x4c3e90001808004e103f000806208006556d8a1c800a080439304a4488080027f28007008001cd04d0588014be046000340390d8001202e284005c08040f90067dc801007a0ac00480892df500003c8008297f4c00a208002ab0068d88492047cd401ce1f6da8017a080b9ad003e448070034584001ec43608001408064f9000260804c23d01800680801ecb000e48802a080294700ca24800610000350fe038802a0819e230012bc8058743f4c00260817beb000e9880d6152a54000c080321d07b75c80240801a510109148036240f30001a0811f4b0044fc80160805afd0003908030082b6df0000f0801e01d0c4002c080e8e5001c64800a0800329019d28801e0801ca5001d94800e258e9000280b8440007e0886b810000e4821010000e51bcfb486c2080155f337ee080301156c00030080078b05b0a080340800199020328806c0800ed50304208024078a68002c,
  0x8001fd01c6c880540800f0d014430801808028db043140809c0801d210836b880740a71a001440815e0300144880ea082202100028481ea08007d30028b0834401cfd8018008108b30006f880164aba94001805d4d4002a3ee9c8003e1dfeb40010024864003808003d7025e448004755c94003208b1b4700004080f41fd1d800f605b88400980802719001edc803a289de8001e33f3e4006808004cd32c08480280802dc700f24c806208025010ed7d880164fc08c000615141000600809b2f000450800e36c52400ba08028c100232084922000007230d1480580801ab9003414802a08016b5022b18801e8449a400380803e8102103481920803491006448822e0800a3d116bc480c60906cdb0000408016080782b002544804e0800b8907d9e88036035b44000cbb55c400420800419080430805c0b29df1000008804e07655c003a0801e1701f0c8802042ffb8001c,
  0x87b1402b008014590574bc81c4151834002e026e80002008077e9019240803c080013308003710661d90028080062f005958801408047b10003b0801c15e4d80014080094d0086b080040800dc902a9d88006080b5ed00486c803e08000e5024da080480802d1d01eb508030027850000a0804efb00f78c804808057a9004b5480ae0801915016830801e968fc4008c08098510002ec801e0808d01000b60835403f2780028354cd801e208005a702699c8064080224b0084b4836e321b8000d6080214f002ff4808cc6637c0028080003d636b4c802404f68c001208001af00bd00801a0800d2d00c11c801e08153d100229080100806a2b000e1080080801051055a6080700801a7d1b7380800e08a38a700002c80820800b159a0b60801a08020ab01d1dc804076f02c0008080118300716c800a03d1b800120800095080026b01edd5001e156918003608000bf01f85480609c3dbc004a08006ad06b048801c08003f51b57f0800c,
  0x802f5700093c802608000e301bd2880340d31a000ba08007cd13bad4802002b7b4003a08015670017588060657b28001a02b9940016028a8800aa080637d00090481560803c3500d448812608026c901a0bc841ac815a800d8c049a8002e080008b080015d57f8dd002a03fdc8003027d3c8005c080014b03df6080280806f110014d0801201d934001e0615300108080010d1db260801a0800083080045d057f1d000408008270066cc803608002b300df0880b408001b70185d080560803cdd0018ac80640e549400422aa4b8008c0800517338b00803a0805b6700041480780b427c004a08038330044788052033da4005a08249a10005d080180800d2d01ae80801808211190001b080303d5db00036085830100024c80f00800bdd00feac807807b5940068080061f5c593c803c08922a300010c802a08125d70000c8805a323e940082d9e36000500f1cc00144084d31d000268823a,
  0x800aa904bdc88066080326f001b3c800e08003d1078c70800a47d9240066080008301df10806887fa40001808008213827908048080006b0262008034080f071000c78805a21aa4c007a08e557f000010800a08078ad002964809c019f140066080732b00e028834401b97001da95c834003c50a3940058130c2c0030025b3c000c081997f000c6c803008055790016148090080007137b8dc800c08002d70cc4bc80540303840006af2cf000140a0d323000008800a08016d9001d048044080307d08687c817a0806253002d288072080048b6e4794807668d6d80042080fc9b00024c800606499800ba082ebd9000b048012080001f08000430f180100381271f0000a0800a8b01422c806808003cb0800649007aa5016e08022b701c87083280800a6309f78081b808011fb00b29080d20a02ac002a080096b002678800a40ee4c004e08007cf088f988042b2cac4007a0802a1d023a508040cddc70004e,
  0x800283251f9080a2080e2d9004fc4808a0800bfb7bff8881ec161de00030081bddf0010c0807c8b6998000208086c300b6d4805e74faa8000c080234504a1f0800801cd6000a008002f90334208002080191b0024a4804808015cd00304c800a08001fd0204d8808408008f90a86f080142b3a38003a0815221000ef4801208007f700267080d22decf400d208092ad001e7884c401e6e000ee03077403da080026b006250800a080107b04f64480060807fcd0022b0803c080002f4d5e188026083504500025c8024080dd39006b9c801808019a90fa7ec800a0418e0000e141704001008018f500135c801808fd84001406b014003c05ae84003408035bd04f37480380803497016bd4805e0803edb00e04080c608002950dbdd480b617613803ba01e4cc044e0805c8700dea88002b27b4c00b408200ef00019c802408126410001ac8016080f517001d888002d74814003a0803a4b0067208084,
  0xac7c1c005a08030670006788038167ab800b4056dd0004608005d10393e480020f6c20000407d7180096080986f001ca4801208009f7ac6ed88012d0f494002a023310008a0805c3900b694804419fb140064398304006e169010004ca1b3f8002c0268a0001e080592100262480e82461d401440d75ec00560800de513ef20802a08007eb43b83c804208012d110c56880480800c31167df88012d37374002e085d53b0001088054340a100054080013300c5b881d4080013704bf0080720804031028fa480ea137448002c4fae10002a3be00400360b95d000100800eb700183080323ab23c002201c158018808008cb063e9881085f673801c615b49c003c080db43001b84803e0a2a58009a08006fd0069cc809c4f0e8400180804bbb00063c80ce0c8f50009a59e02c003871528c004e,
  0x80602f000fdc823a0800a67464a1080b8080002fbea7008044082ca9100008880060803acd001d8480acb2578c006608063e900e1a88030106008000e081428100164c80280800f9508c55c801e08002a101aac0801e08011a500356480303348e4003c080201b00ebec80a822d4cc0134036d8401805313ec01c808097d900610480f00802b6f0018a48204b0448400d827eb4c00340815cad00171c802408008c304c4948018080ce7b0040bc80121feca8001e0802ea5000c6c80080d76ec00162287b000aa65aacc007c0800dff0330b4805a08005d511dcf080d808000df08002570b85610048084807d00015080381c56a000fc69de08000408043eb00c5a0807208001df01a2ec81b215b8b8015c01bb20000a3fed3c0096080817f00096080900b0dc00122082265b0011a4806a274bd8020008002bd03ec98801e0f8eac00a60885709000060803e08067c100233c8034,
  0x19225400b808125150032c4800c0802029110e148026258e80006008001910d9f4080102015a00068087322500013080a008024a10090f0801a080079d11c294803a0800a9f00cb8880600802e250012788348080035902dc78802408004430a97108050084bb65000070802e08001077ed61480fe19e66800dc6da8e0002609c344001e300e48000a2e983c001470b9140028080254300194482ba08017e1017cc8801e72cd9c000408c9dc0050080004908000e508d635010e095168004c080071f0c738080c008010fd1d610080380806d5d00c1f080180800a3d001760807008000e9492480802c0be64804b4a92fc00014bdb3a8001604830c0014080ee4f0012a480240802659000e2480de4523c0002a080625f0002a4800a08017d50cb148805a083339d0002ac804408064030095fc80ac272f64001a08139bd0005f0800a080169f164bbc8020026b04002a0d40c80042,
  0xbc58c004a02c64800060241fc004c081161700012c803208001cf0510e080180a48c8700001080a60802c6908ea1c805082fd0c00cca2bcfc0696b9974000642c0628001208020470189cc802c0800dff0151cc805a1b7c48002e65f9f40020080015b2a943c807608000fb1e81c0803809096ab000010809408072c70009a880960804d9500270c8006431eb000204f7f90001e0800a31b6d1cc801664222800061b3ffc0024606c5400600803c6504dc4c800e080232f02bec8808a093cb3100002c801e08055ed004f78807012fee8013e40452c005a08000c1b8d2c8805009f3c7300000880e40214d0028e08d9f4b0000748208377d54000608002230128b88020168218000c14d1c000104457a0003c0543a8006c0b72d00050971e100090080006d0227b0805a080025f080044301986500beb19ba0004208008bdb38be48104,
  0x80033515c8ac815c080008902063481f808000bf9a728c853003dfb4018c029924001608001f31890c0800c080ca6900085880bc1df290003c080079d031a38801c037680003204fe4400360b5a30002a3f7204003a05f088002601e014003a0801c3d00b89880140ba800001610af7c009828ecbc002e08001e7032538805614488c0004067bcc0014512c5c0004050d3c002423e35c004808006fb0a33a4806e081b7ed0003708160080033b1b6270822202a11400c808004a93913dc855c25ecfc004aaaa590003c0a26dd5000008801808014d50066b8800a195e7c0018152ed4007490cf4c001065a60c00b007f90400280802ba9005ba4802009e0a4001208f7efd000028800c4e5c3000280800407368fa08026080079f1c087c800a035700013e08042070048548002833d800022,
  0x219a60009661af9c00b80803661003894819870e2ac00080806449003ea480280536f4001412194c0004080091d00a434804409688d1000014802a147c68001008007276007088032080264b00533c801808001a535dcdc802e0800c0b002d488014193a300006038dd40054080c17b00137c8016081e0c50000f082a068ba1003f00800241041550803208003cb01a7d48046080001708001250da3410098d0beb0007e030dc400784a7614000a0800e1d07ee10804a11ece4001201ea7800040a8bd000aa08011630227b48216085fc1d0000b0800a08002098331e4800c08000491a0874806208c217900002080240802b3100482880040800067053f10800208005b30040c480940801b4702d9e4806e087b673000068800c04f1f00018189bc0009008021c700166080180afed00070082170d0006f0803008002cf058350800808008230074e080662a487c000a0804429015e40805a,
  0x80018d053acc80740800bb70a813480acb7a9bc0200100002f7a6bb4c00c089d92b00002c805a08016e1062d28802e0800503091f148018080074b04eb7c806008006f7051b94809608002a1080043f011ee1000ead252c005808003df0069fc81640652f402641ae6f4028e0476d800d80a7968000a08009a900e40c802a08019b1000e70801a073bbc000c3e7b3c0034490434000c08f22c000e137be8008808002cfdaa2e880268014240064080079f00cf84802a0578d000cc0edf48003808016db0036588150080074f0253288154100003b2437e0802a085462500006c803e042d9000580ecb2000304df580002a09288c0024059eec00ba0284d005943cdf380102082e7830006cc8026027b68000c081bded0006e0802a223f240034081b29f00093c8026a2fc0800106f2d48000e61d524001e08030fb0004a08060,
  0x85639b0000d8800608982c004443e41c005808039eb0204cc800e0800581003058818c081cfdb0000a084000804133001920815808000df08003ad03de11000674b40c0012082e1db00058080587747500014094778004e030b8400525bd448003e0803e1100af7c801614ea4000240801d750007f8804e01fee400fc050e74000e4fdf38003a0808e1500114c8032080121d0b8e10800a01e1bc00240800cb32f15048054075b1c006e1c6310002a080164f09d04c802e0800c41132ea081a608290650007ac800a080008b1c0e00802608001f7007b348046b0cef8005a080465d0011948026685f18004c0805c05000d50811401add80110047918014a08018e500124483521d2dd000420a7b8c00382e451c0012080c23f005e58802a203cb4005e05ecf8005c080083f01a63080123efdd4000603310000c40801fff007d28802a,
  0x4d7de0002c0803a87052208803a0802a13010c5c801ec3bce8003e080a67300073c8076080011504fa1080900270f00006080cb050043bc80360b23f80026081328f0001ac800a2317f80042098dad100000c801a02ca40010c05bc68025e0808a77001884846e0f033000989f4ee000425f8f0c01680802e9d027ca4804608001f70800223026701003e080e42b000ddc80121a00e0001c022c38003c080260f0014d0804a08250e7000afc80341fecfc00c8bbc84c000437cf8c000cb55d740002027d000006107f6c001805d75400420295c0004608006c5014994802008f695300001480120806571002b3080187ece60004203c0f4003c080066500638c803c08014750026a4807e0930a7b0000108024042838003008000435e3268800403b400000238d6bc0054080c911006604802e08e17970000488026081dfd1000e0c806a,
  0xd05f10002a08ab2fb0000c480120803db5002ed8800a176f1c001208027b30315608036083e2190001bc8116080254b0006588006082bec50002b480602ce52c001e080063d07a200804211addc001c0803d2d002604806e08003a1060358802e0802195042c54804e0deb1001b00b20b000ea0806e75001f74815ed66d8000061658e4007c0834baf000774815e03c1c0021c0817a8011acd8674015c24e4d4000a0800125080015b1823e900180806f8f00a428801e0807321016af480320800c6d0ee148800c0210e0001079ab80006608021350ad2748020081068d00016c805e0800745041b088002080be9f00a24480a008aab510000b480c60802f57071bf8807e79df3400f6080000b08000531cb60101ec1a5d2803e00300080240042e7800a84bd44800160800e1d035afc803c08055970036248002365590000c0803c110012288012080737f000acc8024080015d08005fb00fed50046,
  0x4a82c00ce0800259ca7c1880040800af3006b4080080802b55021cd08076080072701ab4480a4260c2c01b43a2dd4001e08349e10007f880480805fcf0005b8800c28d73000440aa00d300000881540808095002700804411af5800300800445006ae880040800fb313c8f0802a01d43c011630c6d003042632c8004201d9ac00184afae4003817479c00540801fa517f8ac80dc08090070011dc809032a2ac000601b2b8002408005652e9f5080ae0801d7d00d824801a0569000040042a80001408e8a93000068804e0648f400d0080083f002db480260bbab001ba082076b001374814a03bad8000c080045d0e409080080800b153eb6608084082bb4d000068801e22390c00a0080180704e99c80d804b2c4015e886690003608022e5003224819654493803080800c5f0befa880d60801247005afc8050059c2400160832bcd0000f08020,
  0x800f7f03039c800202b2c8000c035260001e08019450026bc8034080493700144c809e08039bb052fc080de0800b2344dfdc82e80801871003f44828208002510081b08076acc14c00020409c0003605267c003c083e3890000c48022080485500103880780a0d28014c080e07b000410801207f9b400280def24001408003a96c685c804c3b99ac00120804c210040f880e6080074b19870480160579c0001205559c000c0a7991900000c800e066188000c224ed0003002e2d0002eb8e414002408009eb001a7c80aa0387e80052304f140042401790003e0800dd515ae8c842425d67c02ba08016130c16a880420802fa50063f481c0080af4f003654819203b850000608014331154f48012080006b0e2ec0803610ba5c000201e6b000120800137080042d0176cd008a2000080034080002b07cc5080142b122800340800251010f20801e,
  0x8007370e0bb080425401a4014408430190002ac80320803ec5000b8080340d8e2803b40806c83002190829a4fde4401621ac5380098350368001ea50d340018166c9c005409e2c40004a9bfe400200802f4001008000df069dd4809843a4d4001e088dff100002080b208845470000b48026142450002407b44800d008006f107b88881be086971f00005c829a5af1a800420812d73001dec804008001c90c8f4c803c083b9f900006c80080805a13005c8c804c059e44002a1e2b20002a0870feb0000848030081b87500065480024cb4a8001e0f42c4001c15695400e0c71f6c0082080ed5b00693080420bc5d4004a08367af00054882b8080006705afc8808e19769400506a1e6c0048080179b00eb7c80820f5448006c286bc0002a08029ed0038c480d80800f43308cac8156080452b000390815c081f35d000078804e,
  0x80a4c5000cf8804e08003e5017164801e0802ff5003770801608003f5c69d8c802a080002f090630805a0802ea300060c803e126020001008009fd016440803e03af040060080103f161f7481aa0800565bf977080d63011c4007a09b870013011b5f000060801231000c6c80303671ac0018084d15b0000848008080079d5ef0c480120801639007660802a0ad17400deb21ff0055808039e50012208156080124102d5fc800a0800c9100d9e0807a0802ec10005bc801847450c00182cdb8c002415ab5c000408001331440b480120800d130028c880302ca468002002636800b20233dc00c00800a8b002814800c45788400b0080017515cd24802212dbd8000c08044fb002640801e081acb700093c801818cc3c00d208000ad04d5b0800608065ff000534805a0800b110092d080120800191012a8c80660807d3900db0080e08ef9c0000408004a3093a98801201e3fc0012,
  0x800b110366f8804208008cb001d2c8042cb7790009c01ddf8007c82914000605089800030080059900312080740ab0280058651a680024083e39f0000c08002080266f0069dc805a0a6fb800820327e4000eb7a918001c02ec500012080026500eb1480326ca2c800d20812f9b001784800426a48c0038317dec00787dc56c043c0986ef50000248050080001312a99c8010080191500c60c8072308280000608083b100102c81b2227ab0027a080704f0021248014081f6ed000a4c800408004250220d48014023e64000c02e8f400300801b91005e3c808806cef4000c1c37ac00620815e510006208004080065b005ad880380800d6901be98812408e9e0019e09d014033c3a76340008084dfc3000154804619c53000262c29940066081b8db00089880160800035065bd4806c08013df0506f4800805d71c00de,
  0x8f82c000c0cd68c00260e06f000468d4c4402a8080099b0d33248018080189b019954801c0a7ba4002008029bf004cac80600a9cf4000cb2f784000a4075800024080094d54d158800e1b6c7400580e4b4c036e08014cb150850838e0802e9d0341c4801e080158f004d288050768b48002a1c69ac00520801ac90fb16080020801b2518e57c804e04a000000a08251e70005c480b405b3d4000c080017f01a9c4801e0aea5000900811933003a508098080064d04fe20817e080059f016c1480200800e210f4f7c80547cb094001860c694000a0801541004bd8802055392800a608298f70008ac8014080160f076624803a0801c810060f080244e2b98003cb4b91000120800ceb0014ac822208001bb02bc38814c07ea9003b80804e95008d608032085dcf700009480d00473c4004a080004308001330462c90036059c84005e01db200014,
  0x800a63003b3c80220803bd100c27080082b8f400072080010d474f34800605e8d0006405c7d800360a3ea2d00000c80060812f5b0000f080080800617a31980800c08f02db000028804808c4a57000068808a080289f000f14846068282400020f9400000c0801aad0818d8802408998c90000a0800c6db268000a08011ab003e7c80020803aa9002290801c08b1dd90000a880263a217c0142080234500b508801e084736b00006c802431d9dc00320800d81099c8080340804b43000e8881c408005a70060b082bc0800095080067f027e89001a08486cb00007c802201aca000240802a25000c1880240800059378030802608011d7000ebc802e04bdf800200802b6d0334288048080062b02f618816008314e90001f883d40800443095450800a13af9400720acdb800c8080121d001fe8815408029ab009c008020080010f087dc0c05a08ff53b000014804e20afb0004c080856d0012a88026957d04001608001a502c8208006,
  0x80de59005630805208010af002814803c0803e65064d34804e02b9680056167bf40036bc4520000ac0738c00b40800c89013584800c5f885400800800dd5004fdc808e080031d257d30832ca1c8880268083681500004880cc251fd00278080118104f78080400800503160b008084080009501abf8801808004a300a548805a063b7c003208007eb0a94f08004c8d3d800420fe064008a082313d00009080089e4d00001e7e313c001209552f900002080425c744c0030080388f000694801208006d900db3880481c6d78004e0809ded00265c80760800a210196808018102510001e08024d7008d3c800808073ab001d9c802208008bf0561c08060080001d080004f389a01018e1671c401ea0e8dd0007a0ab5cc0054079d0c009032687c00289aa964001e097337d00001880660839b6f00012c8048035e8c0198081b2270004ec82e808086b300b2a4802c,
  0x8029230047c4810403ace4002e01f95000480951c00002083493900007480060800b03005c30803039c2b0004065bd700038080002908005930971e104c808028ed0bf230801048f93000920371fc005808134bf0002f4800208001b70090c8806408a219f00003080380c0620000a0356c4005a153fd800500800cbb0137688418069738002008007730a16f880180801e4f014a88809c1d0560000c20e7680028148488001e080387d02bb3c801a08107fb000e7880847d8e80000c0a0a71b000008800a09e0c40006123198009603db54003e08758dd0000a080cc080058f27998880760c0f9c021208029a100e72881740806e7500e270806408000df238d88809c080008308001cf08a931017a08296dd00090c80c03b4c3c012e080085100ae408052080002905d92480440800133080017f21a205000ca729f400420800f43002af880160854ea500018c800808037a300bc5c80c6,
  0x80e45300023c802a2607a0001608058c1005f4c807a3026c001a808016f90071d081141877b8009e082d5bd00005c80ee3a6fb0005c024ed8000c082b6630001608010080073700b7c08090082421d00072080aa60bb94022e0805a29007510803a028c44001208005513070f880140801777010eb0801008a65d300003080ccbd4c08017c200000741450080340802185000ac8804a03a1cc000408051a10340ec8002080003d0bd62880580800d1f2327b8801e22524c00240a99bc001208001cd06bd6080620809e6f0002e4817408022870240ac8436080160900142880da08b054002e024fa80042080008b034404803608012373416e8803844a9580012b08694002a02c06000f0080005308001074f13c1005875219000920c922c001c0800de500b28c8020080b8850048ac8262080589700051080120800e8f1e08f4801aadce4800164f644c00e6080016f08007ed00bea100d6,
  0x874c800de087648900003c80a2287538001a1673b400480800199056144809011cf2c004623e878002c0801c090058f0803630b284007e7704f8000a1d897400900806601005c4c813408000e902ec8481380808a35003e5c81d208002bd1e9ac8803e08016af0009ec814404564c006a2fd78001e208bb619000044814a337c18002e081f625000f54800c2757cc0084080a8970019bc803c7a379c002408038050011348018080048b06ae84802a08001190bca18801e0802b1301a1248060080295d007b0c80260800ffb2be020804808003d111099080580804b1f000360803208015cd015304805a080349d06756880dc085fb0018c0800eed00dc38827609c4bc0032080137b0156388004080bd8b00372080206582e0003a01bad4005c08001c90fe434808a15926001ec08000c7037b68801c6591f000060801acf02855480260840bf7000058800a0805da90003248038,
  0x8018c7029afc803208005150f072880ca080510d00092480a2066de000420800407340d4c800608000b3035790801228a394003c081857d00009c8012046f50004401cac800ae1b0e5c02a607b7a00034080ddf50001c8802a08033d300975c803808310c700079480280800e87025bfc80cc08283450000e480902658b401ec0800101080017f034b8501fe0d3e7800140700d0004e07c3c4000a08002a1494f40805a384bac0032080543700d1488022114f0c009e1000071141bf881b008a6dd5000038802a0803cdf002c84800a085dd7f000060806c080016f013938813260d47c00920807361003e0080b2080150528fd7c80b60b98900388080074f00222080064bd374006008021af0409d480141373ec002a0fb8e8004608396cb0006b480267daa00001817017000400807705001e90800e037124001208000bf0800455016d51000a08012fd002ae480c605c010021c,
  0x6999e8032a0a387c0052080e7f1000570807a1a2664002209de1cf000018803618e244000c08044d700285c803608016ed00d4e8800c6fa590002609ca6400241e30c40006080138b007fd0806c080dcd5000308806408003d1013410801a033ae4002e78d02003a40800ae5020248801e0233740028080fda900063c803008002bd0cf33c805a137bf800805ec408002e04098c007208006fb0cb3888078a58bf800f208001af58906c83be08683800b008008dd0090b8805408005c9004760800c1d2fb8001813be0800400800161014ce8800c08000bf0918c0800c0808bdb000378802a2d957c00081c748c000a1938f000060805ea5026094803e80324800640803d21005820800880411000460311340048080004308000471eaadd02480800e3b06b59c8012080068356d7008094082308f00007880e001dbe800180801ead036a288046,
  0xa7277100000881a8080047f4352b881d622d81c037226bda8005a0f29cc009408026d500534c800e6ce500004803eed000582ee840001e1a9094003c0801eef000c8480981e3dac0036961550006608004930800851004b650004080096b01e3b48014080393d00a55c800437e834004208720c5000108802401d6a0008a08490e700045c8018080cb35002eec809208016b50b7f0880169c4d3401d0397d0c07180808143013efc801e089d00000e0a389400280800b1b0058bc8032b5a7b000180800161014800800a0802b7b0416c4803605478000ba0b414400361288200008609d70000a01e30c0012087fb290000488086087751900013480600802777019acc801004a0dc004217f0e8003ecd6b3400589576e4006e08002dd571520808430b04801f00802b4b000c48802a080022d006a2c80960fb29802a8,
  0x84489900033c8032ac8ca0001cb7b628000208006471349a4818413fca400b60802e0d0007908070080c289000f90804ad879fc033a0805b190186d880080800f95003b68806a0a0aac00d2033b4000500800e4b064ae0816033d920009801edf0000c0f8b580004080006108000650567f10018080134537e2a080380409f00022080069d009bf4807a026fa800c608046c7002e1c82f4080ae61002ec4802e0bd918003c25a3d00038086600000a06822c006c030cfc009007c67400b60801c8d0086c8814a080030106d0dc8196080142f334ed880f87a0588002a080fdf300017c808e0800257066318800c0877500068080026ba9a980800a1672bc001e0800dff6cb250802c08000df6ce068808208001d306d3148062080006b026390805e080a543002c3480240800edb002e2c80bc08004090316c481420801a050528f0802a063bf40012080348b000f7880e0,
  0x8cf1b80018085038d000178802e01a25c002a080016101d928807e080052f0097ec800208071d1003d1880ee08001f70135fc801808fa3c000c23f16c003818c11c0016462228001e08017630010ec801a08004270744f8805408148a90002b082b8b2306000547cd5d8007e08007d300baec800464d90400240806209006ad4803c071ba400726df4100042081da1700135c804808004250aa9c4817c080015b080036d00b98d00220a788000aa08080a500908c825c08010af001404807436b824009c0259cc008208001bb00cd50801e4a4d2c002a184440005a3ca25400447e924400520800137014d60807e080019103764480c00866e2900021c80aa07c6f001da082272d000a0c80d60801069300630808c42ff88010ece62e400360808f650001d08088080026509b400806608063e900558c805c080044f02428c801002166c00060800ec3492cf080c6,
  0x2e8ec004008c045b00006c80d2a03698000608000294e951c80140800f5905602c807008011ef037d9480562e319800420b78e4d00000480100820e790008ac80324012d000120800d21238cac801605a780000e080023900c9348006043aa8005e0800a8500af5c824208001a508001f30d57e900481703f8001008022250023288086c44c74002e9a8300002c08008053811d8802e08092c5003a5c801ec33ed0000808001df00ec00804c0800a61428598808a0e2d1c005c56dbcc00c61a0cb003480803929000880820408001610286e880520800d8b800f3480120800047080009d0362d1007a066314001634c23000383a14a0002e36750c0050080035914e06c803a25abb000244175e8000c34599000781b7560003c080008324a2488098080002b08c03880b208006fd16911c8072bfaab000c8081d4910013a08154d1761801403e79c802b8,
  0x800b3f07429080e808006490576c081e20bfcc9100000480640a2dd4025a089313f00010082a6080189d0115ac80a66482b80020ca19a8008207128c004ec30b88000208029a1002a1c80360b2648001c081adc1000120802a01ba5c002c2a610400060805c87003f088018b8e6b8004802816800b20806c29002d9c805a9f67500060080159b03b9d080142f93a8007214ade4000c0c29d4005e02a390001a130de401de7b20400104080c6550011488006080078b01f79c81ea08d5880044a25bf000dc8b30680006080020b010e54803808082fd000584800a0824193001098801e08461c500015c800e080337f02cff0800a4e5a9c00020c6bd801a4080031d0af190805208003fb41d384825a03317800fa0a117b100000c83d22a2fa000120ec25c00aa08001e76262b88012080434f0168948036080045d00ee18804e,
  0x8009a3454c3080b2080010701be7c80f25c21d80028083ef8008a08005cf12f8f481f21068c0003e08063eb0206848078080e5a3002134800c148814000c0801a35089494807e06d088002a080103f1da3ac801c0dc5b40020135cec0010085cfa7000144801802181c000c6e5a94001a05f140005891fdd001c41b11d800dc048210002c08000b5116d08807808016a9007948802213f17c00060800fbb0d03f8819a040784047a2c5ab000362d7784002e080027703a728802a080565f00a1c4804202e290002c142d0800be29ecec0032080022308007f7007659000c0800a1f0039a080e20803a790004ec801e080d5970001e080180800107080017b083971000e1cb0bc00360803ad50006f8804c080183b078f90801a080491f00032c803a3ec118000c0731700026021134002a4fb470004008003fb23bc50816e08023d502007c80c2,
  0x23176800200801951011e18804608005030364d480500800a850306ec800a08000670cb2c8804807d0b80092080215f02e7b4800603a388010c23b8000200080006503740080fa080007f0511a48042080980b00ceb8806601dd9c00e61529f000a00802735024b10811408005155dfa08804808008270037c88062ae27c4004808003d72bc564801c08009eb0b2d1c807a0a4a38000c08001b10db5208066080019902887c810008013272c18ac808c080017f0444448016045390001e08001252789ac805008009492a4c4c80a0035a3c020a08007eb01986082340808105000648819a081c0010001dc80fc05dafc000a08008bf063b28800e0800269006ebc80720800257035798804009e384b000018800c7c536000920802ecd003e6c8018080102b065f14804608000a7356d008044610e38008405f510011808005810e5140802c08094b5000238806408000c7026e208380080011b0276e080100800a1301d1008098,
  0x2d2ba0000c01c3b800ae030be4000a35c68800b408001510972f080e62e9304000a0807187008c10800e09ee04002881300c003c03aa7c033658e6c0001e943cd40012025ce0003802e7f0003608b940500007c8042080181d0bad00809c35be9801380805bf300ecf881c81c01180048078cf8001c0807d3300030080360801dd70079bc816a08000e905194080240800bf50c70d88094303ab000421648440014080a6bb00031c80100240540032226d2000780410f0005e08010c910305c802408043f900ff3c8096080197915900080080809e2300103080220803653009ffc808420940c00682f32dc00240800653007f24802e08008718dba30803c082b9b10000788192080c2cf000f9c804e2787d803c208172d50020548024476b04005417489c013208007573eb2e0801e024404002a080110b002530801c,
  0x9ef28025a01cf0c00160f6648003808009431a08b8805e08001af7d0b8c81020beb1800da7202d402d00360a4003673a8880076027bdc006608006170372008050099f85b000020806a6ac11c000c048a440020080022d01d8c4803cbb3c5400d8499dd4001e1b90b000a00800833001fb0802c09d52cb00000880a0023b38002408012b500117080ae0803ee102a234807e12ba48001a080014b3248cc804008000df013d34801e08000ef0169c88054100003b1b9b40812ca345c8021c085b76f0000308012080e50700198c80020803c5b066bf8800c08189c1000ef080400800067080007f24f1510024060a98046e08003a90b955c80d8085240300006c80560804a4500073080480800e27036be080a008004c708006b9005521002a080e1e5002c9480bc26b5dc002a080afbb0010008046d2faec001420f234000608000df080011b047541000408027ef0c9c18801a080011900d4e48012,
  0x800c950053c080120800107080044f01a72d00ac0800ceb0c71dc80260803f7d013d68811e080038f27e9ac8050d247e4012003a45c008e08020c5045b4082d80803c0d0319908046084975900020480560800209015c08807208161f900126480424c80d000d6084881500017480240401f40024d6542c002608fd08000608073e70010ac801608000650289b080140802b330022888046088c3510000b4802a06acc800120802ce900279c808c0819cc300017c813808006fb0048f4815c0b7a84010e27fbc8013e1530d4011aa8e0a803ba704efc002e080047f0c9f1880901001b8004e0800bc307908c804e02c5b000120800e5900519c80201b9cd4000c08122c9001cf480061982680154141660001442e188004c0ef76000061213bc001e04b07800180408d800b40800397124b0080360800241051abc8060369dec0072036ff000b4,
  0x801645001ad88004100001f080002f274ef10036042fe4000ca68c8400860801e8900f52080605e0ea0000a7d8c5c00540695ac00482c336400180800fad000e6480420801ddb04e660802a413874005c0801b8302e30c80101b08640026038fd8004c08079cd000330805002d4f000587d0ac0002685f3cc001c106af400c802d55c00460800b9b9a17608006072e64009c080112d00201c800204cf58003a056b4400aa0800a63003110804601be0401d469789c057c0800d01002ba480d80800e75004adc800c043a1c001e08046b104b1e080180800b230b9f108026080038b00846480120341c00012080d069003ae4805403af4c002a080066503482080fa08002410b96c48044365df4001ca92c840026153b20001e04f3c400720a7680004803b2d000541df008003408002f98b32608050,
  0x8001cd01bc20800408000e508002e301b709007a1099e4000a045210008609a394100001c802e1c53d8002635012c003c031d5c004e116728005413d1a0001c080035b1fbc1880622fe48c005a033590000a065004002c0822643000b24801c70d21400560803c01033da08006080640900343c8064098697700002480f008331af00078c82040800f0d001cd481c20800c5f6daa6080ea080260f015624844a08008ad071418809e080006502be1c805a0f287800162a5bbc003e0800a6f002ea0801e838b940018080013d0240d480100a86f9700000c801a023e60001e098cfd7000014803085accc00460800061080010f08f47900320800a7500efcc802826f4fc00921119e000c45537280050191978004002c118007e080003d08002a1042d75007a08001914508d88012080fd310016e48094080157f00f90c81f408078dd00046480fc06ab4402462105f003cc,
  0x1e6c0c004803176400200b7c9f7000004805808113ad000114803c15120c006e06e5300010118770001808018d10053408020080166d1b7e8080040812b6b004338800cb1666000020800d6901af24800a080904f004638804491b7c00066080657d0002cc801c08063410003fc802008067310061dc801c38a93c00200628b4002a080095914fb7080b208002b3070c44805c080038f00461c8036080035f016ee8832408000e90800209036ee104a4086c5810000288058ce3a1800a43c77e00168824170002aaa492c00540800e5d12702480160a4bc8005a0810a8f000744803008043570143f4807e480228003008000d3d75788802a08011a11a5bb4801ea9a9b8001206213c000c01e9e4003025baec000847b3dc000c3106cc0124080493d000ef480e4082f95f000054807401bf4c001e0800fd908e5b085148351280006080bb61005364800e,
  0x18b2680008155a280046b708640012080035918a8a8807a29b65400101bc0e400182c262c00300800e4b4112ac807a0800df35e9e10808ec1a8bc00ce15c63801a8044208000e99986c0004084654000208039a7001ca08042080019109c69480160800b7b00ced08026252ac400300803ffd00631480660801a21029018800c0800337012a60840e1117dc000a04fdd000200418f001242eea08001208e3440002080b40b00034080600801369100b80801c08149b7001f98802a080085100297c802c02736400600806601002224819208d6c5b000038804c4132e0000c08001a5080045d01dcb9000c46bab0001e71c4540026080001312b128805808014d5089808805c192d00002a083904f000664803098cd44000a08002ab080042d0209b90018080005964a95880cc0800d0100fbd080920801edd00140c85a43327fc019a0b14f001f6,
  0x8018071869c0804e0802209000f3c80080801609002aac80160431e8003028cde8002a0805215002724805a080636d013380801e33b5bc00180d878c001ea7b5a800564d150c002208e929f0000188032080016701b8d48018d3144c005205b770007a0809e5f0022b480420c4c5800fa08001f31f068c800c080663b000474815c08010850348fc82ca3c77a003540800d130012a8803008010b10016988008020a080004082c0a700024080560806d0f0036748040ca8f2400620804faf00e5708058081e7790001e0800e080032901bfec80360a586800222572140008080092f00215c805a084710003c080004308008690389c90066150e54005a03af280082402da4003826a96400540800a810019f4802a0d2608001e083d84f0000bc803a0800959002d4882ae04361c01420801db30009d880f808f691f00005880480942c8003019d1280268,
  0x80020914bad0803008300a10000f08002080739f00173c804c080a43b0002dc802a080010f773ee0801e08064c1002bd480320800d79093bc0801608026c306756c807e08006531df988800e27170c00100a4331300000c811a080001317d01883a2080279d0006cc801470ec340048080205f0007ac8028080095f001974805608031c3015d308040033d50007853e8c000084fd5d00058772200004808008ad0bd8d0809808009fd71d44080a2080042700b17c8004096b4c00182ca5340006233fb8007a08014a1001acc80b418202c03ae2f2d00001c080017508004e101f429001e08000c1020bd4802627ff40005a1ec22c012c06a4bc00f608003fd00488882acc7133000541f59f80028380e0800240830d0001e080052f018054800208000250631f080223c1e240006171420005c0810a7b001ee8804c3f9390002a08001c908001eb07c25500447f05a4009a,
  0x58fe1800c6177d8c000208197590001d8804205bf54005a4d4d60000a6b466c0198d6596c01b208006ad00936882a408eaeb900003081562423f401400802db300e114800a0800745013dd0800808049ab005a208046bafe7c007a080006508006b903d721001e2f0954001208006d90ac0008048db5150004808003a90ccaa08030541280002a0802597003d84804c023f9401b00805d4004402df1c006008f684d00004c80109d2c5400260800355038d808040080673f001800802a080038b007884801e080003d21d47081340800a6f012ab880d008010e70261d8800856237800060810c790029d4801c03d944007a08014e3000ee0801e9812740004080065b00fc9c80240665ac004a08016150595008040080201b094c8080f0253b60011608005ad3e6854803602b508005e03003c00e6080038b016e808006080094f00307c83fc420d540166,
  0x8002a10d8674800cb2e4cc000a08436b70000f0804e08156f5000a2c80380800593065ffc807c10bffc000c0800d1f0bce44803e080317300353880fc0822c5b000100802436882802380804f91027dc880ce080fc29000c5c808a080102b012568804c08000f1080063d012301002a09720c009604b780003e08013ed000cdc822e082c03f0000c8800c0800949005ad0800c08058df0005088006080b43d000d84801613e9c0007a080450500f38c804608768bf0000c080865dddd401ba080040f0d2b40804801e990003c0804e53000378800c080cbd50053a080b4080ed1f0059e880a8209ad800061edefc005408000e505eeb48062080448304ae7080c00d9cf00286278fc400861d8018000c1f55c0000a663f2400380801cf91cfcb480700939e0100000c803e08018fd0398e0802e08028d501f194809e0817ef90000f881060af62c004a661538001c060e70000802a620007c,
  0x93e180000a0800b9b1470e4800c859254001e0813195003d9880263dbea40016030c60005004630000960805a0d0018a4806a05bb000072080202700d5b48080080979300238c808476718c01e605964802eeced7e401740823f3f000ba4800a08036050582f080180800f530177c080cc08001b7705678802a1235f40014081c1b3000cbc803416670400060817aef000a6880142b9a90004c080b8eb003708800608003f5d4b0d480c60f7560007a108ca4020a02310800ee0800971001eb4803612d050001e0800c110ddf1c802408007092d3444808608016cf073a80802403ca28001207eea4000a08092d7001500801808acc550000308032063fa4004c0801583001c148038080118d07d3e48046080004f0684788102033684039008c3d8100009c81f208004a90f75f0805602f17c001834b404003a205080000ea80f7c0054,
  0x8007c30321b0807e1d12bc002208001f304a25080381671a0007c67b408006c080035b0858f080505090f003c06dec10007002aa50008c08031a902a3e8803c029e40001c3d1718002606c304024c15dbac000a08000ef064cb0800e08004e10aba64802808009a92bcf44801e0801ecb01b348804e01f11c0030080d3c006e02c890003405d4f8001e053ebc00363b640000540801979105f78802a08c604002c0813b8f003ac4801e0800d871e7810803608045130005e4800a080043f00a3b080a26ae4ec002a0804bcb0019f8800c082d9190006c081260801393000b94829006981400040884865000024806e080fda9000110809c033b48002e08000bf026124805c0d6a8c005a02a37002ce080136732e77c83140830b8700004c8036082c40003a2064e4002608000e528e800807c066978001a0808f3f003164802a,
  0x5ba94002403afbc002406458400503c061c006a948f90002a0454a4000c01b63c001a257c90001808246f7000100822259e174028e08054550014e0800608025f90089bc80220800853016770804e080cbdd00834c8002083f07d0005b08046656f7c00380361b40028182a5400660930e7d000018803c02cbe00030080096b002940801204e21c001e01e4e000de0800c83074e1480b4090aec003c0800e9b014a3c80620ee30003185798b00004095e06f000018801805d468006e323a1c00060cc13000640800833047c28801e08006f154a56c80140801f7501c9b48178080135d00288c801408056e700b8c4805802ea1c008408001195d870c8012080215f038d3081629a754400de5e97d000cc08000ad03ba48803e0d990401680828e1100008c804608002d7271e60800e096989d00001c801e05ce58003c,
  0x2566c002a10001b701f400800a08007370fb43c804e08005d510f71081f404eec8005a0801529008fec81ea080337303d3e080ec0816bfb001a088150340af8000c0971f0002e0801c4f01cecc80240804c7901d2748026080184d012b20802a084dbdf000044804201db28008e08003b904f71c806208014cb01db7880e84bc798001a29b8d401600812721000294813a01f07001b408000e912c528803c08008c317ab10803e1489dc01000827d2d00014480d8133e3c001a08089d1001db0804608005d100ddf4805c8e7d7c000cd3e4e4007e080044f255e68801c082bf4b0000608132080050301842c801808529c01760803ba70153e0802408006fb006008804867cd48003426f3a00056088cb7900001c800a08012b9041e2080560c1574700000480c402b9bc00d40800a3900541c856add9950000c0800b51003cc880120c0ff4004839aef4008e08001a32bd8f8805a,
  0x29268001e081422700078c800c08148a30005dc81580802897000cf480ea080285d001d2083d801c4b0001206377c0034080597500dd34805a0807e91000ab080380800c5b6dfe408340080039711db40803001f9200066088af400020805d95000f108012731374002a1a4608003401c170003208d64c00d60908a00140202ae00006080127100203c804c1013640048081762700018c80740806343002aec802e0803209017b6880ae080383301fa9480a208000d305269880e40800241080049301e6c102a21c980401b005c4bc00d608004b12684d0802a080035b029874805408130cf00078c805008007db023d4480069ea2c800040804a6b005040800e0c1b7a1000004805208000ef010e00802adcb60c00240a53cc00f00808bbb0021cc809208050a1006160815ccb88e800762d1824003c08024dd04f0ec801204e1e00014080015b04c268802261a9dc00b0,
  0x8090950027a8801a062f84003c0817681000dac800a08145f90007f880663e08ec003027414c003208008f5028f28803408008a500f9f080020800959002474803a080410900d938801408007eb0026908024081e923000268802a76125400180800c6d0026548006080060d0c569880400369a8002652623401060e82c001400800dd3276c4080e425727804660802f2900498c8272cdfbf80042080d427003df480122f78200018859e100016b2c25400140d3c9c001008002cf0d5444806e08336230000a0807087c5400050081e7eb0004a0804c0803f79000ee880180811f8d000b2880484a6bc800120816403003054803008000ad080023b0ccd45002a0800c5f045f3082cc3978e8003601c9c4006a0802c9f00082880240801615000bd08042080e7550008ac808428ba14001e08063c1003828803015e8980086081ddbb0015dc8060080ffa9000154804608000df0de5d0806c,
  0x2fccc0016080049d3c20d0808408069c100040880300d4c88001e4bbf04003e398650000c0800d1f03f9b880300800e7500ce98803a0800371742c8c80508ee0a40022081cc31000a2081320f6504000e08077ef0059e0804040392001b80800c110f2150852203d904002e08b1fd1000030800c0805c4700c37880e64e44cc000408005f3da793c806212806000069fdbf400a2080002f080006d055ff10118080f56b000d2080480734d000083300400090080279b080060800a05e89c001e080002b08001eb0d1c71005a0807a69000da480060800a9f003ed0804862a78000da05062c00047761fc00800ff1ac00d23a26a000640800089080068302c6b90020080480b0133b8801808007577fd8b883f401d10002fa0803ec50008f4803816c4e401e408003f50c7884819208004fd0091b0801414e228005a080634f0003048022080240504419080020804f910003348022,
  0x8094c30040e0800e40f5140070238494000e08001eb01124881bc08009f70415d08036442ae40028080009708002d70399fd004e08005170073c880308aac98007208081bb004e6c8006131d78000cc1ef3000c00800aab0153f080620801949001324807608c8c4b00006080600801d7500dce0801e08058d500360c8032023fc0009027896000a208115cf0001f480788ce1b400a2240098008808055c9031ae8802a0840c3700003c803c0800af101e744813e0975f000967837ec000c2b82ac00140800647497b7c8094080138b00366c8078080055d00fb6480480820cd7000b7c8014048a6c03ae08053990157d8809603ae14000a0801fb504c458806e086bdf10001dc800c4b2fd4017a0d26d0001e0801073009afc81420800de518f3f0801a082571b0003ac809a3cfdc8005a0541bc00060800dfd4f01288030080068531e64881bc0801247058230805608031b104293480b4,
  0x27b948000a0c6aec0014080496900ac6480be08898000600800557b6904080020800f43019fac807603039000d4d3944800c408004ff7bb3a084281b9b5000160801795004a7c80966bb398005008018b3009fc880240ab9500064080002908002e7068bc90050080198101119880760755640006078b10003c35443801c2080024b1e0b64808a080623b0007e08038080fb75001030800c080009d04b7a8804608016bd10aff4802c080895100086c8042080015b01243080180800c2f00b380802408047ed03405880a808013f30041d880222baa5400080800de700977c800a080696b00078080860348d40006beee4800340e8e0000140802911005308803a03e094004a082c4bf0001d0806465fcb80038437e48003c0e6e60004e080062f00a714834e080230b001898832e082bafb0003cc800c08006bb0129e4800809c3f400840a2bd400340801feb07782c802a,
  0x4b69000c0086016300015080c80801ce1046ac08030080017508002b304dc610004081227b00130880aa059b34001e0802777018748807608313750003b4806608050e3022b30801208007c3a4697c80aa08060bf00365880241e10100034080154319dc28812608079cf00042c83c6080f3770000f080ae08001cf0155dc8026080240b035618800c09ca0d500001080760e52e400440800101035e6c806c0ccd8f900000480063272a80012080069d04594c802a08001c9027200804208009232cb9c4801e0802beb0157c0801808030d70103708010023cd000720b3154027e8b38b00154080d7b1000af880380800c8300380880285f22180038258dd800760800e9b00d86c80328f1ff8001016ec18001a02833c0102080100f00a3d08118034ce000082c2f9000ea08125a10000f481aaa3a368012a080044f0dc0a4805c083e14900008c801c08072fd00d8e4802a1da8d0000c080229d0016688020,
  0x2ad2c00120800f5b406680802408010c1003198801e5ffa6c001a08001f7080041b014db9002408003fb3f9080803c080733d000208804eaffae4003c08f234001e08068bd000cc883601e9788002a083e04b0002ec838808007451d4b34805c02db2c003c08055b7001aa4802854efac000e080045d554848809a970bfc00420813a810000c08032080884300122c804c0800da30029f4800e8efd080024081a5a50000a08058085b5bb0000908156080043f015c0c802008005cb00bf248012080001f08d9a0800a08898db00003c803c0fe8bc003008011c5026b14800c7e4bcc0054080fa9700039c8012187290002a1cf4c403f8026b4c02ee08004c10131f08012080017b01e3448004080055d09b6dc801234d0a0002c080043f005b48802e080394d00a71c80120804fbb028a58801e08000590adc94802a08011391180c8800e08001a54229a4801e082b96900016080a00800a6100312080180806b5901785081b0,
  0x5c3c700002082eff300098c8006282d00003608158ad001c7c809a0913e00104b5b83806a00e6e68010a06721400280801efd035cdc80c20a70c6b000010803a64efe40006080a7d1000210802a0a13c400200800059080017b0489ad001035504400a208022bd0029b8804e3461dc005cd1ae5c001208003d102b240802a080c23f00042480180805083002c2c80400879c670000cc800602a0f0001a08106d900026c80160813feb000b70800c088bcd50000d880127b37bc005c08022f70006ac805e081bfd9001da0802c08044530015288016280000356966c80860866bf3000070803c08007371ef268819c03eb2004bc2bbfa800300bdd08002a559fa4002663dc88004e2e75540006080a6f7000740801c0660d800084dc12800183ec848016c0800cb305601080660800047038e8c80de1456980056080061108f384803c080013d01454c8010,
  0xd4010c00440800e9504490c828617c86800f80211b8003a07a5bc001e080555b00e80880080802f27059ba8800c081ddd7001360802a08004b100cbbc80c6080007f0800469033681006c1f06b80066d8304c00220802cb7003e28808c10af800024080118d0acbe8802206c09c00a4278b3c000a080046300ab7880780aff08002a081d55d000f3c802a05b80000440205a80198055ef8003408069a30010e08036b9813400ea1589a0016e08085a50063e48378080016f04d22c81a00806b0f00ee54804208148d50037d0803c0801bd7001618802229325c012610af58001208005270146f48032080059900ed80807c0df33800320652b4002e080025108003d10109c900184173a80080080238f001cb8800c08000a308004ff05df81002e7617cc003e0812ed100035880580805e45003c78800e080252701388c80187995bc00544e30c400ca5ad5300030,
  0x821c310002a0807a080b8190008148046c5d8a000260800b9b6ca4548016062b98003c1388d000800806dc100ca70802808350e7000120803008003ad01fe00807a080bb97003cac8006773b00004c02f83800065ee084009e72d72000280814ad3002310800602bfbc001e12fd38003808000d3016b98802203c2c4013a0ccca0001610773c00361e22f800740800065080035b10e6e10136033dec0032080164f0b30b0817e7d435400b408001bb5f654487080800b03002994800c0fa5e40024026f34001201cde800540809f3b0080d0801a0800175018af48036080074b007f10802a63df4c000608020e70019f0801e0800b7b0db754802a0802987000760801628d1cc000e080004707d468802847e51800980bfc98005e084ef2b00018c800e071b4000343701b8000208039e5004e1c805a01cd60002a08012970015bc8088,
  0x22a260004808004434edeb0805808016c30011a080140801db3009ec880103fd008001a07e4ac009c2d4934005a08003f1003958801c081719500138083da23bb1400040cd4ac003855da4c006c08323270008748006074a10000c075ff80028080026b0800301024b59001e04bf3c002a6a95d8003205098c00e408687b500008c80a00827f350000b480e008001a303574c82b24e6728012a534fcc026a1c4940001e12861c011a02e4d00236080139d0105c4802a08021dd0e4c50801e0826d2500008c80220800eed2aef70801a08022b701eab48016081f7ad000630803e08007550090ac801c0801bef03e25c802a080ff2b000b58800608034f10007448026081567f002e10802a080018d05e90c8090080aa4700019c805e08002cf303120800e08059b1003c1c80340800509266f64802c1bef9c001001bb9400a811435400ec08007732f5a8c86ba08002590922488034,
  0x802e25002de4804a5c30c0007e0ba544002409e84c003c0801f9d0cb45c8042080001d132400803a3142ec00e00804e050007ac80e403ceec003c32182400ae0804a5d041890802e08194e900099c80540800c6d306bac80620817e970000988030080062b002738812402e740006c15f978008c08035e700c8f08318080017508eca0803a080a141000294824608019cf00af20802a15198c001e241230000e26dcc400229a2b10003002463000120f81fc0018080358d0034148174080033d21b88c804410feac00660800c9d012dc0800a04134c0012080524b00b17880444cea000034083dbf70000a8800c0800355ce20808044061798001e66e924004809b4ac01a808011c342d35c835408040db01d84480080800e7d00ce1480160800a61144858803208d3bb5000014803063e9d400220c309000260929b4005e080011b00d5788044,
  0x15c93000300b3d9000d2497c7c00564dab0000f008051a30006208018080cf0b0016f08018080f8ab0004c0801c13b8e801bc08024bb0008d0817008a37290000d08060ad803000420800b2d0032a4803a0883f8001a41117c00182d2f8c000a080013d025e00805a21702c0002081bd5100026880581895b8008c261e8002747a1048039808002ab03851880a032f02800020b6cb4002e080429d003dc88006080f341000144803c08005170e5e6c801416c06c002843d0ac00183d46dc001a8b42e800720e2f640042080119b002b008090080f8650006a0800c021bd80046080277f02d21c824627c1b0004e20d99c012c083d2400020800049080042705e0590006030664000a544b4800fe13093c03340807633010efc825802361c00063b3ad800420366fc008c0c411f70000048004,
  0x7a4108001ebf9c1c002a095259f0000188006228dd4007e0819f390000c0800e4614f400540800515031d2c8046734550021008028750296d084040802fcf003968802e08ea80b000024808008252b900068c803c08002f9310cdc80640bd57c002608002cfa8cbe080360a081c003aac5900002008c68d500004080281a45100062081d79100097c801c280000579fbccc0980638d400280805f950003cc812e209f98002803832801140800133c748e080200801d4b0a11e08010174cc00024080009d48eda8802c0801b470a9ae08048d8671000400800f4301ac1080fe2192cc0028080ebdf00068480aa0800bb90dc090803602bf4c017208003c7583920800c0fbb3800180800fbb00d4b880020282940046080017b207768802a080024b08002590068ad40480823a0b000324822a08003970a78d08202090178f0000248084b635d4013a09ac203000010804802a8000028,
  0x8001a301062c80b6080462500b360800a3a46ac005408006f10024b480080801549015a84802406e824001015f474001208007511fb348803e362dd400180800ae7002ad4804c0285fc000e08073c900474880040563a0006c08dfa99000078802008139130001488046145e84001e03dec000440803091006ec880ac081647500156080121cd4b400bc15f49c0036080147136a31880a623b5fc01442aaee402721d06e000be08007c90020c4800e08004b10158488052ccebd4010e097e5e30000188140080042512e9388006ab151c003c080194500b0a48048080614b009c5c80480802911007fac8028080010f14b83c80181367ac002408009713f324c80ea08044f90456488036033d2c001203bf88008c6870e00054073f8800180805e0d012f6880180803b9f000cb8804208006cd01082c805a080150b0275e080a00801f4b0c00608054bd18a80030,
  0x800065088680800c080127d023718801208001eb080022301b51d00660bdbe8003c080001108000d39c3001003018eca0000809e9f0000408001d308002e702e5a900240804c9302a0c0802c1650380034080458f009a8080080803533058690800a3a275c003e0800593012760806c0800853004b38811a7dc54c0328261f6c018c1ff8e4045c0804087000444801260f6f00038123ee0001e08116b30004ac800a08009ad056d30801a04dad40010484dc40078080139f2b2b7c807a3683a80042633b74000c027c04000a10678800142fc740000a088f5c10000b4801e105450001e0908f8500003c800e06ced8000a080173300375c809e093a78001653691c004a0914a800280803a2b0004c8801a44cf4400120801d7b00e2a0806008cce3b000020812408057af00eda8835c08009710074e0835a0808bfd003bfc80963d85c0001809e3ad500001080e2,
  0x3114d8000808fd88002408005bf08f80080121bc56c000c63c4f4008a080b501000850801208011470c673c804608002c500960080f802a4d0002219160400988491c402380800e1d00a8cc81520800139adae08802a0374bc001c0800191080028300a26d001208092710012d88042067224040a0802969000bc0800ca74dd800900805b3d000508805406a42000180d60f0004c08000c10588a8807e080091d6ecd0c80264cd990004c08062e900cdf88050079a3800040804d33001290801408d668001c08001c90827d080d216c3bc00200802db30456ec80d0080006503f9e4808c5382ac00ee0979a9500001881ec08014cb0113a080020ba6dc051609115000780fc4c0004e22279400100809bdd0073ec8036080085d027978802429f7f000aa1c55a4001e11bf4000ea14f14c0030071cb4003023a2fc0016,
  0x9ee30000c081120d0002c8804211228c002e082d7bd000138807e0e0a24003c08288c100021c802a031ef00084081dcb1000228808608001af03e5f48174097b94019208004630087708034193ff8002408001af01b12080021d323400340802287019a3480120800989003e708056aacf74039a0419100026742184002e080ca550003d8801208002d700a83c800c0ffb1c00180800a3103b73c807a08004c12ae97880ca0800d8d0084cc813408259390002448034be740c0038282e8c00460805671001b18805a08002950790148270085f8e70000cc810e17fd48008002cc18000c0801ff31154808012080b683009fc480160329d0000297a4a40012066c2800661b19b4017208ed5800b408005512d68d08288080098f047fa081140800c898048b880960800cc7055c7480320f4ca8000c0802ae300799080a20801b31000a94802408002b300847c8016,
  0x8d284100005080360800cc7022124801008004c70071ac801e080032b0055c88110025ec8001c0807b8b00d4d0840a0807a1100218c801e15eec0002248249c000e080015b01dd20803004e700009a08015170045cc801803d9ec00541baa34000608014e701e76880680879b1d00008880160801b2f006c6c80080800fd101841c8066070eb000420805563006af4806c080092f0de3ec802e0286f800927a04a403184e7234000c252ab4004601fda000420800ec301818c803e6fa460005808000670278d0806c01ad78003c08010e701a2e08020080076d70b52084ba08006df00549c80441332340052033180002a0807381009654800c080fe4d00078c80c8080a1fb000274804e0338980030080a1ed0005c8801c084d9bf000030804838e1400012080e61d0022a4805c0540ec001c7e76d4008c0804d650021f48078b55e4402d60808d010088a88024,
  0x8002691978ec80da0800dab04f9e88078080006706632882580801b231d594882940801f01002990800a41f51400720803ca7002a48800628b66c005a08019c7013998803c2d942000480806b9500ec70807408150610032488006080080f23668c801e0800bb7004de08072080006b02f98c8024080041918718c80222b99b00018080aabf002340806603b99401fa118a00026e0802ec10048cc80020424600040080050300eca0805408002cf0800397016579000c08002390800269023521003087b280001402b718006a083248f00017481e20800a9f001540805e081865300081c81620273c0015808013ed0071308006080641500077c80100801bd7000cb48072080249b001080803202d65c00600804a0f005f2480600800b110315c4801c0800ffb001b0c800208005a700ece0808201be7c00185bf71c010a080d5130058e8800402b5f000b4080059f08f6e880f009386ad000018813e96d86c017c08002872dffa48012,
  0x81068b001a20800a080062b18cd8c803c034374000c022e0c00209d827400822f8ea80002080103d00e2ac80064a670800720813c4003008028d502d9ac80e8080100340c854813439d45c017e08001eb11223080a808016bd0047a0801406912800600308c80034080001343cbf0801e0800a497e5f048032c94550007808000e5017840801c080207702dfa88050dbced800484620080004080049d0056d08072022d3400380801475001c9c8030080dc9f001d5480dc0801025000fcc82060816ff900075880829c0e6404084a41d4026c17ce34004814771c001091c74c0036d61f7000541244e8009c08001cd010530800e080015100c64c80520800abd01329080200816efd002390804271a074001e080005308003d712af310048065ae0002a035f8c001c080008b08000c103a3a5004a0800e590011008046080db67006f8480140c1cc401c0,
  0x1106800052080333506c4bc8018cbbb2400140800c2500a024802208002ef10f440800c0800e57002c8880a4082a1db0001a080400800af1172f2080200800623035660800c080056505cd98802e080ae050061a480b60490c0022e0801bf702b5a48132121780001004ea2000500807b550008c080480a3304b000010801c20a918006e083c1ff00008c80ee08008410039c0806605274c021e073058007e080221b07dcd4820a08033d3020dc8804e08001150279948010b58dec0060080f8d10023dc8084d338540042080016700e460800c08000e5010d888084080193103d50080b40832b93000048801e08002bd01268480080803c6b062764801e085d02b00023080221746cc00c807eecc010008003e50084e480300818c8900048c806e3b4e0000540f12c8003408000d31ca4f0801808010fd000e40803e030764000c0801ca502eea4802808000c17a24f4805a08021970008b8832a080022d12ad6481fa,
  0x8001a30b4cc08054666b2800020809e2300bcfc801c0800c411427648002753a78009a0801169003d4480240b9604001491eb3c00220800295070fb08038080061186c900805808009251ae1708084032e38000c08005d102bef081340893b510000c8844e08ecbc001e22c530002a22a5a40024080052f013344803e09d79800160804c1b000aec803c08000ad08005ab014db5004a0203e000421179c40060080abaf003cdc80e80806b110109ec825406c694000a0924f07000030802c171248006a03a47c001a08f3d190000108040024870001a0804bad0004948018037864005406655c003008018b305acbc801e08003470cf32880460804357005a3c80121d4bb803ea080077900c77481da0340b0007e0800ac0020771164000c02f6a40030059be4000a080058f00e50880c60807091007cec806205c108002a08002ab08002b30162c50012,
  0x1b5ec00e2080358d00fc7880200c25d8000a6a3d9400d2b0eaa000124f51a4004208c8ae9000018803208078e500040c803c07877c00a6173e50000e0801337003e9c800425f6ec0078055fd4005401b804002619abb808a008001b7026248821c046070003636b90c003a43c0b0000293125c004e0803d19003110800a1159a4002a08006fb006b88802a196b84001a08001010281e0801c37e79800185347980066080ca73001d7c803608004d51008c08018116af0005c080007103fc88802e1317e4001e0263400102080069d1fb83480e00800a3900a2c480be2329800002080089b03e21c804608002bd02ddb08044080024b0dbc38843e0802287000bbc81321af0c8027617f6b4001808001190596848010080070902ee84806e080465d003410803a0849b670002348026031d30008208484390002948036,
  0x8041cb000994803a08033c101ce78819a0ca1ec001009d9bf900000c8024156eac00260807e71001ed0808808008830026408054b0743800380231e8001038ad08001a0800115025184803a0800107191ca0812c02bc9804f2080401b033e3480d8923b8c001e2af918006e8e4b6c004e06f1c00066080d28300042480e409709c00240804d27004f84801208023ad00a040805217388c000e0b5280003c08023e3000ba88004037e00006c25b408004401c120000ab0d66c001413e40c004c0c8ebc00322e4d88003c02c3b001b61fadd40048033c1c016ca54b0c007a08015b5061378801e60adec029408032c9023f1483fa0801a17001fb080200f0cd0002808002772745c0803608417fb00017480080924ec003c8109940016033ba0001408336a7000248803a080107b1174ec8014,
  0x2c09a00056080078d08d11c8070080037100582c802a08008dd1ca400801810000472f511080140990b80088080015d08001fd016819003c0301e000066dac7c000c01f6d4001ec0bf400048073bf0006c081482b000138801208014710277a4801208018eb026f10800c3a0098000c100005903b3a0801e22ffbc00440800fb3004aec8052029c2800aa080371b010b34801c0b4c6c00de081c17b001a7080d808145c9003180808c3047180028041dd800ba053c7c015c0a4ad0900000c80500800ad9001c1c800c121a3c000608049df009998802808031910156a8806e6a0a5400584a7c2400060800dc7008c40800e03ed7401ec08215230000dc829408055d900422c82160b1458006c0997c1b000020812008687e30000a080a20806a8d00032c801c0800043040164801803dc7400060800b2305c9b8803c080006b130dd080080af9a0001008009e301908080aa,
  0x8107db0001bc800c0801ac903488481a0564d3400720802615011488801c08007b5b7ee50804e0803419010554801e01b288015e7aa8b40016080006109081080060e70e400560803215097a988010080205f0016088002034c6c005208004a300d3b0802408001374701a8802609629c009a1f1b08003e0d3c7c001c080109107f5cc80240803055001c44864a151e28007c0800089041e80801e0800139012a8c817408123d900024c802cbd23cc000a08002f5080051b01197100060813cc9000f0c806e55b808010e0264ec005e0800f9500153080201a27500066344f840012080009d4b9b00808208000c503c6cc8080081de1f0006ec800608032990016108006607c3c004e0b4bb7500000880de08007db00233c8018435d54001c0644040042080002f0d2ba080d40801f9100a6b8813e09b7140006a51070049808009070abf40803608149a70034dc80d2023ab00028,
  0x8007e1007efc800c08002690176048014074e7c00400801dd70d8c24800cced36c00028c621000ac0862bc70001388132281964003e08093f70089c880600307a8073209eee4003c080b45b001144800a0823e2b000078801408009d9011620801e50f65400120800ae71f418080b8080094d38f97080b4082071d0014b88006bfc69400240f78fc00560826f3500093880121cf934000a0820293000270807e08085eb00a2cc8038c7b17c00402edbbc001202baa000f601ae44000c08001bb080024b06b1fd001e080033d02a8a08036080065b0071c4800e0b4989b0000088016086574002c08017f5002bf4802207e8d00018089fa0000608001d3007d4c806e6a44b800100800b03007b78808608001e7aa0c3c812c01d57c04e60c5ca800d80808df70017c88004178fb0001e082069500042c801208071cb0087f08054080eb010013c880081cc658000a,
  0x8c4f8500003c80c601ad4800060b295c004a0801d7b0f15c8805e03713400aa08007090074988066a27f84012008000b3029ce48370081ae9d0003e482c40873fd300003c80c604c5d8007810ebe8003e08047390007e4800a080052fae3288803c0695a00054217e1800f83118a8000c080064903ab5080820538ec00260f7ca000063b8dcc00182d0bec004884be9c00247d93e4008e1f5750013415042801840fb640000260ef3c00042ae33400aa082a983000a60804e029df4006408021410010bc864208001c116b2e88032080090700b884801c0805f57000f6c8096080eb0700021080083ff02000340801105002d48803c080244100aa40802620c6b40048281b84000a0866700002087f7f5000134800401ea2c0086025498003a02e734002cbd8d2c004e8b2f700082,
  0x42800000c08237f70001b88016080051b005c4c8044463b74001808046a90394ac80460494b80018080296f008238808c0800ac101157081140802bbd0689f8804c0a7670000c01b67800b03ec1980118080281f0ae048813a0cdb0db000004838e205ab80042080033d04ba5c800c0805e7301f5cc805a0800d1315ed48804a080040fc5ba6c800608003014e0908800a08bdbf900003c80c67b3138002a080038b004e0c8002080424301d4d0801608010a5002ba480680801997000acc800a08018851bffc080020930429000014802a0806f7d000f6880300803b590058e882260800305006dec80b6080052f0ebbb0856e080d7a1002fc480085cef7c004808dfd4000a1fc2c000840880e79000048803208020e30c6f1480f60800c9d048b48805e18b34c0014080008b03739c80240820dc00a00b52840026235ab0000408004b1c05ce88014080010125b800801c080f5d10019c8801e08002691aadec803c,
  0x853b8002a158324005208000c7077220804e08032170022bc804e080062b092a18803608003fb0be8cc809e096940006a03b904004208002b3008e3880600803347000ca883ba37a01c04a6022d18000a0801183005694807405a80c00160449400048080045d019770806e083c187000674801e01a6c800360844879000214801804465c001698b59000060801a8707fecc808c12bb3c001608014710b7a80801a6730ac00a2080040f007e68804e23da940096080ece70001c0801e0f536c000c084e4e500008c805e08002ab0800425005f71001208005cf58185c80b409e01f700000c81d6103c58017806b898012601f5e401560800b8d0ede7080304647f000120b12c4004a08012530029f8810208324170008ec802e08024bb00e8c8803270cb1c00660a29b801080805d670007b8807c08000670298208194030578004e080064905792c804e,
  0x804e37004038800c0868a85000030805c20511802984357f804da08018d700d05c80260697780010085e223000138804e080023b17b4c480960800751014d00800808ac705000050807606951c008c088e007000034805e0802fdd026eb08146080e3fb0003ec806a08015831508d0803204021400220801b31013db8802c080b3110005908052080521501158c80180801fe100084c800e1248e00042083dea90000bc80600800be906d37c801e3cd8a0004204219400700cf74400620db038001e0803383001e148030cc002c00285d3fe4001e034d70010a6671ec027630a450075c033b1800722ee1c4001cb8527c0018062c4c0012b94798001e187cbc00060926a00014285b98005203465c002008002231a20b4801c08009f51f2f8480140bc41c0030080247d00259c80480800b8d3a127c80520825e230001208044,
  0x27aa7000241b4248000c95a210001e1558d4008a136aa00014080134900381880400803bb90006d88042080023b08002e3028e9d00620802dc701355080360800955074b0c80460801c7301e3d88038080080f01dbe8801003922800120805ffb00adc480a89b535c004e560d78012808026dd000f88800a0802c9f001b248006240f18005008003b38301f8803c081cb43000730801c080051700e5f8802c06c1c0001008029bf011820805008046b100098080be0806c35010884804a080577d002a70805a0804c2d00ec6c86de08017f311c6008034080008b08000b32298a9008408059210088b0801a137f54000408062fb0034a4805a1e1e6000060800be1001e3c8036080e71f001998801a02bbc4001202b6d0004808001b70ae4c081da5ce634004e6abd70001208000c54847848028080e7f10003fc8054b66274000e020b58004808003f51bd16880520a36440006158c580048,
  0x8001af009cb08132041d2c002208074b90052c8800c3530100026359e3c00423937a0003c0800e3b006f5880041025a000060800277442344809619ae98001a01fa6c001008c6d9d00003c80da0800b8d02e520801008013bb0770408038080012508001f7133851041a27ff74001608001cd008a308372cab834001812f1a4001a08154d9003328803a0367ec00660801e3d059988800608001b1053afc800c080035b2c394c80bc080060707e61c803408075d100794480126b5440003e0805dc1001c04801c44dcfc0014026fd4006cca183c005208000e306fb58802c2d6d30006c02c398001c02e68000126829bc007208007f7128ef880420f546c00060801fb5023448800808003b9014878802408018370074f080be08000fb01fb9c80480800989243bdc800cbb61940062080007f05f168801c0809505000bd0869e1418e4001e0bdf680034,
  0xf7ab401fc080112700528c803c058e0c00080801bf700652c80300208540024080218501498c81780846c2d00003c83382dbbcc00120637a0002817f5b0002008041b7029830802e0c65ac000e03c6880130dc13e8016a1305ec003c1035c400360b61400028080006d0ddbb080140d7548008208051d300042c801e080074f0031c8801e0801d7d001ddc801206b3880014072e8000106887a00014757348004c04c020005a830a3c00420801b7f0008e880021f3c4c0028080011508003df04f05d005a2478600042080364d0005948098080045d00341c809a08001a308006a1013069000e07b134003c080107b00c46c800a09d290000613c95c002408000ef2bdbbc824e0800a3d007ee0829208003a101f314825a0805e3100057880ea04a644001c08023b1006abc806697cdd00026081381f000cec8034cc8c040026,
  0x8003058efdf082d0080136704213080a0080060d011670802a0824c370002c4801e94e0c000ec4fa3780294064e40000608204fb00007c8040b71b54002a0813fff0010e080186d32f00006084774100012c803008058b500ebbc800c085e10b0000b4801208024431100e8800e0b4ae4004c0801b5501272c805a08002e3117a20800c1ab7880068082d9170000988096,
]

theorem S0 : RSFrame.seg 52999816000000 52999816998044 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400410410004510504514000114100004414410114551144114415155111445451414555051555505451555550455455415555511414554414055510515515455514550555455515551510554555455555514555451415555555555555555054554545551455551151555555415550114155511454554551515415411540551455514111554415545515514555551551455415555554515551555515555555555455555515555555555555555551555555555555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999815991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52999816000000 52999817000000 52999816998044 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400410410004510504514000114100004414410114551144114415155111445451414555051555505451555550455455415555511414554414055510515515455514550555455515551510554555455555514555451415555555555555555054554545551455551151555555415550114155511454554551515415411540551455514111554415545515514555551551455415555554515551555515555555555455555515555555555555555551555555555555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999816 * 1000000 ≤ n → n < 52999817 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999816000000 52999815991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999816 <= b) (hhi : b < 52999817) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999816 52999817 RSData.cov b hb hlo hhi
