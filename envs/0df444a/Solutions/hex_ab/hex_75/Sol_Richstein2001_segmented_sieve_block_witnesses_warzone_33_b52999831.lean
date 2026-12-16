-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999831
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:02.011817+00:00
-- url     : https://prove2.me/submissions/0fd7c858-9cfe-47b5-8009-c696616a3782

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999831. Every even n in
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
  0x800185018f24804e117db00006086396d000024809c12bb8c001887a584003008005bf02bd64802603fe3000526c2904004e63a0b0000e027464002808033c10084fc802c8b8a4c00540fdccc04240800133010c14858208d02c10000488020080038b00a28880040800061345bd08024080aa8d00055880060893f8300003c800852c874009006a60c000c4f00dc003a080214105df60800808144ad000cd0801808008210a91608058204f30000202e01c0006bb8be0001cbede98001a080005308000710302a5003c067e7c0040080055729ae4c801804737c00142ad3c4002408023a701355c800a080524b0004f8805c080002f08000658590d1009a0800e8f003d5c80429efa48000e1141cc0004126e1c001a081895f000580802e08055d90042cc802654ae68000c08002f908003fb00e741001c37abf8001e01ce84003e08060730072b0962c,
  0x3a1f4001a079490000c05f48800047793100054022ff8005a0801f1b03de6c802408002510266ac8006080009704452080020816699001cc4800608008f543a2d0802408083a7002db8803608189010001fc8040080421f000eac80380800d850022cc80220801a3500844880240800ffb2ff6a0804a3c15c40042080020901b2f8800408000e302d1808092720ddc002a080230b023ca88082c18b1c0066112cf800500742d8001608003c70c4bb4802c03dc24006a0802fcf0159c0805a080af7f00036c8152643748014a080946d00718c8010080016708003d703278505f60801d2112c7e8800a0f318c0014081fd0300056c8012081bd0d00014880b208000fb4bcd8c801e080a4cb001608806e08013f9008854800a0313f8008a92a95400240800a8116845c801408a44c0058025f5c002008c9faf000044802208a420005a11805c002408057ef0023f4808008141a300073c801c,
  0x817a54013ea8d67800c4080267b0089408032c8ff54002e080002b116e80803c0b93e8002c022d500004080cb030002b88018080065b0060d8803012ce88004808003cb4ddee8800c0808dcb0001b08012a789a4000cc98d540060202e8400320800097080009d0b9ff1001c0809f3b0005888032080154101762c801012bb7400720809373009b708042080f7a50010bc802603352004fcdde7b8005c0801c9900127080700f08d0007a2eb4e4002808358d900024c803808004c1068c2c810608022bd01f2f0807a0800eed02f35c80c40ba234003c08000b501ad9c802c07085c009c0a990c00480807c8b000c1480280483fc00480801c7300c75c800e0806da50002c0800a082af2f00017480141432040028082177f00057c80500667b4002807949400060832a9d0008b880c20800a6721773c806408001f70432fc80f20802b8d012db8813eb5df6c0694,
  0x8005b3132d3c8052080035b12ca508002084e65500005c801207b9f8001c08007555863b0805a080e7890002ac803205e4c800400800647a34fb8811608b867500001480ae080468b018190800a6c5cac00261b2b7000169442a4003008001c912dc1480b008001c16ff75480101547c4000801c4b400d896a72407325d728001680802d65001090808208365d70001a4802a08022a30040f8803c080737f000720802a0a1242f00000c802410c2b4002a816f300098427540000408000a304bd6880420b669400181abd94001817682c00240802c2f00057c80566f71e00012030274002a08014a10036c88010080024b08002e3030c7900500802e3f09d058806401f4a0000e05009c003c080a54300023c806031e76400a017e38c0002218218001c33d830002c08045e302fac8810202407400c01ec28c0168024d540510,
  0x219bc800106f03d8003008002a50482e8803208172e700025c810608006cd019a288012b0bc14002a080045500b9a0800204b1ac009602e150003c081374b0027e8807639d104018608001b700d5c080c82a9d1001ce040b7401f00a25cd900000c80ec08024f50008448076050c10003808000ef0c3400805413f4f800ac080004f08001a5031e01007201d1cc026402f2ec000808001cf05bd5c8004052944005c0800755017a44801cae3d44006075831c016802ff4c004806a554004402eccc002a0800f4d0fd07080580d332000860315f40034081012f0044dc801a5e1078007008033d300af98809223609c001608037010038b88080d3bc0800de445cdc00966d876002941fc13802da08040bd00515480149c151c0172080589702e9c8803c0f4380001209c4d4000e5969c00006,
  0x89c5c006608008150309e08018082ab0004804af60001208057a100be94814a0805597000fb8838a08018850113cc828e0783f8001608030d70007bc8002085df31000148804620f67c000c05471400060852780008115858000408003b90cb1c0804408038dd0023788082342f240044080299b006adc803427612c0030085fa7900006c800c626e5c0096037e6000300618c00074471a48004e080fbb1000524800a11e3980012080139f01539c801208001eb1189e080920cb8cdb000004803c65224400040800409005a0c81560822fb10000f0805a024a2c02009fd57401660806c5f0002d08266080038f00a9648178080009742ed0c811a122b20013202192400200245a4001813e694006008028c100d82c800408025cd00066c803608002690076c88014dd9c50001808004e10063408052081bec900024c8056080161b000cd08054,
  0x21ad400fc0800b930036e4833208002a100665881900800ce5234b2880c2536b34001208013450012d08006049c1c004008006d303821480380803cdd00fc8c802a080392300d660805e08005990800a1300294d0014a20934002e3c4560000c0806a7b0003d880560830b3f0000d481cc080dc7b0079ec805a081fad5000090811c08001e700e2d8800c0a178000b86136500006080075702870486663b9e98006c08001e715f36080444f1588000c0800095067840805213fcec0002080bef30059a8801e09d0040006080365904e430804e080206900938c80060a09e8001c077670005c0800685a67bb8801008000b303c528807a091cb4004825f8ec004c0298ec013808005ab016b548050080771d01303c800a0801cf300edd880021b298c00061e2b48003a08147830006248014054ddc000610eda0001e0847c8d000044801002880c007a027f5000d2,
  0x4a38000660800f6b0f273480e408006d9006cac81da080b0e900bc0881c80803d0d0117888004080004950cfa080c208003050052b480d21a7ba8014e080112d000e7c804802163c000608000c51ae8c0800e3b33d4003016a264001203e120003aa777ec000c0809fe50001a48044a305c40070055e2401aca3090c00d603f7f802460824613000e64801ec997e0004a080d4b100069480f02c945c01c80814e75002e3c801c038c7c0012081e21b00078080508b34e000360800e3b2524dc806c062f6c0286089077f0000908036b073fc00020801931001fa0801ca46bf80066080da7700015c8008084234d00028480120ec7e8004e7656a4028213deb80160096756d000018807408014450502a0801608001b101145480180457bc004e0805047001458803008008a500a8488012036f6c00029ce1e0003008005d507b9408016,
  0xa1d3a800da27bd74007e080326f0007d8802411f530001801d000004eb998f404d81570bc003e08071f5003a88802e0815a510004ec801808000d30c5dfc8096a99f8000ba0801a11000a8c8102036cd8010e01d8740042081e28001255d5ec003e080035558f7a8802408018c1041c80804e080044f353e6c80721de900001e08040db048e848006080094d002df88018032518007e08025970c6ddc809a0805d17010ed880b6035a1c00be2788b003f0080006108000a702871102f4145608000c172d70000e0afcb4001c0653ac00602e94dc002a08009f70091c8800808110c9001258805a6ca06400660800115036e48804608000c7026a84800c290b140092080d9eb000430807e0823d950008748028155eec001801cf8c006607f6980044080028700e000804208012b300617c8042046f7800180433180024,
  0x14f830000608b05c900002c801e3468280096080307d00520c80060899707000050810c08006df008e3881bccc1d4000020dca4400107757f40032080017b010f18801215b974003408005e70a071c80aa02d988009608001f3015d24800a080035523a438800808094970064d88066080037397389480460813e370000f080ea08054d100cb1c8006080003d03edf0802008068b1002cf0806ac97c5c0014080844700947c85980800e352c6e74802a6018300012196eb400323069980016080057793c93c8074d2540400060f7c78003c08007e105f530802e37260c0008741614000a080050901ad30803e280000542fb9c800a080125301086080e0080024b00ade08220081eae50002a080500800925126bc0803c08cf817000038803c08003cb00f01080282f37000002081de670004c4804608003b90cee5080688e5460003c08000d30443c8807c080005307f830802a219b34005a,
  0x5a1edc006c1be8e40156080018d18dd0085640801bc50c497880040801a2f18ab90803c03c0180018d37c58001408000f1012fe080602a87a0001e0c8b81f000004800408024b50007ec80cc06159c0048094f14006c0807b9b0003b4803206ad68003c11168000340828a47000138806008001cf007d2880b41cf2f0001e0800737010fa4802c081ee1d0006c4805450d04c0042090818d000010808894f3e000300be740000c0800833c49fc880023b1c2c001c080023b02ecd48014080149900d37c800a082e48f0000f0801208001cddad4bc807e0f4e90007818000290c4e60801a08003e502a2ec80fa080202d0037c880960800101080011501836d01f20807fed0023888126080183b080db481fe085918f00006083cc08047b10052c8800e080b14d004eec80460802903009120804a0807fc9000344800602aac000240806dcd0005688006080409100051480222552b8001a5fe9fc0012,
  0x800bfb009618802cd0cb50001e0801169001bac806c65d66400120874da7000038807e0801b6b048e0c800408cc2ab00002480425a71d000600801223030570803c70177800262a03940090080086911b11480120802263014de88004030360003208001fd3821a480be0800209052d4081b80806085000dd080cc0861b79000088836604a53c01140801ac90d969c809c1bb6ec003c0830f8f0005b480c63c57980072080019903deac80123b240000040800fd1003528803c08005e75080808024082cce3000ac8803c272f4000500460a00052541a3400780847f5f00042c80420823e990001f8802c47d6d000640800a6702f4d88006320ed400020803835001388801e08062fb0079f4803c01b8140028080020903f00c802c080e54006031b85c001e08047cb00d480802222a2d4007e0648c000a25f64cc0062032e880034081228d0011108026,
  0xc54e70008408007b5012e5880020800649051b24800a088161300003080c6079d4c00d408020fb01fdcc8258848aac02280800377c850fc803a070b7800420302ac001e307bd800360803c1105bd1c803c08066eb01680c8006399348000ca712a000122191ec001e0818067000d80800c0800c830f8598801877695800182533c8002a0806ff100d5fc8050048a6c007806b92c001c08024cd06cc6c80389bb864000a0815b150003a8806e0801ee300101c806008158ed00017c80a80801a030142cc806a0807589003df8810a072614002208002f5080092f004b9104ce41d03c00148c6eac00220814b33000378801a279c0401a8190be401ec08111400120814b39002ef8802a08009234f6b548068599e34004c14706c0026081b1f3002140803c0fe408000611485c003c0806593008404801e7989f8003c1000700004,
  0x82918b00043c8030029a5c00480c3d64002e071e08001208000b3121fd480180807825002dfc800206ef900028080091d0872a080189388b000020803899005fb4805a08c258003c080006d08000e536970100160a3457100000c802a08008bd018a8080143f3ef8000a2222c4001a2381b000225bdafc00260803bd7000f8081e62096a403367e6058038408006110332c080280e1ff000021715d4001608f940008008000e9080030504b1c1005a8c317c016e0b68100046047a6c000619f968003208056ff0043048006084d92f0002a880400801de100097880060811b13000f3c8048080468d001b3c8042080485b005ce880247fbcc00024083f6f5000078808408015f7004b30805c76fc8800103313c8001206c954000c1677540078d6fd1c002a2baa7800c00803d21001cf880060804fa50012848048156f3c0006,
  0x800be104153c80d00804a8700048c80488633dc00020803497001b20801008535e5000180802a08002bd04df1c806c080970d00027c80147095c401320800419018f98814e0c038401f83bd09c019808056710012fc81680800a97012ad48270080421900186c8014082277d0002b480ba08197cf000140800c56e328006608077cf00304c809608001f308003b900a4f1000602f3140054089d740030080022d030694801206263800046bff100006080bcb9000654800e080460303e06880280babb800788e3a88005625fdb4000c08001070da7a4801e1e68f8003c045df0006408b9b03000018800c03a5f0004201b06c00261eee600124174a0800720828f030000cc80600805a4d000ec4840815864c017456358c03120818737000528801806f6d80024080038b54cae0802c08213830001588030123008000610d6bc000a50bf98001a,
  0x80285d017bc4806c08000c12d3a048108080098516dc2c814a08069bb00488882e608100b7000edc80aa080f6530002c8834c162b1000480259e00066080474d00a83c801e08026530095b8800c0ac8c0002c0800f170033f88046c7b71400140800c89001bc4805e0800d69004518803c080000d08006d91200010074136418000a080402b02d9b4807405f68c004608001850743d0803008026c9014fd080bc08074b9000d488022d3cc2c006282dd50000608081c7007cdc802a10001370140f080a847350004d408003a902a7a883a008001a300b3b880622599b400400800301110304801a08002e3129da0800a080e40b000d5c806c0536ac001808005bf0e45648014153ae40030080245f005a64801c284334006801ee5c001c560694005003dcac005809aa81d00000c807a0800e1d046208801e08003fb06025c8004080166f0213b480263a6e58003401bd8000120333fc0044,
  0x22e48c000c08074e7019b6c801208002a500cc00800802fe90003c038f1800303e43b8001608004cf074964801e04c590007275caa4000e1629b0000c0803b23000488800c17c680015c08006d901b2d8801c02c9d000900837141000090800208dbdd9000034804e0697900048080063dda6a40800691472c001608000130cf1688042083c7e5000084802a3146100002b5a4f4006a08007ed07eee880a4397a50004e0806b75000c1c8264095e4c05443722c400e40343bc002c0802fe7000f04801008002bd2d4df4805a08a090000607d8a4003c6f99cc0026469360005801a8b000120598d4004a028748001007021800200800eb93d8f88804e08007c320cb8480480816b0d00097480160540c000300806be101e960801208017e9001a4c80a40812bed002284800a844aa000204ce1a0007e,
  0x8115eb000ebc8034080134500189c80440861ebf00020c806408087b30015fc8038080152502a4b4803a08000c108001eb028249013808052c30003a8802608005f30042dc803a3116b8000c08007d31a2380805003c860002e05976c000c08005bf08008230032dd0014080047f1cfc3c80160800c31419778800607e714007a080074f0183f880960cbb9c0160080006506cf54c01a01d19802143ea7b004d00800cb501b9b080d20800095040c3480280800bb7008c94801e08005570e8e00803e080204700113c8022080008908001c11143c1003c085db350000a88002081a4590001048070082cfd100072c8024a2297c004208000b308002ab042d69001a08000d3d56344800c451c5400de080348b0019d0803a08025070919d4802408000e5080094f012f25000e476888002e0901bc001e0800493239460809c08134c3000288807e08003a10092f4800e080366d02ed30801e08001c90c75d480be08062d7017bf8806801c808072a080574d0007a4807409609401a8,
  0x653c8003c674b40000a08003a903a284800c0abf27900000c80f8b0e75400120cd78000a002364000d40b7e78005a080187104d1f480120d4bc00048084a4410000b0801e15c904002a0801a03021fe08072083313100004c80a61fd0d000e62cb0c4006a3425100036b0a30c008a07f3b002600363d001848dddb8025e2740a40120080336701635c8006074e800038096f4d5000010803080b4b000780801acf01834080164aab94008008029210075dc802e0841b4b0005888014080bd19000b50800c28b33800b815adb800800805a110008f8804803e6d800d0080028d1497a8803818842800528efd6400c20801cf9028fc0803a080774b0151ec853405478c0044080033700821c80c6122410001e561c4c00340c729c0006081a74700042080680801ca30d80d0801c08002570390a880da,
  0x8071ef000ed8808208450cb00003c800c08009fd04907480060800281006b40804a08006fd35143c802405b154000a0a035000141de19800cc023a10002808000c50a1340800cdba6f8000e080172703e294804208001670cf2f88012197c2c00ac100004713103480bc0237740030080010f0139ac8084056efc076c9cf29400bc0a178490000148058080a27d00c2f480aa0cb6780022170d9c0078080015d0a3f44801e0801fd30007388030080094f017d18808608628a50000c4800a383748002c0800bcba4cb9080060805f6300065c804008038cf0022a480140da9cc00163ca5f0000e02576c003c0802f45003bbc80240215d40040314d6c0006080058f0057a880200801619001538803408005ad02016080a4174a48019c08013f3046e60810208570230000cc8476080bbdb00019080280817b310001e0801e0ed6fc00120c1c80002c02d0b80078,
  0x6411c00a808002e300d1c4800c0264cc00e609ea15d000008801c0801b2f129b7080480842ae700006081521c369402280fc3f4007002a84c00080b7c1c005827b42400fe0801127374cb080ea183efc003408016af002634804a08004815362c0801c4e04c8002a08007bb03bebc801808006d90c182480680802443000a84803a08001fd030840803016bc60003c05128800722fbe0c000208012b519a180800445de78002c08003d78498e08016080dd5300144c80360800f3108143880360681cc008a571818000c0809023000450809c08000c70800373058e19005a08003054a66dc802a0802aeb003390805a08010a50147e4803003b784002a0800137085098800e513c94000a08022250477d88036055f7400020800f43032ca8803a0804e2b037cec800c0800071080032b0398650054081e0f10017f483bc56129c007615e610007e32a2040012080273500abf08044,
  0x86cf910001c480a009c49b700000c802c096634b00001c8010096970b00000c801249b2e800c808134d700053880241b296000c0080038f19b860803054aac000281232d0000601c11c0014081b34300031c80040801e4f0720e480c065daec001e10cbd8007a089771d00001c802a0800e1d0106f0806008023530d39f0803a08571d30000fc816404d68c009a0800517031500804a08196990001b4819c0271d400e0d8dd0c0144081e45d000cec814808167d70000b48072080c71b0023e8813a04dfec007c0f6174005608280570002208036021d2401b408001b108001f700d1dd003e080d8d70061d0801825aba000b208019151f559480c60800061080011931fdd10050080991f0036b0801c24c1f8003e51e71c00940fbb140056080202d000d8880a6080016102a24c811a0800139134bf880020807633000274802408007611abbac80760508500056080ee4f00019c810e73be380256,
  0x98544001e080002908000950f6889013408007db047a1080460800e1d18b4548006091b6ed000018801a080895100bcfc800408002e708007f700764500247d4204007208000fb46d490807e0801b4101c8cc80180818f550000cc802406a4640030080009746e9e4800c0801d3f070fbc80f808005a71cad8c83420800a8b06e6308354051c3800400234780038b8d668003c999d400064080074f7e12488012080a1290020c4802a2d2280001a080123710884480120ef4b8004608000a71c8534801858815c0038080024b97f4a480880dd88c006c08252af0005f480080891ec100008c8028080067f288354802058ac9c000a0828aa70000608032080184d002eac803c112aa4002a083576b0006d0802e0ca4f4006e074338027439dbf002b25a5bd4016208004495517d8805008003011ae288803408015bb271da080960814dc7001314804a0282e00048d1a3d00036cb62940168,
  0x4283b800060801ab1000abc803c0849ef1000114802009f844000a042f9001100800f29002a10800c08006490a9ca8800a0613440006080ff0d0011588002080564b000e6c800a080031d00bfa080300800b3f003840804e08046a900039c8048488ab4000c080008b061e24802002e54400400800d850015b480900800607027cfc803c080b0b10012e48006080cbd7000ee8802008024df05cd28803a02a87c002a080730d0004b0801e08190670000b480301ad33c01101a656c000a97dc40006c08041330414a88050080563f000418809a081500d0001ec808c42fd8405d0053944003c0d18e4001c081230d0017f4800e080c59b002fb0805808118c70001e08062080042d08411c823a0800097021e4880640d5f600018080280d006210800c08006f726d168803809058810000288016098c88100000c8026080040942be9080b80ef0400050019ee0000608cfb4000a08000c54899008096,
  0x1b3548004008000e5010a28800202150c00161c6c38009e147cec003a08003d7009af88024080914f00f6608050bf30c0002e084d3210000b4800c29ff4c0168080489b00044482100802861005ab481100800b3f14c2b4800a0816c450016988002583ab40054080014b0c57f48226080115f00beb0801e083b3e300066c8006847f080014020740001e14ef94003654c578007e259abc0024080629f001f048046253de80008070b8802040800d2b0022d080781b2840012a3d2c240042b488c800240800e21001f20804a080a7ed000f74807008087c700ecf4805a080f241000f78801e08060bb0008ac80b608006f724253080c608114f500026c808a134dd0001608014bd024d74803e0803e2f00ee788064aa0340000c08024af01264880cc080279d013230800208000b5080083f017d2d00f008220db00062c863008239ef0000bc8024677834003612a5280058,
  0x8002690a6280804e052a8c0118416184015008edaaf00006c80ea08000713042c080da08002412e3894800a080074b298128804e080009d08001193b6b8d002008001f7080058100cced0028080107301e03c802a0800239059e688002bc081c008808376370004ec80628517a00142080004708000e305742d00a80839365000054804a08015bb001cb880a20d4b040312080003d107750811a0801c130010e4803421d1dc001408282c00220efb68001408000bf0741e0800c024298001208011a5004bbc80cc080078d008744831857200c002e0800dc7121740804ac6de7400040804553004af4805409396d500000c8042080003d854ef8800c0802419003de080360561b40072081db210019b0803e01a84c001603b8980008080004903c98880d00802a6d07eb88803e0944b990000148004a9818c0072974f70007a080025128b07c80521379e8002a080052904e60c83bc25c9ac0018081aac005a,
  0xb58fc00042080486b00132c800c03429c00800256f4003c49c0cc0010080015d1156ec80d20805dd701b79883b6080260b006164803a0755e800560409040028080760f0009b480243db7140038080f3fb0008fc800c0c9fac001c14d4440002490300008a218dec005e08182210009f080080800a31052f608082080705100026480b0162a9400285e95cc0014080332f00059c80240800371008954806a080298f0099488078134fe8015cb66880001415dd4800480804faf00d3b880ea02156c001c518afc005a08236c300022880ec0eef3004141dae18028c02e170004e3d71fc000208027c1020650803c08072550119a880420800755005a64801e09d558001608422c300009c8012194f88000808001eb02a2c8801603f534000208009c7001b6880284c3ea8001e080089b012bf4800c080103901788c8032,
  0x8015cd00223083a806c140021c084e380010067bd80032080103d006874802a02d4f0001c1701d8003c14c580002a0800e21514a1c80503698ec000a0800cb5005bf880240751b000180498000006081511500011480ae08156830001088030080006106fb588036717e640036080129702bce08068ae7c90005806fae0001819b4b00062898e140016080042d13764080061af0f4006208024cd002ff08040080586d002b50802a08011271978d480ec080314b034fe48228080b5ed000a5480de08005937e5fa8817a0863a690001e4802e083d0070000d8804208010030b4a5c806008001e7048e7c800c0824055000bdc803008056ff01dc7c80f060f6e401400806e9f00100481de04905000c808a3405000080801606fb1c000c11afb4004819472400080801d8907cdfc8010080341300063c800e100de0003098cb00010e429e240412,
  0x710238000c0803509003db0807e670b9c000e080510b020168801c068580002a080561502b0bc800e08000b31d70d08034d801f800784dcbc8006c030120001a0acde400120800ce30a7e4880120813e7700010480220801a6b178aa08078080164507e5d0804a0f217400164182f000140801efd00953885040800b2300224081725cdb1c012879c124009608013570ce0e0801c2091d8004a380ad400300800eb700853480821290300030080432501dd90801e080067900999c803e085c280012080027700760480d608013873786a881160801369001e64800409f56d100000c8024080c1450001a4800c08054eb0052a4804808039e5000984800e080b4b5000968800c10fdb0002808001eb019aa08002089d940012080038b66ba9880160216b4006608007ed042f00801a06db8c00120804f870009988028ad9748003c0806dcd01aca0814c08000ad016148815c,
  0x80037101f48c80120800977003248804207bb3c000601b9b800480807a5700d708800a08000c1084a74803c0800e1d09291c80508244ec00ca02cb380026080860900443c80100800b93039a5c801406e14c002e747ac8002c080465d00466080ca0802e93011ae4804e081b569000c908038457dc0001008003d100aaa0803608030d7047124824008031c7065004826a06af2000c21cdfe401fe0423200096032c5c00be0805455002ef8803816fd480004080010f0135c0800615f2dc006e0b651800b808044fb000af880081826f8001c01e06000480802f5100087080440800dcd0130b8800a36cfe4000201f1300066080026539167c80ee08010b1040e48804e491a0c003e30a1b0007808002cf3c62c0820a080076d320434833c0dd5f400040ab65400b408061e10003cc807808024b504754481046fc2ec0082080032b0297188030,
  0x216ecc0016580da00144080316d070b18803809c9b97000008807e08006234132dc800a0801a51053b38802a0808fe1000264806e044e480012dd0e3c0036080030100fb9880580806c9b0199c8800808010a3041f78804808011ab0aaa588070097531900001880f608000bf858c8480d4aa923c029a08002690b44a081e6080007105c0cc822203f6b001680800209675200802808034ff00861080200769700010080049d04deb0803c080253d01a7a8806008174d30000d880240872d00030213690000608100c3000414804208001c908001df034261008401d4d800020801f0f06343c800608040bd0020f8800a080035508e29c80360801e710048d8809e08091c90011cc802a02c918007608006a34a613c801406acf40010080335f072264802a08000a7080013302cd31009664f80c003ca21d7c01ce0800a99008370827c41848802340800943007a10820a01b89400bc08002ef00908c804808011151780c48024,
  0x80036d06f000804a0edca4000a993be800320807685012d9c809a160740002408000e9080020b01b259000265d59c002224e250002c8bdd3800661c93b4001c080058101956c802a5b9c8000e620491401c008007cd54336c83ba0800175075b4081ce080028112a91480cc01acc4023604396000060800acf04ad44801e080232f002a58806c08001c911b400804203ceb4007608000f1080011503d051001417ddb8000a0803d2d005a9c80142bfcf4001e0801511316270801c3a4e680002080a7d70013fc8094ab8574003c07a5440002ace010004e0802a890072c480ca08364fd00036082d608000c1080017f053d0d047a08063ef0084c0802c2563d8004c08008c34e63908068312c800010080033d1b0f6080a80c2fd0000c100006d997a888032633a7c00185a61240010081a64d0016d4801a01d0b000481563800016080085f0097bc8044,
  0x204660000e0800dc701ae94801602cc2800a808001af0104b8800c08006f101a250801204143c003002196c0012081ab8d00058880cc82d1f0004208001bb0103a480fc15983400ae0800751001fc8801409340ab000010801c05c0b800600801cb70539e8805ca49200003c06f158000a59ee6c00fc08028130074dc807a04f6e800ead11b4403fc0b5e94001008000b5080017b02bbfd001a080001f08a4a8800c2c46700060083ec1d0000b08024080143b0a355881f265f5fc01ba01cdd000124b131400121308a800120807f1900138c801454b0cc00e2063528009c86fe200018080057705d090806c0b74380032b056ac0340d201d4003c08023bf002784801208033cb058398805002bf58002e08193fd0012b480540816bcb00024c801419f024003c03fd8400960800e9b200ba8800c1ab5100028,
  0x8002c5008b3c80480806ff701e604816c31e66c00266d38b000641ad1080002518d34004602713800248e21500002080082100653c800603c9e000600b4b6002701bd540013008000b3019560806606ce34002403ba24008a080a0b500022881767a16d4001e4a95d0013e0800fef08ccbc81ba298da000e6089059b000074818408015b50c3e4c8012043758002008011fb002cd88034080ca7500108080082ee37000a207861c002e168b70000c099318000c6d9c2000620d98140028080044900bb44800208005e7028288802a03671c007e08003d700b1f8802808024dd000708801eb6ab3400b60809ca30004c08166080191501935c81ee080050901145880ae083226f000344803c080019901c51480a00801999009f548014080a0fd00746c85ca1dbca8000c0ad47000300802359003a70804002ed700018,
  0x8009070f94e8828e3ec41400180e051c00240800ac14ec40c81d4184364010e08003a13f376081c2799c840142080114708d648802408000d3080020b0aacd1005002189000160803f3d00350480080805b7900c3148018875c14006008004550033a4801608005b3012b58804e0e075400181994c40090080c7c10080f480180d03bc003c2915640006024b88001808054c5000408808a0802b2700189c82c00800f29001214801e080303b003d4880060b980c002a08039790007b8805808009250e2ba8803604be6400542228340002080006108000ef0f9011005e08001a50b637c80360a1cb803200806fcd0004b88040042f78005c086e05300007080644d99880008080078d245668802e080f0350000fc802008010f1013c04803686a61001660800139011c0480780800d5509d6ec83e40800d1f00e2ec807402f884001e0817c6b0018588006080319f000b2c804608000c508001e71e44710026,
  0x5443b8014208058f1002694805a081f039000390805a08253390002dc804e080001708000ef13c681003608019b504f4948008a8fac4001e02b7080052a643dc000e0800b57096278804c080092b015b7080260f028c010e4e8c3800660812dd500064c80b4329adc00b844f4fc000608011691e5088818608000fb07ebc48006562d40004408006cd4e8d0880062b38bc0012080044900e31881b608010b1013ed48034080235904dd24804e080003b04d328803e080038b1c6ad481c0080dcbd000bf4828a08019b10454e880fa1b482401c208003c7005730804a07496c000610f9f0002a275d340010086f73700005480360802fe701c0b0802408016091e6078802a02ea04002003047c009c0803a030019cc803c4f9e7c00180ce04db0000048082086ca9f0002108096080361101d49c800c7174bc00680d973c008208001855e3c088020100001d233188817209b1cc006e,
  0x92872c001e08010f30058e880280224e800a208024c50025a4803208021e90a6a00803008091bd0024e0801c1ff0f80048047388003208020e7038fa4800408097c300501c80960800463233640818c073a2803540800c91003180806e07f4e4000a080222500081080da09ade1d00001480220783d8003801f5680046080022d08003cb0070bd002c324ddc001007c95c00141e25e4000a08003ad0304f8803244391402640800fe9059e94804e6c80e00022dca28c005a3698880054080017f08004ff009a81000210061c005e08004c1013bc080c80287f00036103d8c006007bcc400100801d7503fc3c8054080cb6300054c800e080511100be60801e2259dc00040808d9b000714801a08004bd00ce98801e080009508005fb030a05000c10587401fc080157f00e78480180800305045144802405228400420813f2b000660800ed1c354038e080078b0134288110,
  0x1e750005008000c508001d324b411000a0803f3700090c8032235238006c081790f0011c0800c094127b000038805802c7d8032a0a095c017a0801459002fd0808a208194002003dacc00360803cb50003d0801803ecc00036126a6c003008023bf0fa8d4801e09cf6800480800c5b0d64f8806c080119b0741d080b206dfa402a0082014007808009a300e31c800e08045ef017620807e08cea3d000014801207fb800010a8d6e000120800449032304801a043b080018dd4308002e029e5c006e0e7aa001aa0be7c29000004823808024850038348012a05e88002008000c708001c10e2739013c08003a10fab00805a05fcdc007408003a904612480060db35800ac0800095080044304c8010014bf28980006081c8d900010c802a0409480096025f940046080001f4b5dc0800e080f731002e0c80907e7c9c001e7b13e802041277c00006,
  0x80101f01578080500802be70029208012a627940010080ed6b000f5480f20803775006428841208095390003548020109f4c000a02b14000326296440006080d4e7008a7080821ba65c00500800043080048b039315003c08503bd00006480840800241022d9c80281c620c007a08002f5231778800a1c6c8c003808098870053d480540801ca300519480420a7ff8002808006d9016b48804e08000ad01e63c80785fe6d4002008001c1c32bfc80280e2eb40026061c00004008000530a5a80807a18bcec01140803199000d8482e20cda6001681925500048080006d090c4080a001c2000030020e20002aa9950c001804e8dc001ab6f55800040800097345360803c080011b566a7880e655ca74001224da780028398658035a08003f10042cc80084ccc04000a278010000c28552800364681440050028d9c00be,
  0x801e4d1124a4800a5606b80186080d95100062480b0080166f01a2fc83fc080327b000974818608080ff000578803a11412c00320800a670084e0801e080036d53a2fc80280804ecd006d2c80480800d790521ac806e0e0b7800040b1ae0003c5c46d800060808f65008afc80082da0f400be080485900f75080601a0b50002404f038007a08001fd146f1480581e7cec000c083e5bb00023480ced22330037e08050470022cc816e080010f0f2d68800428d9700012031ca400183f399c00e003edf4029e06e4000018058170007808008c30392a0803017c280002008006472ed54080520ed03c01400caf54002408000a702948c802a0800565026180800c081d177000838801e0803a2702300c806a4398d800fe05062400760800b11531db0802408000d3080017b03f9d900502ebb18006416704000de0800fe92a8334833216b0e00010,
  0x80236301cae0815a080023308002ab01e15d017c08044bf00041c81d2080011b200550804e08028d9024864802a059be0006208027b90048f48028bfc34c00060800043063300805a100001f46833c804a0800bb7a86158800c12c3a000368dd1240054080f6dd00018481f208566290000c8807cca90b0001808000c507ed808020020e400046080160f000f3c800202fa50030a3817ec003206c908001608005d5017cf4800c03828c004e0981a801f4080065500607082fe648864003e0c0c38002a081d84003a8e017000080511a0000408011e7001638802a03b3c4003018f6240008080a5530001cc801608f1780014555d00005208000ef02651480607394ac000c10baec00020afa80000608001370265fc804008002c539594c80900800d0f0042e4802a08005f3029b80805008000c50a2b20802a09a5940042330aa80006,
  0x8004cd62e26080840800fd124e1a88002177a8400041679f400b644b2e000b20a9f44000e062ce0001c08008e1006e28800c0e9af0005a0c8db400600800277016fd4808c0800185011f8c802808002ef0e1c0c819492a08c00e20e872801c408003d121e4408028600090004a08002331e03a481361118d003d408097a5002618802e6481740012083898007a2e65bc00300f04cc000c08054c50006048046080157f00fff08068321880006a1e9024006603ace00032b528ec00060394f0002808003b300a4a080666fd434002a936600001a037034003408002d70435e4807a02ecd000241d0fc8005201ae1400c80c7aec00300808d7900189483ca91c200008c0800a3104a6d880042ad0e000a81000065248f10802602e0240010080067f010e84802c0bc8840036,
  0x4a5500066080029545621c802a0800d2d01005080020349840006080bc7700a280809409e3fd1000018863c1bff60025e4dbb9c002c080427d03b0d480061aa2c0001608005bf0218ac801a0c6ce0000c0800e7500fed880726aff9c003c28c5ec002e01e0f00012035f4c002c0800dc90299bc803c080068500e20c802808042e3000b64803e14b2b0006c0815b230003c880660800b99001bdc801208922090000388046080b9930006e48020384e440040083acd5000084803e06ff40001e01cebc000c08003a903ccdc8048658b9400060800e6b00e0b080280800a6303c00080181f1eb000140803bd704329880280803fbf028e18809e080c7670004b480060379d00066168e240040080017508001a504a335001a08018a700569081f855ba6002b287dd9c02b842fcd4003c1000025501d9c800a080489b006540803695c46c0018917ebc00a2,
  0x800067023af08048080061700fae080500886b0d000040801c06cb8800aa080040f00373c80b8049c5c006213b680000a617874003204a8e800ac08002510a533080420fea24004e11ac3000840800935306768800c0962700050080368b000850800a4eeff400244f73dc000608005170556c8800817ed980010080ba530041e881b008008f5432c188104084c84100005085a408016ed02071880140864e000420802cb70044fc8040a4bb24004e21c240005c08299cf0007e880367bd7a4000a082c06b0002b880380800fa10022788054360b900016080c00500083480300807ded009c24800c6d284c003006c39c000e2a6fb0002a0802bf3005ddc805adb92f8006a08000bf019104804a2300e0001cb05ea8003e7926dc00426ee268003a0801db30027e4808c0e0bc400c4080046900c36c8006080016f08001c9039829006c,
  0x80008b05c508802c077bd0000a08437ed00009c804a380b28011e08014a108fff480c208018c100f4e880520800a9306410480a40814fef00077c8076083dec5000570844c0801eef00ee1880d002cf8800120800829020a0c80023c479000547f15880112080833f01596c805608029a7002a888022086c0cd0000248054080914500cd5c80300880f0300003c801408070510010048004080266909d0a480082b2344002a080010d00f53880ba080187f004ed4803a0836d690001b08020080127d00c490804e0823df50000ec807c03702c01525215e80034080024b66a050813e1911e4028a08b2b5f0000a081c20801039001d2480d20800089080009704daf9001cd714800056080b8b700046c80120fcbb0003a080005908001d30ab32500480806c35000594808c08012711cb5e480760800757008868807a56698c001c0f6c84000c2b25ac0050231eec002a02a37000f00802bcd003eb080040800d55014088800c,
  0x8005d17de23880400803afd05875881760828e610000a4856a1361d8000c080013d0125c0800a080475103fe1c8036082fdf70000c080780a30500006080073704d274802a9a8090003c03d8180042d4124c004a080730300d9a0804608002c50aee7c815299f070003408002ab09ac08802602d85c005a222e7800280818d6d000348800e12b144006c2d3344001070bfcc0056afa21801c60801af3002d5481be2177f001360f215400060800f7f0205f8804a0279dc004203f02000ac136188016a0cd204005a08142750031c0804c06844800682848d8009a170514003223e6c0001e0801ab101ac6c801054cf3c01580ccd7c005a08008f515308080dc23c088001408015490027e080240820fa50000888006080100f00229c801608001af0316e0804e0805b49016bfc80c004c86c013208047b10485a0800c,
  0x8018c105ee3c803808037df00071c814208003df3ab6188048080b201005b08805405eda0002a02277c000206a898004c1a67300072add21c00740312340018080617900034c8006080041b15eb88800a08001d3007a648014080037300826c80cc080011902bcfc803a080002b19b360801280dc9c018214e0b800064c20d4000a087dec10000788008093448002408001752e3f4080b41866e8003c101ba0001210000891fd59480125dd83802160aaf7402942928c4017808000611d50ec803c023ba400781e68c4000216a9c8004e26f96c00341d5584006608000c1024a388038046bb800186ddd0800300803637005e18806008021f101a3088126081eab5000afc801e069df0004c2d784800180803eef0022c8800c2123d000365a0624005408007d30021e4803808255a90000ec80880802c2f02f31c8122,
  0x830768014806da58009226178400340b7174004413ad740118080bd1d003a7480c008212db000fb480200801a2d00181c802e2708b8000c0349e000080801bf70043108042084c61f00005c80541b01240018080026b0411bc80100801a05001fd4805a15ed6000201ec260009008114b900070081003c2d00005428ca880230045118013e2165bc052e08013ff0a29a0801008008db005700802c478fa800224a47a400085fc2c400300801b050047e4804008013910411248044080019135c53c8052a27f9800500805e85004508802859ef08000c080153701a4c080360800b11111f6c800c08012af028c44800858c9ac000a0800f5b019f388066080022d08009770071ad000cd7e44c01e2020bd0000408193450001f8803e0801df9003b7480fa08041f9005c5881443aeb1002f40803bb9003318817408013bb0e1ea0802608ad7c0004,
  0x713898003c0803a31000a20800c0809815000eb8802c08001df08001f70144710040080065b07d07080020800dbd00b8f4809a983a1800020800aa901b79c80040800053030e348014c4856c00060c6bd8014201a9f400603a8744000e0805aa90241e88192215564019e0b3048002e020004000e890b40007ec1052c0024080c88d0075bc801c080e1f700036c807e02b608002416bc0000e408054eb00031880b408000e53ee470806609eebc004847987401e2030f100204080312701682880160801f39000cb480601e0d14000c08000652a993c800c080a7650026f48060102744005a08045e3002fb880203261f8002808092c5000258804e080baa300437480cc0be38c019a080085d0feea0809c0b3de80028086bffb000108801808079af00862880b60800359130f7c800a11c3e8000889c40800122248cc001c01f07402ea,
  0x826a95000dac801c7046c4007a082569f000190803a40b2ac005608028bb09db108036028a9c002409c9ec001c9458640042080008b0800139621721004a1fe74c00be30fa500002087b36b00014c805e0818ae10001b0801a04628c028e080cd97000d00850ea9632c008008018490162ec801812617c00c408006b900ff3c802001c8dc00a60800685052c208024081c8fd001128801208b7dc003e09a6a8003a08064a3006a4480980e8024000a32ee00002408011a50521e8806e4579b4000c08004b126bd8c801c1b9b1c005c0800abd003c04803408006532d47dc803c0802e6f000ef4805a0802ccf00174080cc0803bff00b59880740bf14000880800427033f9080201de9900012056554012608000a7080035502540103a80800dcd006a90822e0e659c004c23ea7c0038084edd30000648066080a65d000580803a0c02c400549540b400c6,
  0x1e70bc0012231378003808001a5012788808a080083338551480ee08000b50dc578814a0800821c6ef1c84a4af68fc007a0808b1300bd38803441b35000200806be1000850801e5d2eb40018080070901d65480cc0802d490370f480600cf31c00220802e33000fd880f656a1d400f0082a4790000e480204a4ebc0048546e0c00122677a8002808000a708001b7021049000e0588bc001020385c000e2051800082047f4c00f68aea30001808000432fd120827c06b328058e2d540c003c080051b012114806e08004bd07b9e8809c0811c71001dc0801e0ab37c000a0800a1f14e59080149868a8007204a15c003c09b84c006a4429f800380814f210001788088080016f0530e880300c31380020239ee800306c44080018b30a580010083358002c3c3d30002e080041900ca8c80540828a1d00018c8008,
  0x6bb00045a08009050839c482060801a51001040808401e478003a02969400120801933091f208066080127d05ccc480c20c8b10002e080e54b0003fc80321c52f00066085ee3100016c80521073a0003c085bad70002888008080049d3c5b28801e655d0c004c08003ad402d2c809c081cb490004a4806299bc780016080972b00bb5c801a08005950188f881720800fb3002ea480c608008bd006648806808000df018f088052030504003c080033537d2d4801e0815a0d00063080360802e2d05a60c801e080067900856881a6080073701e58c801863fdcc033c426b3c00a808072d7002bfc813e4bccc8001e0b2b64002a01bf58005e1a835c00124dd85800480802ba501bd08801a080bbcf000fdc80123a20d000240801ebb0d0df8809461e06000de08000b51523dc802606480800289b25d800b03b2c88000a087a7400de6710880096,
  0x8005d50f034880ea0800c9509dee4820607925800340801a1100312081a0080edc5003520814e0a298a100000c83380c72ebb000004804208000c108000c50af61100460847f93000084802c080957500a0048036091180003a080003d08001d31e378d008c054de4008e0800cfb4ccf08804208296db00009c803c080022300b19c80787c0c74001408008c30aa09c8024086160f00025c801c0800233009e6480020695c000128d4acc02b8080782b01037c8040a5d89c00260809b59003160803a8b551c00a23130f800fecb8f9c015a085d93b000258802a02aa14004208002cf145860804a79dbac0100080477100377480f0080043f00a2fc818208018b90009b880760c3ef4000808387a300049c80121bba3800040801e0b053a008006080051701314c80f208003a9006b30800a293ed400126f949800020801091002ddc8016a1c7a80002115f7c0010081ea45001554806e08c59f500002881d4,
  0x804409000dbc86440801f91015c648034080a0df000e4c800208051c1000628802a033adc0006047798000a080013701f3ec807a080015b02a050803a086929f0000b4800202b448000a12a1ac002a274230004a02fbdc00a012dca4002a0801253001e788110763af8001e08006cd04c844802e080aa8100243080143cbee8002e0800c891095fc8122080c13300092882ce629fdc03860a07e00010080001f22a880805a0815d9d002ea480a43fb9b40018cf1edc006001d65c002e1b22680036066f0c000e0801279000c70825c08007eb0ce5988014080d23b000bf08028081e64900108080260812143000c94802a081e2410019608096063cdc003401d10c0006d62cc0000208001b10296b480120807195000898802a063a3c001608002773e2f0880080800edb1ed7f88024086c0a90001c0800a0803469000f9c803c092e5c00542ec2fc0012,
  0x808119008d6c8026080092b07cee8800408073e7005160809208011fb00440c80700c915c0030a12d0400020801697005d68801c025bc00026081b7c70001c4800a01ba200036b3aa14002a743160001e09555c010208001850800407014ee100120801acf000c6c802c08993c001e0804e050060f880a608079a30086c4800267fbf8026208006f72eb09c80300204540200080509f00047c837808005ab00a7bc8210c37ab4004804921400360800869008f08802808001df010b18805473815000068589e4008608c188000c08000df249c8080160807673004e54800c080025f3883d4800e080f257003620809a0800bcb00926480260806a75000460800a08000a7067b9c801e1576b000120800a4903558c8096168600000259987c012c04ebec00ac1e8db40288080035504f0ec80260800c7334bd30804608013d9001104802008002f90d415c803008bd2c004c,
  0x8002f90125648008080c6850025c4800c5e3d8400100c051c001e08003e503624080480800b3f10daf0800c3124f8008c080003b080043f09610100100800d7900cc6080180803ea1001ad0807e08e83f100003c801e0801b7f012a98802ac9c5c400ba5b85d00168322c2003ec96500800242da1c000700dbba0000202062c00340800d030201b480260804f63000d28802a0861ac002835af9c00144a52bc002808010af006d44801234c4b800420548dc016208953e100006080d4065468004c0800edb1bdaa080140758c801d40549b0005a041f44001608191110000f0800e080c911003e9c800a067c80001a0839f0100017c80280816c0300012c82669adf900082080010f131694801e0964e99000030801408199610000b8802811233800bc080151701390081ec0b6cf801bc082541700007080ea11f704013e08005fb00bfe08016,
  0x32149c0082080665b00040880de287184000e0814c2d000580801c403ed8002409d20000320481dc00240803c0100da2c806a2e7e80002005c74000060264c4003c055f7c0018080144d000e84803c03c07c002a788cc0001830871006240804bb30056188264080728f00158080280370b000200c00100010080099b00573080261c0b94006009bb07100001c804c080062f0560f48018080480b03d7f48008089f683000044805803edb4000e01af60003008001eb02e940804c080146b01942880060800829c45ce4806201dcd8005208043a90018cc808a021f6000b408011594165f8800c09f720003c080010d076008810a08004eb6b55bc803005147c0016bf59c800360800101c080ac801e080098909c5a08018812b50002a08073c001803c80400180a8150100000c80180808ff9004ee4806601b180001e,
  0x8034c9005cc480540828fe70002ac801a08009ad12927880ba0c9eb400049f89dc0032084af59000098800a08026b300e4b4800e483ce80088080042d080074f006a3900540802479046da08020c8726000823646ec00022948d8000a08000c70198cc805c096bfc00880ecd9c000c08308b900048c8060040cec00780800d691d44d4802c0812eb30024bc80063eb69000b8087f7d7000060825e080521b00315c805403d7940048082634b00009c816e08038330013b083f00803bc30281d080141cfad8004008012df01e3a88002082802b00090480b2080022d08d120807808002e71f24b080ba08000e908003e501ce9d005008305d10002b48036080a86d000490806c08005db005cf880280789d800020800ffb1db28c806c031ed40018080fc59004b74800a08000ad01e5e88032080c51b000404803a5522d0009808004bd0030a080180806251008990802a0814801000154802a0a56fd500000880d80f63b8001e,
  0x253280001c559fc800200809d3d000488803c080037113df3080222cd0540036180d20007a0800425078dac807601bc0000e6082e9400c0042e3c01384587140136087c571000198830e3049640114080017b1e80d4801e080f8ab00327880280800829db85f8800e0803901004264801008005c900693c803608007c90022208072080800f001a4c8036080564b0003f08012080059916dd84809808016330b4704800a08000d365a7c88012086e4d70000b480360800e210ec5f880140861141000170802e0800e27001af4801e8cb158007809ea48000e699dc4002e080229f049c50808c064898005a02b2dc024c092384007c080c71900044480d2364cb000207de7b000460800e09176e1480300d547400b0037b34015a080015d01ca108014093688002208002231395548024bac114005408036b9026e1480200a2a1c0372a4bb500016,
  0x80bb5b00b2b0801438dab8000608c33a900004480162dd6b0022409e64800e2084ad19000054853608075eb0005f880ccd1b520000610e994003471253c00300800bf5008d3c803875d5340088080023900bf7c80083cb7ec000a051588002a082112b00012c804e08001010148c8801a4c75cc00062c75180018bcf5b8001c0800c7710dcd08098b255600028058b9000081d5c00008808003b30800409010291003c08014cb00c70880180804ad50011b88014081ebe7000160803408023031190e880cc08021f50082e0802c08058c1005e5880460364bc03900805aa300e01c81ca86cd28022608008f9022ecc80560800c0b03ad30802407c918002205b10400720800419006060804e08e0bc00ae649188006202fda4004c28e714005637cca001080866a01000110801605cd3c000e0b0401f00000880220864cc0002,
  0x2dee84004e0becb800240800175a6aba0802e0803dc1003264802a081402f002310802408306b30002e8800e08008ad05c84c80580960b400b41edee40036215748001a080556700058c803a5c0fa000020800b4700238c800402c814009c0d41fc003c02324400080803daf00545c80e819f9ec008c080bd6b005d5c80b40800119080030108375d0094083dbd7000084815e01f0a001605ea6a0003608000b30188dc80180437dc000c15237c00360802351024600804e98973c01ca048530014e08003770111cc824e08009a3178b38813e0836e8f00005c802e08000e30800191290941000603b9c4000602c448008a0800ce5004df480020447500012ae9e9c00c008188c5000cbc801213aeb8005208008bf0060cc809608027e3009c188012080002935c28c8042080008b08000dfcb0911000e08159670003c48070080057703b394801808658c10000248024080078b002c4c8066,
  0x800e270070388030080001d09ee08801808388b700067880247f52100030224fd000a408a434b00008880fc32885000280647a0001e09fe04001e177fd8000e01c5940004d28fc4008a02733000124d5d34009008fd0c01ec0806803008bd4848e647fa80144080025f0aadd0800a0801981000f6c8060080071302090480480802ea5000ad4802a0800061080008b038e390036248ae40048080172302081480020b9ab80024039250005e18933c0024c01bb400140631f4000c24fbe4000a080141b011d78803ea9cd14006c5b9ce4000416d9640030259bfc0014149d4c00960800d55108898801c0206700020cd439000f6b733d4027016b29c056a09a430000a2a735c001e615de000b0080e81b000200801003a3e0002a26f94c003c33d5840008,
  0x8003c7072b2880a20800ac100b4fc8066610db8010e04d25c00380cc0ec000c029d1c0006531508002208000bf05e20c807a13705000360430f401300803c4f00ef6482e40fce9c01a20513d802e402a850000c080043f00ddc8800c080224b0ec1208010081b7d9001680800e080069d0a0e34805a08022b7010e70801e6d4d1c007801f2a4000443b57c004808047b10003fc8026089446b000020800a080219502313c800208000a324b46880043b6b800014080047f8f58f88088080545f002328802a0801d39000e948066083d697000048804a4a3aec0118030dec0074796e14003601f510000a0a9194300000c806008000950260c48272172a780210080065504b06884380811237000688804c08002bd3c6ff08042082a88d000a8c8026080a9bb001060800c0804903007dc8800a0936c3300003c800208036350006b080462713440008080017502b8a48016,
  0x800cf10117d880a208001679cb3f48024d2f57c00cc12485400740bae2c00ac08059ff011f1c8014080002b0c9cac800a081b803000168802c081551b000fe08060080aca90024e0804008003e50bc460809e1000095019504800c8c273c04c228b71801a208d04c300003c8012043c20001a08048550014d4800605e060006c08029e300f7d880708af408003e1ed45c00123aff48003c52d7d0005808020fb0038a0801e0fc2ac0006088278004a080062302e9cc801003eab4009cd50cb4003e53599000160807faf0005048030d76b8c017a0800d55014730801208002ef0187d480b008058ff00624480f003b66c05e20805d6d0005c88012087a26d00019c80a008607b500006c80a2080002f24d920810e07abd400620334c0000c0806db70004d8804808603230000388010079cc8001808132eb003798800809066c90000288004080017b502bf08024,
  0x444f00258080214107824084da084da7d00003c80960805bf10104a080200810e8b000560802a086c0f100007c8006069dc000160800e6b001fbc8014081daf700049480300800c5b006d248016080009d1871a080448d8c180066080062b45f91c802a06cd78001c080003d08000c503bb810012080059f0067d4802a55dda800aa0801a05000d54802808009497292ac8186035f5800f202ef6c019e08174970006c8804204ba54002287eaf000180802b99001740801408029830007d880300813c7b000208800a066864009e1ac798001008006cd0eba588008080109100531880d808002831933d884920cb15c000a0802a01002d30801e08003051f440c801ad44b6001f208a86c0064168e34001208000e9ae2a90800c053f58003c08002ef17f580802a07bb340096080107902ca00801808004a9536fd080780864d8f000060800c0800151022d588054104ca0001a08003a101142c800a,
  0x4aed4005a1524a8008a10394400320807d6300412080060801459265e04804ea7e9d8000608013430014a48078c2fe1c000a08395110000a8804808003e500c46880720430d400082d6094000c08068ff00136c804008004631dee24801e027b70001a0802f4d09c59c801c43d81400262e5a1800f006df88001c080011b110e8081220ba8e402524c796800f00b06dab00000882ee080011919c67c806018f70c0010a1040c00060402900014080017f062278806408017411b7b00804a080183b0b4f94805a32f3f8005e0801d3f02811c80240a1bec00420800e2100ed3080123eacfc0042080004f1ab3f880242ce5c0000c3f8e08005c08000b3042df0809c08004cf0076e880d07d17c800b6b8838c00a8085bb730000448004080191b002664801e0809e27004158800cbbcf8000509b5120009406f3780024,
  0x4c2540056080027700afe8806404c140022a055f2400486ad9b4002222c908005a602d3c001e080025900bc58805408000e529f580803e08012d104eae48088080008303a7dc80540807705004b6c8038080060d027de4800a0c32580044088dc0009c08002e321f7d8803a38874c0030080132d00542480301a1b04009c396f9c011c0800985002b7c856803084c00aa29ddc0001ccc3468004e08001bb1b0a8c803c0808329000f248020b8df4400184b3844002e080002508001191235b90120c79308002008019450046288034186240003c08000c704048880080801e3d005bb880409fa3980050080bd71002038801023dc78000e0819fc90008ec80060801ebb004150806c05c7f8000a0808a77001dac802408002ef4bbafc8024080152900281480fe3ffba8021c080a29b0048a08226d3dc940380086f451000064804808021b3001334801c,
  0x3e3c40068044e0c00483e3d4c00780801a3f04d46481d40806697002924812a08005810541c880120809c0100339c805008014cb0415c480e208006c51247708116080103900149c829a0cb81000c006469000ac08040910163f880021d8064007e081f18d0001b8801c0248a0001e084f2410000fc802c08d9a4006a04072801fe2ebb7c0024080154900441c80260f9d78008a0320b4001e0801e890eb028800a0398dc000cb9b5b400fc0873d7b000054801813014c002a080008b29de70801408701270001b8805e080771b00020480360800679017ee0802a0648fc000e3f005000ba08003e500d8048090080254f023c148148080002908001a50a932d0416080bd8f002f20800c0800293021778801e0800e350011bc80366084a000182e41d000ac08000652bf81880e00861813000088806c3f01c00010080a243000720800c0801e0b0037c8800230404c0028,
  0x3f2640002138aa00052081605700066c803884c4ac000a08a98d1000078804e19845c003e080296f0335e081900800db73fde00823008028ed002da0801602fb8c004408001cf08004630224d500280d95e40018080026b0a2ec48060080bb97008cdc80301a36340078080670300cd4480860802629004810805a14075c0030239ccc00120325a8002808012b90113e8804a0800ce50117348052082d5dd00015080c202898400169384600030080004915cd8080560808af50092e4801c21aadc02760800f472499f0801430f1b800b218c39c021003c9e4005408029a7000c548008bdec8c0036022220003677a20c000c9bd82c0004080031d48f9e4800808003c728fb8c802483f7440016080015b1fd01080441810e8001e0804831006e24800408019c72490e480480800af300ca2c80c80800be903b4048004080038f2f1aec801405da7c0028,
  0x80011508002c501bd7500724b2d6001741daeb800fe0521bc058e1180a0003a08058df005bd48056393940005808005db07257080143bd038007e08035bd00c214801808002d701803480a6080a7c90046b0800c05a168002c080118d05318080220801d2115e82c802408035b70008c48006080cdd30025088096080139d00bd24800e080e6f3000220822e01b4dc0010022bfc0098c90e1400164ffae800480800971020088801206e364000603223800a22c040c002a07aa90014c74570802b8196b5800040800ceb0364e08018080afbb0061b0807e080e8ed0049148056080011b08003350465c900480800b57002b1880760800bdd63872480080800115192f8c80880800fd118d3448024080582702c13c802c08030d700ae9480463c8dc000540800ddb0b75b8805a080247f0f870c807208001eb08002cf018481002a2fc82c008031e4fc0178195c9c01e22ac218000a,
  0x894a1400069ae91800080800e75004bf8804c1c68f000c00a4790013a5033240042094d847000028803c0800acf97ca208154080038f00e9e8800808004694bf6f8804208030fd001474804608004e15d5178802608021b500623c803c0382f400d208000e9080025f03193101a2080bacb005c1c801209ae180060494598002c0800eb118a570800a0294e4001e082e53d0007e080480801dc5000e1080200801343008e7080b41093a8002808018a7003b58831808002cf01b5e8801e0acfa4100000c80440c8cccd000004803c09bf54500001c80ca0800943a9a6e88270082b483000b28802c01b3200024080c98004c08004cd08e200805001baa00024080008902da788096844b9400707ab86c0026d855400076080810d01497c80ae17efc800b0d8a1d800480883323000028801208061b5008e24802a080535d0072108064080063d01f7e880140805d13000aa0804809adcaf00001080a6,
  0x394fc00521406a00060080a1e30014a0804a02da54003a080074500937880600800b93215d48810403095000400801d71008c10817a1b006c01041476ac000c08004fd03226480ac08000fb01b6b4801236db00002a098214006c06df140014080057700ef148096043e80006408099fb0013f88038080a83b0028a8802807a9e800e0080127d2baee880a684f6b4009205c9d8016808513b90002c881c8cf3c08003019da580028024618001493a970000408003370539b88146080207700587c80049db2c4001e31f2d8003831266800040800119080037103edc100060803833000e0480b60812a37002698808a08017b3000d04805e08016db007f388030035e08008a326f6400480800515005b2c82a008a8dc300006c80f2060d700022111fe4002a081484f002f588080798668002a081a47f00008c80520859e450000c0807e,
  0x800f4f0693208022080b3f90022bc808c088f06f000044801808024791129c4802408186b30009bc801e081a9930002908004080002b0800071734ce90060080269b002ec880081569880016080249b00138c80440bd0dad000004813608083ff00b5f8844a1e2d3c00143a819400180769fc004286daa8002aa98794001e0671a8001e0f532c001e080f4df00022080a80800c4113ed9080b2080ca8d002fdc801e4c5b10001408010b1077548803c1e487000f601be0c00540bae37900000480280801aa7000edc80200800dd311e144801c630084008c11c02c0024144044000608002410126888016085f8330000fc8020039644016c1a880c005623940801d40800883011ff080283a97a0004e080014b6d239c806c276c240050080179f00befc81e6074840006a3249fc0062080d6610001888010236c58004202bdf4000808051890012048018,
  0x4f0cb000540804291001c6882ea08062ff024934802e02ca18001808024f50017b8801e0801951000b1c800e081b8db0000b0800611dc4c000403c504001e081c93100024080b0387da003a201fe1c0024819d64004008018c7020cf4803808009f50149a480180800a6f2a8404805a165a00000a896f1c00b401d19c0056028e68001ea2262c00400804d33004f2c803602d1b00006080029301874480b004aad400120800bcf004520800cab9ce8002203945c009c0a71a9900000c803608011a700de6080540806251000c18803008082f9010ab8801e08036e30043bc805a2aa00800480800d2100c2288050ad2298004603ba5401be080094999e9b0816c3842b8008a08008e9005f64805a0815edb002c1080de0ad45f700000c823a080033508004eb00c5a100f2026824006c01fd44001cc6116400780800d7924b10c802010786c004e,
  0x8000b54281c0801208004fd024dec80022534f8005808006d3023c5881b80800641037f78814a080193106575c80ea0810d810001308018080346900116081d849b8d00044080509f011638804643b11400421a179800120b62a400e40838ef10001a4810e08000a7080033b029311008a0814fab001224811408002770800283031b6d000e1a8a7800d20823b93000484809008030c7000584804801e3a4004010eb4c00240828cc90002c480ec08001c93ccddc8124045864017008012df001fcc80ac031a3400028216c0004e08018550012148088080a1a500bc7c800e084a4530001d880100800b29030678808c084aafd000040809c04a698010e7ef5e4006c01c54c01ba2b5d2000180824cd700057081460804a4101b6ec8088082b54f00030c800208035b7004a5080460a3632f00000c804e522a38003205c51c01c20800d870503c0820227aaac005a0a55b80044080a5a90017808088,
  0x8032090034a0801c080006d9517088090080048b0049f880502874c8004602dedc00120617b8009c0800185239400801a0c785c011408029d502051c81ba080077313629082189c6e0000a008082fd00e7c0807410000473c29f880e21d08bc0032119db001361fd31c002020f7d4001e08019a31fe4e8803008018d100da9882b603768c0036029af00020080116f2a805080040801d870017b8800608009070b6544800e080067f004ee0805e0800137056094803608007510192788038080220301ac3880423e3c2401000ce96401d6137108023225a15401b8080427d00beac807e08211b10002c88004080c0370004808012082588500021c80303de2c4003e080edd9000c80801e0df4e4018408000e900f81c81a0080d811000db4801008000fb031bb48018288c24007408002411788ec803a2f46f0009808009e300f0a08036029bc40012080017f0190108028,
  0x80102b00a9a4803c0257dc012202510801fc0a3f8002b42b307800060de7c4001e2aef90003a02cb74002a0806bff00124880b608579470002a4804e080010d01c700800a07ec84010e080015d08001cf01c4d101020802ab9000c9c80ba6049c8002608003b900eb9c804e08000a70800329043f31003c08000e508006830184e9002808004813cd728802008104ad003938805a046bac00780802fd100a91c80422c51c0000a0803bd700a20c80b40800eb127989481ce0633a80078a2b4a8019e6ccfcc01f208005d140e2b88066097a505000024805028afcc0036087df4d00004080360803a4b00e56c8012368170000c0805c750004e880940826a01000a50833c034608001a080071f03341c8024036254003624c010001e0800bcf02f6a48024081c6870002bc801e0804c7f01f81080820b50a4003e08001e70558d080125b4f8c0004080141b25c89c80500477940012,
  0x80159b286854801e0800fb53cc570800808000471a9f008070080715100132080984ad410010208002a100cb74823a0800f67005f38802e3bd8f400140801e2b001c048042080058100b8f080b81e0600001808c43eb0000308048080003508000530444c1002408007610027d880263d763c002e082466b001050806c137538004883fb68021208747c0114080010708001fd0143fd02820806fbb0008c8817408019a91e72508150041e10000a0800d69006414800e08003a930d8a0800471398800360800a1f0c203480c62fa4e0000806d07000520802cad023c1c803c1458fc00260800851003e98807008003f502aa08801e05382c00de08011d12639d080420808f4b000714807e052b3000260809d61000b14802808006530043ec8012080139f002490800c02e2780038b0991800340801b7303dfe0802c0801e4d00d5b8802e084ae3d00012c80de0800209008790804e04086c002c04f0940064,
  0x1c17800e40800065036ec080761071b4003257095000160a8f0c000e0800a8b019808800a08045c7006564802608024cb00e2a880d80877c3f000058806a08020b1001adc8078a669d403ec172a6c016008074b100443480780f9c5400e603e3000016028eb4000808003df00fa6480287fa09400023270700024072ed800480295b8000a0809793001a0480a20800fb304e5408038052a50000a6bc1cc00141c1b0c00d207091001c8080015101fe2080100800829682a40807808178af0000f080482b314000328068ac003008bf24001c0ae48c005c02a4f400cc4314dc049ca8f4d400300828e110003cc8006082cc35000450805009079c900001080280803bad0034e08024080013702e5a8801a0fc634001c03bd3c000c08002c501881c8062080098902a77080340802f410047b881c40801273004de0800a,
  0x7395c002408003fd7ff8b4802a0803b3901339880a218210c00d20813019000ab0801acb11dc000a0800049248358802a0824ba7000324802608001fd012b3880940805347021b40807adbd9cc03a2cb55e801740800ed53f91a080fa08010f304887c8038081ec7f000e3c812c01be9c000a081be2d000090805408003d1c41478805c080c937000310801008032e9005eb08018080049d07fc2082d0100010d06fa80800801d5f0000c5ea6a80004080001d080032b0b72d10006080062300b28c80080800b7b034d5c801c03c654002a0800061080016f024ca900b60a8efc007e080005313dbc0823210071c03e40801aab00485480a2080125f1bc150802c033958001e20773c002e0802329012660803e879be4002404b644002a08001a30800647010a19006cd07530008e270f2400020bde900024080c1c3000508800601a88400220639a8008c0809c970001a0807008238450012c0805c,
  0x26cd98003a062e8c00ae086058015c080cca30014a080080800eef1a7cb08040bc2e9000d206533402a808000d30800139019b95000606203000160800df300120c804a08003a1006730804e0806e9f01883c80e4083c1690000648078960f14023e88b180003208017c9003a1c80642b629c003038dbc4000272f2b0001215f544004c61eb4c003803e4ec00220fd0800024b7745800ba6e11bc00c6080009501cfc8817c051740019c0802fd1038298831a052ec4000a08008ef4af940801808063d90044108068025dc0000c080161b0015f8802808030370046388018aae1580024080062b00f8a080323feb64007e0309800016080032b64a0f480421342b0000c08001df0516a88044084386d0002508024117c58001c01e15000320802875004d5481e003ac040150080043f0036a48018080083f005e648034,
  0x801f670308f482d20a0e75f00000880060804243000bfc80d204cef8003605c9fc00060510d000cc0800b03003d88801291a21c0070080079d92b2e4818c01dc940042080163328f4e8811408001d3008430805008000672ee7d0820a34762c012064baf4001cc688d4001a09c3771000010803a0800d4f01d3ac801e08000f10201608044081cc5b0002f88022adc694010a08003e50c850080a2081047b00226c80a816759c03360800067067400806c1d6168003a26445c002c08011830fefcc80c608000f10ca990802832a78000125ff1e40006139350001e081140b0013a48036090f1c30000188006364dc40012186918002a08026c901a66480183e7834004a0a26a0012c0e651802508b53780038081e03b0002a8801692c364003006408c0012080555b002a188078081e1070001f880181927980002701d14007e,
  0x80c203000168806c2cece000140807ba1005a98801008026270012d8803608e12d1000024802c082c999000194800caa54e400360c04d0002e08066d10005f48008084bf9500016c80840c0beb1000004814a160fe8008a01c9b400b4469cb400460800f0d127ec0804e0822981000c6c807a6bf470004808cce000100800d8b081d808054080004724766882720800b8d9286b481cc02342400bc08081df00064c819e08000970293a8804808086410003b880040a0fb0001e08002bd00ee4480b0080528103178c800a0800223080032b0101a1003008000ad08001a316b301001e0802f0500093c800608108eb0009a880429eb914004205e0b001860208140080080501d01c97c80280239f400ec0c5adc004e48b320000a0817c03002304802612f980000c080042700c158801608014590030cc807e08004eb00924083b408307810000a88060143358004408025f9022670803008094970009b0800a,
  0x80388f03d35480101000013080006119565500320800527c3fb18800c2a9c50000605c41c00340801bbf05580c802a0802dd3040638806021cc78008c09ceb99000010801ec4037c00220849baf000330805ca3b8180078198338003cd4569000b208001af080041901baa50030080abc5008994800e0aadb0004c08031730056b880320800b937d846c81d8b4b8bc017034b8a4005a08009a90c7c90826a0800125016a24809608012b905f1d0809c084137d000068825208001cf069a94800aad84400066081a02d000294801808060d90095f4801e0ce9b800541028a0013221188400420800fa3067098805a08963400020964c0001e08eeac00460383580014082b5550001708030077ab0003659d3a4005413967c00d62ef23002ba08091f100080c818408011d720e164802c08017090041ec812a080577700c6488026080f6ad0000ec804640545000fc,
  0x8023e300272c80be08089db0003308050234bb000463a4e140018024d2c001408021fb00796c8028278ba4000c08052a5003834806204e62000f0235240001008004ff009360802405b3f8004e0800c1108d984803008124b10009248512c39fc800f699045402040800d2135c35c80401489d400120803a5101b5a080321c63f4001c080474d004524800c080062b00366c80420a9098003e321f7c00b808331330001148006055050001408046b1000d48802a8a9d6c00ca08036ad00072080120800a4903c114801a080d2170006988016047964002a01b2580014090e431000020801c3ed0780020476678001e0802a1d004da4804608e53bb0000608008080240b00569080a8779740008208005e701a81484dc08002e71a788c803415d04400ba0c163803ba080096b20ef5c8038294064000a08183b30000f0801e080050307b5ac80a4,
  0x858c090002a48030cdc1fc006622b040004608180170000e4801204d670002a4658f400120f5e38002a0801a6b05ecec809882eb5c021c08214406de086c6230000e0802e06e88c00020800293012d4080342a7938004208207410000e480022a689000340807b170002b880c05ec21800420c7f7400183c02dc00060800727c1ad18800c02dcf0002608032cb002ddc80160800de71169b880f201a27c00e40b37dc00107ab6bc00180803d3300171c8032024c88001c08002a1178e008014d131e800040b1e70007e0800c2f07272c80320800239080031302e45100662580d400ee08005651a7e58803c080028100eb50801e08000ad026304809608bb091000078840a0801aad00760481c294bbb0009c0804b7701155880340cfc90000c501768005407d6100032080215f00421c80fc080085300319c8076047238006e,
  0x800b5700997880060800b65001a1c816a40da0800341beee000c60801ce101557c868688b32800e47c3b80000a080844003634d400002613908400460817eaf0007f8800e2824b4002ead6b50006e53d52c001e080022333ea2880641000067033090802008122d10003b0802a180acc004008003fb27cb4c801a05b378009a0d3d7c003808959b700005c80c47f52c400020800641008b58804c08032a7002040803219e4e400040800f470066fc802a72d500001409e9c47000008802e080892700083480e40800f7f200d0c814cd3a14401de0808119000a20863602c43c005408000bf01f08c8020bed864001c0ed21c002608017c9002738803a08024190396cc8032080fff10001d0800c1272080054086f0410001708036084644d00014c805e08a166f00004880203a5898000a080032b070254800e3e74d8001608000a709dbfc8020,
  0x3254ac02b408ad0210000a482ec08000c1060ce4801a0fdea000100800269013980801e0808c6f0052a480620803653000b80804236d8940046072990001e080064927d0ec80960801607001548802cb63bf00006080131900118480340800f43036ccc805008015d7018524808208026c3067db8800c01ae80001408001f70104088096080161500235c80fc297fbc0118080181d000b34801e1e4398002c082af79000110802a0c6214005e0816a6b00132080aa2f9084065829bf8c00a4080ca4b00047c804c080115f000f0c80200a3f34001608147d1002c7080440807969017e58801808079af0007788010080019930f3188080ccc4d8000a08003ad076c5c800e0803feb026558802e080007f080015d0a380d00e01c37240042a2df880016080d28b00030c807a031f58001c25ca10003c080078b002b988036021b040068080943f000a948042254288001c08424f3000120803c,
  0x439d5c000a030b70004e6e6d2400080382cc004095307c00a80788340026081c9c9000098809c080f4af002870815008001bb023e1080c008003fb0d691080a808007f703fb6080b23cd0a40042080026b03538880300e0f2800120508d4000c3c7fd4003c08027e303803480084399640028139c8c002c28ac7400303d6b7c02da102a38010a080def500018480a60803d37008388808a08006f71310ac804e080016719e2b880b608935c0160080bc1d002cdc8024081d857000a8c8030090bc4001a0805a29001600803c081a2f3000508809a95fd8400020cd5500016131c6400085f50dc00543ccc7c0028082916500036c807808112a900017480a446282c0004058e0c00067be5b0003c0804451035448807ab6b64c00540c2af400c6199b70003001b7100160080233503d8f081fe,
  0x80119b0131f482040800fef0033e4807204b900000c080008b01ff98801a08176f3001bbc800c080b98d001f64801e119f60003c234118002a080027701c45c80fa0800a810077a0800e0801e010054048046409d2800981b4ec8000c0800d130256f0803a1a9e74000808477910000d480720804a03001778804608006d9004a1c8002314e18027604528c023e13db5001e2080b165002404800c0471ac006402a9e4000608003d74ebb20809809c5900172082865d000474800c5c55cc00120804e19007e90808608123df0037cc80124711600024080bbed000ba8804c1abd4000128c0484006608016f900147080140fed880054245f80000a18222c002408004bd562d3480680819489000ac480ba080114500106080d608000c120b64481b08406fc001808008f9b085b481f40802fdb03130c83ac081fc7b0002ac801a6c179000160807ef1006b7c8050,
  0xa84ee4001808005030a4a54801201d7180008080a0e50048b8802408003f102baf0804c0b3538001e080005908000e50a6eb5001e08000131e7440805a25f74c0054096dced00000c8060080004908006a306f66d006208070e50003a0800a0800737006d448002080517900af28811a052edc003008010a31c618c80180808cb100153480240800c0b0eebec80c00800301400c6480340b97b400f81ebf6c0034172d640056080a26b000230800440ddd8000e27dcac01da0801ecb014c6882467b6e1401981606040078412f0c010009104a300002480fe0ada100070080729b000270805a0a8700f00000c802408004c1986dcc800894b73c00060ec678002413ec5000780800049080016f7e09a1002813b2d000300f2c7000360ab2b1b00000c801e08000e5080089f013459007808045bb022a5880c608030bf0004ec802008028bd037b94802808000b301856480560b25b000e8080044906d74083ea,
  0xcc78400186b8e8c003408000ad080033b01d305008a081d7cb000fd8800c54f780013e0800e35045f84800202e60000304c1ae0000a080610f00363c80122acb28001408008e100d0c080121a143c00180805539003db4802a1494c800720aca0c00720802f7d01751080f634c29401740330a40034083b8c056069e8cc0016349518004a082906b000164807e0a5fc8003c09dee0000468e1e80050080d5b9000448802e0800239475a0480181e2f64003074e98c009c897e4c00d8080006b093e4c8024080020b080028d06048d003014595c005c2af97c0028758e74008008007e100430c800a0800f4301d820802408012cd136f688014595db000244139f8000a080008b08001e7084c9d003c08082b100056480081d2a6c00465f6580003c080007f04270880860431b4020e06a3e00398023e7002da,
  0xa35f27000008801c1194f0000253c92c000a045108000cb209e0007208027550111cc80323a05280088080ea4300097882060b9efc010e0806983005c6083ae0570ac0240086204004e08014cb000f08802208064c10019d48038a9564c001008015cd001e9c803008005e70029648012080059304e5708012080b4c70001ec800c0800241033b94801817acfc00e008059ff007484817e5d9eb80080198b780060080065301cbb880240801159014d20801608010a5006d2c8006189b280078080363102cef880180800053679128803c08002330079b080242c1cd800241119000024bef7580014c8023000280817e870003c08018080004708003cb0c90f100360806c7700153c811a92e9b0030633d8cc01289a793c003c08035dd000f8c817208059f30055c8806c080163300132080028d3ca400d0097872300000c80c80800ac1001d44800a10693800aa,
  0x8017cb00327c802008006d9004c9480300226f400160804f0703195080787622a0002608122d50013ac806a0800397149dc0804808000430906f0800ebb229c00a0080b49d00764480aa041300005e715c7403e40871b2500006c806e080064d005fe0801e0368540036dd48d8001896a298014808a684100007881740d29f0003c0699a8003e0806e4500030480244a688400640800047080021d068ed5002a1806480048080003b08000a3192e594044080cf9d0045e0802403c368002a1811cc0052083a7b7000720802aaca34c0026080031d2f8600858808ffc23000010813c08005cf0307f8803808497330002088004080017515fc00805053c2a000760807d5300075c801a08007c900de40805408008e90779d8821008795730000288012080018508001b1013a3d000a08002b3024840805008020b9002a2080160801537002274800c08000c708000df02d7a5008c06b32c007608005c9003c7880d214922c00b6,
  0x2ab90c00100806a37000bdc80060800d550234d880080dd9d800160800f5b002094803263a1c800c03108c8008aaa6c0c000a080004f035700804808029bf01dfd0812e029cec03b40d7554043e2b1cf00072089a57d00002c801208001df007be8801e3f857c001c28f77c002aa0212000082d6cd0002208000e90a9b9c80a208000b30dccc8800820c3d80016080004708006fb03a6d500e4070b54004208006d9014ac0800c080049d042f18805408008ad0274808032080164f19ddd480364368d0000a0800611003f5480065503b0002408009851df448805008036e902933880dc08009fd00eb50806229db5407180801807004af4800852503400481106bc002222144800060db96c0030969384001a0800de70084c880100815a4300010880244d53500020080478900fe3081844297f8000814439801322cd9c4001c,
  0x7a664001a0807d45000670802406c728006c0800443079c308066080959f00706c8064080434f00173480620803d43020668809639a73c00460801843001800806678ce7c004a08021dd00236080060812e9f00024480160800821011b388074317a8000720320ec00b299f408004e080642700512480a40c0c1c006c0806e81004024801c03a40400562e6ce8006c08687c1000040805808007e1033450800c1abb180020034f18013e080143b00af94802a08158ed0001e8870c08074dd008310801e20df84001e080467b007578800c080abc1000b4080140eae98000c06dc0000700800ec3010ce0800e22bf74005e190cc8003c750930004e0800101084e7c80206b24bc001c080035910179c80120801319052ea880489c4c0800e40804ad500d8c0803e0807b1700eb64800c08004fd0560b4801208000e9052648803008004c101aae880400800185020928801a,
  0x8000df032a7880500809f9100354880300856c81000308806a08216490006b4801e116628003603b82c00380815c9500013c800a0808ab5000228808608000d302482c8046d30e600006ad53bc00060822933000078807803d60800260c6c4e900000481b40800c2f085b3c815c080d0c1001bfc8396080133701e3c0800e874c3c004e080079d00a5388010080cde700082881260f47640362cc3fe8000a080179b001e8480020800a81015040800c5bb398002e01b09c001a21f028003a0620f4002a08009ad0a0ef0805a08003b920a00c80540813a4100014480480804969020bd48008080500300688c800c13a18c001ca21c740050088eaff00001c80220af020002608019450051a4806c0229cc00fa0c02580020065c980046161dcc0026069fd000460801c0908b02c803e01e0c8001e08000ef07f3dc818408002c503c6fc84b62a1a2800ea,
  0xb4a2ac0154080138100b484807e08015c10043f8802a0a5396700000c800c0edf3c005406f8ac0014081d81f0002ec8028db03cc003209b3a800e21bcf540360253b9c002c0897edd000044801e139b70002a4c9214005a08001bb08004b10222e901e408000590b8140827c01ea680062085e109000034800c0cd64c000a0800043080008b52bdc90014090178f000010804e4035340028080624100048c808a080f21d0011d080300243f0003808be58f0000208018077410003c080041956cff88004080112701881080261190cc00284ad59400500802921029e648048080399b00082c800c0804d3300379c80120803307031b98807604a4fc0302080025915254882fa11239c00ee026868003c080024b02607080a80801837094920805c080570b0002f8805a08023ef0047cc817a4f68400040925740007461b5d8000a080046300333c804a151ff0001c,
  0xa6994002e081208b00028880060895bc009008051a702fb8c803c0da064001e0800907007368804e28d664001201cdb8001e216ccc0078a53f8400660d5060002415919800a20285b40018110a9c0036081695b002958803c0800a1f231780803e080099b0035848012080010111c8a0802802a6f0000e27e2f400e408073c9004b64803604504000ba08003a10667c4801c0803ba50071f4801455784c000a046788003c080ab19007c208042082a70f0001d480180739bc0072b4f1c800ec2ee010007008003ad00951080d4081732d0001a8803408177df000a808054104538002a0800b6f04329c82960803d91001e98831c0800f531e0c60800c04b438002c08193030002b08018081f3e5001480804814c17000043b35c80008039b7800640fc690001a0806b0f00353c807e0800665720da0804e0800265009af48084,
  0x9169fb00001880320800bc302d574802a0800a93008b10801601ac1c0060053c04004a97fd30000a08007cf001cec801a0803a87036dd8802a28fce40036226298003608000a7030c34803caca734002a08003e51216f080180803eff01238080548a88780078a7748800ae52919c00c40805f0900645c803e08017330153888028536718016208009050022d4812208100a30004d082d42fe5a80144080033d14a30080e404bbb800b6220c0c000a080019903ffa880da09e42fd00001480160588d8002608b4d400587e1d34002003d6e4014a01dc680004080003d0800139063001000eaa4eec004608001af010758800c19bcc0004a0812211000b5c801e08016a90776b080300800337080044f00ef31001008001f7091470803c082774b0004c880b031fc2802b20310ac02f408011270aae4c800a0800bc30443b880723a4a24006e04de780072,
  0x8003e510f20080780800d3f0068708024169c98006e08043a500049c800a080dbb9000348806c08000490800061156f01005a080095f00a67481c4295e8c00a208000e9cda38080ac2290f80024a43ee000080846f6f000110800a080af9f00045c8056080015b0386b0806065f27005200801bef0b0bb0812016071000541b11e800320808df50005cc801008003f5157b9c802c023ac400d8084b065000104810608003d7162db0814631689400c0080311903ec7480661d7a48002408008e10d8cb0801e156dac000a08002a1005b20800e0800943001a74801608082cf005ad88026080076d028d6c800c08587bd00019c805a01e7400004084fd9f0001f88006c10cec006808051350079ac80660800d2b02d23080dc0806e750028c881da08034f100156c81685ee4a403300800d01015b1c80cc03e6040014c609f4009c038c8400a2057ae8003c08002d7080035b0064c1002408002650082d88028,
  0x9df7e900000c81646b47ac023236cb70021213378c006c05a35c001cd6c1dc00ce080007f02aa60801c156618010e080265900c3cc8014080089b80c87c8010aff89c0072080085d29106080ec14db08004815db28001c080019905f4c0802a228a44002608009a34e7d608022149ebc0038a86dfc004208008a5019ef880a80805243002728801e08005a726455c8042066668004c09ffc0000611d21c009e04aa9800ac0800035080011b11f3a102b438b4a8004e1d6884009608000b50194b08018080d5c7002fc080120801993002ac4800c071f24027402edac0296a5e3b000060805f77003fac801c08006b901a04c8024080a22300039c800e6a34a8002e0800425006d8c80180802f83004b2480541bcc0c00800800e8721ea94805205af900056133e8c0028080289f00b76c8068080585d00e554801c080191b0100a48036,
  0x54ef400600800d0f00174c803c351084003608021730105008024100003d0800083065e69003c080323500054080680800dff00c89082b836b60000c008024fb0039808126a43e240012cfe1500034080565f00a1888006151fbc00360825b31000090805008000ef298c70804cd7df48006c241020007a09a22c003a25abf8000c0493e000201db660001008000470f5f4081500751e0019808016d30a485080141c40480084080a9eb005d4080360814d0b0013cc81ae0325f80174080015d02fc1082762b848c002608003d100a138800604fea4010823035400700801a2d06d59c80b608006a1025c9080420800833005e64801e080913d010b708028040260001a3c886c007e0833fe900005080040831ead00004880180802e57001398800e194044001032937c00020aff28010e02f954008a08016ed011408801610e3840180,
  0x8004431e203080360800acf001ad480280a53cc006008001eb1497548030052a340024080063d0c4674803635fb20003c080518900e928804a09ea940192022730009c0800745007198804e05749401c6789990000608008e10027cc800e03db8800c4081f7db000f60801e0a7a0c01040800b470023ec804008052bb003eac8030047f04004a080089b5888188094080004708000d3b3a48102780413b0004201b7c4022e022eb000040999f13000018802608000a70d294c802208d89490000188024022dd0002a08019490c28ec8012ce84e8006c08002d700738082e406a2c801e009fd9d7000008800c08001fd080026504b321000a080766f00030c802603c680002233f7bc003c0800e2f0030cc802a0856843000030801e08009431c6e9c806e1e2678000a080891b005a0c80e60811c770009288184c303900014080754d00ab08807808007794a2c2880480800e570160288292,
  0x8010b102541c8014042574005203f2a0003c080026500f078804e080378d01130480a239c0d8008c761fb0002a0801feb0835e48094080025701953c82b4c1a2c4005259b3f8006e0893da9000034802409509c00120800593cf2c60802a18bd5c008a08003290d78a88040021018044c081dba30000e080701ff380002c1241c8006408000a703036080a2cc548400020507c80046157c5c00bc354d3c000a01d1000002052ba4000ad1020800f008002dd23ab88804809e05800a40801087006c10807c01ae6800bc080021d100f4080840800c5f45fd4881ce01c2d4002420f33c002808001cf085aac801e08009f709a12881d422afa000142da7d8001e2f014c02ac93491c0232080035b406380800808037ab00935080100801475033c30801a5202f4004e0f8d8000a0080abf50002408008,
  0x80bff30007648006080030547e6c0807208055ed00259c807681b910022e01ad3c00140800ef900b954802e3b73f0005a02c634001408011830fb0fc800a1864e0001e4f380c005608012413513f8801e082b0330006a4800a081d3cf00061880360868ee500005480142d58b400cc080127101085c809a08000f101438880025c43d400120977709000020806646cd9c00905b4b940010081170d0003548284035fcc001e080ca0100527084f208059bd000634804cdc38540002080014b012fb0800a08101ed0002f48048087f631000024804e0822003000b10803008001190800161058c51003208000b53e443c801c2c9cf4001e0800edb005778805c9660e0000403dcc800240802dd3001590807a08005b312c48480460802a650b55f080620e5a74000c05e6f4000608005d504cf48839c2e05d00052080038f00b3f4801a0804fbb0014c880d012958800d408001bb07387080b2,
  0x7be7c0024038e140026491c6000a60242f4001a08021e50326e0802808001e7c66330804426025800fc0810f0d00019081980a95e003a272e81c0112761e08000c02dde0001e0800d870027b48030020754003008029e30021fc802c40afb4007c1cb21c000e9574d800e80800185014658801a01b10c00484a58c4004e0800a57b7e1e880180800805548128804008e1b800480840d8700025880780a0938004803f4c800ba08007cd003654809208007cf0025f0804c08260d5000bb880840f3090000602f57400780865713000024800e0811197002a28803c08000e5048f40803008000490e272080042dd2a8008008007bb002d088006080684500ca9c8034081cfa30001a4800e0800577017f08804608002e705925c800e0804bad0428e0805e083240d00057c805a08006c502b7d082e4081c71b000b98811e08021fb0226d483ae08002d7017f708002,
  0x82452f0006bc80060818253000280801808004cd0034f0838e34266c0056027a880064080009d080019139fe4100300805f95004e608002098dd1d000014802a0803661000478806608059f5000cd480040803085000b4c80541230e40050059b9c00600221e40036080059500734080120804e2b0286cc802850e8e400aa08012bf0f6c9883fc10f400004808025ab002b30800cab2848001008001f301ed988036080c27b0002f480188cff1c005aa28bf80020152818000a87855c003c0800c1195fcf4800c1779fc004e3bf53800200801115000da8801208001b1033d4c805403a6940492080018d0196a8823a0804a0f004cdc801e0801b73004a6880b4020ce0001c08468cd000408803008012b5001ab88048218778002a18f0e4000e0801a1103b008807c08017b900aef0809c0800d8d10a6b88060080341b001f3880121c2f9c003c4808ac00508daef40034,
  0x5a18f4005e0800043080004f8e980100e45610a8002017ada80024a1831000063a5b0c006c1f7864008808010850054b485c002989c006c084a1e3000214803408000c5080028310c765004a080a37b0010d8800a5088fc0008383be400600800d790159ec806a084143500021080ba08001fd076d7c800ebf2ba0000408009fd59dd08800c211b00005c0800cbb0fa50880f6080bd61005f9c804203bbb8005a0831d6900005c804c08001cf0c8154802c385064004c080042d00d584804e08001190e07008036080632f01bc3c80f008019ed07293c81aa64d9a00194081c5d10008c8803a06f1bc00086907c400480806f9d009c2c804608000c7112a88801e0564b400a408d550b00001c80f48bde4402dc0883bf90000b480500d774400303a4e1c00c408011f5003aec801a08005275d3e78808e080103d13b6248116080949f007c108004080483100af388036080b8cd0001d48038,
  0x80019908003f500b4b102d008002659a823080060803275013eac806408001671a16fc801e080000b1627e0805049fc0002826b7c9400a22005e80216081507f000124800cd676e4000a0805125000d2080f0080cc4300168080120832399000264800c0801afb00111c80c0080002f0b86d480ce0e4028000608051f7000614803a08025730cd1288042450c6c000601c4b80024025530001201d76c0092081eb15000e08801c0d99500066053b140018080de19005ea4802a080074514a000800e09724c000a6fd1d0013a0db64401ce40e5c0021a01ffd400ce080035b00a330800a334314007808030fd0006fc8072033ac800200a45d80030031d980046081dcc3000f9c80420fdc98005402c490003c286cc8009608016d900849c813808001370706d4807a317e180052475a94001419f55c000a1afe380086,
  0x1d2bc0054052b3c007e1b9a0801fa08160b10001cc802204d5500068082d9af000b8080040800b7b017568806c081345d0001e0806608005c903f054806c0800e1d0ad82c801e0800095052440801e139df4001e04486800182554c8005a080217305d5c4801a02b93001540422e80008080125f0bc7088054080229100aa3080d0080f7630000f08110a60fd000240801bd7001eb8807077f718000c080089f00567081640800c6104c7f8809604cb7400e202e0f800bc0801a89028ea0804e06244400041d07fc00260804d6b0003108028083144500042080600800599004fe080842b432804623b33ac0006080bc41003b58802408001850800371045781005408061c700ec5880064bb12400267de580000c123e680022080e755000edc81445fc3f400449f0a9c001c08f8e8b000024805c05fb54002a15fdd000be0d7b140002,
  0x803661001a04804a0800251080025f060c39002e080026b01c0d4802629d430000a08ee9c00480800a9f05b4dc81920e1df802f4080009510ce6081e0059d6001500d1f40004e08015d700d88480440819a8900116c804e0841b07000080800cd07d980028400c6800c208047fb002294800608002dd09ef48801e1dbce4002a08008cba538088070025608000e080207d03a594806013a7bc008a02f5d8012a0800277026e448258081fd2d00012c805008008f507a42c800a08900ad0000f08026380fbc000608103ed00029880580796c80008080d2fd0051b8808408015cd004eb08012080028d00f974816c083264b0000848026080548f000598804e056fa40342080036d006c8880360800ce500308c805e0fe04000de72c9fc00a8080110b00348c803e082a74900006882d6080229d04973c806c05058400060802f0b000bd8801004a8f80036080010753bfa4803820fc740040,
  0xdb1f3000160800059374c7c842e1a04c8004808449f9000068800c057160000a0800335080051100b27500380800565003bec804008000e508dc5480ce1ca84000700d6da000080801e7100d75080a8247400007209cc2c001608001bb04ae508302764bdc010c424e5400240800095080013742bd0d0050080f2b100037c8016184d40001207e0240054080021d016194801a08004cd0289c080420326840012039de8001008016cf073e7880485fabb8003038854800e00806cf500033883fc080061f003490804808005150043408072080025900c95c80220801fe10093d8802006ae08001e081962d00037480b80807e4100039c801408018c703e23c801608002f90065b880b4c378f000120800ffd039894804808017b30012848032080cf8900269880221151dc000e14fc98001008008f5006fa880240800017080001d9e3131002603a38400100800d0100347480ae0ecf5800de,
  0x80819d0101d8822607b0e4032608044a50006808006080378d00172c80040806a750010148002080010d080013d029ab9002808000e91dd378802a081474f0000fc80025b03c0000a0803095055614828408002a175d984807e0835b4b0000988132080ab5b0015a4803c58e74c00460800199350340802008008f5018e00803408002593f631880060803d7b02b85480260808a2300044080820800b7b004314800c08001c9a9068c801404928c000a0803581000618807a07768400c408003f57821b48024080014b08002e3015fb500424e372000780800a6f169590808411d5e800b00803653001a0882ca0881540010264024000c76e684010208015410954a880060814def001ee4803001eedc00260215c00034cabd0800c6031434014a0ee3680120030858000274fe6400360f8de8009a08007c00202c21bc00282a213c00800801529001a848010080242904bc9c804a,
  0x5be4ec006c08090af0063e48092138bf8024a080119b28a334809e05b4a8002424d00000ba2618e4010c22c7dc028e080048102b99880500800515003ff880100853080072080406d0262a48186080046300a99880740800dd3054040802e1cf9d4003c08004190ca464802c080a3db00833c8036087778003008011e70075f8804626cd840008080115f00313c8016046500000809f6f7f000010802408015c50541a8818408004e105766083360801e1300975c8008ad554400660b9d38000a08085510080dc8086200000729ed68811a0801f9100080c807208017270058a081e40805215008058824e070984000a083d5d30000d8800208017c910831c806413fd1c002a073c980002086df6300003480120807d8d00eea0800a0801273000cb4806c08035ef046bcc801e0800641ca94288026218564000602452000600bac200004034188007255d8ec000e,
  0x801bef0360f4801008000ad080032b01f705002c13733c0040040df4014a66a12801f2063894005c030ed400247c6904006608000c50196b8801c081929b0000c08006080061f003b04800e080096b47166880180385480016082603b0002f480960804d2f0009f0803223e17400d208002653d80c88180080402101266880f614b97c008802da14006208004b1046658800a0822ac30000cc80320808d9b0008f0804c035418000809539802b8080019903fce882a00803a15054f8880040816b4900075080300803091000c9080080802543000a0080a00800233007bc0803203783400403d203c00c861f04c0028080836f0166a480060800125080015d028411000c0871380026080b93b0068748028080e369000654800c46eaa400300833b930004748032080a58b001ae0801c046f080020081258d00057880ac0800923049dd08030080016f403530801408006112bb99880ac08000a703b910804e,
  0x2f17f0000a08003974c0c5c80360814bb70018f0801a08005d16ad1dc800c080509300452c80fc08003551f34b4801280c9c80070080a1c3000888804a0905ebd00004c80280800f29060bdc802c850744000608001c908002a102366100340cd758003c03f48000e60422d4000a08044d700a6e080c62e06a4004a0802659009b8080100804789035d608248080a63d0001d080ac1c0e1801e808402dd0001d88052080138b01983c834208018ad00d6808032061c0c000c08026810017d4803a080122301785080381ab06000f004954001720882079000024801408b52a9000034801803847c003408019450035ac801e08001a321ba60801e488d84000c093b64000201dca800100800527c44b6880ea21102c028408012fd0020a4802e09ec70010a0803f670147bc80460800aab019f5081ac0364b8003408000e90e01f080140800dd50013d880a0400b78007a0801fff03e5648060,
  0x8024d70ccd2c80242c750401020800133022f6880980803109000898808ed4a27c006c081b03b00012c808008c45c001040fb540012080008b0342f0803c080010f055d88801208000c508002330203dd006c08181ab001d3480ec080416b0186bc82a608001df030b98800a080048b029e5c80a80800c8301f7ac805a3f5ca0008a08007616dedbc811a080005902848881760802e07011d7c809a08003e506a8a8800e08070e50008cc80160800dc75860508012024f9c0014c56adc0012078c8000d217f05c0066205510002e08003352b6194806008035d50008f48042080026900ab90804a205aec001c15783c001e823d2800b0a38b78002e080afcf000954801e080010f02f9d080380801ec106d10080769a184400920be3100058080826100264080423fae54004a08125050000f8805a09a3540030034d1401d808022e10e990484d008001390153d481a2080062f0292808008,
  0x8007d31143d8800e52c3cc003047d67c002a08005f33435b8803c3ff3100022080076d0021e4806033788400060801f670047408018080064900291080782bcda002943a7e68056a08008413bf9ac808008002f50061ac80223cb2e000c008013932c0760801a0801069151864801e0802239000eb080460838053000384800c080858700194480020800d21002ed880a608005f34dced480260801f7b00331080ba0e4c7400301c32940046070e3000440803e29022768802a12e8c4004e0862eff000028804008014bd0279a88038080098900629880040800565007020800808059030021d0803408003b90388f8805a0f5cc4000608005990036d8804a0800eb90026748166080035b0e5068839808b38f700006881ce1118fc006c06633400120814503000280800a060edc001e08011ab0078f080e608006bb009d6c803c08028bb00dfac804601ffe0007a78c4fc000608001b708001cd02cc21002e,
  0x830bf900009c809c0acb8400201664a4008e13f2a800562df604006c0804c73001ec48082082bfa90003f080420b51f4003208036d1010498804e088debf000044804808001a5017fcc800a09cfff1000018800608062dd01c5fc800202b478003408022a30153f0800e081debd0009bc800c0826c33000064806608012470492d0808a08004691244548022080215b022c388440c99ea8006c09b3200022cd953c0006080015b0a07d080e008870530001308006188fbc0012021220002a6319240046080009d036d80800808dbb35000070800a067e0c005408001af276c5480241571ac00c00804ffd00083481d40800eed015b4c800c0a925400320363080052b2d6ac00140800acf004bc4801e05204002bc1d5a280212081ac0f000254815a627ed0003e02a04400a019ba2c00620800115043f70803c230968000c08006410371e08064,
  0xef3c4003e08005fb047a38801c080095f0fc1e080064e018c001808000291fd79c80560800455009fb88034080033d656c10801208019ed0012e480180800a3d0889bc802408000c5025dac801a080d6550011c080180804c93004bb0800408cd2050000488084081fc030003008042542874005a08025f701c368809001fc3800441a8fa0001c0801b41056568838408095350014a080140cce4804080b2d587000008815007ddb80018a977c800160800095080039701a6dd00b00801a21000884800a080015120faa880505147a8001847d568002201f794003c082dfad00011480cc08021410331d4800801aeb400349c267c005a0800cf70092888020c99d58002e08003ad010194800e0800313038a10802e0800f250151bc80080aed840028167f34005a02cac000984a7c700070080006b6fa650800c08005d109fbe8800e69dfb4008ecd3b6000c008005290ee26083ea,
  0x1da0e0005208054fd00b034805a034e48004a1221dc01ba0801f0f045d80804e03420c0060080109d0057fc8032080023b08002a1013dc1001e11c35c00180801a9314804c801e2b6f180018080010d08002570cfc590034369d8000060803cd100765c800c0801093110fac8038084e1b7000134808208137cf00037880de45ae0c031e08091d900213083d8081893d0008408008080254b0c28d08012080f067002cfc80366d6d6000f608894e30000448250080006711ae7c8018080349d000c3c80120807f39000fc08002084049b0000bc801e0843957000080801c0329e800d4100001708000659cda210030a07540001208343f900044c803a08fee37000048803215d634000c0914ec004608017e100d3e08002080281b000964800601f7f00070080019901e690802602c7ec000c09b5b400360804fa500b3e0801c08056170013c880bc0812f13000910830c2dad98042c044bc0000c0800cb50548f880ca,
  0x801e8900d4f480a4080006b19c00480e27ff57800060888741000084800804753400a808005a7336b0c8046cc8df0001408083ed000cf8802a08d963d00002c809408002f93a7c1c8020080074b02e63c83540e3a4c00120802a6b0015a080766fec9400d26ee830001e043d6400c208002bd07447080226dc434001e01a670004208becc002613ef40002a0855e6700004c80ae082183f000e50806608007db5d140c814808ed1c036c08005bf00cb94818001a0c400c206b068007e08510c000608018770508908028080044f007e0080500809fdf000da0801e08067c10106b4801008001b727162c802c0804ee90113d480360800e2f03cec0802a08002e30110e4805804212c00f65f5590000e0817549000e2c806a0800e350338a080063e7bdc011c01a18c001c024cb400620623e0006423f8980072020a240140b0ad64008a,
  0x5c928002008006a1002c78800a5abc4c001a08020b91461d0810e0d591c003408012bf06f654844a5919d801f208000ef1ffb9c812c08003971117bc800c0b6bd4000e74d4780018345ec8001e0803659001ebc80340815ec50000b4800e048268001e081a4b300084480360800b9b997bb0803429ae280008080006503b608800c080181d005d20802a7312c4002e081339100039080b008005ab00595080cc27108801501244d8011e080a93700021c80720b5308000e0863437000274807817f39c009a0800df305cfe880320806b4100e32c81ea08033a300f6c080b60800281d934d480b821a31401ee0800623002de8803416ae20001a0802fb30278bc808a084ade5000088802e0ef214000e087b87100002080520800a31002c4c801e023a00003677166c00ba7328a00044080109d32cb888042064724016c0800125080015b04029d022a080043f0800a610034d9006a,
  0x435d8000c0846a450003f0804494cbf800d008008237bdc98820a088a4ab000054801408008e915274c800c086535f00007c800a08017e9093540801a2fbc64002a082cbdb000b08803a01a8ec009e4c43f80124151440001211e74c00180c0ce40038840284003408007ed23d00c80febff588001e527aac001c08001bb0091a480da159f500030080006b2cda70801e02c924005e0800053080022d1fe4690002080144d04ba0c80280859053000054801406a3dc006a08041590016f8804408022bd0007c0829a22941404ae082bccf000150801e080029300b94c80120803ec301b030808a080955d002fac801e20b80000240688c80006080582d003bc4805c03a3fc000608056390004e8803408000e30800407019c810018080279b0f10b0824212d1fc001c4309a400620803c85000890800c08029a70691188012082c5eb000254804222675000120816bdf0001fc800a,
  0x800dd5194a5c8010080a23100033c800c0800d211571c4804408001c1045fac8028080138b00240c80cc08001eb1331dc8026080091d4d73f8801611aa2c009c3c8cac005a080009508003f1026eb10150035a30037e08196b7002484800c080475d000ec4800e08003e50119c080060800f7f0d28d4802a0800097035ce0800c08012bf03678880960800b57070b7c80180800727981e8c80040826c930000fc80200247cc0006080433902a008806608132650039a4818608075a7004e40826808001eb231150805a0811ba50006248060033ef4000e08093950017e0802a01a8c40078080e4eb000ab4800422cf8c0012777d50000204970c004e0822ffd000cb0807e0807a9f003074804608021c1020c58800e504dcc00760800515317f40803e08014e70011ec8058196e3c00c2080279d06127080180800071080011b546fe10006893614000a0829ed5000240807801d4f000501eb8900222a4b76c0136080031d4e8400800c,
  0x7cb48009c9c4320003201ad4c000401fdac001a047680001608005f324fd4484ac7c49cc0100080435700854482dea0ae40005a6fd9b40016080008b0acda08030080146f0cc00080020883e150000648012080549d01857880720d8d64007008001cf09ba9c800818fa1c00b4080038f00b0ec80600b6e0c0024084b5470002d4800408000e3403fec80989f40ac00280886c9900003c800e021b50001cd82b08002408001c10cd11080fc0800071139ae8810208027e30bcd6c811a080066500bf4080b408006531135c88084080094d211f50801e7df3c4007a0804e2b0121a0809008007090263808070080004908000971bcba100f8080074f034b1084321682b400d80801981015ca4802808129e5000e1c805a080745d001a88803e080014b01192c801e0573a000040803ca70086b8802c1c8e80022008001011e5c40815208006d3300d7c805808112270039fc80420808eab0013f88026,
  0x801d2300e9c480180803ab700260480726e53b000380800a6100a10080de0805b4b00044c81749c92d400fc0801a7d062e3481da028bb00042080087130f44c800a0821553000138803c08001b1163da0803c08007f7007848800ed9e6f400520801de10046c8803608008e94942a48006080018d071610804e498594000c080215b0007bc8036520b3000780800d010028e0803808018c116c330802808011d1015720801208002bd2b710c80e008087a90037c4800a0c22f800605291280054080042517eec0824c08005b302b458809e08021c700cf1483e236ef28003008002f507a3288002080079f00a64c80522e1160001414a5f8004205d9440094080026516311c803c0628bc01c40801e4d00215c801c0800ae50380c4800e1ec098004808022910011d88012080162500731c806c163c94004e120970002408013450047d8805e080753b007bb4803e0802c9f0219d08058080078d7819e08024,
  0x8060d9027fb482ca2e4d7803a20805a9d0067448002080c6350007408006082f7310001cc801e080010d080032902f82900040800823667ad0804461a2b8001c048f30001e01ec6c0008cb36d400780810c8d002264803608000ef080018509b979002410b7c00052080d169000564802008000e509688c801c11808c00360836b650002b88032080191b000acc80540716bc00a6080019108001af02ffa104700800b99022880801817c7700042bc7884000442441c004a0802b690007f0805e47be0c002a0319e0000808053ff003190803a08000d3080025102603500c801d45c001c082919b00009c8128080813100236c8030080010f1cf10c80c002eeac02a40800de70012fc806243aea8005ea7c904001a1b2f7800100800a930059b88024080006108002a50bff41009608016bd01200c801e6ede5800a8095d0d90000188284080085dd86680c102263a0400280806f6100558c800802a2b4004c,
  0xb7ba800cc0821c5300010080120e950c001e080ea43000820805208000c70242f48002657e38001e08c6eb300001c803a086830b00004880080818b65000d488030080a02100dc5880289ceef800360800d5500615c80602d54e400729c49c800563e1a6c00a6108a8000d808025f902a0308026080051b0800655004cad00f4026d9c01d40866bbf00003c80120803e4103e0108246080c2b3003e94852808012b51ffc5c801401b0bc001608006fb1099e0802008414950001a080241e78c8000c08034f1000b0080100800e7110e1208020080011b1424e0805e081b0050018e4809e080a80b00132880121551bc000a0838bdb0000f0802c080dd69001b8880466505bc00261cc940002a081e33b00028480065a3520002a08009ad00518c802808a32f700002480aa2b37f8004e08000612260dc810608185f9001140821c0808a350010c8801408092030020208006080016111f85480781e691c0064,
  0x8008537a0184802a09e754d0000188060393f480024080138704ef00801e325b0c0050d14de400760808e8d000648804813d4a8001e08cea400a4080b345008504803c08005e705240c802402d1fc00d83f299c00780800097080050901eba500040a0866f00000c8132080007142cf48826a080063d0a491c81680800b2d27678c84625dd590000802416000401a00a00008080657d004330802809ba00003008005090110a0801a08000f105a7cc8004076a94001a080896300559080240c1598002a02f52400123a2eb0003408006d943b558807410ea60001e384efc005201f2c0002c0802a9d026578801e07a914005a01dc7800d2a3de24004208009050034d08084022a98010009218610000188278080069d1bc998805219433400080804d95005dd48012080003b080017b707e01000608051e301423c8054067594005408047dd0006c48006,
  0x8082df005bfc805208029d50006d880080857665000308801c0476d000320891d6500008c800a0b68c80018022cf8001a08001bb33d72c805a42e32000222241e4008c0800d8d095fbc80be0801369000c18837a11944c02100802e37002c148312351a9000ba04f56400420802e57044098800a08000c1110ae4800208054b3000c4080340800d1f439ea8800e128f3c0046036d50002445808800440837d03000760800a1bd434001e0802ce3045cf0804810ea80007e17898c002c056fe4001e0f6c50000487de78000608001670223d480087760bc002e51bd300018080ced7006b40801208001510125ac802a080a2790001f880bac06bdc045229cd70014808225730001208006066da40036082252b000c78806e0800f953347b480e4080013977ae848004080085f0020f4801a179e18003a081955900192c80f25e28b0000a,
  0x51c3c000c2b8d14003805fa8c002a02ac28003c1f2fe00052b7930c003808003b901b83c806c55249c005402c44400c6080099b14b90081fe0800dff02cccc80342c5cbc074a082a499000108801a0803aa5025c0c80580234e4000608e5ecb000018800c08004096a59008008b332900010ae96f00012031e3c00020e492800100800871052a5880480801a690017b880120814e87002b5c807808000831f656c800208078850030a08028083fb950001508002080fd670004f480240d091c004e080094f5d9478809a08002092f532c809201efd0002405b648006c082309f000310804c080013d080014b0263e9001437cd9000040781c8004202303401b20800acf78ff808240080033d083b00815a34cf4401220800e8751b42881c00801f99019db880de0800ab5002844802608000f1080059f00ff8100280801bd9002730803c081fd99000af8804e08001e700b3c48020,
  0x80002908001851a5585000667c9b0005a0d44cc006c0d941c00240800503016d34802c617f8c00400800c77004a1c8066080008b080047f02a8890042085c8c001e0c3618003608a834900006c8078080155f00fb64800e291a000060084c7d5000040803c49d2a8005a92d134001c01b78c003e2560a000c6080c8290023ec80b202fa300096084808900003c81da070ef000140a9ac80036020504000408070ed0051fc80d408007eb019d3c805a08000b34678a8815408042d300ec108438080c7ff006a808030082cc57000660806608014d50010bc80260815fe90000e8802e0802a4f075c6c805439926400062ced88003209a57ab00001c80463e0f2800380807807003758803603a9cc00060bf320003a0800a49002dfc80262d3160004e5107dc001809d00c007818760c005a0801d5d1c75308030084630d0001908028022ec00066,
  0x8427870000c880041bb550001208017b300507c8030080e0d5000654804a080266f002a688024183df00030080177b0019708034a16058003208002c57d25448046081426300025880c6118dc4006608001fd995e80808a080006d1396bc8108d3c73405c0083b929000364800408019b500633c801a03ab20000a0f0fe400246940ec003e0814ec70007d8806034151800a21ffbbc00a2080060d234c80804c0c2fb80036080c4cf0001bc80020301a800600800e95059f3880820821e59000bf4803c3cad34005c01b074002a08046790003b0801e01b2a400cc0344d4007008042530004ec80660801979003e10803008228550000f080f823786005c2080045d0358d48062080018d03464880480800b03003e48802408001c90083c0805423bf280034080315d000990801e47efa400cedc421800700804adb001848805a0801fd3000714800801c0fc007c,
  0x474b00058080007124c900808a0cc54c00020a071bd000008802e0800d3f0028ec800250d958000408018c1189d8080240b5428006c021ba0000c0800c7303d6f880180800a4943c008803608095050043d4805c082b0c700006480166f4728008a08000e508001190f9f2500540800e9522cc74801a080f7f1000208801c1cffe0003c08018eb002fe8800e0b735c0030045a9c00540800c2f025ff483c0076f0402d60804dc9000f2881fe080082125844c800a01cea800140800f075d29608012023504008e0804d6b0005a0802a0815eef0000e48012080050b03b9e88012028be4002a08006791b0d50803c08001b105ea8880200800ec30052e8800c080071f0030e0806408000c70b14f8c0120800e3b004b84809c080115900d4dc80ae08005151588e08008092db001fc080177708b3c880560eb864001c2e81ec000608093e5001218800e080147500b0b4802814712c0038080275f070504802a,
  0x941b000ee08001f3129c3c814c13013c01420802abb00e2c8818e27cf7c003a08003978a1d2880063bd66c005a080ea19000c1880680802593007c48800608004cd006ba4801c0800097460734801a0802a7300d820800a0803497045e04804a05067800883900d8003210ba040006080038b013c288046080b1a90055bc804e0f58b0002a0898ec00ea0a6f98000619227c018e53ed80016608000a3149394844404740c02180800fb500ce3c807008000837a6c64800e080063d00670080465113a400260800617011a38803408000ad0171c08018444450002008001617fc33080160801f7b02af8480300853cd500003c8054bdef64002608001b7016870808408008dd002d88800608002e30cd7e48012cebc28002e01ceb4008023b6040046d91130002a0625bc02c627f130028802ffc003d20804d6503cd8480300800e6b00efb48006,
  0x80002f8426288032080161b0bf824806c2062fc01120a6b18022e080043f1842b48026082fb9700025080060809cfd000814802803bf6400b074f23400400802b31001614807805b2cc001a36ecf0005a080653f0076fc801e0800dbd07e220800cc836c8000c080157f005ef0801801afc0002a09cf2c0018063c34006c080594b000a1c80d00832ae9000834854008023590d1c64804a091b687000010801e1d1914002202a390002008023c50828b080420802665001e6480160800a1f0ac7408032056f24003a0800dab004c68802c416cf0001e08008f50030f48006080009701d6c8801c0b8b900014aa8718002a0855f070003348018080080f038674801e6ea8a800580812509000558807a01e92c0042080010702170082dab3f9ac0048085eb4004e2572e0008008007c309a2208090080130720c0008070080298303ca20802408010a30059888014,
  0x31c7a0000e43c82c003c14f7ec006c031d6c00180b9b4c00464107780326211484033608000131edcc080245c55b800221d54c4001275819000500800419c300508046080042d0952a4802044d8b4000a08286150001b080d208012b5002844806e341e70000a11b71c00740801da5097114800a0800af307ef00808c2fef7800e20800059080040f0652450032434fc0000a0918aa10000248036080006d08000e5082ec1000c08002590359588014080038b2df5008030080085307072080400800b7b003960806c080059f01baf8823c0284f0004c8a895803da01d92c001c07590c043e0803b7101b4b0800608003d702f39480267e6458000c549e20004c08770d5000168803e0c5b9990000048042080916100263880042ff0400002080d2a3005894804608024670e55f080087c912000120800dd3032884803c085759300026c804008061550040a48006,
  0x18ca70000653c3fc0018065b9c0064082eab90001d4806208022030083c8813c81b2b00446080051b5933ec828809f524000403d0ec0018082588b00009c806e080013907f18080524dc93400de0801fb5025aa080f8d379300052093bcdd00000c80563da7e0002e0810f51000da48006080003b1074a8803626b50c00120801ecb00ca6880020828fd300007c80182d05a4001e0802669000d8880f0028808001608001750198848072080dbf70020b8801a080118300385480d203fd9000d208007270334dc819c080031d186c548026336d28006408003d107b840802a085fff900006c8308080226702c66c804c082fa4004a0211f00004133f68001408000a702c9008088038d30015808005f3008ec080762390c4007808ac3c0098082d94d0001b4802a0800e592050a0805e08011e703caec815008036110010148042080095f005a00802601c27c000a,
  0x81c9f70000b880240834fc9000230809a08006f10045e4806c02c064002608006a300525880cc08002c508998080420801eef093404801e080006707b34080cc08002a10251a8815402ef80009e0571c4001209aba0000c2c7698003a080015b0676ec81d0080676f0003dc800a080006b08003b30f042100b0080d8cd00758080ac51b0b8007e076f740074081adef0011b4806a02c3d0006601b39c00200806db1000224802e08004eb1d0628803e16013c00c60800bcf00e600807008f1427000060804406e528017407e97003ca082248300039c815e08004cd9ecf20802e0802af101c0148092080285b002c20800aba75b4003c024d8c00c80ace34005808168ef0001ec8002d6325000240c32a80022122f040030080e63f00015c807e080032908004cf00586900d810000833d8fa8801e080484700114c803803c67c000a08002d70fc91880180ebf3800080858280084,
  0x8059f300aa2c800aa5e77800020e1ddc0012080004f030f10807008005511a1b10802c7869e8025033b418001408d296d0000508090080055700673080060804807001694807626218800c00800c6d005898804408009f529959083ac01ee2801ee0800dc901422481ea08084410002b8802408003a1005ee080485fd930001e0845fd100012c80182b5474004a05d1f0000c7a87a8005e0803cbf0306e4801493139c004608019ab020ce880320bee7bd0000048004080007f07ddb480ae7203c0000608009ef07338c80060cc468001447ac8000ae087f4b700004c8042304f6001786a1490001208002b3032acc800208009590836f8804808022bd04226881ba0802d0700165c82ee0ecad8000e0e12d40024080772d0025f480228a300000a2080027704329c81ce080005303c8a08258c34ad000020807d1d001714802e080078b078c308008080002909ee008024,
  0xab1e00038080006d09f1d0800a01da0c002a0ddfb800c008007f7b89ab8805c6783d0047208004b10153cc801461e49c00a208000f102f14080ae083399500004c841a08000c7017db0800608004558d8e6c802808001c90382bc8042080018d189cf0801e041fdc0032080062f11d730800a080014b032dfc80120208f8002008976cf00002880480836c350003f880940806da500078080660855e1d000084802a164520007808008f9a6fa70802c176018004c08009ad565c80802418a3080078058638038408002ef020940805008000e51414a0801e0807c07000d0c805e0803c11000a68801408002e3021580807c080082101552881b0080008908001df0344b901bc021bd000140b0f38004e183014000608008bd078f208040080e135001320800801d0b0001e08603170000648066135c2800dc081fa5d000090802608051250023b48096080005906c2c88048026608000c08099170033708012,
  0x300ac00ae08e642300001080c41a623800189db2b8002408acf00032080a3e50003d4801201b8d8002208034910306fc80060809acf0039d880c20803d3f01276c80524a68b005880807633000d20800e771e14000a53cdf000300260d000080800b1b095b008012081052500075480180800e17059dac8006080a0df000f208070080010700e4c0800c030c48010a080813b00067480042cac8401640878b1700019c80340800427080060d004705002a0808ddf0005b880445e2b80000cc5df580288080023903ad1882703fe5e8001c45f3c000020e31bc0040081c9330000cc804209c7f21000018807406e050007808008db0b78e080280800e71011490805c080134913cc8882fe13008c000c8d35c400180800ed1002514800e08049df01bbd8800c0800377017660809008001bb08002d70091c1000408006f700658880180901f81000018806c783570002a19c4c4001e,
  0x81a995001624802ad342f00040080009738571080140807dbf001d48800a08042cb0005f480a21c1b50003208005510051a481ec0802b2700203c806a080c1e10002a0805408c5080012080020b00fbf4800c0869ae5000024804243e528001e05b08c00420800ab5004578804a08000e9037f04800405e56c003008002dd0774fc806805179c000a1f4298002c0800883a85b0080d663384c05be08010850ab858805095ace8000615987400163345000026080194504deb480186058340006127c78003c786200001876e1900124020d18001e92640c00240800edb00380480da080250700413080c00802e9d001f908064080116f029ec8815c08003d700a59080ea07aa3c00380800b110015dc80780800fd9016acc800c616bc400540803b2300228482f80802f810005048038048094000c04bbfc003c4f4504000a08cce80026,
  0x89844000608014211fc278804808012d139e1d880741f3a5000160801d39002d3c8018024b4c003c0ccb4c003001a94c000808101890008fc801676704000420800011080005342224503f20804847003f88809006e038007808017950013e8806408268cd000180800cae5598007e08001a3032c1c800e505e500010634a70004808011c301c92080600803dcf021420800e16a77c013c2f4954014c06bbac01e408000b31d918480060800137750120800808005ab00f65080221ba674000808003c7518204807015429c006c08004552c2824801e686f28005ca9b0d0004e25e0a4001e08003351f3c1880660801bbf0044b480940809cd700290480fe5abc3800dc0e301000e608001c126ca2c82a601a52800a208108d9001814804208006fb003f708034080707501e5b8801e4f314c00080800c416f93ac80168b72b000605b7eb00086,
  0x131580001a080d9d3000d048036080031d00692080a008005950055e0805a022df4000e44b27000120804553005e9c801e0365b000ac0801b411cea98806202e39c000c08033ad0085048030082b2d90000dc803c02164c001e080038b0800407006429001c7483b000387d0380006c034fe8058e05cf140118080015b051f2480ba07bd68005408250b50000c0804a33b164000c08038cf000adc810e0705f8006608031a9008224803c08552550002ec800a5cc5e000060460d40036092b38006c04a970000899b840001008013490067e080320808cf30053a480900804d8d00388c81000800251014ebc8120085337100017480bc03ecec003080f3d400108487b4001a0803835001bd0801e0801a23000c44801e080134f002cd88034080100f003270812e080033500df6481da06a9c0007803707001e601a7dc00220800a7fcfc8408006,
  0x800949002a58804608002650079a480480800b5d03dac4801e0800e1d005fd0801a0e344c00100800971068c64801a08001f300c5088046080af57000294800e08018ad023d40800608001b1011044807023118c00f8789344000c080108755f6ac803a080110b332778800c01a4c000e4ac7718001e02ef2c00a402c69c002ead9f5803b6080012503604c81b0080069d01961c805a0801727004bb88006080428900b8fc80160805cbd0104a0800c35485800080827013001018804e080cedd0002b4809a7025e800c0a21fc800261b8894002e080021d00fcc080ce2a4e74006a081b64f000e1080080801b47001340803c495308007c029fd000500801e17005f908030099110000a080279d0487ec804a08002f908004ff0066c9026202a66c001e417408000e08020e7019964800408b600500002480f608a79802be080085f5cfbd4827608002c531a790818603339c0012,
  0x8050930355e080aa7be294004c08574eb000204800e0814ced00195880480800b1b0077988004023880001a08e93c00100805261001fa4806603f8a000140837469000098873c08014cb008f4080c808033b9074bf08058080009502a480803004146000207322e000a8080003d05ff5080180819939000560806a086014f00003c804802af9c000c023ff40042080bf87003de0815c0800a930a5798801808002659c6528800208001a30e8fcc803a060c0000300801b050036608062064e9400180806c83004abc801613a580002c1351a8002a080148d004204804e04c808002a080fda90047cc809408212b30000cc801a9d9c88002e080c6cb001eb48044276c7400460800925014b08802ad7510400980806e81002e3487da0801e0b041360806a0a9cd400061c740000180e74b000204eecb000a0081abcf0000f080860b6f5400720a9d20000c,
  0x8004ff00d5b4800e183d90001c0be758000e0826b49000194805a085bed10001e8802243f86c005008028df038e0480c40800f4d013cd4815208000250d1bd8805208002bd3e12ac804e08036070058f881be0805957000e148628305334007415d664004608018771f5e2880082bb2d8002ece6ed400181d4c6c0002083ac63000208801e0816033002b3480180804c6100052c8022172f680036023a9c0014080040901252c800a31c3e0006208003ad013934800c08146510000c4809608006a100af88801e70b67c007608423fd0002d0840803dda0042c08000c708004cf017689005c08003d759f77080ca08002a5020124806e611ea00010071e80000e080042d1acf24800a0801c2d0c8670802c08011ab258308801603b04c002608dde4f000080800c684548006c080004f201d108004080188501b048803820100800103168a8002676bd54002a04e3f8001c,
  0x800043080017f0db181011403055800e01769a8007c080973900c5a081100beb800120085f83f000040828c084c5290000488018933a68008c0800b99005a20804c0803ebd0012188008080007108001cf1d2329001016b3d8007a08003f58f992c801c5413a4004805535c003c08016cf003714800e67c1d8009a0806e9f003a8c80380203e4001e084409f0002388024080406d000460801c08008594afd48808c080080f00ef508124080114704ea9884140fbca00054140448003c080015d04e9c0804a0741f4000c08000ad08b49c801e025bf800420800d3f0100f4801e080061fb98b38834c0d9c80008a08008cb005304805008152a5002e84804c09086e9000024802408752210001448074330ff4006c174b6c007e08264050008308018080001f42b900802a0808dcb002abc801608018d1000a8080120585840030080098f009b1c80060802615001470802604c44400120800a1f0a7080803a,
  0x294fb40036081005d000fc08056d8796c01b00800abd0164e48196080003b19ab088138080238f000ac8803e083ddc003c0806aa300254c800a06b790000808000a3053480801c024b8800060800f47002c1c8056080446f001f908054080183b0457d8809c08001af023f508064080187f232c38806c0a1f7000a20800a8514b20c826008002ab032b9c82b69f17a0003002db40002063050000a6022a34000e160f78003001d948007c0800eed3ff3c080ce79340c02a60804a4500068880cc06a3400042080227500559c8016100001f080004316e631000808005a7038f008046033c24003610000491760b8803e47c70400400811b1500018c800608004ff00570080620c5b54001c080091db7f17480720863e210000608150234d80001e0800be98a65c480080800623023d7480040802c41000c0c80140a6364004e0801d3f0011a8813608002cf03d28480125cd498012c,
  0x2b80000063a96a40036811d5800540278a000424ca3ac00aa080060701c9b880100f25c8003008016e5000d08801a0c36d402580422e40480c8611c00280800137030da48062160af00048080d567000500805a0804d0f001dec80222c25a80008080006d044f6881fe080100f3b8c7c8016080198104557080241800013c1c39880300801169274758805a09758400360800167044b98801a026a140010080197900f4bc801208004d56badb0800808012bf0bd38080040907bbb0000188042080003d0800139423bdd000c08137530009cc800643bc3000a4ab1498003a080036d02a06c8026105368000c045bf0001208000431b5eac805e08000fb080012504827100240732480278086641b000028804e0811f7d00036480dc080092b0026f4803808217df000a4c801ccc71dc01680cd944015ede0010002e081027d000fcc801804ce0c003c08109d50000e48030,
  0x82edc03de881db800e80808285005f88807e03d464004808000e308000ef0873e50006112c80005a084319b0004a480180803a5100453c800c080102b0056c480320815f3d0001a080a6085764000e080475100b708801c08023f300138080240811fdd001ff8803e081949900026c812c080c293009b3c800a1b963000440801a930035f8805a08075a70003bc816801b32c0006080c473000128801c4d3700007e093ed3f00000c80680803599003874814a4ead20012c022c28031226ed540066028d48003a4a52b4000c0800175080064d009985003e08057a10009508016093833b00000c80ea1a8530000608147a10000e4805a08030e5001a10804e08003df2e75ec8024a8a884009602ec80007e0804b5900dc74801a0802eb100857081da4a777c00786322cc00060801a8703eda0800401fea8001e08009c700e874801809ac5c002a0800fd948c3a8801205b4c4005a,
  0x1a776c0058080046908004cf007f45004e08012d10b2410803e0453bc00280832ae50000b4808408004ff0085148014080353300560c80240802b6d001444803c7baff4000c0dbefc0090088021b000044808a080009d16cb98803006ed980076080a2bb00a47c80aa08013d50025d884387c7a0800549374f002a002a9b0001c080c3650063a88042072f84002c3a45c4006c5c5e2c00486be3e40094022ca400bc080895100027480061d5eb800220800cf7028cd480f080bfa400840800a99002db48036169cb0001221cb64001a0800a7f017c4880103e1e8800547bb310002408001c108b2a88014081bc61001c608012088844500002c803a08044c90007f8805406ba600012080025f02ec4480080804dfb0007e4807608000ad330c0080180800265546330800201a2cc007e080035b0059b080841d363800a613e50402c608025b10008508126,
  0x26f2c002814eb540036080013d0272888036080143301212c80480801c2b00333c80f608013430ce31080368fe914002416119c00020802f0b00050881fc0800c610549c0806e0a2227b000014801e080099b00b6088022080043f041db482160806c55004d888086080075532202481060803b5f06756081f408f0080252080013d080016100b51d002281fdb00014b4aad800582d3318005408007eb0bdf30801808000d30ef160801a76faa400580801d950e96f480060825379000750805a0803c1f01dff480f208005d53e05a8800c4172000030080098f002da080581aa51000960802f2901887c8002080020b08003e500ab4100cc0800955356e7880220803299001c74802a04eb100044082bbd9000088808808003010476b8814004b878006408003770800511006e71061e080033b02aa44805a083bae30003c0805a0800c31001284800c0805cc901322480aa088e44b000020800c0ae69800b40800097036b6080040800a31006a38800e,
  0x1e808009a080006513f1f4804801f5e400b408001a504613480260aa8f0007808007792dcc808030080006d080015d058161003a08003cb02fa24803213d398027c086c3000060a9f2400167a4198002a08001c1080027708a9b5005a1490d000420801085003cb48018080195b00edfc805608004c1005690820a13d2cc00b208215f5000ac880aa27257c006408000df0390e4806210fa4801c81a2df8003a0800a931afeec80140491a4000c,
]

theorem S0 : RSFrame.seg 52999831000000 52999831997816 0x410400000110500114000114100000414410015451104104441400551045450404545451554055450414511051440455050551455510001451410550115550515511155154455554411415551555554511554551555455554555451555555555555555555555555555554555555515555515555515554555550555555455555555555514551554554515515555555554455515551555555554555555554515455554555555555554555555555555554555515555515555555554555555555555555555555555555555555555555555515555555555555555555554555555555555554455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555515555554555555555555555555555555555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999830991808 0x0 D0 7670 = true := by decide +kernel

theorem F : RSFrame.finOK 52999831000000 52999832000000 52999831997816 0x410400000110500114000114100000414410015451104104441400551045450404545451554055450414511051440455050551455510001451410550115550515511155154455554411415551555554511554551555455554555451555555555555555555555555555554555555515555515555515554555550555555455555555555514551554554515515555555554455515551555555554555555554515455554555555555554555555555555554555515555515555555554555555555555555555555555555555555555555555515555555555555555555554555555555555554455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555515555554555555555555555555555555555555555555555555554555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999831 * 1000000 ≤ n → n < 52999832 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999831000000 52999830991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999831 <= b) (hhi : b < 52999832) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999831 52999832 RSData.cov b hb hlo hhi
