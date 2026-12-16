-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999716
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:30.995806+00:00
-- url     : https://prove2.me/submissions/ca3a56dc-7a5b-4d7b-954b-c8731a1367da

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999716. Every even n in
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
  0x8056f3031e78800c080026b1fec30802c080258d000c8881147b3130003008012970099d08028ae5b2000022473f400300802c57000afc802e12ee2000240801613042798801403abb000040804261000948801229ac3c002a08000a307533080bc0a1858006408006231a3250805647e25c00d208001bb08001cf0705a1007e080016702354c81e0082811100011c8510ac6a8400de1700a8002e858d4400c80802777001264800a0800c770232c8800c06153000180801cf9001f808030080c1330055208012112d1c0072678f780024080003b0b103080120801a8701704c802c0804d95006574803a574fe0004a089c6af00004480a6080a6cd002d00804a080fe9f004594800608002dd01e4608046080075700279c80140800047041794800a080055731cba880200801fff00bee8800a01ebdc001e0804771018a08808a0800bf55df87c809608000d3080010f02ed89001e08016cf00288c800e0800a210054d0963c,
  0x28620000c08004ff003498801e2644bc00603cd854004a099e78002e080260b0695dc80d20803e33000ac880c00800d8106ca688042080071300d7f4801e0cd608003e1c9ea400307cb29c0034085094500003c80bc0803d7b003a1c801608016c30953d0807a281314002e08003fd03f9c080980340d005d60201f400541134a4000411f43c00300801fe10016bc809608087f700ccd88044080137b27062081b00274c00078508f70006c08004b105f318800408007c300f9f08006080062b0040bc80480817ce7000294800e0651980030083cbf5000068803408146c50015f08012080122b0dd7e48026080041b08007cf004d81000c0b47c3f0000088076025c74001e1b8dc0003c08040b702497881440654c0001415b678002e065d24004804605c007408010390044ec83160800dcd004ab880fe080955f00349c811804517403e0081478300061c8022,
  0x80444500b6c4801e0801a6b0815b880320800cfb315ea48084080c9bf0001548046441ab0002a3a071c003c0803ab70061ec80082a8474001c080871d0015fc804218ec88000e08030fd00335c805e082714f00006080064895ac005408003970316a4800656a420005c08000e908001cd01880900700800acf015fd880140800083b999e0804c0716b80110024a180028080001d132978809e04454c0018a17fdc0012b3cb58021c0801591002e908082080478701836c808003851c005e16761001980800a6f013560805c080a88000a09a06f900000c81100800cc70316cc82880436cc00a808043f100049c80340800dc71c8abc800696cba00092081b9c5000d7c801015ad4c0002280058006c01b940003a0807fb5000204803208032290007e880520c734400185306f403d40802f05067c6c8288080127d000e6c809608026c30ef810801008721ed0000908018,
  0x30394008a080329f003dd080600d4a70005e1f356c00200802fd10012448022080919d0017108024080030518d128803808184c9000118800c0800a85053e00803c08045ad002f6880a608004c700708c800c080006d0a0b5481260528a803240800dff01251082040e473801440821e750003008264080076d01c1888020080c1c3001aa880480806ca100fab88078081cbcd0008f880425db3e4000a080094f0965a08032020d8c000c0801d3f01810c801020058c000221c8c000042b5c180038352258002a0f406c000c535a24005a7d8c1800900800dc701f6788004080187d00108080140807e6b00ce78802e0533dc000608caa9300003080140802a97019388807c08001bb03c3f08020080002b0800655072fb1000c080164f000c38813808006f1005f38800a1faebc01282b2884006c08010a3139a54811e8f5fb001ee06a18c0444794a64006c08009590028348028,
  0x484b0004208003f1003c3c80080ce567100000480e808000d308001250363e500f2080033709af5880e80ae7f800b00802e6f002d28800a08005092491a4805016966c005a6af8b0001c076f0800d20414fc01a608002e300c0f8832807a3e800ba0803cc703c93c80260af8df90000088012080006d08002bd04f13d00340800d87006bc48002080da15000d78801e9b4c4c002263a60800020802e390178cc803c4d3e24000c0839a4b00007c80120804eb3039ad0809015a2d0000660082400586febbc0036081cd2d0002e8802a08000a3018b04800e02fd88035e080101f0f26ac800c080109d125424801408003c7009e24800a0800773094608801e0f0d2c0006080003508001b1062b81001acc548c018ad10fb801640814dcb0000b080cc145558031c0801a11017a6080260748f4003007b46c00760800ad9058d2880320ab95c00166bdbb8003c66c600000e,
  0x82f90300010480ac0801a05126d74812c0800c3106ebec80ba081bb81000df8861218e34c000802a81400b80692c400620802047000c508006398d2c002e0800cbb153c4880260cb35c00101a67b4000c3da0f4004408008330404a4808e08000ad0c882080080bcbf0003c45e6a8002a12adcc002a6ab2f00048080293f054220802408e668700002881d8080018dde21a880120823e8100065480a40a360400540c25940004080038bb6352c802407514400aa098a22f0000108322080070900254480180801867000fcc803808000e301750c80287c214400200805ebb000c64804e08004cd02b2a0831008005b3049ec0800e080c3010001ac8010082e97b0000fc801a086591700005080a00800223017250802c032ff8004e671264003c08008cb079f9c80640804243000bac806c25df64007a08043a900097081242935680026aa2ad400dc080673f007ca4802a,
  0x80bd9b00023880c40800029a2b64080e00a958000663fa35400a20824c590003b080a608165f700027c819208000c102940080c615fb04008c080014b3c7394800c09f041700001481a20802e85008a0081fe20000130e7b6480024cae0000180c7f70000ab1aaac001401a114005e4f8a38002c080f04700038080121f363c000a08001b10ef5388018cd08a8000e080078b02558c804209c1d2900000882bc08003018a7e008168d243b0026c080c8810002c8815c08d3f07000020800608018a7001b7c8040080e0d700015c800c0800b47159aec800e0436a0003c8bd45800cc9cc2900096080103d013ef4809408000ef015c0c8054080103933ba5480cc26be6c001e08020a108880080b6080176300238c801c08035a1009b348014080575f00140c802204f71000780803551001b0080080802f4b003250801e080e7f100169481540803d750023dc8018733bb400327bfe18007e,
  0x809b630004848040080010101497c8098993f5c004008118fd0028ec81040804307001d5c80660822a27000b90802808095b9008340809e50014c01bc0844f5d00028486d20451b80084081c445000aa0800a08097b1000744801e08117ef002df0803051bb5000060b26a400300800d8b00768c804e06cd68000c05b8300038096a79d0000208010080002f080016723a60100080802af1002e108030080244d090f1080700893abd00003080980800295093b80809a055e6c016406bbc4002e080009502c71880781c49b80044020870008202724c00600805315011b2c80e408029c30031bc82280fc57c012608070ff00fa6881640800db701b340803c01a938015a0808ce300fa8c8050039b84002208000a708002390655b1001a23d2b400a2026ba8001c08005d500870080140812ea700039880ac0802a0107bd80814a228aa40020098174001c080062b048a5c8042080052f02d0908014,
  0x132ba000d8a6587000620824ec90000ac842408126d700059483e608037a9003548801e03230c002804dbd400360801fe10250e08026082fa8300046c801c08fb9db00003c813808002a15100fc800c4a1f240026039c08001c080683b00375080143c85e8000caa9f90004608000c157da04802a341310005a0858b3100008480140bbdd400c608041ab00050880100d2af800185220780006080017b0996e480060800f43291f60806c08048a1000f488032080050b0041bc800a1665f0003e8a64cc00180807295010f1c8036168a480034207450015854a720008818be5000740800c5f01542884b404638000aa08463d500013c8166080349101eea081521565bc00402d852c00180731dc002a069d98000c25f860006c082c3d1000258800202a824001654f4f8000e0802345000a5480540801f970869bc8060,
  0x77ee00001e03fe7c00860dcf48007608195df00092483060800a4901adc0802408000430800223152fe900aa08013570e84cc803c0a909c0102026f08009a0821acd0000cc8066d77618001e080752500138c803224b998000485e9000098080052702b570802a08b21c002a080005308000df0b936900420800de500161c804e080f599000568800608001bb009b84815a080035f5d9a0880c806baf800300e01580034111cf00072080007108002390975e5006c0801b3b0050c480260805197039f5882d003cc080270080d82f007bc882c408000fb022120802e032d24007803a284001e080d9390004988018083bb7b000048803208145c70036a4809402ea04000c26a6fc0074080d68500262c801e0802861006b60801e1e770c00c0182be4000a08018d700fc30803208b1f79000014806c0801675000c5c8004086b84500008480a8084342f0000b4803008003130588fc80180419340006,
  0x2a2b8002634dfe400104639a400180b0544002a08013bb0015d8800e0801db717848480220800bdd00226880d2d5af8c0038025ff400360801edd014a88803403ed30003204eac4004c0bd72c003cd89b7c00fc080344502de04800c968e140008049ae4001208cf7a90000288018392d2800280803f3b031f988026080427d0006ac80d208038990661d8801c08000bf0296d080620801b23007a9c823488b58c0426142b8801e6058304000c57a75c001208010f109b2d0801e0803c1f046ce4801e0800751c20308804663bb2c0026082644d0001c0805248d80c001e1195e0005408002dd080055d00f22900360800dc91ae05c805441da7400080802e8500152c81123e70f00018080079f002c40806612c21c00120bd030007808331cd000120805a0920cb500002480023079d8003c46ac30000a0801f4b02cc7c804e,
  0x8162d10002ec80040314c40012080026b080042d00b9a1000804ec7000180800265479ba080240816505001268807c04ad600026c37bd400782f0fbc00d60be8a80062486fbc017a0d7000005a03d43c019808029d70dde24860608012b5041f50803607a534002808007cd03d35c8008080685d00c3ec806a11235000720800ad903b82c804236d518005008065e300de98806a04dab4001808627ef0000e4803207550000060801cf90008e4802e08000c508c028804e09ba24000c08039dd0392c4803c080102501e384803c0801d1b1a29bc80960801381065b088012080aa570004a48006080ab07002118803808078d30098a880be080078d35927480a4080afab0098ec800a01eb70002c0514e8001e465bd400240800e2f00253c80be08006bb2b88b887ca19244c000428830c0030080af8b0007bc8018080c7570001bc804a1b52280054080857b0077908034,
  0x1e307c011e0800d0100f528800c08007b50027f080080bd1a000c0040b20026e08096a9000cfc83f898d2e4002a0800409b9fa80805ac883dc00580800dd3025134805408076690085bc80260850453000248811408009f702f900801008005150ba7e08014084f0eb00005880040800a21002610803c080067f408228805407d07000623478940046080008b08004e1047041000c241e48007e0807d1d000504806e08005fb025ed080180871e33000020801608082f1012054800e0801393000e08801087de78000608000fb08002230282e5003e080460100043080dc0853bbb0001f88006bdae9c0024080032901491c804452e4840010080010d3ee17c803603e8b0000c0dca58009c080002f0db24081942474480364643ef0019801a220020a0800eb109495c804e08066d10170708008086f9830001608034727f68009008015d70090a88038080083f005d98800a01a25c003e08001eb0090c88006,
  0x8039cd000cc0803e97cad400d0030dd4000608040450020b8806208000ef08001b7013355000c0800dbd00c6148042080010152d8488094081833d00045080b6080020b0ac684801eb84cc800900f4168003a080bf4d000bdc80ec0808d790002d4800a080009d01fff8803c0800f31012c3080780802405004e00803e05c774001c08002a10085148014080a3d500095c802416a05c005e080269f08922080240804109000498813a02b72c00f40282b40218080052741174c81a808382c0020080064d076ce4801294df48004c0800c11026d0080360824055000144844a8f160000780801af302f670805068af10000408130450039488008081fe7f0002988012080082325fc9c800c128584006c0d811c0004c0e09400420476580018080552700037880bc55d7d0004668c5d40008080059f0157ac80d60310c800142aad20001e14a14c004e021d7800a2,
  0x1fa80001804f850003c0e6198003c08023f30087e0809617201c006008000e969adcc81a206aa1002c42d2418003e8bc72400820806f6501f848804208002a5a4135480e01e0c8c012a02a7b00048080035f010800802a0804c9902f0c48014080a7b9000614800408001910a8f6c80920805f950107c8800a0cf2ac0024c9f57c007a08036bb003f28803408075d9000f608072043ca4002c0febcc0012299b40005a080501d021b24809a01f4e8004e0800595524f9480140804d41001db4805208001a5082ad0804a08010f10e131c81e6080021d08002410265d100420800cb306cfd4802a21ce1802d0034df8010e080594d00a4e482bc081d4b900060c8008080044300bb94803c10cb4c000a08002a5040308805404dc40001e080096b071c348038308504002a08016070014c0802808629dd000150801208008e11c014c8032080059576e14880280819f390019c8806c,
  0x80064902d600808a0839ef500006c8008a3c03c00640f8c64003c0b99c4001806420c0054d4cc64002a08009f711d2d081800c957002760807217000264848c05fc0400360d7100000c4ecd08002cc6797000220803a130115a48050080a47500269c8028080149f08a024805c081cb490000ec8018080336b03a72c8018080fc9b000494801e08004cf010f788048380f48003a080d08100219c80020b9900007e330eb4000c43112c0006080a3870051208024039548004208005b356ab44803419e24c0002080249b000b38809c080a9a3000230809608011ab005bf4814a080b46700415080960800cb9043ea480224f794000749f16b801840803c1f000f9080780b59e0001e081cba9000234804a080038b005dd080462b347c008442f3cc000e0802fd10537e080be07608c00ce074df800b208002a10193a4807804a28c007a,
  0x4467c002607514000be080024104fc5c803005024400aa0800e6b07157080840801835002f9880242e184000460815f7900266480060805f5d021798801a02a04400360a3460100000880964c8f8c00ee01cc80005c87b52800040826099000cc0807e080e6ef0063cc801e092ff6d000018808a080005308002dd10cb55014a045ea000260802bf30033f482e808000c508000e50124b5035a08004bd1baf7080120828bbb0008d4805e078510004208280c004e0803dcf046ef0801e3cfb94001a0804f2500a76080301351c0001c0802d610017e8804a06856c005a6d8a40015c0a04587000008801c08001eb027e70801804b360006e3b2c94000a0adfd000440811b2d000598802e08018b90ab90c804804518c00cc1a8c14000e080006508000956d55f90016080019900d1c4803001f77c001e0342c000068801640036080649f000f48800202a56c0022,
  0x800745019e28805a1d6abc000c39a274003406be74001208004071790d0801408001c1020b48800a08008bf0026348012080684d01f830802031dcb000c0081fce7000430800c05c0d800060805a95000c44804608001df00bf40800808003553d66f0802a92d22c00ea0801feb0011188010080808d0038b8802c080296f017c308172080046300c00c811c080470f04c294807808001a3ad83f4809a0800821005250805c0270b8016c0687c000fe125dec001208025cf006860806409fee800202ecbc800340c039000060800373494d3c803c51c62401880816fc70003c4804e14168000180800773418a30805a0228340004132a14002c87e17c00344a4d1400e408007273254ac830208023f906395882a6093bd400043f23c4006c0595d4000608002f534299080660800053031d948014b394bc0036244490016c080445901aad88006,
  0xec4d0001608000e31a781c8012c52e0000243bcbc80072082d1fd00039c802637f7a800a28f028401ae08002e702e398808c080540d0004d080b204d18401b295add800185a38d8000c0832a29000140801c08002dd55879880560ac7bc00280bb4940006080144d0133808018080316100057080740820cff0004888082080005908000d3044cdd001e8e79e806660802011023f04807201d748009c0803bff001440800e080061f03e7d4804c08001010113c4800208080db013358801e36581c001e0811f0002a080058100472480c4098d240002081a7050005f080c008114a70004f0801c08014450052f8801812343800f00800b2d018918801298feec00480801c99001e6c808c0803fd30039c4801807163c00460802417000de080500816a330003408024080706300038881fc080006b058b00818c82a478047a21d6ec000e938db8005a0800aab0056fc801e,
  0x802bf30049e08020080064900bc208034cd0698002a16fd1c0042298ce000983aec7000ca0b0304014405810401b838b894033a0cae30003008001a30345f0803c6af75800380801e2f0c5ed8804608005d5004fbc800e0801faf008a40801008001c1027a20806e79f1b40006847ef8002451fd100018026cc0003a08124cf0006fc8044023794000a080094321bd30801808003370f720080260800fe9039764807820293c005808003133716948230080df7300067c804808007450ee43c80d804912c01ae0803e4105d64880a40910d001481110c002e8080199901b6f0802c10000354af6d8804c0804859002b80803c095f4d9000018801e024594009c0cb1240012080038f00489080a4117a48000c6e141000b40a9a9110000088004080071f47e1a080a4080074b0d8ea8806608024df0c58ac828e48b29000240801ef7001948806c,
  0x46c398005c918d90001e080cc430006048084a4452c001c0856cdd00012c802a3b6d60002008123730018e08004044898000e14c26c00c60801ec5004790806625d2fc010001c4c4004a0809fb3001ab0810e055ea4006408001df0800371017815014c08029c3007eac8028080069d02634c80309cb214000608009f7200f28806e080a7bf00ada4835e2d5a00004e02bbb4001e080153d11188880740803b1100c7c0808a05435c0168085ec0300005c802e08000c724a8008020080097700794080d212e38c005e080010d084ea0809656ea34007e080025104e318800c0967e0005c08052b103203881981c7f38020a0801a3f00124c810e08004fd3782a8804c080004906e7308014025508007094de980012049764002004268c004c216c2400020812c71000e3880041c6fe0005a08001c1025cd4801e61803000c608e98ab0000548042,
  0x80b5010040748012575cd00020039530000a082784d0000b480620800e7d001828800a086adf900002480020af0a0003a13986c005408f8e15000024801208003a1003de080260f319402dc081b47500044c86f60801a9304a4b0802a08000650271f4c060081a0cb0019dc8016a0cb90006c0807edf000258800c045900000208449c90000f4804e081b42b000fe0801e08a95b3000034801608011630012a8801808001af33f0a8802008063eb000a28800ad79484000c0406a40030080030108007c3005ba5001440f72c0022025f50000611081400120e8ce000c00800257594a208050080e5a300014080a8290f3000822b12bc0020080207d07ced4800a080037312d33881bc08019331f88a080cc080555b00607880e0080cce90006c880348324a0027608004bd246114839608009fd65bea880141195a000128ab9840070080035900530480561016f000286d1760003c,
  0x5725380012022bfc002a0800b990097e080800250a00016080017f029bbc803c17898c0018286cbc003801e62c002208008f52b7ef8800803e9a8007602e19400265757d0007008001a38c3bb0800e102554009608002c504b038816c01be70000e04b9040094080164f0116348050068ac4014e080005908283080424313f400300801549063f0c802a0806785001f688078a7bbd8003208013d904e8a4803a100530003804d66000180a32b0005e05886c0012080b25b003cf08002060c7c0010081a231001aac806813403c03a8080028d70539483d02c5dc40038080637700035c8036061c30006408cd18300001880420808231004e0c80021d69c000d8db5e90007ea47c1c00940df284001acaed28000c096aa000044725d800cc0800a93008b80803e08061ff00026c8028,
  0x36e9c40054c848dc003e080036d078bf880ba0f66940102080bd0d0001d0802808008c30027c080720800dcd13c49480380a6bec025c153a140014081b6a90011b4802e08004a317e890810a068df401180823dcb00009c828a533d0800dc0804fb70040e080ba08005cb0c2a24800c0802b2701d24481380a5dbc001a041050004e01b0d4001e60e2b8002408113e30004f0800a0c468c004e0800b2d10b360802008040a300142080a0080002f08001d3186061001a082df9d00017c80640705e4003609124e9000048802c0800043078c208004080025f01486880500a3c267000008806001f178052c39a6e0001e1de04401a608079c90046e88090981e9800e8080015b066be8805008000e50105b8800a119ff40068080430f03b914806a0869d630000f0808c14f75800a8341ee80018564908009483d1500008d84700002202fb140012,
  0x80486d0026c8803a4308fc002603ca28001c160fb000383a5a00001e2743dc005841306400248a4524001e086aec1000030803207e7dc0004020c0400661a3988017a822dec016e080076d004758803e0801b5901bcec80ae0af450000a080022d01038c800e080240b04018080540875587000188800603426400360ce320009c1d6738001670d67c00300f3aec000621fd50003008ed25900003083c87b48a0026208001bb05ccc480542ce29c00360800dab0027a880560800ec32edd04806408033250005f48038080722f00eb3c808a08156590011f08028871c80002a080044904b12c808008004194397e48004069eac0050053fe4001c53ce74001408053f5006e3c80362d83a8001008022f703f318806e0413d4003608112b70003b0804e10e634004e6c7ca800180800a210deba8805e,
  0x4b8f980082080134303bfc4803e1c61a800a6283c74000c080179b00e39480622d7cc0005408087a9002d0880588818c801ac08005d1210170801e0cc42400040800481006abc8044256a5c0022164880004a3133840066080094d1239a080281f0d1001da0801e9500771c845201d9980082024d740032084aa7700019080940802113007d88803208f282b00001c80d808046d3003e8480762e5f48000c080637d00e490800e08002bd05a2148072377590003a08000a32cd0e48002080078d03bc48803c0800a8b009460801c05f028000c08826b700003080600805383000750803205e1a4005a0809dc30005d8802e08004250134948086080018508001bb098c510138080045d008f2082d408030cb001848801808ee2ef000018801e08011d7005ff4802a0232f8004808025ab0022c880200b22991000008808a082737300007484da08015370014e08012088274001008010212c9ed4801a,
  0x8001b11e7da08090080961f000600800ece3674004608bcc8001402dfd0001e06461c0040b2892400985c61bc00100801d23000dd48048569e5c008009a27c00160804c33000828802602e1440036080031309fe90806a0800a6707928480080812eed000124800a098628003801ab7800d608090af005b4480b40800ec36ecba486f0a416fc007e0800eb7005c58811a02aedc00b035630c0078080061701748c802a022d8000305ce1e000160800ce385fdf480084ba0cc000a04df10001458cd68000c02dcd0000c43a3d800460320c4006e080269f0c4ab0803acf7fec000208019fd00272880480800c8900e33880040800e2f02eb0080141cdde80052081b54d00198c806208700270000d0802409a29801d408c3fc70000808006649afc003c0805d410004348018080d32b00232c80fa0334f800f8,
  0x8009f700189c801408000ad06c8cc80280800fa108f28c8044080bd9d00019480640800ae5007d1c80383b5ba4001808164650000c48004094b22b00000c804208008590c55e080ce04c54400ee0800f7f0031f8807a198c5c01960808b910077888062622504005208001010907e0805408006110b422882600804121005fa882080800af1001788805608076630013cc8066081a2a30016d0801665f30401980800b890ee32c80a40f9b84002406089c00220b1b40000808004fd005450801c3db918004808094130007688024080124100ca2080744b7da80186080608501d03c81900804b650129fc806208003f1557f6880062b46a4000408020c50264b48066080582b00ba488068080ad5d00b488803c01d7200018070870049c08017b9005a18807401aa500090084eb2f000310800610000a76482e4809a080017f13bf30801a22f69c000605fe700004c03cd8000e0800f4702c9e48076,
  0x8007eb01db08801e053d0c00e60800a2185f100806602c3e400641967ac000208000a7080010f017799002808030a90088f88074083ed070000b08018080b8c700020080480803a0301037080c6081603300089c824a080e56d000e70801e064df400240c45b400240800f0b2db78480ea0800377006a5081080248a0042e08012c100211c80e208032b3003d8080360d9f8c0006022f68003805d18800821b105c0050080033d00a424800a080430f005820803e08020ed022e648016080224f03f6788008080d823008378800c0b1f1000461f7b5c000e0255c8003c08013690025f0804208211a90000748036080183500650080700800a390929a0803e1880d402aa11e9b000b0bdb2d00046077c04003601b16800e61cb64c01f006ec1c009808002dd0120a4808411062c000a4e5a00012253da3400600803f59000a3c8058046b0c00fc,
  0x80020902852c829208006ad008778803e075d6c001241d458001c086268700018080600800053080011515f6c100900861415000120827608004ebbe03bc803608007cf0143b8800c6b03d0001408049e7000958807e08005170800773003125001c08068b1005f4c804a08034690004408030026a20004006816000142b5da801b6080611b00070c812c06b78c003a276000001e08018fd01c50c802ca4ebd4001c08063eb00aa348042080384b00c39080d2080010f0800185018cb50060083ecc30003e4806e0805d550028708150138490005a043a6c0004041d3c00180cd2cc004a04a2d0000c8b1c180054316c900052080020908003fb00722502fc0c8c0c02e20804b8500dc9080428b095400ac0302dc01380218dc0038080018d03e48c80100812f710001ec803c093250b000024802c080e7670050cc802808002b3b97d74801e037278001e0800b290016ec800c0809a9d003f84804e,
  0x800301010b18802a02fe2c0030046d1c000ca3389c0036029fa000962b0a940030080254b04d514802a3ca680006005dfc0000cd72518009601ba740008042a04008408010a5003c1c80c60806ef900dc78808208000ef5312f4822402c08c0112080959b00019880082a8a28000c0800e754c18c0800a0b64b4003c02b38c006e080f067005d88806a041cac002c07b52400280808d2300045c80660800097089bb0807e17df5400c0121b9c01a60fe6d802920800f590f2a9c80080ae77c00220804faf004ef080360806023000c0c8006080006506c948806e08000e90800329011235002e01da6000d46743a8004c0800ed502ade0800201fd24007208067130151d880240244f00034080146b0427f88012221514000e13eda800301326e8001c080330700087081681690e0017c0801fbb0500c88156,
  0x2a2f4004a029768001c0800923038c70805c0802d3b018868803a0801f7b002f9480b425f6d400083bc584015a083b003000558800805bb6800105a73f80086080b26d00028c804e01acc000040800859018828800627d314010408009770f89bc800a080218502a3f080a808002f965b2c080fe0790e402040802d9d0006ac84208c7a0c00460d4910000e080220f033d3c8006027d88001008004a962cf28803c0811dad0000f080483a2ea0007e85c4f4005a0800a9703537080540e45880030034d28001e1b7434004a7c18180082428c94005a08001bb080021d0af021001a08003df229b74801e05e0100078080017b02f08082f206102c000e08c180002e06a9a40054b22aa4001a0800de700153880460800c8900246c80563a5f70006c7579b800f60801d870aaee4821c36bc2402160351c80028,
  0x31b44000a080276b001278803c098d30009007e2d0000608211b10009cc80a208659930001e0802c080025902153882ac0a07fdf000010804208002c5053b848028082741500009c802c080d21f0040dc8010664e24008a0615f00030023190004e080003b080033710c38d00420800f4d001ad0801208754c002a167028000e08537df0002848022080363507e4088078080d0cd0001f88060085445d0001c880fe08005db003c7c80ca7040e801e80474f800a80803f650022d8805a0802e1900062c803408001337c008c8084097fdbf00000c802402d564004e0d38f000060807dbd015c54802408000d30e040c800e08785e30000e08022080003d437f1c80de080143b0010e0821e0f007c00340904ec002c08020e70a4dac80a03c6d5c02c60848f19000038801e03694c007808017c90234bc80e201f5a8000614931c001e0803f41001860802a027fb401700801d4b0010548058,
  0x8002a5028340801008002776f4e6080f0080152b069b4080440939f5d000038803c22c24000e808002f5008d9082a20800a3155793c83d826987c00522b89780072224934001a04894000280db6f00012080188504f5cc800c02063400a2080c9e300117080080806439000fa08048080051101fc1080062dfcf4007259cce0000a7e7c440006021e4000b00800737003320802208001d3542e2c80f6080095f594f90806c083e5eb0001988014080276d0007f080600800b29001510801608004c70b7ffc80685a266c01720800b9300fbd081dc0813b6b0002a883840800b6f023ff081b00802897017e108034080229d07321880e61c74dc00060c64300058080b01500060080360347040056d30a48001e087f1b700014c806408002650d4acc8014080d84d00098c80040801393053ff4802001a524002e0e55d8001e0801d9900a80c800c2e382400500801c2d05cad48024,
  0x55b740012080358f00e6a88096080293f00763c80766ca110003c08032590153d880840800097080016f0b70f100380800e3b0039e081b4080380b00e2c883240800c250093f084d4082b8ad000738800608780d30000b4805a08003b305f2f8802c0800fd9006430803a080044fb4a7f4801e085f8000080522100084882ad8001c080145904dfd080020848293000034802ebe1610002c08005ad01dc988012105f2c0004061ac400360800329009c6080b6084c8d10001cc805a080002b06b6c08072208d24002456a4dc008aa2cf8000240803d37000da8807216a80c00b813ebf4065a212e50003e0d2104003a083ecc50000c0800e180964002a01e2f0007e1b8a6400120534100024081e9a90007b88012152044004208126ef001640802e3fd59c00ce0801763000f2880340805b1f005ee0802478f918004a081034900199c801e080c97d0010588084,
  0x78d340214080878f0016a481402a131c005a5c9d0801c80f2a88027ccb8750015c08003c700d8088052080091d169c74803609c17d700001880243078000024d6a718008c2f2f60000a080375d05aa14800e08089c300cf50803a2ad3ec000608001f3bacf3080ae1786a4004e0801247001ab8800e02807c001808004e1032c8c8004399774000608054f700046880b6127ba4004608001cdcea3608120181c200018080065300b91080aa43972c019007089c023a08007ed01018882825e8c840068095778900002c805408018b301ca448006080132721a6c08066195fdc00180801bf7002a6480120806a75001de080ca08003ad04d43c80ba080160f000ac880086c3538002208062a500066c806208021e905708080460800199009e34807a08008c33a9f0080580802cdb052ad0800c01a5f8001426993000240231880066080008908004cf02e66d0018,
  0x80036d9ffed8804608002dd12d434806c080b107000384805c0807baf004d9c807e0802f0b0036508424085ed270000488006080a7c9002244803055c59c00084fc39c0016be0a40012c02c0b801d608002593af11480a80865615000064801c080078dadb4c4801a291e0000c60803865003d0c80520745b0001a08009f50634fc80040804451002dfc807808001995976cc806e08033a10045e8801c034ef0002a08087a90001bc801e08015f7001500807e08018e501da24807a206650003c08002510220e8801c080036d2338e0813a99af6c015a08004d500a8488450080876b0005e8801806976800aa6d2424004633a488001a8ac4fc0018080d1810005bc8018080004f03afc480104a907c0060ab1f5c002c156b8c00061e5ab0000608077590030d4804e03d228003c0800a751175f080101031d00032080259d0452d480460800e9b0d0c808024523ed80122,
  0x2750400b60d9150002203d68c005c0800eed6127548070081d72b00059480ce082f5e10004b880a2080018d080025901f48d014ebc9fb80050081386b0005d8804039ef58006008002dd15577880621b0ac4001c08000e9080071f01d2a50144080060d390e348018080b6ed0009b4802a08197290000f0803208006f701c69c800408001b1080025703acbd000e090218500003880f466b8200008082b9070002308108076d0000129ebf3401a455124c00280800ad906294c80f0ace5ac002031b19c00120806c6500890080126480d4019291451802461d8034002406ba4400821c43a0004e0dd454002c08016f7004d24804c085c5f1000114800c0807e2b004ca4806c228d2c00de083756700061880800807861004b38804c08005931cafd0803008e1379000030802602984c00360862ebb000088804e082a8400a2b9f558004e0800ffb2743e4801e08f214f000040803c,
  0x801877005b8c80445cffbc014e0f7f3802a20809d01001e94807008001391175c480fe08009490ffb48807e081bfd100060481ce0800a6fa723f0815a14d18c001e080009d080017b041e8100060803b390073bc8018081d7f7000444801a080059f00da9080e20800c77025a1c80200808b9100649480240800be9009034801608015bb2acd08805a6b6b7400020929e000c00826779000b2080040800223059dd88054160a700030510450005c28b508006c1c8040004008000bf01f44082840805c47005e28823a08049b5001ebc81daa92df0017823f160005a0801e3d000dec801a0806fcb0006c88004bfa7b00078080028714cc4080360801c55021ccc800808014210601e480302fb79c004030000036f0d0c803208004690fbf8080280f57f0000223f32c0010080263f000ec480480800ae56d7b8c8002472648014e08091bd00020480380b91a4b000004801c0801ecb0be3bc81ca0801d870edee08232,
  0x800833d7c8f8801a080430702321c8036080060d02a7a8802e3306e4013e08000fbd2e1c0806e021ac401da0a2c201000010827c6a8a780064385890009828ba40002a26a70400780801f490008b4803a08017e90262c880aa0844f40058c6d344000c02b0d4006c1e03240138b7258c0036080a829002808801a0800287699c04810802a9ec000408000e308001af0372fd00560801c2d000a40802408005d500aa7880180cc938002206f5dc002405a69c009008045490009fc807e10fe600024080addb000f78801e08008a50086c4802a08286490000d8800c08003730a0ef080240ad1d800ae09e9dbd00000c83d41d7c8c032a04fc10001c66f5b8001e0bb5fc005654c25000040807033007f6880302f4978003608004a95b866c80269843700034081d5ff000198800e06e584002407468c001005c9f4000c,
  0x8000bf080063d014d4901b8060bf8068a0800f2502faec80463560e80044080b4b5001a00800a3a5d7400d85c5aac0038080007104e8ec8018080619300aa8480100f3774006001b95400120816cc7000108800208017a500337c80180802b13083cb480b206870000027d9ec4001c0800ec300414c803e08024c505aad880460823b150007d48026764b10001c08009ef335478804808bcd47000018807e0802ff50271d4800608000c50283e0810e110e5c013409ae8c020408ae8230000ac834e08104f9000a888088031d58001e0814cc90006cc800e080163d005770803a0800ab506669c801e0d23600044074798003a01dbec0018abc38400a20805c75004a70801208002f5080033d009fcd0002080288000a080062f03c9cc801e080049305878880722be39c00389f047c0060080067f478fc4801e0d3ce8000ad1004c004a080080500298080600801a8707c2408004,
  0x1ccf78004e0879c9100016c802a0801bf71517d8803a096da400b41bc774003c08002b30129b4806013ccbc000e072f28002e08029f3032d24809283fe28003a08058c10086dc803808001250fe23c805e0806695000468808c2f4370007251568400706f7704001a118028003c0801367001180802827b37000142dab680036558acc000a3b9448001e080032b030c9c82767666e005c40d3608003c08024dd00c120801405f48800720803a67000994800a08002ef095f40800e080a57700139480641ff2b4002a0803cf102eab880320864ee90000dc8046098e68002c08044bf0226c08012080cec900643480423525f80072080dd230016348012080050b0b6d5080520800ac10ff60c800c080890b000d7480560930cc3000028802a080036d0a9924806408001a308001cd068ea5006269c328003009d3b6d00000880248177600018180000b7d01d0c0ac,
  0x7cb52000940802cb701d208805605d5a400060818049000580803c02c2d80010080e567001608804808088910009188078041178003c0802bcd04ca708008082899d0000a080167b6234004246a670016e0800b15080c04803808003a908005b300544d006c09820d700001c8114457a840004080006b0327848002cafd78004008004550ff948802662226403cc01bf6402d0115dcc00222152b0000209202c00223aa6b8001a1937b4003a9eb9e0000e9c5c74000a08003d708004cf00459100022eb574003608004639afc0080520846edf0000b4800c0803307001794804e080155f0517988014148e8001300801aab001e60801208e27b7000024800603e010007809bd00009008001fd736320808a02c7cc014a0801fb509ac688018080078d009f488042080003b41fc9482761a67d801e80809127000c68806ab147c4001a048440003c,
  0x807597000b90800a080074b003a5c801808002a100a32c801a0800e95002cd88004083ba4f000090806e0759ec013c080026bdd0b448014080730300175c800408d34630000248032339a88007651c48c000808000fb12a5ac803008b43c700004482260e6c4000240800ac100dd58801e11955c001208023bf00ea788006080043f0d70ac809c0c2d5400b008021970076fc82702c23ac02ee080014b0335d8821ab57814004401eadc000a080002b2c1ac8804403f5600070080021d07a580800e0ded04002208004d50ce0a08014081397b0000f8800a216444002408000d3494c7c801202b2d8008a080040f020904802a99e6d0004e0802ee700846c806c0801615004f4480b65aa69000be0804d270328d4813a8a8fc000548377b800220803b9f002604801a08006a35c0aa081d80813dc50002d0831a080091d004c2480366bf8d002682a000000360848cad0000cc801a,
  0x8008ad52938c802a0808eeb002640805a08004250035dc800e434f30002a08045bb00206c81ce08066d100080080c6080062307432480f4080103900149481ac2b747c04b60812475002de8802a0802b8d09040c800a080002b0bb620801e09129c300003c80aa0b5db0000a0803be100164480660805bd5000270803e0808af1001bc4801071e38c000c0805e6900027c802408000d34a5b54803208002e302f8d08010080014b04095080360800a63062fdc801e3847c800484becb8004e081752b00114c803c03a92c003c02baf400686ef054001e08237370000e0800c080023b0093288004080127d45228080200818cfb0010408058084a20100003080e605df740046666d98002008002ab5b8cb880520a3d34016a03dd80005808054d101d31080240801051158fb880361febc400020817b6700018880880800175050e3883a408000ef080014b011ec102d00800b6f09efe0803c080047f00f298801c080089b0062708050,
  0x800943002520805c0803437011af88040092988005a083ea8b0002048042080001d08001d34e6ab100361565040008037d3c002a08004550047208012080127300361481fe08000c51d078082f808243af00057080a24c2ccc0038080015d37f67c80c6030850006a92235c0054080a03f00162c8050081e35300073c806601c4a801e408000fb04f4a081281062b00078023d20001c08018b90ed9a8806e09b86c00040ffa2c000208053450013c0800a080063d00fef480300bd15c006c080013308001a500e6dd0012bcd33000f2080073707f15c806608001e708003b9022661012c08091850001a8813e0800059080033b071175001e062e30003a73f0bc00de01b4e0027e11566c0046080136d012ac880fe03c81401a22a66d800e0027278007203aba40060074764002e0802a730b0ce880546228f0001e0837aed00006c80180811f39000f6c800c080267b026034800c,
  0x1500780042080024100f564804a080df01000c70814a5df2d400100d5da4003008001c97df6dc805408007610039fc8056020018002a0800511004e3480120801a210f6c1080a00803ffd0116d080180800df323d7808006599e5c00246b36640042080050900c0a880660f14c400204043840006080149f186f50800a090defd00003c80680806c2b0059b480b4111e3c0004497664001895e2240008080003b08001259446fd008e26676000ba14afe4008c036184016808005d1008c8486b208010c1004e60801a04a5dc00360800d13005080800c09bb48001008009a357fdc8802c080be8d000130800408007b50123a8807a16a7c40018080177700155c80221243800018080009702b3b080d808024850021608038019f7000360d8ac400402375c4005608001c103093880360800ad9006a3c8006a4f020000c19c288005808178d5000468803c,
  0x29bfb0000617de94001225f4a0015e2d655c00be12e028003854b8a80010080756b005fe8801a09caf4010c0800ed5008b8c801408101110009dc802a045f10005a03848c005a080119b0210e880345d0900000c0d51c8004208006df123504803c0848667000294800e08003f10ac1f08076080020b07598480480802dd3017e2c8162085e2550000308360080128f000d50803e08029ed0528c4804e0803b7b01647880f61a443402d00e641c004c080dc3100014480060800fd1001e78804a08000a7027a0c800a04e8a000420d616401688ef29c0012080968f00fdc8800e1174e400165692e0001e02f5ec000e4b1918002a0841ab3000514800c0800115023054800c0dde840012080177b005c60808836c870005cb68ac800662b4d1c024c080115f001d9c821a01d7c002fc4bf388001e0804e79000ff48052,
  0x800b23b84100806e080092500c284803a8d3e70002a1eeb2c0044080048b003a3480c0735bbc0106d203180176080b58d0018dc809a064368018e9faf9c043c080017f7262f480560800ddb006c98801c0906ac5000030801a08032b3070c5480180800493024b248024098dbc007608005e724e1d88020080502901f328803c0802c1700452080220800bc31f9f5c800c218bbc000e396808000a0800137080028700df75000608009ad8e0b488020314ac800d208116dd000b7480c0547db400220801697000de080680800b89022f30804c080258d0fbe68802065de4803f008002f900749881e60ab0bc002e0818da50006908030bf7a500090080006d032670c00808217ab0000a08022080457700048c805a082a24b000108808a0810b2f0017f480963513d8000808024d904fcb8802a080085319dce480520800af3055b60801e09eeb5d00000c8024049d7c0054793ddc000608000490800059147dc9006c,
  0x7eecc400c8080079d006904809601f778006608018d900472c80400913a403080a2904016808685570000dc81540800107080020b01f02d018816dca4000c0a4a14000a0f42780086080050b061b74801e08043b500043080461b68ac001a035ff0009c040b280016080e2fd00024c80420cbd7800181bdff800120805083013ac4802a080141b000c6080248047980032260c2401da0847fd5000340802ad70bdc00a84f45cc006a0e3358000604c23c00143fd92400820801aff01647082880805999000c008330080226300126080560571f4003c0e817400042c37e4003860d214000a080092b020790805008054f700043080360800a6100763c802208000610296a080c808041bd0072d080060807c3700136480280801459003abc80560e1f38008808014bd0028c88002080174108640480ba833780002a45d8dc0016,
  0x141f64001622e150002c049fa80034dc45b00014099598000c080050b144df08030080011b062390800a0800e8f012ffc803201aab800c01802c8015c15ad60001c13afb8001e08005ab523f44800c03b574001e0802e1902cbc88008080399b001ca880b806d1e8005c1d0fe000061ee09c001cdb17f4001a0b0c38001e0b824400b4056e0c013022ce5400660800b99004b7886b00e2468001617958c00ba081127f000708814408051e30014d0801818ed60002c0803b59002368806c02a17000160800529008f4c8008080202d01dc54802254477000080eafe0000a0801e0100759c8026c4900000ae08018c700b0748012022e800024045068004c0891a390000608012048edc00140808ca7003a1c80160804bb30015d880860335bc0042025888002e699f24015c,
  0x80a2230054d88170080025101e178817e01b4a4000c15f564002a1ef480005008070270142a08090080b9ad003040802e081dfc3001584805acf5a90001a01b9040078c1631c00640800e1700ec7c806e1aaf68000a59de7c0068080035502744c801808046330003c4819e0807f8d000238815408332170001508150080016105955081640802ba9046228805808052eb0006488006080103f282354805c05e5c4003a337e6001400800b1b3cee6082be0801d21000d348046080028d07f008813a085f0b300014c8010080004726af0c802a0863f59000270803008033eb017d9080205bb4d0001208021f508122c80163dbfc0006c081f9ed000bb8800e325e440012c4b2480006145bec0028085b23500015c8122080197901764880280805c3901f2a8801ac812540064080013908760c81d6081cd99000250801cde2298062a08000bf013e0c80b607e4b8001008044fb003708800e,
  0x80727f000c2c8064080014b03a62c801e0db6600042080125f01d09480720800eb908e09880200801f850ebfa8800a0b3d5400440808e510003a4803c1a580400100800fad57ad048006080078b004ae880540801efd02bd70803808007730030a0802e0842c400446cd8a4001e07310000360608d400ac02eddc003807114c003a0257580018d984c80062082864300008c803013a11c00a00800565068964803c080112d05f7cc809801c0fc0034080146f013a94804e0812ed7001f6880de080adc30011c482c408000fb0100a480a20d4a9001f2083cb4100003c81701f7014000c080229d001784803c08004fd009a4c807c05aad4000e0806ee9002c988042c3d33c0078080474b0004f4801c080070900fa44806e08005b30287208084067fd800460803067031e9c80501ac53c00120801d87001328802e08001fd42fec4800c0817ed9000c6c80fe095e280088,
  0x9af030000c08002f902b7c88022080685700441c802601fbb800960801ae301eb448012931f4800300802a010019d8800c0863eb30000a0801e02024c000c32458c00160803ec900bbe080120800a2101ad5480b408016150100ec802008036bb000a5480be080094d06e658804a0d372403ba1b5810001c08004a9307a28802601e07c0022080478703ae7880120809c2f001e3c8062081d95d000220804cc9f498001808003ad06676880b408005bf01fe308002cea02c00d208024fb02f5a8812007922801a810552801f408001cd056c508016392034001208030fd007c80800c080033d039e28801a10000299875ec803008001b700e7d4805208002d705cdf080a8080132d0022e0801e45ea6c0024dd54f4006208001fd00f928800c08008cb02128083c40403380020081609f0014c8802208facc0038080115904a1dc801608893350000a8802a08006b919632c802c080006112a4b48504,
  0x8003a10441a8803e085a0590000dc80a808025010259b480040800a9301ec84804808003b3080074f00759d005408040eb001e24800208001df0087c8801c08006cd07ec60802c3678c8002e0806bef01a60480b608000ef080019901e28100160a59e4000c01bb1c0032790bb800060807d45006e8c80480354ac00349a55dc0126080006106988882b408002dd9237e080cc25cfe800061c747400162f7db000140801ead000f98804c08135e9001dd080860801df5001dcc80520814afb00132081024f704c008c085e80b00002c80ac084b45d00005480380800949143084800a08016e5018ee8804813e7080056061d440052080fee90008e8800820f7f8009606970c003c080050900aa6c800a0348c000c24e7f9400ca0800e7d0382f880b008004c73cd5e880ea07f93c003a17a180002408004ff0331c88066106d64001e08154d5000a5083000800925002f10836071a27000b0,
  0x80159708225480660800223393d20802001ce200076121f7401b0084c73f000054806e0802fa501ff788118082875100082880081e3b38003613d63c004608001b10103808026072514001e0825cf700017880240ff77000820803e110079bc80020d12b80072bfd2ec065e03b568004a09b7d0500001c800c0dbd6c0028080296901271480025de7b800760804c610103748014080002b0e4afc8040cb4414007208af90004a0cae567000004801c01c5fc00a20800935024a80803834ed3000340c5e680014080006712bd80801c10f578003628e39c00320800841026cf880a808001a300a7a8800c9af610002e1c5c6c00062a0978009066c3d8007a1de64c00cc67c63408021b0b880006080088305a834808a80eea8000e083dc990000ac8006166db0003408000a3027a3880120803a2b008964801e,
  0x474ca800540801a870061e0801a51e97400180efdac00120802add0224f88016113a240042080006508000890a02a9000224e8b4006a3381300144038628003c0837e3b0001b080da080022330baec801e080a9870024e080fa0826dd900029482300800a3907204c80720804be50208b881209ea57801d80bf268023007c40800100800d3d5d8fb880500a1ab80046080d1d5002f94805004fb6400121318d800287189680014080d1e300011080160d50fc0036083acab0004f88008036b980042080599900958480dc08000e5064b24811c080037100755c803a08000350800101c1b601006203fb84000a084b44f00004880200800e595bf388803408290ad000180804808011c3018b10801e0800851008d3c81fa0952400220080044f101280806028000037f0bc080f0080150b09042080720294fc0008080016f0f6364800c03435400063d9c58004e080881b00076480a0,
  0x996fc01dca22d4400d008020690006fc81b20c0da800240202d0006a080132d00144c800e080125308966080180818653001870802e36684c000c2e226400320358b800c608020b10044cc84de080ac1500b910803608f097f000024803c08006230d48448074080222b00b4bc801807f29400042834ac000c08001a3080044302beb500264eb15800a03e09580006093f5bb00000c801e08000c708002ab0eac61008c08010f3039ae8800408000e9080052702c28102fa0800095080094901cc75000808003ad0bb46c801e7d7c4000a20669d4001801dc14004808016150b55a4800c0801843004e8c80580803a63019f1480a499f91400760828169000240803807ead0002a8a1e5c00120e28980124080125f18d8f08044344cc8016c0db8700272080162510532c80280ac3a3100000c80246ded8c001a08003d139a300802a08032e9096e54801c08170150000b4802608629890000588070,
  0x3b3140012080f2bd001210811a05c21c012003a54c042608176d7000110810c01a358003008005290111488032045b14001e08031670005c880340800647144750802a08027c50078e4803c77b074001a0805e2d000af0806408009851d9e08802a4eedfc002408034d3037a94807819386c00680800f5b08cf5c80a80800481010bbc80c0386c0c001c080085303294c80900804a23044a24805a099f30001801c8000056343b340010080006d1f99748050d7873c049c08000c502565c80a408009fd069dcc800434b45c0020b19ff4002210c308001e08003df080048b00a315000e0800419cec4b0804c12df380060082a6ad00016881582c83b800048c6ee0002c08029a70ab688802408590c3000080809a08000e355c104801e080094d006a5082ae080026b02b8d480481afdec0040265e24008c0326140076080092300912080421979940024,
  0x8002cf939928800c83da00003008003470669e08046675cb4000c097234b00000c803008072e301845c801208009351aa7088050aac2a8001008005e70030788072ab87fc005a0f822000380800b1109d1908022080008b080010f073fd50006080035f04ad6080260800e5903736c803c169174005ad81168003a08006cd003bc4808a094e60002c117ea8008a03fc64001214fb300042092abc00100801d9f0169a4803208f626f00002880120800371023d8c803408000ef051414823a04954801580e7bd8035808036e3046b18817403fd80006008003dfa293c0801a0224540012670e68000603c89c001e05d22000060801231008e24804c07ba5c0030080ad0500057c800c08005cf5a8f34801208000e908002f501902100328e180c007218fb0800820806e150053f48020080b7ef00013c803a08031ff0034e0815c0446880002081f10900025c8048,
  0x800e570013fc80d008004070254f4802003b40400e41358e4000a0433c8008406a0b0000c08005cb0a50a88032080041b02bf4c800a0800161013860801e08000fb1185848024080097100281480fcaa6844003008005b3080067f005f65002a08000470d7c10803c3088980008080006d0a62e8803a0803445053f1c806e08079010048688048084753d000488838808025d9019f98806c0800f07030d20837a16594c004c080668b000e3480240202d40012083576b00004880020885aff00005c806c080919900c704802a7ed47800400800233049a28805ccacc400076517f74002408000710a230c801a080122b01c958801eab9604002a0a24a8001613596c000608002415a98d08078a0d8e0001432679800c6080094f9e78bc805e0872dd9000030800205652400a008052190063848062080dfa30005688034cba6c000140803c970044c8836416dd3000020380fc065a,
  0x838a890000ec84f8080ba7900097481f20801df502ff00801644eddc0030080002f084f8480200800ad904bd848046080489b0003488048024bb8004221afa40024076f4400125d66a8002a0804339004d0480265788d800161fa664006e08004b1003580804608008ad062844808c33d8ac007c08009fd0071f4802426601c00240808ed3005424803c08002a1480e7c804405e9dc001815637c002a0a27d0002e093f6c00d208007e102be3080f29b546c04bc080d0a300064c801c12b544001e024c0000300803085000960808a0800cc741924480180801ac9003d5c8026216dd00016a8273c00560a78a800043dc05000020846be30000ac80940806b5900069c800827bc6c0082080010101fef0800c12e448008c08001a508002c5046e4101320816e05000b4481ec0832fa7000064801c0802e3f03275480020808cb1003818800a051edc0020,
  0x866bf900004480061f72a0000a080102b00396c803008091d900645c801a125f180028091fdf700004880a4c2a620002208006a3b384ac80420bbcf8008c08001912a08c0801803f650001c080909500061880540800283028530800e0ac36c007208002e73b8eb08052127a04002408001150fe8448018080247f00285c801a08004550073a080580bd0f0001e080961f00018c807e08006df018e88801e07cc5c0060280000308000c753690d400e0804819010fa0804008000ef416fa080f6080cb65000144803812794c006cd445ec001602508003d80801e2b0146d08218080002f04c5e08052080144d01e804806c19c74c002a08003a908008e9004231001a080133700f914800a0815ae10005b8800c0800a8b04a7908054080403103631880500806593007498801247c654004854ea94007e081a177001018802a082f7ef0003ec8192080493d00170080640800f471365188024097d1001040800fa3004ee8808a,
  0x80281f004e14807c0802d1f01ebc48006080bbc9000840805426ac4800423ccc0c001aa3e0a00004080296f04f488802a220fec008c056c840066359b6000340800dff056808801e0806179020b14802c080026901a69c803608066610029d88012153a24000c2b67fc07420800dab221b68806c0803143000c608002026d2c00900800ef9001b14800a08001afa67bf8801e08001990c82d4805407866c00020802335035c00806c0be2b8004c080b58d005250805a080094f016b24800e415240000a0800e5700aac4801408017a52801ec8066064348000a08000df036ccc80b41b2664002660e83000182e4a400042a8d394003604e59000244cb2a80016a530fc000208008f900cf98802a08078530022e4803a1d80b0000c08013ff042e5881a008007ed006068819c08008bd00660080604aa0c005ea0800e09002f9c808a4bd2c80036,
  0x201c802bc1498b001c4080024b080045d00de99007e080478300035c800a0463980032080043f011e7c8016d4e0f8011a082ee2b0000e480b0080013301b38c80720819fc1000ef08024080016108002d702208900040a1820002408017330036d88032080147501596480d6080010f080016700de1902760da5740032080187714dd888040251aa800020801aff01061c80ea08dcd810000208010a9a10000180f11700006081237f002ea480440f81a4000a0c8ef8002a039ef400e6080096b001798807c03dfb0000e0f19f400540801c19029294801c100004f49b024806e0801079001d388046083b9b30000b480e00964fc013c0800a979b15f48026080025908002dd0116a9004201f8f4000a08904d500003080446c26a8001208002b37a083c861009ae2c500000c80d408001eb0a171c80040803f7d0007a4802c04b8240028080073700caa4801e0abc9001ac0800ffb583b08801803cbf80072,
  0x800425004698804806e7a800300819e0d0015d88042082b98100087c803c2def9400bc080aa57006f648012080013908003fb00e47100220800bcf09ed3c803608008bf06d8c080020800175067afc80460e23b0004acfe7a400fa080051b01de6880301c78680032080a5df000214800a0f7f50005a0804a4100033c80560fc830008e0be884015e0ff57800180ab968001208040250005ec80ee080057713fc6880da080033d0a3f2480100c2db40018080fbb70022bc8056598e880592080008b09e28c8014421774003408cf3400481efc8400328ccfb000065d38ec009a506b50001e0822ddb000954801a16b520001c080060d41611882e8030dc8000c9f0fc0002c033e18000c08005f3016210805e081227b0009e480143af2ac000608018ad0019a080e808003590bd1b0807e080061700c03c801a0800607023920801c0f67f80050,
  0x8000e90fc36c802011cc2c0096413bd800301724a8004c0b28c00080080025f03a04080f62438ec007008028bb00b2d4806c025644003e0801885013ba080160805f2701659c803208002f9022fd084a408275750002a88096292da400d608005d10230d081e80800209297320800c080dcb5006c68802808001f301ae08801e08026ad0007148008056f8c0052080a5dd005f88807e08d64cb00003c800c0801d35000cb4802001d0fc002808016af00f6fc8018080d9f100270c8014080156501670c8024043cac00580ca71c000c684ccc003c0daeec00547a3cac002408005b300843c8062081834d000850802a080035b7a7334802e08000350538e0801e0800b29004254800e158828005a08055630003c480c46bf88c005a08004fda46d4880fe11c5dc025216b0c800f00803bff00c358804c0802a13001c8080b0081806b0015e0837203ed7c000a0863e5900004880d8,
  0x800cf70f5c20801808013451cfcd08040073470004e080006b44774480180800029080018d349a95001808770530000248056614e88017a0c2324001208057b500b6308190080016f021930813e0813e970005f484a608490810001a880de080e1b5004ed4808e0805e2b009750803c080011508002930a08d900200801ea114c67880580800e7102f958800c0800713028dd08044080118d1286488070083d8710000a8801a08052c7001f04803a08000ad08af608048025ad000080800bf515f8c0803408000ef08003a902eba9003c08118ed0005a080aa0956fe3000014800c08000290adb0c80100285e40066490908007a034f3c004c093ab3100000c805008001cf5de7a4811e8fe860010e75a5cc009e0801931017c68814870fa58032c0864d9f00022080281517d0022e0800a751f0554802a0805315013b60800808056d5000730804808006fd1bca40802a0d26ec00280aab8bb00000c80e004eefc0084a9d4f40034080051b00c4148024,
  0x30734004e01fbe8001c375c30007a080019917d4cc807e0ac060005e08c583f000024805c035374010e033d9000040800bb90bdc7880960800eed0382a4800208000831482c881c603444c01fa0801aad00aac880220583bc00240836bdd0000b48036080089b4e2160801408001cf00d05880420800295089ef480160e4fd8003e08006110098748030980d1c024a08ea10900001880500c170800ca0800d0f0041dc804a080149904d6308072080992900020c80fc075bd40028367a7c00f008074410014dc80b608086750030b88166b22a14002008020690a0c04803a100002b440ef8813e3e5b9c002a0801a3f0037c880480888bdd00013880020801ca3002074801e08001a502de688046097efc0060080020901110c8194080042500ca4c80cc0809b6f000d9c80b80801a050140f48030088388b0000b4806e08001eb10f7c0801c05ef68000c08000c10141908036281d3c0032,
  0x44748000e0edc640030570364012c0888e31000064827aa0899000620dbf1c003a0232f8001e08af2970000b4803c663e4c0026080062303b4c8821c068f2000ae084cf400940801a2113fd1c800e0209800022080ea190004a4800e2c89a0001c073848000c49371000080813f27001040809a0867b3500006c80240ff744000c291d7400b604e940003a41433c04c20844c89000258801408197c90000a0807208000490364c4805e080130d0234008096377c94018c080224f134e2c80ba08f598001e08007d3008e44800e7407b00004080263b000cd8803804bc3800240800eb905aeb08012505bdc001e08003590e9090802a25fe04005a086ee8007208000a7ce9bac802805f7b4001e080017b0201d8800e1434ac012469e93400140459d400fa0805293000f78814a081918d00218481d0,
  0x879b0c044208013f3319218800808005bf0066c88060185a08005ebc742c008a491ad8014a081516d0024cc80da080e3c500148080060802f110005a4801c08cf4c001408077d5000fd4805a0813e8b0012a0800c0813e1f000ab880280803b4500f40880da0823a0b0002b4808803347400ce08046130040a8800608085fd00995c80160802f7502c8e080b4080055103b298800614b9d401400800c5f2861cc809a081152d0011b8815c08000df0ccd80802c08a1280030087723d0000b8809408008a503be20811c08011c3009988805408002872ba8c082d6cc2bdc001c080de830001d48120083d09700021c817a08077ef004608802a0800d1301a9dc801408062db00134c8064080fa3f0023dc800208046030030a08012054a4c00582e09ec002c0861e1f000094802a276560000408003fb041688802008efb99000028800408301db0003f0805608018370017d480d2080041901cac08232023784001e0772200024,
  0x80064102eb3c80ecb5ea3c006603bda000c608016eb024a04807807303c01fe080095900b33880820802593004ac48012080004f22e78080141b34a800220806bdb000b94805a675120003e0646fc00180278240052080059595f9708018080acf70080a080060d03a400084a647c0178080026504080c8024080072701e30c80140801a8702d424807808f0f9500001480401815cc0162038fd0009c06b1d800262447d4002e412290005a1b11f4009039f1ec015e083d59b0004c081cc0e2b18033c08034d30026708008075460005408015410a18a88010038f580108082122f000c18803806a7c8009c08008bf00296080401c806000380800e57023170803005039000520b78940006080007108000f17bfde10012083515f000264816408008a51620d48012080006d08000b3086351002a08018b9008ce4807c0537cc00ba07bbd00032,
  0x5c13f40028a6be0400440808d710002fc809a0800e3526b53080300ef3d003f2080481d03f5d480a003483c002608014451496e0811208043ed04bb1c80120805507008778801408006110531b08066080215b0417ec804601d298001408004cf00ad508006080243d005b84801e08011830104f880340800949004380800e30906400760802849032dd880240800779005d9082ae08004cd034aec8082080015101e6f0829008016e50032f080587ee10000363791340026088ce270000c880667acce402aaacd928014a08382db0002ac802408011d10146f480080c0236d000004800a08030d1002c2880360d374c00560763d0006004a590002e080018d3f6c5480d40800b2dba262c80584116e400080818d3d0000bc804208004c1080055100305900a61bbd5400081673840046080025101ba2080780f879003bc08017cb00e0f880cc152da000240802ba50010a8800608c8d0b0000148004,
  0x3b9e80008a0333fc001aab99c8002225394400780d9f5c000e0808321013ec8804e030b9c009008014e307ec64800608007e1645320801c092372700004880200800089080009d485ff90028080013d080023905fb6900a801c06800500805d5500065880ca081849f001a0480124ee6d0000206feb4001e08004cd023230806cb0d00800a00803983001a88802a080068300f6cc80080826f510001848010081c0fd0000e480720800b1100ae90801e0c2f94000c1000017080006d2b5ad5006c080c2d500060c81380f425401a60800233009e3882e601dae40218031eac00120b25b8001608000fb5a71348014080013d0107fc801208001eb136990802e0ed69c002c9f2bf400280984b4001a080166d0018688046105b7c001258ace8006c080006b4899f08072b15c940104080358f0030ec803cbf61dc00280803dbb01a8448300145c5c003805bcb40048,
  0xd2f100018080141b00f02080244d1718003a5a0bac009c08009490071dc80146488fc00a60800ce5003eb88080080a98500189880c4029610025a08001df253eec801608010bb1fd550808a08003733da07c803e02858000100827373000720800e0f91e400a6d7e48800540942939000030802a01c4c4001a097b58003c0801db70131f08040087990006c0838eb7000048807a1a4f7c0112080125f0037208408080350900ba9080140800ffd48ae6880543f910000045f5a58001a1ac60c000a028c5000441720480082051294001e0800b51001cf880b6087d84f00004c801e02a040002408003e502bd18805808236930003d8806e080fa970001fc81300ed3cc022e5345d0007a1b44fc000c080eb09001b5c80240822a6b0001048004080229d000bdc801a08001af03fb60801c0800f4300a9f88020080491900cf08813e0837fdf0005cc83d6,
  0xb635b90000088016ba7b6c030208003f10050a880d60bc694002ad34c580030246978006608012df2e395c800c6c9564008a080004903e3a08008080f67f000fb0802408018130a347880400800925297fa880ae74f0c4009208005db02b208802a70be4400a008004cd00864c807a29ac80007808005d50a44b080be02f3040030080fc0100300c801408edaf90000148004080143b00c78c807408bc10500001480c008031d5000a7c809408001cf0497dc8122081819900091081cc0800d8b0039a880306175080024a0f77000180800dd51206c0800e08118b5002fcc802e495f18005404ff20004208013d5000c2480de08000250cf120804808004eb0e22908006053cf400140811f8900479c809c8793dc03c608004270039f881ce0be084003408099530002dc801412ec2c002e080189d021ed0802a1049340042bff44800181022e8000608035d50041048056,
  0x2ea9a400100810c4b0001ec801e08014d500670880ce080118300745480d2080006d080020904800900b2080024103c57c805a08f0100048080ab05001a40802a08001610c88bc801e6f6810001e080055105e5e482820802ee70008d080cc08038ff00055880ea027ffc034e08050b700943880860800d4f01d5cc804e080022d2650c0800408038530098288044d837d0000c5cbcb8001e08137e30003dc800408016390d99ec801a288da00054080206301c3d8814e02edac00200801bef06163c800a08000590a2a98801e080122300bc4c801a0803d1f011648800408223af0007b080ae24597c000208003d72b20508018384680006c8945d8002a0800c5f2de1c4803c08017d503a2d4809c08015d700125c826a08004e117f4708360080e6ad00011080580800517005be0802a0807439003b64806c080003b7a11748030d825740074496a14002808009a30088448026080011b080013d028011005a082d47b0004dc802e080157f061a40802c,
  0x8042800462406fc002cc36b24005e1cfe1800303e7ee8009608003d70093e4805aa7b548012c080078b075f3084921bcaec021c080ca5500021c80300404c4001e0814aad00121880200825579000b18803404f35000385783e0000c0801a7b03c3e880540615e000360800a9706695c801e08000f104089880640839d5d000570802a06e58c000c2dc6cc00620807939001400807608014750010d48038080127101802c803c033e0c009008096c1001bdc804c1bdc2c0072080179f000b708014297a18005408011151141c08064080fc59000678801420e010034804e1c0024c08004b100aca880660801c9903719c8120083be330001048040081112b00419480620800509030dd8800c08023c5053440801e8d8e9c00307fbbb4001c08010a300df5c80182a27240006050910005c0c9a280016704c04008a08002e3d79c58801a,
  0xce66400240801d7b00255c803607cfc8003021ff4800024e275c00100809e2700644480b0b7306400d608201230015d8832c08011ab033b808022353154001255a748009808016092fe438809c0800151077150800c08058ab0018f8800c01a380004c08000711411f88230080316d0059388072080fccd00185c8064080f5630004d4803c26ad14004ad8215000c408031ed0059e8803c08000fb24df50803601f94400240a8eac007804cbfc00260801a0512aa6080840803acd020a3880060801c27001b4480280811b63002184801208a7beb0000a8807201f08c001a080026b854b40800408070ed01d868800237002400464b9af800180810007000b8880240803581001cb0802408008c307ac8880de08020e30015b480c804940c00d8080008308000a7022bad004817776c00540835d7f000754801e080be5b00a238810e07b544001c031eb4003c2848140002,
  0xf5b9000160800bf500a50c801a3232d000285af300013a0804819001934802a065f0800826387b4001208000590800199031e31003c0801039006d98804809dd88004a087cecb0000d48040080026b0f8fc4803c2c87f4000610000df028cb080960803f91007b9c801a2c3b30002206a854002a08307ed000618801e08361630005dc80aa33fba800ee080cab5003e0481680800a3900239481443c2d0c001a080051b005f8085340ad638006655cdec003c0801d21004cb4801244fb10003c08005f3006a18800a08002e3015e6480022fbbe0002801b4b000200827e59000070802207b0b400320d17e800700807489000348801209e3c4000608000c5030a088042080125f11187c805a25f9e000025a1e94001278179800300315f80022080002b08ce5c805c0801b25024adc8030183aac000c05697401da08558f5000250836a,
  0x801b55000cf480960803cdd000428810e080bc4100052c8060080392f00061c81f20371780012081cc9d00071c800a0c6fc00012100037702283c801e0fdaa00024038c88001208020ed08528480a8080e6c500189c802a080cd25000150800c0800373005ad8805a080046902f78481e866f394002808008291be6f4802a080474b003090803822a420002a087879100016c815a08099d7000378816ecb4c8400fe081dc0b0001c0816c080008b080017f356509008a0800db7031d9480b6081707b000368802e686d24000e0801c8100257080102e0230003608062d50031a48026075328001e080183502998c8076aac310005c787aa8001e080042700add4800a881f58002a070f74014008019a901fc9c802e0d60f80002098c74006c08101ed002d7c802e02010000502b90a0000408a69b500001880960530c4010a0802d070008c885ce0803d7b02817c802004c42c00c6,
  0x11dbe00018080a29b0004308004021978003c043ef0004844f160006608016932427cc8020059f44002e0804a0f00061881b25d0b84004e0800f470019b8802ece883c002a0847dad000078804a0803341000ebc8004c689f40024038c4c00060440e8003c08013f900aaa080480270300020af18d0019e3ce2b4004c081745f002c64804e18552000260807e7100049c80180800f6b0156d4804c2c7c0c001e08031b1027c9080c608045770007148048080157f06bd3c80269dff88002210a5d400060811b67000a3880484895b8008a0800da3001e9c81940b38ac03900819dc90001b4802209c87a30000188078289638000c0800277015ae080c6050d3c002a0800805036d808002080034702b04c8006080300d00cf10805e0800fd30010448012083b7050000f0801208596cf000084803e08031450005508018080358d01c640800408060850013c880aa,
  0x813607003698803608161830008e4801808019b500c6f480820d3ea8010208048b9001b6c801e02a288002001c8e8000c01d3b0005e0801c81060f9c80149833ec00242a23d4001008034e1018f9c80ae1892b80056035a5c005e0f25e000d25e6e54002c5187c400c0080003b08001195756fd0102122060051008000250b9480803c08096350005688006488dac001208017d501fd08803439f0300072081900700045c80060d9080005c51de8800460800061080009702b47d009c08219790000fc80540805cdd001164806c080789700f3848158081c9310000948030080c3830002cc802e0800199010db880b4080406700d410807203bd2400440801aa7002bac801c01b444000eb3647000160d341c00080806e8100866c804c22cd64003614a7b000060a52dc002c18eb94008e08014e711faf080380800bb90094c081560800565002efc853a,
  0x8ff10003e080247d023564803a889560000e348c8c004808000ef0bf47c8030082122700094480c634c088006408002a10663008044354908003638f4ec00660800371018a4081a2080078b7105bc818c08001b70800527013dad00320abc800006085247500022480a6080048b00a848806690744c00085c4874010208024d9001078800c09cc70002a08083d50002a4800c18a99c001808004fd165884809c0d2efc002e08000c52f1c00800c1f1088004426aca0000c37fec8000c080011501cab0801228a4bc003c024c94003aac58a001e808004cd0031f08064233bf8001803b2c8004808031ff09cdf8808a080006144f634815049f56c0212d26890000c08050530004d8803640339c006c08003e5004f0480a20897e6d00007081f008006472571f08180080080f002bb08056080112d1fbf1c80302550ac006a0800d0314cf708014,
  0x36198008c080050b1447608046c45534000610c90800140800373014aa08094081723d001788807808002d708003050076c903440806fbf0005c084000801741257dc08140083f94300004080242e1c080030b29168001c033ea00078036150005408001b1008988801e14262c00060cd500000e08032f907a054802e029fb8002c20f39000101e73500020bd0b9000161ef2dc00240e85e400201c25cc0016083e249000390801808005572e7c4080060f1d7c0072080f709000150803e082dd8b0006a4800c0489d4004208cb1ef000038807018000079b827880c8393848001c08048e5001350801a0804a8700a8048018080175d0bda1c808e0800095023af080ae42a83c029a080008908000a3041a0104280927b000120843ab9000314802803d40400080800edb001aa48004080084101f074806c08000a70202bc80420229f80018094c4ad0000188024,
  0x88b7f50000bc806008000a3080067901b725003a08028df0b007086d828b900016815333000020ba031b00000480600800151019114806608009079e4ee0800c080012507e0f8801e080075701b1c4803a2c8e18005c0800f0d5e4fe0801208c130d000014801607c3b000447e8588001e080d8f5005d34804019ca64005a36649800080802531000bf8802a15949400a8307c24000c0823e910001b480360384e000900bcf80000c2cafc8005a0ff4e400045c14d400b6cc04c0001808009eb07273080b8080101f0185a080f60800d3d00117c813408007cd0d1f8c80ee0800af1049c5080e4081f139000648802c3b6950002801dd0000200691c00312080013902a0bc820a0800e1d004fe880160874c87000054800e100001361dec0800c08013af00ad9880040800ce30016e0800e084f6400242f97dc000445ddc4003c083d223000354801e080016108002230123010024,
  0x8005930a32b480d408000d307eca4802ac87118000608003f10c4bbc8016080107b03105080aa06e47c0030b2ba24001e08001eb14a0a0801c1937880002022f9c0054080321500aed480245f79a40226080188526b218802c0a4270000a0800199080038f01c3ed005a61897800320802b8d02143c82160800b47092a8883d80b822801180806a7b016cc88030080024b045498803008005d1085c688032896b040022101f1000260470a4003c063614003a0896f5900001880141d0e10000a0809a750009e4803205f558000a080115f0b1dec8020787f94009a02235000300d785000fc0805363003af880c20804643002bc480640805261021cfc80a2057fa80014080127300550080180800fbb002890805e08009ef001c2c804a08001b70f9b8080700858c03000120806009cae0008a08417cd000144800e080018d138410805208003cb0155ac80080222dc000c,
  0x812ce500015080120802fd10007448032080010f01a88880f070cc180046080014b09773480c0a5213c004808014750c0dec83f8080061768b8ac82d0080020b080029500a4250144080028106fb8480820802ce300051080320800eb1219f1480060804273000c8080180af07000102e9b90008c034dc80018c01538002808021a1006768801e4ec4d400080801ec5038264801608008f50056a08042132a2c00140af924000a20c6a0000e080154901300c803cbca2240036080075716a86080520800fbb2c6a3c800c0a6016700000c808008003fd00ff14807052ed2c001208060790005a0824631c25401380800b6f0162b4809023fd3c011a082fa410004b082640850e7f000108826a1a421c003e0802e93001c78801e080207712fdfc800c19eee4001208000e908001fd0151c1001009df2000de082c93b0001a48014080062f01d434805a080e07b0003e880300e3df8004808000530fe038800a,
  0x2b233800d8084488d000068807c080321702b470801eb495f400020817a370012b0800a080010108001fd026cc5006e19b160000408001cf08001df097bd900d80802867002ad8809c080159b0955b080c8082ec850000a0808a08011fb002894809a081a27300088880f22ea594001822f3340004080421900c4448006d19df0003c08001cd01eb88809c0327c001d6080a939002d4c8078078ff404b02c03ec00c60805197002b5880780819b23000958808208267790004448006080048b0039d8800c0820a890014a0801842fe70001e0e4294003c093a94700000c801a01a8d8000a0800dc70211ec801e0b9d48000c122e20005008007c3020b00801c080115909d6988012080ede500246c800c053f340066080269f020640807808063c500225080420856d5500023480240800b2900c09c801a080305900d070805a1b01ac001c14d39c000c263bbc0044080bfcf000de4802e0815aed000108806c,
  0x2ba930000408007eb003678808c08036b90004d080280802c9f000720804e01f2cc00089537c400360800d2d001678801208001a3009a84803a0800eef0af05080860ab47c0072080129700d5808042081c96d000f0480a0409ac4002407f92c006208017e900257080ca08000a7080015d1c947d038c92cb64028008273d30001bc81ec445d7c00020b0ae800121b388400d212a2a0004eade5040046b9a5e8000ecd086400580cfb3400440804e1d0299fc80180605fc001c087477700003c8032658e98000c082abff00010080be0808af100f81c803c308d0c008caf71dc000a081165d0029a0803008001f75f988080500800d79003b608066080f0a900245c8010409434006808037f70004cc853a0ec450032e05b4f400a40802065000aac802e035a900032082e9c90001348006080220f0141408004aaf2c8005402faf0002c,
  0x3130e8009408002bd020670803c080028108003d100df9900de08009ef006a8c80c007557c06480801d95006bc4800608b6edf00006080388cd2900036080841100311c80180800167080037702a9dd0042080470501927080246b3818001c0801dc5044d3080020c60bc009434f25400e40809e330001a480d2080016734df28800206607c0012080092b1826308052019ecc00260800b7b01c2a0802a04846c000c08032770026ec814e080429d01c8d8802c0800409064e40801e27b7d4008401f9e4002e0801aad229f20804a0805df1000364851414d684024001bc9c0014100001153000c800408040f90016148006080275f00061880369a0e54004a086bcad0000b8803408002e3077c40800211714c001602589000860951eeb000034814e1375f800440801ec71184608070080008b053580807a082996f00029c803a08023f3003618800c080050300cc008014080ce0b0019e8800a8deff4001a,
  0x866c10000808010f102da00801e07e07c005a194830001c25bd9800960806c9b0055a4803608048310006c0825a082188f00022c82587d02b4002408004cd002f44800a080002b6c7c80808c40319800340800bcf6bb8008012080055d0470f4803c08001fd20b23c802c08056150002b4802e03bb5000121d5674001e080253101e8d08020117650000c0fbbb800a008017ff07051880800803c53001838803c0804f85029a40803a02e38c00ae021c30001203609c003e080010d011510803027c4f0005a080120d156404823208024cb001fc881f21555a4011c21c464014a0802ccb022598806a0801d4100263480320322d0001208018670029ec80222e5e8800c608008ad00aa6480de14364000da08023c9019fb48030c8e234001e08eeb000240fce48008208063e9009abc80069e1858000c08000df5f5200800c080a1ab0027a88008,
  0x2416800ce080033508c09c800a023088001a0800e35086f2c80120800abd004ea0827c189a88020a08003cb02cf248082138b700176280f1c009a01e6f000060800f5301efe48018120c84001a080177b15a9c0804230e0440082082f893000348800c07bae0002004b4a0004e080134f000b8c8042a73fc0011205df24021008008db03a14c801221c76800060800de7123ccc803808039eb012b74807c0800175011b8c813428cd2c02ec0802813019a6480a20800f670119a0802608005c900f244800c08026590d1ffc802e080030504062080560801b3701c384807c08017d5005cc4804a080856f005858802a081af8f0009648058098758500000c8048080146f00bbd4801a08092e7002c608018040a500132cacde400c6080004f080013d04df01025e08009c701f5c480e4088b36900001c8010101964007ed276e0001a053804000a01c27800500800eed1a26888034,
  0x80ac6300059c82da096f18001a253124006607a69801022d757c01fe06c478038a080cf5500040c803a097da000420809fe500018c80542ea6f400080800871001e648040ac203c002c06fc1400160e4660001e0801ab10219e4804e083492100010880240888000018060690003808dd7cb00002080880800259080026b012571003635cd6c002c26245c002a02316800b40327d000343acf0801aa038b5c0018037614001208000831f55408008080032b00b21080f4028338000c01dcd000180803fe9011b8081a008000a308001e70868c100dc08019a30182e880c208033a3002a3480a608002d721ac38802c08083dd0027e0803408006d9190ed88080135578005408054fd000790801c080078d005e38805c01a9e0015a083cc3700050480060ea4e000621674ec0010747f9c0060080f0e30009cc80240800e1d0051cc8066,
  0x8023e301b20882e00800829b7844880120803925001fec821e0801fd3022f5880640806c910036f0806c080026b0f1f088014c85bd0004837d2600040080ec4d0002a0800c0800257062868801e474bf4004802499c004808173a70005f480180800e870010bc80b61000013178a90801817f5a000460800bb9042ef480180803457004914800e410ea8004c0800581025f50804808002d79a2ae0828a6ee72c00120a49797000008805ac4a62c00361a0f3800420806e7b0013848078082e6630000bc800652ee68002208006650b9a9c812e3bc158036a0800133080055d015535005608001e70800455011f09006c080083304bd30802808137470000c0810a97261c00220744d8007808522d700028880543d6c50003e080448f000db4801008000431a0784802a080172705892080260812c53000f14801208032e9006410801601a5a4003c1122cc00080cda74001e01ca80005a080478700c6a48018,
  0x38fed4000e08006a10efff8803408110c500069080200804a410044508016080092303b4248036a0d268004a069524002a11b09000d0038730001201cc14003c08001a308001af00b1e50030080096b818874802a080003d08002330567c1008c0765e8003608238870001ac8018080303b00244480a208038ff000578808a4c301c02ac0809fdf0014ec84725f3ef800907b853800680254980016314afc005008004eb00b0a4807c080eaad0006b48078068f3400300a271d100000c803008026cb0013ec802c0808c27002254804003297c006e34c220000c08211ed0002f8805a0843ed900049c809408003a9039bf4800273e08800ae080017b36c34480240808d01008624803c0f10cc000a0263b8004853575800141b0a00008a08018ad002fbc80f05ce874003015e27c004808171e5001784801e08062dd009a60803c08018c101d678805a080af130006f4804e,
  0x8038e102a0248030080136d2b9a9480080ca99c00364f4db00064090a9dd000018805c080283f019c7080043afd58002a080074b034ddc80180800c5f00147c805a080078d94551080320277e4003a01dfb800600801b65002ec880844cdf10006c08390d30001f8808c5229400702080280d002e9480e41403d400221000025115110801408005cf089bd8804c15f2700054151e78002c0ac61000160213cc000c0808d71006c3c80240801a890011f4800208000891efbe080d0082f357000240801e2ec98c0074081b54d001f948072080026b317408800421b19000420800611771144800c05f7e400082b5e0c01000800b1509999c8044029024001c080134901faf4802097de6c004632350800420803661002ba4801803ea54003204e82000a8080033b0084d080d035c9d0017408009e3002b9885d20804ded01c5ac80ac108804000c,
  0xa44075000010806a080a9fd0002c48042080014b0d7a4880120812565003c84801208000b3bd5d30808c08008f5263798801e08154090000dc80d0080097100ec948014081a6c90007cc802208003599cb6d08012080061739addc802635b30000b8080163d01afd0802a08006650108cc801a0800b47005848801639fdd4005a08010e700f678801e3eeaac0012b5a568002c08001df019b7080120803af300070c8034715614000ed5840800520801b470873848032080026b32f8c0809408007cf0023b880200815607001838804e03fac4001e03238004bc3ac6b804ce08002b3084fbc80300801343021634800a1354c800740802f4b0029f0801008003473f5bb08036080a80b0004148018053334001405905c0004080037301d0048012080000708000e5348001003c0800b3f2f7a38802ac02334004208000df4b2a90806e080040f1c6b04801e02c728004608012af0d71b4803e08032f9022150803c0801e4d089fa88016,
  0x80007104c750836c0804bbb00059880300a4d813000008814208027170553bc807424f98c001cd1f55c00aa08257710001008054082cc51000068801c108ba000a20841eeb00006c80c6080019908001df02625100f00800851001b30803225bdf401b608002f9008ce081540800337025188800206917c00341993d400080810efb0026fc80d66ecc70001201d9f40042a99f6800140b3e0000be0400bc000e21f39801f6080006b0c945c83a8a33f2c001208042890061c8802a080025f242a0c800e0259580012aa897c003009afc40016a6e0d8003e080105112110c811408018c7000b2c801208016f9004120801e0dc54c00040845c4300009c8060089e801000054809c0800269006084803208499af000080806a37fa64004e09583290000308020080066503d09080720801d9f004eec803009009400160801337086fa0814045aee0072a08008bfd64b5c800e,
  0x5e8e4053c082d0c0246080a649000418806603001400041c5d14002a080004908000ad05343100180801f010022e0805401cc38003c180000b08000616edd81003ccd7ad80002080ba25004dbc80300803cb50065ec808e0802e2d001d88800c08001bb0175508008080174100b4a0805e08003e5012b34804e0800815027d6880d203e55c000802ca74002801d4fc00aa031f1000340800e9b008928801e0800b89004314805008121930005548024026ecc013808fea05000014803a08015492c0f4080b60800455004d44814a17ad4000e813d8b001dcb5869800060f2be4004c537b04004a08000e501b2808222087a0f5000064807808002ab01fb948172091a28007a0d77ac0028096324003e168d28000401f7a0000c08002950208c8800239886c0016021828006c08000a3026280802a0804465007a7c8054588abc00a20811f890012c08008,
  0xc2718001e080125303807c809608002ef2652f080140817a350002a8800a080032948033c801e080080516b7c880026ac0dc005808003ad709d4c80200dc1fc0096080990d002f18800a0999d2300000c803811134c000a46cce0007207e15c002407e47402ca0461a00564b5acb80014080028d159c70808420ceb800180478b8000608000e512cca48006040060002a06baf4010c080037318c504802601acc8000608008150173bc803c087d0150000bc802808010c953c6c480260805bf1003b4880120802b550053fc8016279708000208d552d00001c8004080908500153c800e0a3a4fd00001080061fd32c003c0800821002c148022082aa3d0003d88032c2da54000655a2b8000a08dc7690000248050081b0b3000094802edc063800561fc62400ea0800c830dbdb8806008007eb0c3118801e082d9f500008c8096082f3150000a0811a55b6dc0058,
  0x8006b905ff94804e0800281912870810a253f5400224ad588001408f146f000010810608016ed000c2483320f97a003cac608640038080b0e90001648054080089b01529c80580828c6f0001a4800c08015d7014664809e11c650003a08062ad000e7c805014423c00102835b4001a0800823008228800a080132701110c80180bfe5c001a01e910001e24f2d400120f8e1000828204ac003c8586cc003e246aa8001c03ff00004a080158f005a048034251cac00260800f532e5c88804c174a20001a080763d0026cc801208023bf0017d8804609884400120800e3b00d9f880a2080c3bf00069c80d40b1d9c045c08495d100035c82e2150df000be93882c000605ddf800300800463007f388002080166d02110c80e4080028102dd7c803030488c0004080010108a5dc80149cee3c00dc01a85c001a02cd800064,
  0x800c7700183481e6d3a9800064080263f01c038802003ee18018a08016e100435c809007cb9c003c3b9e140050083e51b00023c805e52c7100020031df000a8d991e000120800d8d0cf8148018377e2400121ff498015c24329000163d047c003008029f301aa54801430dc340040c0717c005a08027b30c2118802408014e7084a80805cb88608004e3eee64008e7c34d0022e024cfc029621a0b80060080125303d468802ea4280c0018080011b0800745011ed500febc1dc000062e9454001e080061f139648801068185800ec080c0000d60806f8500054c82900800061080010f02b3cd005e0801a4d01bf488014084cd57000110801008059e90011d0805a0808a23006edc8008145304003408002dd026dcc802c0804357003ff4803c01dd2c003c081c439001e5c80d68464b0008c04a398009c2fbcc0000a,
  0x80227f055e10800c0803b1b00140880340802db50731d080a4081158009a086137f000114815e08323c3000308801608006790f5034803c099f3c0012080877f001f508008080040f8032c08016129bf401e8da2604009a06bbb0000801d4800048081042100085082f408000ad356d58800a080655f0003fc80142212940058023cac00200804e05000b54803a0800a6108cdd8804808001f708003cb01240900120368f400060802c87004f088068dda30802940800443232810827c080410b0093688114080e1970005f080280801b9d1a34c0805abe2ef400140800d8b2021b4800a18e7f0003608043690217ec805058cb8c002815467400241cd0f4002a08003fd006b2880121218e400360802dd3000dc8805608002bda4b3ac80520f9d380042a9e924002c5dd0dc003a08000530800281030319003608002b30a761c803c0858dc90001d480860800acf0599c880e2080e8010028a48314,
  0x8016af2c9610801e242bec000c08200ef00033c801e0804609000c0080744d62b800340800617038c70803008053b901d430800208006f716af44800419488c001e0813a1700178880920d8004000405d234001a080025f3eb2c8801c09369000742dce78003a08040f7012dd486740346640030045544001c0802e7f00df5c800207e5b00210cacf10006c0827a3700029880780851e7100003880466cf1a400021a51a80034080758b000270800c0800593061c6880123020c400960255480042266b440038080d7db0051d48004096d2db00000c8074082e3f900047c80040252cc00984fea84013608007c9003840804e551d0c009c080015da29e34818c080204d000bf483de0800137080049d02bae90062d4872c000c080080500786480360378b000120fd12c006c18e264003a0800db7032520812802243000300267b00030,
  0x802b970720e4807e0824727000090801202ff6400080818f6d00017c807c579b340032080cca30087408102080b82d00022c801608ac9690000308072080122b030744802408601ff000264800e081443b000518802a0fb93c01f808001eb080026903725d000402da5c055e089dc000020f1ffc000a08000c5250d58805608005d14b98bc807827bb04000a08001a302983880c008099c700ffa88014123f50001c16d4d8005a08b2f0f00003c801408018df11e4b48018082a75d0000a4801208025930195f8801241819c007605db2800480803dcf005f28800e081ce61000914801c080bd35005f7c802a02a7e0001a0995bf300001480b80800047080014b06144d0036080176307d67080ae085853b00015c8056082662f0001e88028080017f00bf58805a080e0f300183c80205cc98401f60811c3f00013882780800301a6c148818058d7080108080f925004798829a445d3c00100853017000054800e54b94800ac,
  0x2ef4c004608003f51872a8818c08008dd06e370839807922001c203799c007c0800265381714804a08039cd060f1080840800f07006bf8804ebe3b640060080a00100019c80ee08000c50b0790807405ad78005a08d105300004c80160800b997748b881160801da5092d048010080008b296a84805a0800c8949d418800801a768000cc0ade000360272ec000a0818bdd000a20801e0827a7300039c805081fa040016080c4cf000bb880bc080158f2279608004080009d04c69880122ed664008610413800101b3618006e0820ec9000974817a0809ea10003888070022c68000c0d1700009c08d374700004880f20800a7b0040c4853a08009ef1049f0804c1e6ca8003208002c501abac801e0b73d2100000880e20801ee3078474800e08c2d8002e08021f5004524803ea8148000a0045cc0002008008db102400801c080132700a998803c06ff30000268e8d40040,
  0x1ff68012c080006b035700c24808001c1017510812c08075b5000218802e0b9604005036b53c003a02ecc8000e08006790022ac821a08002ef00ead8806638c5140038081f4c900064c8016035f7000f03e7c9000d20801f7b044afc803c0801169000dd480183878c400780840f19000444809e080969d001d788030080298f0020a8803c0800d810977c0801e0800107011a1c803a0a85d0000e081b0e300013c807e0800a67003538801058fff8006e08512c00880800083ad7d5c83740801edd007b2c81122113200074046658001c080944b00c24080de96c9fc000858cc540052142c5000323c253c00902436a400cc08093b500cbcc80e408033ad04004c806c08040eb0005ec80c061de24001611a3a8013e08080ad007ecc801808006c500971480060800f67002490802c08041e7030b6880221bd914000608001a30364688074080ea430037a08036,
  0xadfd8003c3a8ad0001c08092bf00499880262381440024080826f001bec80240805fa1006b448036080191500593080040802e6f0952f8801a03700c001c1866b400083f8dec009401ab2c0006080009508003590881b9000e02d2b400f0075ed40052080858700769882f6080254b02d2a4802a0800ce50a0078816c0803ffd019c20815e0dce04007c09425f100000c8236068c00000a080094f002ba4804a08004690e84f8801805b34800108aca980024059dc000080abbb000a8080260b038c20801e08008f501627480be046c08001e08010c90010a4801808002c5005a6c801a08009a39784e880be16a8140050080013308004d50305d5001e08098a700055080d608251a10002ac80320800acf501b60801008021fb0caf80800e08004933da32c808808015c5002544803c0803f410069b4801e0800083080014b4a286100fca144f800020802e0d017a64804c080009db0fa5480480c4e540012,
  0x806b9501f0f480d63087780006080028d074e1480180804c0f00ed848032304d18005a03154402f8501a5c00120802735000a208104802538003003fdb80082080014b5e64c481ce029f58005a080549d0005c480600fe064001a080013701861080040800fad027528801422a140000408104ad000138806c4d21a0000205081c001e13486000e80fe7f0004e58d0dc022408003c7005ce480fc0810d230002cc80a2080017f96b87080300800d132f9b10801208084250001f480340a8f1b900000c800851d2f40036085f7800580242b8000cd03c800030080025900eb20810208113170044ac82f6a7b6f001b408001f700a818804208001671dccac8002080003d03c4408006081dfd7000dcc800a0452a000ba08064c900032480b408604a90000cc82f4080092b022434806c08002d7004e6c803607c698008a2ddfd4002c08b3b6f00004c8012,
  0x80f4450001fc801c0800a610072fc805c01a23c0024080032b0071d48046681780000208016db046f6c803c1edf9c000c169d0c001c52067400500801655099f64802a0b0bc0004e08028f700998c804c08030a901281c80aa080229d00902881780b8458014608121d900067c81da03c71800e2ad325c001208000650b8260804ac921dc0030080abaf00105481cc100002549f9bc820aa3d580009608026c300aee4807a4516a0000a3c276c003801efdc00160b72d00006080135d005bec804a08005c90063708048190d8000300543e0000608ba2c004c925ecc00da080872f00681880160800d2b01a97c80620807a9b008f7883f008004450049e8805e080013702928c803808000fb080010709336500280e6fdc017c0828f4f00008c804801eddc004617b0f8002a080094d51ad34804408000e901937c802e208590001e08018550051e48020,
  0x4abe8002802e8a80002adc4040006080953900039880160800959ac7784805608003fb0069108070080314b0004b080262a79dc00a2080074f1d9d40800c842138001e21d76c002e05ec50003c08018d9007ab8849e080feb3003444840408000a7080030102261d0004080045d4e833480120813ab700061880200803d2d0065d8802e08001eb08002dd060c6d0002080377f01db7880cc080191b00121080240800509854dc8803001b4780006080028700ddbc80643a227c005408005ad0041c480240801999000e64804e08194e90003188032080c325006adc801e04707800640800af304020080382609f000360888bd3000034807808038c900881c8016327978003208003df00943c8060dae63400305279ec009a56c1f002dc080946700f4f882de0fb404027a1b8e980152092b6c001e080155f015a18800a08000c156430c8050080201d01886c803a2bfaa000600997e0006e,
  0x804fb700fa5880043304e0004808001b10800209027991004edb5cc40008b5778c000478be4400cc0c7ecc00420805029000540807e0864f5d0001a4801408038e3000f64805e080160700a7a0806e0800df30097b480b41a22f4010cbad3d40146144e7801e410311000440863d5b00002881c2044e1c012408005e70036fc80306c9b34000c080a9b100063c80125c9040004442b1f8005208043e100120c806e4ec9880028081c7d1001248801e0801f670bd81c803c28d99400180804aed003834805a080139f000f9080060800de700477c807a080263b019f90801c0800595022b7880b6080079d0b8564800c080a4ed00b294811202f5b0007408f708007203af4c004609c4dad00001883cc080161b000f00820c08003c702e7a8803c0511f000a6080395b012e9480de08005f3a0726880b00a46480006083db4100004c801c0860a4900008480420801271023940802c,
  0x5203d0002e0800061080010d03a3a500660803d0300523880263220e400a208079070159888328080643901b918804e131b5c0038770444023e2205c0000e11daac0028087655f000024808a2ebe40001808001f7008af08032080152900d7cc81a20e2ea8002a0f52d401aa08012970092408050080001d08000c72a2061405408a272b00003880220801a2f005634802a081e9110001e0804a0802635000a2480060800abd0256c080660816a9f0000d4801608001f3009cd88018080387d00283880061bf4ec002c10882c003409e03400d208000b5042a68807a080dee300013c80240f8204054c08075eb019ebc800a1868400036080d483000264802c08016bd003ddc800ca62344006a3baab00096c9057c002613b29800060a6634001008005bf08271c813a080042d01445881682d23f800d808005e700e85880160f3834002a8e7f58001808026d5000ee88050,
  0x8037d5001f5c8078080af99000324817a08002d70083b8837408001010800115013b71000608077050002e480a208010f31c0000803011f260000ac09e64000e0801a3f01fd5080540daf080018081badb00008880160804453000aa4801a3a8f68014e0480cc00180f0984000e08085a90001f0801276735c002a0632a801a20801a870bd2f480c80800dcd00607c801c0811bc003e2e6a30001208013c3016474811805ec44008408101870009248014517a8400040acd75500000c80184ea6a4004a1c8700001e04931c0034080064d0405fc805611e630004808004a3087b6086d212e554000409cc66900000c80060439980032058a9c003408012cd0dbbdc804409038ef0000348046da94a800020801b9d03bd94802a08040870004d0804c05f5f8007a79304c00162304a800a80816c03000438800208996c00100803d97000ccc801a,
  0x802029000d248064082beb90002ac80120804613000ca880268516d4001e0814e490027d0801e2bfc0400040a803cd00000c800c05a504005a02682000320801ddb00163c80c40834b310000b481a6080c63500140881005db0e800200803259010e28800a04ee1c0002080044f10dd50803c080014b080022d02ae99001c248a600080080015128c16080420b996c0022a24b78000c4554c0008c03f68800b219c44c02cc2870cc002808213610000fc81da01a4d80212080283d05414c80b80801ca5060c24804408007cd007a6c8018312cdc005425fb4c00060c1898001001cea8000e3afd84002e08005150c9db080629405a400160800557005fa0803608001a500e5a48402080035f099cf080020800925001f1c806a1a260800020800265005e4c8084080013385eb14802a028448004208003df0709f4800c080020b08002b300a4a5001207bbd8008e,
  0x2d1d74008a08001df309aa0804c1b9a38016e0804a5d00524481f8080332f00f9e484680800301007c5c8006080035b27d1a0806808023c9029b10800c447b9800120824c050000c4800c081b5650016cc80220807d9f00271880aa08275f3000094800a0800a39025dd080380800067035ba0801e5b85d4004208027af003020803a35928c00200806c19002314800403b76c019e08007c300316880681967c800c425d0d0020a080089b0025bc81b0085a5890001bc804408cbca1000014801808414350003dc802208003fd00e5e0800e02a26c002808021e5000e94805c05fc5c007e15a7c0004e0802f1106e7a480b844b9bc00e408005ab00936c802c0cc994006c0800293913844801e08381b5000100800c08043f100a4f8804e0c7eec004808047c3001e94800612dc7000a008001b100ef1080c011b5f006320c73cc001e0803bd70009708004085de800240800257007200800e,
  0x8063430072ac80640800925007d1c804a0b7f38001e0806c730071cc8004146a3c00ce08000a302bd988196080032b101e44804a33c30800f008059d1014558800c08012710016d080e401b3080036a9b4fc00941990ec002c07c454009c0eab14022e201f08016e2d43c40088080655301bb34802a08028d9012c18800808aac8900002880160830bf90000548060384e7c002c080091d011a4c81000808c27000624802a0270600030149dc0008c080023b052718800a080064d00744c8036032388000606b58c002469b754019802dccc012204412000940806cfd0007f88090080036d009258807e08000e317e92c8002809908001e065ecc00061036d0002e11b11c0012026490001e2268b40008089444d00008c8018080e915000ebc809c08000df64bf04815c0fa05400e808015bb11f634801e0474780032,
  0x8000591231808014259568011a04d9b4007003a6bc015008003b304ade48306039348004a10936c01b41a966402420801529030218804e035b2400180800f6b00130c805808000430a0ecc80560a1ee3f0000108060047e30003a094bb6d000024803c08183a10003548008080094f03cdfc80ae06681800540a1e100028080095924d3e0800c09cb58000e0817ee10010648054227c7400460804ed100655880900ae798009e080ace1001d74802a08005cf14afe880c008022e1069e78814e3f1e2401bc08010032ba4fc800c2eedbc004410702400120680b000360438340012085084b00022080100898a130000c0806e1f66dc002e3d6938000e0802665009e2c81b00800bdd6a11ac821a1b2328028e0bfde4003c089694002a06a7d000bc0800a57003d2880c001cc58003a08001070c0f5480060813cb5001de8801a,
  0x80763d00714c8006080288100bb98801abf14cc03b808154fd0020048024b45a9c001e08085db0061e0802a43acc4000e4197d000303b32d000280800071246780804809e850002c0be0d8008e0802e9d09a95c804861274400380806f85000784800a080143b0011b880fe080dbcb0043f48064080023b016344801408019fd00f77c80bad4cb88007e08001cd1f894c832a072de800726da84c007e080ad5f003f38805e0801cc90af2548018b2008c0038b89ef40024080062f08008150025f5001c038d3c0138080871f00138c804205db8800bc221bd000ba20c8cc01f8059bf40024062a14004c080637f002454801808081bb0002ac805a080762d00661880ba08003fd04a31c8048b3a5f40014917104001c080040771712c8012080023b00a560804a571924004808543b9000074805e01fb00005431c578006611f61c0006,
  0x360e800642a8970000e08004eb006034800c08015670033ec8006080279b001310805405aa4800ae08471dd0002a480cca37a94019001dd540048d7e6ec001827003c0024080544003205c858003a080044904350c814a080289f04b24082be9c6dd40090080df9900123c8138080f89f002ea4801427abdc007208008bd003e3880303dbfb800240801a1109fb8080fc0800e6b02172880181860b8003c0810f0d0001a0801e0803fcd041b9c804c2435c4003e01e3b00042080007122160c801e09225c1000010816c23c44800381e9c080174045ce0004608000ef0ee94480800800a3d0059848010080018d091bfc801a0801d35000dc080400800665131040806c0800191080030101483900de080236307b6fc84280800655005aac801e57c3a0005e0961c3500000c80080801139001144801606f9a8005619563400cc0800e87086d64801608011690327488072,
  0x801feb073e3c80924bfa90006a089da4700005480f019e1a400440e370407440d86f4000608066b50011e080060813d930013f480400f05ac003608c575900004880081e872800180800c31002de88046080280d0006fc801abbb778000a08095bd0032dc80a40df5bc000a094b78002416bcf00020d9717000300bf810010684fe34012c20b464009e080224f007c1080660fabd400b40800b474ca6b4809c08006230045d480060299d80058080084100493880da0800ffb001234801603f3d8011008493c9000218822609936c01320342d8003002b038001430aa9000fc08002ab008368801c13a4600014074008009a49fc440042080009d22f440805a0805db9004284812c128f3402cc0768bc00d8080096b00cd64805a0800cb3002a088030080f5d1004028803403b3d000022ba5dc00ba,
  0x7c1e8003c080012508006fd00d7110032522b5c00a6db5d60002408081050001c8803008009596b4d68800861f1980016080750700068480de083340006008005ab003480800c035a18001408012c1410cc080340801343009b8880600800ceb0057a8802a1b8ae4001206c6600020080d48d00092080420ab9740072083d2d7000088800a08063f500246c800208003771ebba080fa0fe85c00b4080dabd00455480f008001335ddc44811608a8de700005880fc080004f03c380825e080181d08224483480804ea100175c808a0801f490014208052054894003c0802d8900c3b48012814c20000e029ce4002e08037df00229880240808f3f0020a0800e0805e1b00452c805e047bc80056080064d7cbc14802805280c004a340208001c08054eb002580803e08086d1001d54800a08002bd08004bd007bf1002008e963500001080ea08060d900462480a00827d4b000084803608001150252f080ce08127b7000f448040,
  0x81307f00062081c60800a3912b8a480601e4854000c083aea90000b4801208004a301db08800c08003fd0c51c0800e08004c10dd0bc800a24beb0002c030b9800360807861019f4c800a0a858800a8080215b0413e8803208b30d70000148276080087153c938812c080007108000a70277410022080017508005e701158d004e080001d082fe080620800a970185248054080013d00efbc806c60f6a400164858b0005a08002d705e0bc801801b35400247d2a04004e0800eb95bd5688006081402f00081c800e08020ef0a4e008058199bf002f6080335b00f2548018948e6c00061014e8007867f618000c0801bd10132e080a04655a00078080074f3d1490803006ba9000d2084670f000144805c7dd50c030c081ccdb000eec823408020ed0591a4809a08002e300d0808006086c71b0000cc8008072dcc00341a8584004e080156b0e5320801e080610f009384800c058734007e080016f1718d08084,
  0x8034c901b5b8800e63a33c008202ffb80006080337300075c80480800283b7e3dc801e278df0001e08016550e6d8480f2080014b080079f013851001601fc440036080127916f7e880540802dd3051ed08006080046300c99c803e080062b02dd4880543e2ca00100080009d08001330b8921018873def0006066ab5000040800427007638808c0800c5b7cc0708082397674006e080509f006830803408001cd080026b04eca900ae08032170135cc81ee7510300190080b713000b70801a45a0fc000a16cae8003e021a340076080041b031aa0802010982000282a9f90006e361a1403ca080305503f2a0801808019db000ab08096a38ffc00bc080121f002eac817208f01e70000188014c841c0001c2f9ec8000e080497300281c801e9b7d3000220800517006384800208129070002f8801c17e41000060dcd4c00b4080264b0011f4805a081e60d0001c880800802e3f006d488114,
  0x184d08001008008f500c37880540802d3b001230804a3717f4003c01a7a400a208005110f74e0801e04dbfc006c0800883001afc80280302c401d04315e4030a214e180078b76b28005c09629c7000020801006cf00002013204001ae08009a91458fc801827a26c00180800dd5025d1c804a087010002e080a56100135c80564d00c800180e9bb800540801b47006d30804e080682d000f8c80a0074874003e08002e775554880840812ea50001d0801c04063800562ae3a400ba080b1dd000598864808a97b10000388010092b54f000018800c08002cf61701080140802a4f00a7f8801c050970003c16b8880188058138013e080d0bd005e7c80ca854148000c0df800003050ece00020080217d0084a0800a20841c000245bcc800180800c731c5dd880340804937024db0801e0800b9306c444803e08003d10775288088,
  0x800abd005d0083860f65bc000a40e120003008aa800024080026b022398801ab1de64014808000d3080016101806d03144b5924016c080170f130b84804e08000c5019b7880560fdf6c00de080118d1c1ab0802a081af69001da480341899cc002c0818c49000d4c800c08000d301ff04800a02de10005c0801ca518e00880a82e78b8001c08364270003f0800c08008833d5c4880020814ddd000134803a08003b904db2080020801df5002b1c801657e2b0000e0ca027f000004802e085493d0001c8809008001af0146e881580a2fb801c0080001126c5c8842604d13c0014080668b0010e480640806607004644806e080006107513080068c680c00060bceb80024080121d01d15080720804513000b9c81ccdd768402520500d0000e4f5adc0016054eb8002ccb6870000c08009ad83e348802a0811baf00092c801687a8a800245beff0002a0802d710005348002,
  0x801391245598803e04bb2c003c08029ed0149248058080015d080021d054a8d003e1965b800184fd498007e1be7ac012615b0f0018c0fcc3801060801ca304d7e480bc55bd24017aa0790002c808000890478b0802008002c504dff08052080004f080007f090fb50042080013d3ede88800c0802e01000b10801e08002d713f73480020641500010100009d04911080080804d2f017780804c0800aed0cb5c8803608cd92500002481380800bc300549c800c0801e2b001adc801a080e2d30004c0800c0800a3d00287880c0038c38037c4879b000320805fcf0004b4801c08006d9004e6c80b4080022302613c80ec08276ad0002b482b8080008908dadc8078080082116e1cc80720807ce50064708052080002510d2a4802a080175d056d48803e0cfa9c0042080834100084880700808fef001218806c0812cd900366080140800053080017b0378990028080082300d9f8805008df13b000028807c08002dd6f36908042080021d21ab9c803e0ee5d00028,
  0x80122300df74808c08055270007c480ac6bfa6c015608051e302d420802608027c503eabc80700bc8ec001ad00580001828dd100030080348b001270806c08007c3cf129880487d039800700800cf101180880c00800e571200d880420800c0b56c214801208007130088808056080922f000ca4801c0800139195f9c801a0801a7b00db688010080a1c50025c8805008000bf118bc8813608000b505d93c8092080232900d4a8819c0800239080028d0260a1023008006490a6280809c0800013a2a358810e7afaa400340832fed0001a480120b2c20002c100538029a18ad2c005a1dc560000c08003710538b880b8080052952d8c8803c081f26d000f60804e080905300183c802a080e615000990801a06a16c001c5a11dc003c0802e19000714807a0814be10000c8800c0801c4b016180801c080064704c7e88072080156b0070d480360804f3f018a68800c081930f0001e08108105e1000062a99b4000c06cd5c0042,
  0x80052f0808a480265527c00034080187f09fb288012080138b00c5dc805039bbdc009a02676000506ea4c000240800251018368800608ef7b900004c80040af9d400543954fc006c086c5bd00003c8014080006d4053448048080094302b66c8042080b0cb003268811408009f512b480806a0800b111a5f2c80a4083c6050005bc80221e4320003808011ab0915708024094408005a080015b12e8dc8016081c6c700031884a6084274b00046481360801675002190809208081af002b6480420803dc100042880040810d1b00042080021032040052080485b003a388024aed470001e0a752c004a0800059080038f0e426100d00800ae7005dc081ce01bc3c00120802c93040b008008080351700a4f080225e0cec0026043ee0003c08003a1032d98808a081c7c9000434800c16554400282c22fc000e0800dbd0e5e10806c0b0c0800480800061080074504af09063a080f3af00051c801e08095f9000468801e,
  0x4f524000208012b9001fc0801608d7dd700005481980800b6f010fd4800c1f9164002c08008510061cc801091650c0038040114003004e224004c080003d06eb7480260800679002d20804805017001bc02d81803ba0573ac003a080001708001cd48acb1004408003df008de8801608045310031ec8012080214f00094880240801669047790801808000d3050e2080681dd1d0022e092ba23000014800c44ad8400160801e4d0030f080383f9080001208009eb30a784802213d8380008080004f107a98801c0800b156f5f70808c080013d11b2888060068e58000408035b70239708024042e88004e0aef54008c08000ef08003b900fd4d001611254801e0080025700fa3886663205ec0008080008b080089b024cad004001fb240006125520002a048e340056200f600036082023900025c801208000711cc550801202d91400180da7bc000c0803a870003ec804c,
  0x8a71830000b4801e082156f000d20800e0889f2f00001c800608001cd080052f015299001c03f78000b008006d303da2080100800455d4b20080dad9cf1c0196080b663000ba08086080778100511c80420806fcd009370803008030df03fd1080fc504f98006c0802573005c208648080009d4affb0801cc85e78000209aaec000ca76fbc001c08019ed001554806c08019c7010a64809004a76c008a0800025068bc88012042d14000c0349a4000e08011e702f860801e080179b0068a480280800125080017b01f26d0012214c50000208d0d4d00005c8040080018501077c806808023630047bc804610bdb0003208007270ecbfc81781a6a0c002c026af40064063954002008077e1000964808808005992fdd5c808c0be4ec02da08020a100294082a21405ac00ee080139f069420808408005ab0bf2f880320b9a5c002e47f568003009934800ba3cb754004a05f3300016,
  0x8335570000a88048082b1a70000788020105a5800700804e35000d6880260543dc010c080391d0008ac8336080024187e5c8839008068990002e88026d25984004e080002508003772fb57100189c8660020e16f38c006c0801727134b8c801a0800095034108801c080fd2b0032408008500050001e08387b300008c802a072e60000a0802ff500105c800609d380000204cb1c0022337968003c080021d34af40809277dddc000ca84da400760e2c9800800805c89002c98800c0801915001b80801c08000d30d0d88800e22fd5c003c08046090419e4800656c308003c080358d0007108156193f0c0012b702600046080cf890003248006080677901aaa880382bfb88004808000e308003ad01167901a408002e7b96080806c74b058002208006bb01a94c82061a93f801b4080037305b6b082900809b9300155080100800eb76cc87080a808196000180800acf7cedb0808a,
  0x8005ab009754800408008cb758acc80b008014b1001b4480a20803d7b00dfa0808e04079400060800c9d079ba8812c08000a72644e080480c7e300674149a9800400805ebb003528809208e2735000044804208004b14bed8080120900d7b0000348052085f25b000258800c08005ab5bcc208062081005d00116c8036dd24f0006408020e30175388078530b98004a08042d300dfe4800a08eb2e3000030805a080016f016f14803621b070002608003a1016d3c805470e4940072916228002a14dfac016c0803a1502232c83080a0b9cf000014800a7585c800f883dce80048508138005849eb28003c08037ab015c60800c080006109ee0880a253331c0060080055101362c801e028d28005c08006c5043df080360554bc0168080065b00430c8058080033526d114803808070cf0003c48046470f5800980800107080033d020009006c08001e702fb60800408005c91d9b68805646df8c000a,
  0x82fe6400180800fbb2a1b048010080033d5e6c2c8026132238000c08070870004c0800408064010005e8800c0d8720013a1db34c001e08051250016f0802408071830040888054080020b008f8080360313ac0066080477d000cf8806c02d310001008000b356cb50801a02b4bc003a0801f670b2f3880367c314c003c0862baf00018c8020085b8cb00013c8004080019143d1fc804224c46800543e51d000240800481081288806008000ef0124f8807208004bd0478d48012080179502ed4081a0080083f08500080dc0804a5d0074e8807e5c0ebc00e40bec8c065008957c000408010510054848002080760f001288803a520ee4004808055070003b4802608002c5008e7880662982740024039e2c003008058c7000304806081c7dc002e080035b71c028801408a8fb300005080be0a4b8c001808009852bcfa480260801e01000b4880b23bb2e400120e13300002,
  0x2bec0001a0801f850018c480a224cdd80010dc5cd8005a0826c2700006c800c080096b00201c802ca8089c0076202d28006e5385ac003a0cb1d8012041ff88009204c79c0022081caff000360803c08005a7010c68803840a90800461281240042080085900fbb8812607d90403201443a401d24ba1b801d6080612d01b88c80785c272c00220800665004cf8800e9b11cc001e0800f43060bc0802407ef38001808070c701d558802e02cf1c000e080254f0008308046084d4f500008481d609dd08002206078c002608023ad06d9e880b203cbac00380800b5100aa44802e08009f7070c388012080a41d005fc4801a0803ff1035f00800a080102500285c809032cd6c0006673bc000320800e17025ebc808a0647480070081381d0000d8802c10d4d0065e080064992f154800608992800600800a1f1622b8804a,
  0x3224c0034a79274004208031c700052880120ab1e0d00000c80d208002ef01c56080cc0355c8006608036530009fc8026023cb0000a0809de7005de483ae0800be9010bc08014081969700014880060800053c4cafc801ccb16e4000c088ad4300012c803e0803a630079c0826208015f70eb854801e1ee64000301708e0001408006d9055f28805a6f29e4005e0860b7d0001988090080481d000a3881820d219c002e090fd800020802719017b0c800ad89450004ec509f400326204d00048a6df20000a0801d350833f48032078958000a0be0ec0078168dec00920811b5500020080a6524f34001a0800c5b09e480805208007bb67c1c4806c2dc954007a062330000a16a57400084df7c400300805f9900124c850eb65d700008c608e00070c5bf800044080f50b0012e881ce080071302d1b48006080c7f90002508088,
  0x804e0b00ee5482ce08002a100c70881ac08001f30082f0800c08055b70038088078073868000a080193105f964800c0935c37000024807e1b28800002080aef500047c8088029bec004a0804a87000968803a0d6c2c002c037c240042680c180012808124001008000710800241106add007e08001af0fbce8800e0801147040d0c80fa080e7490001388008080be8d0003688048080291107f538816208016d3001f3c8072081199900065083d209767f1000014804e08039bb00275080104aa750007e050b2c002a165540003c1d0b080032471fec00520805975002dc08042082e8730003fc803c080103f005e7480480800bf50034a480300904d4003e0851a57000068806c0935800016080002b0cf264803c080031d06bfc4806246ab180018081359b0002d8811e080bf39002db480361e6fc00032084cb05000034834851ce9c01200804fdb00991c80120e50d8000408001b1010e608026,
  0x8000ef92ab4c803283434001c8080308502fe9080402e3410004208029d503fe94800c22eb1c00126867300026ad9f0c00040801a7d0ce19c809c0800de70028ec8036c339d800606f83e800240801cf9009b7080bc080055100cab880240a602b700001080224f3dc400080cb50c003a0800097080016f02b489000c08000c501545080087328c0001e0ba2a40202340e00001e18447c054808189c100061480581b59640012386b200032080004906160c80283c5514002a1a7378006607500c003608130b7003c60800e1525f4003a33f090007208104cb0001ec81c20840bf70002b880140807b55004300804e08021a1001b648012080089f018ec08048080049d00e9f0801263fc2c0034080217d001adc80129beb00001e08001b1210354805a08000ad080025907c83100a209c534010a24fe0801cc0802eeb02a1e0814c080010713c6588072,
  0x8001df0528e4804a08026ef00bf20803a08007090029f4801e0289b00066080139d0018fc80060801d690cade8805c080276b0933a0801c081a6bf0006d880960801d210008dc80360b2590001a0e22c4009008564790000c4804c0210b4002a2ce6b00170b1583006883c8520004a0800581024e24801c08004d5002dfc800608e9f8000e080b1a9009adc803a0800b65003e58800e45431c00d20803af30128d880ee08002f559fd5480120555780036080028704620c803c0801d7d106d4c8078088eb170000fc801a08001d300ebf0801630eb74002408008c34c8aa4801a3b80280004081707b0009c080a20807aed002454803e080005908000a302c90100122e5694002a0aef0610000088006081ac150001c4802208537df000108808c8ab4a002100802ed300230081ec080385706dbf881ce1d443c00ba90c838012008024790b03088010048c4800360844a4f00005480c008010f10054248054,
  0xe45f800c402f25000861ffb0400940800f4f31356c819469dc0c006008001b10089bc80340842c19000234803210000476647c88028080665b000918805a08012cd02679c801408095f90005e4800c08200f50017bc802808000fb03423c8006080160f0043f8847c08006b94af39082980803235004f80801e09168f7000024804408026690044d4805a08008158cad4880948984a000420825f070001bc8006085bcc90002d080140800ffb0195288030080589701f4a880240807c7300698080060ae40c000a0816d390001e0801413e4580058078cd80020081352b0002a8804e081a8f90003648070341f3400540801f75003b64801e08011d737f518801212b16c0006783708003850319801fe12bfa4019e0800cb900a930809c08005d5040a0882b00b215800da21226c00f0180000d5407f4c08408cffc009c5a4804004608018ad002b388074080cd490003d0804c385ab80012,
  0x5ad41401183f3e7c0336081fe49000768806c0814c65000f90849a09d1fc0076091fce300003080200800a130f18b0803c614338001c0ed3c0000c0825c63000078802c0800dc70f4190801008002c500b6d0800808086c30036e0804c0802e5707ef488044579500002a08001b102b8d4802e08001af0903308086c965a4002408000f1169874804008e5d750000548012080a04f003dc8800c08001f7023040808c0804eb5004838801e08009f5002b248096080060d05bc40809c19a52800d00831fcf0001f882be0801ecb000bf4802017d424004c0806ff1000bac81dc03edf403e808019cf206094805008003fb003c44804c080b46b000474802008007cd001d84800a08008411a3e80806c11dbb80026106aa40010080042d022a34808c0800655018e3c805a1c6b7000420800595004f24801e080b0bf00a6908036080c61300290c80121d7fa000420800a7b019774801e1a782000240802597004ec88030,
  0x8499330000848006081341d001248800252f93c0010080051b0055a480840801e95000744803c2e818c00860304280144258950009a0d2bdc000c080406100e9c480180802b3300e214808459e32c003009f9cab00000c80206b27a4005208000e908001b101a359002604cf54003a080058f31b2888006b42e14003009b3f40134080076d0060a485340790dc00100800e5d00414c80063b47e0001a0800241016684805e0800cb50045908038356380001c080008301fde88038082eee90002d8801203dc0400a801c624000c08162d90004e480460801acf0018c08060080048b011100800cc543d8000c0c62700006080264b00f5ac8018081c3c001450564c00160800d8d3a374080b408e00b7000018804edd888400600f4ddc00020806fd3000398801c0800283012240809856f810000c04d1f8003c08029d5090c80800a03d56c0014,
  0x6875a00012088a71300009c8006080041ba362f08038dc3400001008001b7056d6080a40801ecb04952880222536ec0236080254300452883ca080172702958c800e08041bd01afa88036183cf4003009defcd00001481ba080010706337880ba0804a1d035a6c820c0819939000fbc800a1122d8008422fe9000d20802f830023f4801a080008908000c11da6c9000a080055103b6648062299ba0002e3f9edc00086d61e400240806d31000274807020eaf40008c4bdcc001608001911df79080140cde8800540802615032e00804c080015d0800481031e4901580800b3f004928807e08000ef36502481da025df8004208000e90843dc811a15aed0019224303401da0a0fb800340483f0000c0801c19000df880842251b0005403bb9800480800bcb06c9a880020800a210639ec802e08001a50504a880de0803419030da480781d5e0c0020a959bc00a0b85294000c,
  0x8080770008f8804605f4cc022808000c1035b74824c157ca400860800101052dd8804209083c003c08009850a3bdc80040801ce1011acc80020369d000ae78bd9400100a506c004a6852a00034080155f1b8b6880bc0801d5d00484080a2080105102e1bc80a80800139080082900f19d007e084ad4f0000708022080a3d500284481880801e3d0547cc802a080026b01ab18803c0365f0001205b6e40028080004304f7f4805408016190021b48044080021d1941ac801608005ab00504080065d7c4400203820b400648e9524000824253400e80801297000c9c81d602c1e0035801cf5000660958bc0072080106914994080ce080bc770008d480a8165af400880801f5116e06c814408569cb00005480741a61f4010815ba4c00160f3b88004808001df2acdc880087d27d800043b19f000a40848a97000418804c31a91000680ceb400010,
  0xa23f13000008802808022e50269b88008022ad8006c08065ad021e50802408001071441e880580803be3004608801e08122c900036c80847913940080080042d110b4c84a408016330c7a9c817408000610291c4805808005950bd54c806c08017e10d55dc80360515d0004408b801b00002881f86bba6800100bc3b80014339370000a4a7504002a08003a1063018800c23dc90004e0802a5501ae4480060800d3d0289c880ae0801d39001f448012080dc75000348805005e9e80018070ec8004634947c003c487d7c001e08006d902c9888024080008b08000b548ce71006c1add680018082ea470006a8801aa81f3c009c08018d9004004806a0806d5d000618801401a2c000cc676228000a0e48dc00081cddbc005a953450013c08011d1075c4880860377a400c40a3b4a100000c811413ce84000608735490000f080200803cc70427f0812a080026900819c8062,
  0xca5bad000004800a080333500ef5880080800b23001aa880760800d875f427c80126a64880050ce61f8005481809000c6080062b1075ac816cbb00740374b17fcc006a081bf8b001350807808000ad2afcc0804e029c0400200800bb700172c801008032e904aed48002046ac0001c10c1880090b57d7800800800445019cb8805a01be9c004c07ac64002a08001c1080037700b38900f008000711cbd08801e3fc924000c080028114b524806e080083f0024c880306b5eb8002808000670b6b98800e055f9c001008118a300030c80080234a4005e5ac000010a080050b9dd944811e0800053039c308332084ad650000a4842a080a38700490880060809cfd001a4c800608662210001e0802a0819639000bc4803e08001191a71d0803a25a1b400621cdc980046049c14008c062084001e0800313310498805ea4d99c0030080085f03b634807a3e4ae80030,
  0x4e56000acaaf928007e0804d6502556c824e08001bb08001c10675710034043b7800d4080044300e02081b40800af302299881e236953c01600292bc000608000fb0125e880f0085f8a90000788014048620000cb33608011409cee0000c1078b8006cac0570004202410400120802681019408804c0cc39000500a17b000420275cc000407257c00ba0803dbb004b90803808035b7003ca0803402dbe8001e092f340024204024009c92661c01ee256460029a46b67400be080017f2062b0806cdacaa80012080430700551481b6233dd800c8523c480054a0d830000a0575c40014122f74001205c99000540805047014c78804e02a7fc002e08005cb0084f0818208008e90035cc8076082533900006080140800eb90cb828807608173ff0000b4800208007570136b8809c3958900042,
  0x1ee24001e0801f3900ea3880fa14fdfc008c3d36dc012408004ff00311481ec9e2c1400d2080acaf000d3880361ddc840002088fb8003a14bcec003208012af0db1408006047e040076034278018e01d77c004e656f90002e0a812c008c01a5fc002408384c00660d8e08001c0800a211374f0802c0871de9000058802e3d21740030179f3400b0a68a540118080448f002ff481220818f9b0009c8856a080028d00571c800a11f58000300827fa9000de0808401a658005408006ad00de90808c08008830370588012032a5c004c080701900027c80240e03640006060d380012c79f140048022e840044081e22f00011c80820805723002fe8800e0a0d44001003eff40060080d2e300039c80300d3df40006082536d0000608020182860002808000f13651f0802c080259f003308806c,
  0x8153c5001298801e08001c11e8444804808017b905660c81360800445328710827e0800101380fa48004080155f2dd794800808080bd0004948006080008b15be30804c080036d29e33880380800b150c2a888046080013d00cf6c8104d2d304003608202fd00014880122d93d4002e080012510daa880423fb67c036c080043f04b29480480a191a300000c8032db984800300801639000c588036080002f08000ad0b288d0012781a9800701552c800c608201e900114c8006053850003e03594400780363bc001c0802a6b000dec80861ea6a00028080075100783084e8080006508001750e230100d6b72d2400060800511076c98804208031a900a37480140802e6f00377c8004791754002a0800e090459c0809808d8f00012029f54003608083d7005a8080280800097040110802608089b9000cec812c08884ad00005c80ee07bcf001b2080357d00db6480180800a130053b4803c0236440010080011b08003770264850038,
  0x49d8c8004a8585fc002808002930c9ec480440805a7f00413c8018782e24022e13502000520b028c006c179ebc0030067d04005a08004cd00429080c00abd50008c061958006a2cf25c006e0808f5900717880100800e71066fd880620801ca30189a480640807b190014f48026de251000be3d539c005408023351211f4819a083e347000148806c166d60002e0810b550041c4800608728800240800061046d7080020803c43000734804678e160005c143828001c03bc10005003d670004802534001f01951e0000e08048550006dc801008000950236f480320b20c0001611886c006e0800c110035c8835803c2b8024802c518002e75096c007e49bc600062080259300541c80127624d80052080cfb30027cc80620800f432794d080520800bc3002664802008064c10002d4800a07ac280038,
  0x800ffb39cafc80420807e410068f0805e080058f1633ec80c60800049080010f225679008c08002bd970810802a0800bfb04be2c8060091968300002c804003299400b40800fa7001f148032cbd830000687b29c01240816d530024cc80900fdcbc0158080576d00047c824ac5b4e80006540f9c0026081c9f9001b20800a08030ef000c848002814778008406dc0001063bd5dc010e08029a705fec880e6080017b03007c80f0160304007608006790a524080260f8ffc02140805c2f000e1c800c080b647002b2c80600801f010f189c800819a16400061061f8004614349c00ce080380b0009b080a883c1e000040800305017c88800808012293e6d6880160861c5700009c801278205800aa36acf403f0ae011c00b43c7b14006a080098909cfd8807e25ddfc004e060cf0000e08139db001924807608002ab0250f8806c0811135002bb0801806e9a00024,
  0x808335002008801c08012df07e2408002526b740036de0d3000d047c31000aa080ee67002284801224218800129cb3bc007002448c00120800049080007f11d631000e0800ac1006e2480705a9f6c018029f19c000e080728f009a4884ae080023b4d001c803e080016100e720800c08010bb01068880607c7e28001e0b908c0030977a04006411c2ec02a202d8e0000602131c001608004492fbea8805008dfdb1000028801808000e5010df880ba080077902ca4c800a0802ba3002a30801808014210026a0800e94b46c00040808ac70009e48020087ebdb000164804c357fb4000c08004190cad7c803e03bff000d808003a903c0a0819e2accac051a0fc99000120818011000ccc802a14020800a808012b5087108802ad21f2c001e0801a4d1245a880180863f850000d8805419f98000240910f8004a024e0c00064de8280012,
  0x8ed9e30000288030037868002430ed70002e080018523841c801e029568008a7b5c7c00e01d7ab401b40805179035d9c802008000e3080033b01a57d00a225679800460800065023cdc810208e4b801401dfd08017a21a09401aa3c7160012c08130e1002f988012038b040094080383300218480127bd038001a26bb4c001e11b918001c938c70001e05fae4001a01ab0000460808be10002f480060800a2100235880182d856800360800709027b9480c82a859c02a604033002d008002d710dfb0800a0839dc001e0800067654f008030b7f4e0005a08883c00cc08018c7000f24800c04440c008a080029508cf588024373c20002c08b0e21000068802e080125304b23480de0805623000690802a186b1c001e08324f500072080080802eeb061f3080760800199080044501ef0d000e080a55b00015880583eef680050,
  0x9585df00001080400a845000f60800fbb37bad48044080025fccdc3c804808002ef0264ac806005a3d4004e08051e300065080ca08002f904e69c801e7ee64000088978f0002208027e305c21480320800f4707b788804208013d500b294805e08004ff006f4882460800eed0034d482de0800c73006b0080fa080055705abdc80e6080033b20e640801808513000420b67a4004220b14800060800ce50029cc800c631ef40168ce46ec003a080e68100276080142270680094080496d00309081bc0801bd102f7a880200800da37c4ff88058365b380006bc2a1c000e0b23c0000608003f501053480460dea980050db4b6800a6080694f008a9c801819ccbc000e080413f00059080280812e470034e0806c08002f5066be8833c0803995000f30845c3cc1f800124d44740002080201105935080067a0224001208003d7009bc0803601e5d400460542880008,
  0x8075d90005348284037dbc0006080269f007948801208e398700001c802a08799f3000070803a080007f080040702cd3d001e0948c000ce085b4400d2080954b000e0080420258c4004e08034bb000920817208a297f00002480120800611060978801e08002e30cf954802a021cd80024135f00009013596004400cbde003d80800301686590801808000ef08001d3044c810022047cdc002090a634000408105bb0004bc80a2082d5d50000f0802602dd24007c09e83b700000c803c0800313080085d005a0d0002,
]

theorem S0 : RSFrame.seg 52999716000000 52999716997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504104514105145141545101155045545555514155555545155555155544145555451555555545555455555154155515545105555555144155145555155555515155155145545555555555555555555455155545555155155554545555555555555545555545155555545145155555541555555155155545155555155155555155155555555515555555555555555555555555555554555555555555555555555555555555555555555555554555555515555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999715991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52999716000000 52999717000000 52999716997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504104514105145141545101155045545555514155555545155555155544145555451555555545555455555154155515545105555555144155145555155555515155155145545555555555555555555455155545555155155554545555555555555545555545155555545145155555541555555155155545155555155155555155155555555515555555555555555555555555555554555555555555555555555555555555555555555555554555555515555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999716 * 1000000 ≤ n → n < 52999717 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999716000000 52999715991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999716 <= b) (hhi : b < 52999717) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999716 52999717 RSData.cov b hb hlo hhi
