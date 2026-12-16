-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999732
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:07.654155+00:00
-- url     : https://prove2.me/submissions/70882446-b07a-4c2f-add9-dcc89efa06bc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999732. Every even n in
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
  0x8010bb00ca80803c080274d076ae8801208021b500249c801a08004d5040390803a127c2c007405ed1400700f1a04005a0811d53004740805402f2c8001a080156500c79c800408013ed00e8748038080074502c18c806c90433c002208024b5000cf08014d3f4f800760802afb017ebc80145b8f4c06e408002d700a1148018459cac0022042d98000c08001af00ffc0802408006c508006cd004039001e08002dd0679bc806208000f1080027702f0c900662d3bec00a20825a65000278800c067db00040081997b000330801e0834be5000624800c0804855000d5c801808133010002c480300bc06400f213e008003cd01ef000280339c00134087db7b00009880301e7dc800ac08001370239a0801e08ff4c004208035dd074460800208005e736bec4801e087f7f30000a08016080003d080021d0abb4d00080801b9d0025948030080016f288794802e04c93800a8080d157004788805608261730000a4961a,
  0x80008308001190716890048088ce2d00013880b0031958002a081ba0700044c803a0800a7b008d30800c4bc648007808001c91eba188018085bd450000a88036080076102a804803807feec001c1f5bc40098080114706d19c809a01da000054083fce900004882b23519e401b601cae802d230349c002e0812ee7002ec880c2080031d30e95c801c3122ac00020f34d8003408003f10a1be0802c0801f0f0025d8800caaf2d0005403c2c80006060be4005203d188000c9b6880005a0800151054504810434fde401320827feb0000a080280801b6b050910800808174fb00010080340800871001d88800c04ff80003e080247d00167c81e6151378023e080a2d70002f4823a08080a50044888180080017508001b11571b9003c08029750007b0806e176494004203adf000180c9dc0004208010c1005344804e08026530009a0807e08002dd030e5c801e020b180034,
  0x805ffb0064288048136d7800303bd96800760822f370001bc812e03bba000a01ee2e0014408001bb01912880ce0445ac008a0801fa50cb1f880fc0801f9d0798b08102099e8401080800971011eb480480c3c3690000048096080047f0f1de0801208018e50498bc80be2bb3c0007a0807f4b000874806a0800fad00fbb8800e080022301837480223a79e8001802e998005c080a4750012d0800a82c41c0018081caa5000d148050082e59b00029c806408047e100069c801843f194002a0800115016500805402269801b80a17b3500000884c80806f8500d3e8808e08fb73100005480069c6f3000861364a4008a0801727016f90804e08040f905989481cc83430c00140818e6f001414800a15ebe0003e25f4b4006a064dd0000c08001e708002c5016b4900300812235000228801e08023d500f5f4804a145aa800a80812a4f0001b8800a023e7400082659040016,
  0x8000ef080011b0f56c10010080b249000ba080124ef3b4003c0807c8100b814802a0800d2d0026108042b5458c002a081557d000138801e0801ef7140484806208b4ed7000028801e0800d2b002a1c830494482c00080474dc04aa0db53000180802849000980802e140ed4004208088930063608012130cec0006080059f024390800618000055ada64805a0800d3d1c06b08050b4901000180802fa5007ca08030081d107000080803c0800a8503ff58800a09d4b5f00000c808a080004317d720801e99f624004e030d0800240840c000141dbe580030081bf79000598803a08011ab011e2c81a608060530055a882380808699006c4881ec08042070074108098023e00005a0805aa902521c803c0270bc001c080a75900923481c289fc580048113e98003c0817639001830801a1ae2bc008ad72ac8000a08001a30c0f9c80060807861000948806e080317f001bac8028080366b0045cc8092,
  0x8006b912da0c8016117ab0005a08000c108001a5018a75002610efb000042746c80020b0f6980042080036d0125fc8018043acc0004080568300cb948038d4e6f400400800c9d2024f4800e081c0ab0005c0802403d8c8007008008e908009fd001ab9059a08241a900066c82ee8a6f4800f612b0c4002088afe4007e080064d004b2080486a33d0001801e760003a05b62c00600800f4d00492c800e2104f0000c08000e98d1cb8801008006b9289128800208002c5057df4800c0800bf5033f5c804208005096d9e0880940800c1100837080d408119e700255880ac0806efb0108f0807e0804f87000f54802c08002ab00d4a481385a66ec01e60800dc9004240803c30f3b8001e247f340016080af5700036080244403e80068083cf7f000098831840cc88000a08001d303a25480127876e0001a084738f0001fc8006139060004001ff2000a42d4988018c,
  0x2274c00660800709463608809e0803853008b6c803a3bf08801340800119019a20804008000b5031b6081980800e9500d6b086fc322998000c080008309bfa080080c15b0001e0803a6d001c64800408008ef001bfc802608001a55a7d0080300802345014ae08036080035f0693bc804e1bfc88000a0b80ec00c84ed1bc000c087c52b000044800c3121cc0012c714e0000c0822021000418800408000b305fe80803e080313902d424801208a85dd000020808804497000244b2148000e03ad3c006c080136703269c800a07f380001a03046400f4d62804009814acc4001c080029305589c80d208002ab0101e881f40b00f005da03e2ec006c896ed4000638b488001e080c9e30012b4801a034508001608209a70006b4806608007c3013d70800801b6a0002a0801bbf004594804c0be884007a08010b1001a80800c08030ef0063c88036,
  0x80044500ed3480400801d3f09ede4808c0212fc00e882a96400ba2831100194083b6dd0006888136080855d0001bc804401d30c00de038ea800540801ac9003a30805e080abd700017481e0080011b1d619c80bc02b7b4002209efdaf00001880800803e05003838800c082880004c63fc18015608054130014c480420d5b28000e033dcc00780801ae303251c801e08052eb00089080106c489000480adac0002604070c00660800455024ab8800c0800f4f039f70813e080017b02ecac85702acafc002a3763a00058080008b01d4f0801211630400363991e0003c0800449004f0880120471cc000c031a94005408003d70052a4800e273b38000c0950f00004ae4ff8001a41b6040028080652f00237c804e081a2a30000d8803c0f38d0001a023f840004c1a3dc006208000bf08003b3029631000a0800c9100594c800c,
  0x866559000024805a8607a80032080077302c80c800c080033d01b56c802a089a8800280809bcb000e58804e08011811165d480fe08004e10649a0803a08000a7080011503bb2d00b6080040900b44080a80801cc9050330800c086288012a041ea400a2080005908004430ed54102a209fcac0048080189d000dac8066080100315ef6080d202be0402bc08003ad0b7dbc815208003a107d96080760800049080033503fd8d00368903b800120f0a8c000e0800bfb01c7a8800608035c30774d4801207680800660800cf16dc87480640932b8300003c800208003f5033880803a08004c1060b94803225a2d800340800445046a4080300800be114bfe0803c08007eb7d16a881020805293012024820a080008b0991b081040c1598000a08044a104c3ec800808000a77a28d4801871d9ac002e080187d011ec8800e0ace340012085574d0002a8808a08003cb73c39c801608004e1032028804a01dbe40054072b6c009a0800da301eb8881be,
  0x8005ad0030cc80380801b3702cd74802e29b800000c087fead000108808a08024c50673a4807a1758a002b005898000684a309000dc8597b80012079fbc003008003a13c837c800c01ba7400c0a7d35400925f41780030080238f000db8814a080243d001d8c814e080093515e8c8826a313e540014054d1c0048080336b00087480240ffbd4001e080319f0008c880240ad350000609e96c0070080c371000504800c08013670dcaf4806c7d3bd4002a13ef6001b6083ec53000054808a08003e57b2be0829408000475cdca880141cba1000a8080205f0420808078297a900006037114002813cc14018601d6b8000810c898007e7f2e2c005408201b3000db4805a080049d00d1c08166083bff3000294821004320c000e08010c9045ba880121a156c00120800d7903c2f08042042f6400d20800ce3002cf8805e,
  0x88ce09000084800606dbf0000c09f3861000018801a08003a1b4cfd48082080184d098b80804808a570005008b20630000508012080bb9100037c816c080010708c19c80320807aed00173081d2080476f0003e480860371c0002e02625c003208c689900008081fe080386f007d4480160802f4500b388804a0a052c005814c2d400a208000710209d0803626ff94012608a10110000d88042081147f000e0480147d531c002a0805dfd0002f8801c093ae0004a05e5a40064080015103f3b4804242f000000e500dec007e0802d49000818804208b1a25000074802463d42c007887373c035e0801a2d001cb0809808006ad00454080be0800eb70070ec81800800bcf00243c8036080035544ffb8808a08004ff00fb0480623c8680003c0de598000c0801459001a90811a0800dfd001a448016d2f45000328c8f94002e08004097c7e50801e080296500288c808008d2fdf00001c8064,
  0x80616f009ea0803cd107a8003806b4e8002e08007d301188c800c08001d302a144806e27ac28006a034284001a0813e000280ad55000180a18e0002a0727a4002a0802f4b08e6088002080020b12b78c804eda163800ac0f54c0000e082709b00019480ac080297500506480c6080296906ec40801a080015b08001cf01f0ad0090080069d02fd44812408a5deb00003c801e08021d7004218803ed803dc012a08003df1cb94880f80a23ead000008821408014e72ad50082c411c238001ede285c004a429c6800341551c000b008018b90015e080ea0800ae5004c248030080621701f6c480640b2284001a0ec410008208004b102dc3c80740804aed00b81c8082093fc002a20802f570005a4800408598c00320803581005630804608249fb0008dc803c0c7e6c009c080004908000830507fd003e0800b6589b0e881ce0800ae70089248012d0e508001c3528600042,
  0x98a6b500000c80180d872c008402b824001e080096b02dee880602b8798005c08466250001d08150080195b02167083540817ea90000c883d808012df207ed8803a080a42300572480200801d870049dc80428b6be0004603233400720800de7005610805a0215f40042027ee80008cc01e8000401cfe0004e083e8b5000294801e08014a10137b8802a080124100d8e48030092973f00003c80ae6aaa4800120800e712c772c800c054a2c00184e4a04002a080013d5cd078803208011d72e0004800a16404000d21afff400021f6388003a0d6fec00182000007507e348012119a30005a0803d850113c48032080016f08004eb023789003401eed0005008243b30000b0806a11394c00ae13e900012202528c05800800e8f464d54826c08017cb010c54803001e71c00180b51ec0024080b37d000604802a080051703d898803408000e5893fd08018,
  0x80db91000268802a08013bb00269c8064080229102c9f480249d632c0086080f0f10000f882400800ae5047ba882ee080684d0002bc803a17fbc800562731e400940d458c0006080074f80a9188018081ba390011b880960806b0f0012e4807408022a3000b0c805405941c001008007c9045e7c80181ef24c0024551904018c08001370f9dec80062a3e10002c0821781000328807811bda8001008000a3357ca8801e08012290715d480a813e30c000c085bbeb0001a480b63009e800060808af100f8b4801809c7f4001c22491c00da08004e126e31080ca080ebdf00012c83c244a29801d45cc65000720809de7004094800a04993800b4728010001a07925c0016557970001a08014e700100c80ca2a127800a4080005904cc40804c08006bb2cdeb881100401080052023e2c0036a70358000c67a8e00002080425b054c5c8010,
  0x80006d031ee4801a0802c230bc660811adb079c001e3e35d000b4080475d00e1b88012083387b0002e480120820ce3000080801804f910000a082303500015c804208058c7000a3880cc0801e1302a5a0829092b900018a8573dc003e6744100060081fccd00037080040800b650087d880420801c550041dc80266009b8004208001c101ba8480d23f2cb00088080065b007260800805f17000de264a6c0018380b0c007cdc4d0c00360800f0700c54080aab29ed400fa310b48005a084d36f00006c800c0800ae709099c803608161b30000c080920793cc01c837297c006402a8dc014c080f5630010dc823270ff98001e08c364000e056ed0002a62d2fc0058082f17900014480380834f090000948078053e34006a0801ca30f26e8805a03d194000e0450b800222f7ad4005411544c00609dd66400c2,
  0x801843272464801e08005510c6d40801c08000b508000c71919b9000e0c02ff100000480100800335004d6480780801ae3005f948014080008901ab4c808408267e30002e4802a0800ac1002a98806a0809043002ed480380b0b84001e08178cd0027c8838e080013300bcf482120805d6d0006f8801c0804db100ebe0806c08004cf00fca88062087e2470000c4800a080017f02ac30800223ef9c003c080e243006f2c81382abadc00ba236bf0006409fa08000c0800065080068502931100121e60e4003c080044f0800515009f5500a4059bc40034081193f00041480c85eb9a4005e09cc2eb000018803e0803bd703857c803c080060700e5c4803c275164009a0800773002dd88024658bf0001e0802b690006cc800ecfb018005e02267400ec0803ff10325c48178080015d080033702358d000c031d4c00308ddd1c002608054a90020b081b4080139f00b1d8813e080b64700060c83361e9c0000181133d000660801505048abc8018,
  0x4ea64005aca3d3800eebfbe54004810f1c401ec0800d2167c7f480380803dc100de94801208010c90820d08034cbc898003e98241400300801fd3002cec80d61afb200060080015d016260832a08008bf0038f4804abae2b8007c04ad00007e080f5030008dc820c2dc64c00606c88cc00060802b97000e60800408028bd001998801a080010f031d44809a0802dc5007470800e0cbb6400281f8384001411cadc000a673e480048173ce8006c08608b300006080a40d90280174080036d015f508178081cfd3000780804403d1c800e208169fd0001ec812c083a03f00009c8014081337300091c803008191401de14bba8011a0800cf70020f480080806cfd0003d4803a2a0f60001a0800923001ef480120316e80010081dfcb000cd880780802b8d008fb8814402367002100803d7b0004b0805c3f8f780012121b64003c,
  0x293dc001451b81c00be08a43410000a8801808018430ebf98802a08021a112d98c80480f9f3c009e02cfd8023408012af01a00080880801727061710800274c4ac001611b140003008015c5086fa08006082abd5000c3c804a08001251e124080b408008e111aed880160804705027fe4805a080008b08008f5020e990014113e7000460582fc0054080018d0800209065cdd01d6081ad77000670802e393d2c0080080af2b00883c804c088ca7700002480720800e7d0020b8801e0801a7b007efc80301139c4003e055d80007007c26000da0dfd140016080486d00444080180800815003e70802c0820897000098802808016e5002088813424b08003fa59486400540801b2300219c800c07b1d400240800071023dfc801e02fc88000ea6faec000a091b82f000018802c08016cf003dc0803c02d358006606e564006611e5d0004e0288ac0054080f8c900110c80a8,
  0x8005cb01e93c800e380b28001c01e5a001340320680036037d6c0030199de4008a08005c9036d488142080019113b6cc80180800119044eec801a080060d811e10803c1e2468005207806c003e080029301767881f208012cd00101c8100080170f001764806008002cf01f50c80540801b37000e1c801a07c9a8001008003e50d7f288050080035500bab880e4162ad0046e760e2c00de6dd4f800580802b33000a98804e0802a010cbd54806201dcd8002a3039dc003a0803eef0035a08024051d980024020670003008ab611000030803602a234005a085440100021080120808eff0001a48014248e34006c0812779000f1c805e080fbe9000f9080125f814c0018080112700906c8012027b580038b8b9b801a4080c8001ec3c7c8802a608203db0016f48034080fd6d00030c801801c3bc00120899bcf000060808a97f5540018,
  0x811659002140800402c4780024516ff000cc3ae5b8001a0800139a3e2cc80700800a6f2d675c800e88a0a8004208000e5080033b024be50048080ca4b0051dc840c31baa4021606cff000b6171f9400be8df708015841ed180124534b70000c06271800200a82037000008802408008330029908018a230e0004208fc8c0018081bb090015ac804eb3b1b0000a33b7e400960801079011070801e082543f00015c8002080052f9414d0800a30000035435d480360e2a70001880f82000c80801da5000cb0808439cde800b4361ee0000a08008152842bc806e394210002208007d3da6ba4834a080c13700462883c4d0cad000b0080015d00ebf080660b588c00340800335020124804410fbd4004cbee8f4000e7f858000280a1af000266e738c00040801f010009848012062b680014084b0890002f0802e,
  0x9e5e03000010806a08009f7001a34869608000c70141f082f4143a48000808001df1572f88034a7c790001e08005d51ba47c80080878be300005c8042093f175000020800a080fbc3002304801208009ad01d328806c080177b00cd508026d04b3c005233b76000020701bc000c0800ddb0268848004080373f00414c801a0964a8000608028c102132c8022024d08000e30ae5c0004080093555988480020a4e2bb000010818c0800593006ec88016d7cebc008a47efc80014138a30000a080001d0b0e1480202afadc02580811f8d0012a48198080067f8736c483782f28dc0024270fdc005e6316080038080cf61002b88805813bd68009c080013d080017b00b491001412bcc8002a01a9b400f0084622f00008c80220439500006080092502e5cc8048080358d0394748030080456104dae4806c080489b004d4c802a081813d000168802a082c569000354800c080030100aa4c800e,
  0x805340001e0808eb100143c8012080a6c90012a08022080004f2ec7348006049d1000420803ba700fabc808a080029502b7e8802a0806b9f000b6480120a9500001a07819400044a4d44008c8f7904000ac04668002a0803ec50191ac806e03b0f8003006f718000a08002a5043eb480080800e350018ec8016080501d0161b8801e0e69dc018804391c000a080235300dff882ba083479b000044800616775800460fcf8405a00808b1300429c807e08036d1000e70801a080309503523c803a053cb80036ad7dbc0066081a44f0008d0800808019b5086b60800a0d5b340008080044309419c8012786908000c080204d006a40805e8bde5c000808005db00345480a60519a8008c0800fd101b0708028080052f01f440802402fe08003c080007112d3808026088b77d00007c804832618c0012080020b014f808024266b180010080028d502d588044,
  0x803e57004f50800e080005907f1e480060b0dd410000088010080007f08000a72f1a99001408163750024e0805e081f3630008c4809c01cb240098080faed0041d4803a1ca688002c7c06100004080037709cb28801e0839b7700006c803608001c1b229c080480818afd0000908014080ca2500029880240cfbc000e803cb70004208b97f700008481f4972104034208011ab03d280831c0803b03000c18815e314324004008005ab087d14801e08006a10625b080060842dff0001d4805008046cf032d44802e0800737488bc880080a8f88001c0801ae3009d80800e08f1f5700001c80b20830c6100030080e40800dfd02c17880022ad57c00420801e07002ff080400803c7100255080060bf22c00d80806f3d001074800807180c002a0800c6d033050800641800c002808011630264e4802a08062a500486080808cd020006408025b10033188188449b8801f002c148020c09b2a9b0000108466033a5c0002,
  0x54718001601f59c007431c90c00a0080187f0df26c8056080020b0079a8804208002e3207a24802808015d7084ef480200800e170011ec801e01e3c8000c0e495001320805e270003d48028080059900666c802a059a7800201a13b8007203a16c001e0802e2d02286880345c5da000b66e303c04800ac98401a808011a5015a5c82e808137c5000a5c80027fd65000060801e6d04261c800c68d67400060800265007360808202f30400fc080013701a25c800c08085f90029dc800c0934d4002c080a24300a3e48022080007f08000df20b0c9000208064850094c48024080b629000604807008006475bac7c800c083b14000e06f118004c0800281a1ad20805006ecc000640800c834516c8808c261220002e01aacc02c6a1475804bc03f800006619c28c00280a0e9ed00000c806e0800e751bba6880220800aed855594809c02346c001e,
  0x351594000e0804c2d00ee90809c1dd7a800540805623001390811a0800fd119dfa4801e4365e0002408000e3074068804e0800923128134801006620400086060ec017806782401c40820513000974805201fe90004208148310007148006080001708000e53ea1e1005008023e30029c0803c729518001208365b700007480300300ac000c01f5740042056ae80004038160008c5150d800f647960c00c002768c0048080109300df9481180968aab00000c82d208030cb053578801c080043f07aa0080a8080ac610004b0805a0800a67017bec815c031dac00d808025f903c39c829a08000a308000e302b7a100500800c0b1ec940803c08000fb014938803409eee00032061324002402da94002a0801ea108f3e0804e31e65c00420f3040000a096684001aac5878002a08021850008e480640800737016cbc802a08061ff007f38801a145b04001e,
  0xb99f400d8100001d3040bc802608366f700031080344fc7e800081a9498007e03cd040094d12fec003209fa4df000010800c080094f00f4b8801e044d8c0006b749900040321ff000d80800013080004729e501003e28d09c00284d559c02d8080240b000eec814e08002e37d8fc88080ca905800100800f67092a78800c02b2f0002007c5d00012142d8c00180801f51003b44804e76858000480814bb1002ef0809c08024d90258c880c608023ef000854807805c12c00060424d0015c08056170164f8801639381c00bc081a5690000d480d0029a54004e0806c55003dc8801e080058f631f2c80200815d3100139c804608005c901437080d2085ee4000c0802ec1001fd480ba08009ad0478e080d204e4a400480801f67007bfc82b204c2480198068c2800a2080006b080010f0e8d65004aa09e400006098e19b000014807008065a100423c8024,
  0x804c3300b92083461e1cd405820800065080044f0237310018399960001a5f1824000a08035dd058ae880b635892400782d614c000a37f548000c102ff000540803821001938807e196cbc007ebbdcd000080d7f20002a49c154004608002691fe00080260d67b400600800b5144c864801e27ae68000a0803df30062dc8068c9b82400280802351002154805c4be54c00720296680054bb8ac00006024f5c00060801855005a288012080860f0009f4800608328910007188184080060d09fd5080f2081dc5f0006dc802807d30400e0164b3c00ea0800c1112b3c881d80803aeb0004c880060800397da631c82ca466c6800122c62ec004e0800043c98da8805a0802d3b01e99c80860a38e8001e08150a700144480180804ffd000cd480040802593001074804408092570002bc80a89381640066080013909f740803aa4715c0420,
  0x8009432a60f0800808028d500104080d008004b179836080660e00c4020c0e296c01865e6270003008008cb8b9a508016080025f594e4c8008713ccc0052ad7c900068029b600016080077300684c8012b6ef50000c05c5f8000e0bdb6c0004080329f004ee480200801319061ef4802208021d7022ef0818c080010749180880187ae848012658a6ac0038080d4c5008a0480101e2724000c03a74c00b4088933f000024805608020ef0014c0820a08010a3009ca4840e078fd0004008000bf5f5d1080321f2f8c00ee08085630002d0804a0815aa500257c804608007db48a5f08024080de97000168804e01fefc003c0800fbb15aa3480ce0805cc30140a88064080062f0178b080305c7930001208b0a8500003c807a080222b00cae8802e08004c70103a4802c0808be1002794800c080b8670003048054196864001018459c001408001c1502e4480220812017001728802c,
  0x8188b90024848038040b8c00482255cc005808041cb01f5cc8008a28be40022080074b37ae08800213cc4c001e080008b045008800a09ba66900000c804e0db288004253141400180395340002080038f08004690082c1001c06604800560dd99c002e08001d3080031d00fa810114207df80426080057707011c83500a70bc007807e9140004061f8c00c20800e9b0010f0805208638a50001a48020557b9c0006765d00006408131630000d880ba8e3ca4000808033a1000c14801c02ca24000205c8a80006080090700c7ac8006080201b00c0208012080020b00d2c4801208001af01f3888028080075100ba18806e5caf44004608016e52994608018080689f000270802c039428005a0803be30443fc801e08000c71e0a4880360801a3f01f3648094bbf38c00c80802f4101d114843033e3c4002a0228f0007e08008831f5e64801408087b30001cc808e,
  0x800071082a8080400808843001500802608368470000dc801211aa70000a080594d0018e480660802da900069080441ebcc80066080014b0157ac801c0800ae70089dc81b2081df7700184085f86bdc3000b4089f58009e20425400065fff20003602423c00221a9f700056080cca7004c1c802202b380000638dd8c0024029a0c0014094c36b00002c8036030008006608005ab003afc8124187074000c0e08a4001401f24c001c082422d00060c801406e8c400060b1ec0b00000880962d2714001e33d8500052d83c5400020800d8500f7888042021464008e176448008c080096b0029908034a8a8480042080ab4d0084548006020a18013401b95002d0029ab001f0080023b0e48d0802a06822c02060852d000fc967148010e614c84005a08016550b08d880b208000bf05a69c809c,
  0x80078b0b670480a6080bdb30044e8815e0805ae500a03c80a8089d80b00001c801808011d1003bfc800a5ab53800a207e44400180800eb9024ccc802008078590002bc80ac080094f009e64823006989c0102297cc8039682d60c004809c13b9000014805a08000ad02000880360800fd300316c80ae27488000160444e400120543f0000c08002ef417cd8800c0805437000900806c64f578001208002b300a4f4803c087ef35000054804804c46400787da30c00620800b3f07fd08805ab76584004011fc7c00aa0241c00262092cbe300000c802a3925080086080019906d76c80b808070ff0041348200080577d01c51c81ae08004cd007dd0815c0af7b8006c08001073537c080180935d0f0000308008080003d0a900080840fa4180006080063d67e2ec803470ff5c006208011a706e8c080280802597065c70802c1245c8006408000e33da9708026081000100089c8042,
  0x5d83c0000a0800ef9006f3c800ed362d00010080163d120db0808a94062c037208018eb0b7a0882f6080077901bb2c800a4068d8004808024410ee5788038080f6cb000578801808018770d134880184d07c8000a0817015001ac48054080121f295d34801a0877c35000188800c08024f50d3130804e089c21d00004480ac3c909c0050aa666c001208007f7001e3880407ab1b800240868deb0000908084535548002a0810f19000a5c80140f7c04007608005f36257a080a40804c0d00060881800c89f80130082e6090000a885601264d8001e0456740054a2bf9c002e080040f78bda8805c080071f100540802213c9bc00ba08004e10272b8800c0b7f90009c08008531a90b8802022b5c80076080065b12a4ac8024404b2c004208001f30d05c0802c0801b41038a588004077fa0002a08008590086c480120802e970783a8805c06df10001e1e14b40018,
  0xec6b8000808109d5000118802808005d1005d488242125fcc0046080247901906880aa08522130001648130029334008c2fe49c017a080011b059c188022076b0c0012080003b08000ad052e01002a080124703a26c803c0aeaa4003c0977cd100000c80240800e1d0010a480200279a400ba08000df02254080fc5518d8008a0800ed100211c804838e154049e081e1af0008a88012521f0c0004089adc9000024806c0800f07019254806208000c708001af0459210016080066500237c801e080eec1000138804e080078b00585c8018587bbc004e0806bdb00039080208e87f00004082008002408021f1103a408072080bf71007fa4801e0802d9d00af208036068db4000208005cb017dd0801c63f468007e25eb7c002a080158f002508801e080a26b0007bc80180801933017ba480a80835ef7000054802060f01400ee0801b250016b0815c08075a10007088002082fdcb0000f4801082dd84001a,
  0x7e7200008061bd0000c08041ef0439188018dacf38008a080690d0185cc80060e7a28004c080189d0953108042084c5430000b484ce080373f008610801e08009a3529a7c8020080026916720c80a8088de4d000064805e0801a170298f8803808011d7001838800c08025e103b0e080820800445008f64811604871002320807e9100aa4c80020a30b800120803f8b0006ec80300653ec0040080775d00b2a48032087bda50000e0802208025cd00b7cc800e06c7c000240631b8004808000fb0131c880465bdc7c008a0366d8000c080cac9001950837407e8f8000601b92c005e08000610517808008563110009638c44c002add4d10002e0801e8f014d8480266c36e8000607345c00220e8488001a08028490176cc803c02c3240046080010d63f6c0801a0809f95001054825239194800a007cb48019408007c3056d80800c3458c800e8,
  0x800d850315cc80140822ae1000a24804c08000ad055f5c802c04f70c0010080f4af001df480180803cdf000a7480380817263000c04802a08010910082008048190f10010c08008f50129a881883665a801b40800209a65c6080540808ba90006d8808003ec38001608004811eea0c8006081a9a1000900802027de40007210565c001c0801ca30432fc80020888c4f0000e0803a0232a401143e087402dc08151550000b4800e08084cd004c70804265c3cc00040804973001b5480600801ebb0870b480141e6c5c008251a158005c02360002440817ed9000d08803c08001bb346b00800c0801db715d878808c081ff9d001510801e08091c900a57c80a00802e570240fc82222002b00062100003b0aae84800c080e8ed002684801857b18c00360771380010037698000e08028db01402480640948b41000024801a08023ef0aa92080420a2b91d000014801208059e900050880660a79cc0046,
  0x229d4002a0250c80014094d6c70000108118080467b01d2808030082a9850005a081ec084849300010880240804a0f00330080aa08077350044cc819c080156500e7cc858202de10002608692750000bc802a03f9d0001e0808cc002a08008239308c080060a93ac00225f0a90001a080169300ea8c80160803b1102a9908014192f08004008000471882f880380800e9b00d138804899698800420803e87001bf4802a1512b00070832bf00020080016108001f70164310018082d079000440800c0800905b1a73880700823e99000498800c08003e54273b0800e0914b400cc4b728c00065ea0f0002413ea78000a415cd4006c054084004803b1fc03bc08213790008fc818a73386000b0080059968f74080d60802a1d006ccc80800802abb0ad9b4805a0801fff000860804e08037ab0009ec8046080017b00a1b88030080205f00acc880560826d05000bec8072049dd8014e,
  0x8027a70029ec8196080055d1e6f30807808009430065a08086bde5c4002a08000c70800257092001007608028f700788480200800c31003314816e0800e752334f88082080c4a500012c80900858745000174813e0ada7800e608012290d10e4811a0801e07004c58803608007090935fc807e0800aa9073450807696573c004835e44c0008028c34003a0f3b1000320800f5b4d96bc80160832a49000420801e5a8fc4003e02f60801000801a7b01b558801284f30c025831830c00e608076210026f880c03eaf0801b608191ad0001e48360080063d009c4481560a9e1000280e7ba000240826731000078801408000c5012890804808003a103aee0804c6a3de8001808006072a61c880062530ec000e04805000120546dc0046038f400012cea54c001a76f2080004165ea0002a080006b266664800e02c6b0009408005d5080089b002c29002408043ed003180802a,
  0x8023b1000eac800608065b90055c8814a0803e57001284808a083295f000630805c0800313018c688016bcb9ec000c0e2a4c00566504c8001e0801d7b01f34c80520800347006bb880083181e800dcbbcb00001815b19000440809fe5001b688024053600007826e7f0027c22892803580800713001f68808a0800b9900744c801a0d8b20003c0800dbd0022e88040332f58009681fdd400500802cdb0446a481f00801b59003bdc804401fd14000a617760003e0800ae5010d6c80720800425006c808028039b10005408009230088988014080021d02aaa0807008029110079808006bbacc4001824f3cc00444c37b400161dbd1000ae0825c810007ec801894341c001a0800ec30b6450807c08036e304e108805c67b8e0004c08005510035e88050245e78005408006fd8b48c0800408026d50830888072080110b00683480c6080008302bae881a6,
  0x13059400a60800e5702d7c8802c08007bb002480804611ebcc00600800d0113da54819a080026900e500804e0b8d14006a0801f970041d0802a0800755010e3c8030096b75700002480060800c9d0578d080140800d131fa948802408009d90047e080e88a8df0009c08018b9002958803c080065b0098a081bc08006bb8bb64881922eebdc037408133690000bc80160800e17001770802605737c003608278db0002d88006085c20900009480183b30d400460800cfb0b3c7080420801625007014809808003b907501c806c5bc204005a080c9b500053081000802f11003f3080780802abb0040808056080078b003fd4801e0839605000578821a0800eb700170480a20800c73097c20808c080018d05fe888048041788004808101810000f8801c47eb300006080068300225c80f0069da4013a69a2100148080001108000292c4fc1036e082b17d0000ec805a080eb07005330802a08007db59a77c807608012b308e110803808055f300748080be,
  0x8006c50052988060080048b006858803008016ed119e08806ecbf3bc00061f7ad00004623058010208000c50b7c3c804a019f70013ca381f8004801a538001a08033470006d4801ececc180024042bf000a801b4a00060022b2000820819c2500011480c208044f90092c882f408047a50005b08100085b94f00021081ca2cdc44000a09dc2e1000018803c080143301a2b0802a0800d4f04889480180800f0700c894802406170400425dd2c00012082b84009608191ff001e3080a40804fa90009c8801008002d700cdf8801a0800e3b00b564801820eafc01d8083ff4000e05c49800540807771000ad0800a0ab708d00000c801a04fe38000408049ab0046e081e2081081100229c8316645e10011608000a7025ebc80dc0803bff02e0ec8098080269f00d534800c084d34001002b5cc001808058bd00824480740807bfd00b50c809a1b3948001a,
  0x4b2600028107550000c08039fb015528802c139d60000a08072cd002a5480061f4880008c09cc880018544fa80034080ab05000c30802c08020110370e8802e02bc14004e061680001e29ef44023695601800a608003f12cdd8c8446080e52100290080cc080011501b388807c08000a72c69d0805c08012fd014be880cc720c20005e3ab6e4001408026b305ad9480161ae8f0001820c5e0002a08008ef0d410c804a080afb70006f88058140dd8001e03534c002604844000522479a40012080006709094880de09a040100000c8066080041910443080500852b550001308004082dc31000138802c09f7ce300001080347f6c38009e399cbc001e028c90005a0800ddb002614810c080015b06b274833808003b902897c829e09e298004a0e174c000c0800d5500904c801608026270015c080124fc73400b608095e3005210804c,
  0x170764007004452c0038804a0c00060802f05026848803a08003770325a4801a0800737007c00804208a0db900001c803a0805cd70025c8802408b388d0000c0804a07d83c00420800971002b288004083f7430002a08002665194002e08000430800581057e41003e3ccdf4004808010c120257c808a0800095080026503f921001e0800751004c3c807608d4d6d000078807a658ea4003408015f7020994803808010b114305c8228085c351000034801635bf50001e0800cfb01fb9c800655507800140801915001040802208037010205a480240806c290003848020c62af4001e080224b02ddd8823856d768013403356004920801723001fdc802a08003fb00a028802208178a30010d4801e1be898000613a7540018517a4c001a0800577905a88801e08084f700044c80120801bd100e4f880820800c890127bc8056080018d0a1f38801008003350072d8802a06477c00d2080003d080007f08ea710116082e6c300024480a2,
  0x804ee900037080360803e0f00097c802801b4140072090075900003080483acaa000081363f0005a084741d00007c801008043af02ba648014085ef1b0000ac804608003fd00ac38801e0adc34002c08091db00f8ec8066080dae90001b8801c080049d1551f0804a03f614009c01a70401120800199499980807801f17000c602f5bc000e7bdcb8003c0801f670afc90800a0ad24400b008001cd056c0c801cc3cd44010e080011b11bc9880962545d402480802cff00316c80fa0a519800440ebeb0000c0842f53000508808a9def7c00220800cbb00180081861e38c4001a08000e502b340805a1aba6c00a85994f400040829b3d00018c806cba1f44004a4865c8004c18a0b0005c0800b6f12b0788084080019908003f500bd5100125b2c3400c44caa6c016a0800d1f448630802808099c70005a080181ffe30009c05a708055a,
  0x33648009008000bf088038807e08025930015e481340a1cec015a03051000060396240086080a4d50002d880067c8b2c010843ec6403880801c8d0017648012c7e5e80036084ab6700005480180a0d9400140800a9f00de14800c0802395002e7c80040819769000f0c801a080059f0b06308004c9ca3800ae08001df010e9c807e080082910edb0806e080ab0700728c82a60751b8008e020dcc0248d2ea2c006608002dd03ab10801821a2e0002e03bcf40050080030103ba4c801e08002a10d6ad8803608010a302872c8010136794010e08001cd0438008036080025708002f9015e950054433194003256ee28002808049690006d880022bce74001e0ba248001e029cfc0034087911b00002480aa0e5400004607f20c01f4112b34013c08082df00642c85000840bf7000074802e16dfb8000e080064d00595c800a73cc68005c,
  0x16891c005808004cd0b2ac48050080067f12f10c80100ba8f4009c0815db1000264809c080061f4cb3b4800e0800e1d002db081784a808002a80794f00072080177b00fcd480720a1578001801f3b800640802f27049fb0802437ef18010808031db048f48813433f8b000fc080711500083881ec4e5ba0003090298000106d8060001808026cb02ec50806284bd040004080023b045c9c806e083408004c30ac50003208000b50a7a4480700800fad3f711c801e08000e933de90805627e39c00cc08425bf0001c48076080051b0210c0800c0832e09000498806203eecc005e08034bb004a588062181c9c0102088d6003106f5c40001801c5f0001a0800c0b15103c805e4f356000201356a000342a1a28003806077800de09439f5000014807208151ed0009c880e405ba20001608059ed0274bc8030491e440066,
  0x800d87004d8c8042095dc4900002880700803a150186d88084080b263000210816808532000080800bcb02105080a20801537060a3c806c088e67b00002c80fc081767d0022cc843208002a109a64880c00807db70020a88096080279b00328c8004080025909f3b481203e00c4003807c99c000408029ab018c0c802008079b1017c2c8022080008312c0a8802a0800eef007a1c802a08000590483c0805008003b3039e20802ed172f400900803745000f6c80f20803afd0128c0813e082d01f000214801c08460c0012095328003608043270066fc801207e3d8000c290dc0006c0a4448007a02bf0401ba08025f700138081983ca350027c0800a61002bc88138080ed3d00133880f00800251062e088044080079d005480800413e4980038054fc8006a08000350af47c819a05d40000280e64f000260820f5f000a4c809c08025810107b480182fde6c001c0801d230017ac80261e45680006,
  0x2a96c008408045110009248014080149f0022c480666f54b800601ef458016c0c4200015eb789cc009c03010400fa080c3ef0078d880aa0267ac007208000590360e0801608019ed00152480183c7d4c005a08063f50089108072606d2c001e7a415000020801a89004db480542c83fc0072081c19b0005608246d88954004c08ba4c004e02d72000540802b3d000c7880487998d80060043788001408017e90ee340803611b87400a006e75401a4080c2cf0001d4829cbb282400469cf8b8003235a53c001208007c92963008034080159109f6d880200a6408002808bc92900001880444d5e80002a080005308001375f1515007ec3dbb000ac302bc8001484c59000940801343008fe88002080008308002cf10d1a5006a0829a97000150802c06f1d8001c36696000500808369000280805808002d72f9cd0801a,
  0x8a13c00160f6cc000260803c970040f4806605142800a80829fff0001e8803c08000fb01d320801807e53000304fe110003c2fc3f8004e0e20dc001e0801f51007e80807803f530002208009e300183c805c081cbc5000184829a06112002e808a7300054d5b468006408000950458a0801a67b2d40042080050b0fbc9880040804d05000420800e0809743003a1c801008001cf3a43ac800698c8f800020f9b9c004c0273cc006e08005290049a082345183980046121bfc007808353bf000054800c08206470000848012080188f002280800c0f6f48007edca85c008c01c55c0034a37a5400f810606c034611b650001408011e7001ef880408758f8003e080ac5b00799c80240800fb3378854803408003b3006b4c80d80860ac000601bae000c6080154901173c803008002410219e4802acc2be00006,
  0x3654fc0036080068300966080140800851003298805801f93800980ad4889000008c01e1b944c000a081016b0001c8806c0840cb70002108084080003d051eb880ea0804b4300492c80660607980002082d2402f86c0abc015608001c1dda34880720668ac003e080058f179f0880460801bd90124bc80480805c750004bc801a2a8d68005e02ccc40024080004f0c3954802a7089600020088135500002080601350e001080838ed500007081000800eb9004b9081aa34893c00247fe7d400500812701000604801e0818929000208806c34b4400010331860010e08093a7005bd485be08ef89f00001880066d1d0c001480659c001208001fd14ca5080060800c83001204801208a86cd00008080100800833057360809608001df8b5d5c80204ba85c003002e684002a0cc740008201d04c000c080015b1156ec816e08006790484f88038080002508001a50c19b90036,
  0x1397a40286090420019e11570400443ea9bc00480b3974001209e158060479eea00012080152b00120c8054544d1c001a18000115a5e60801622a1240008bf0b94003c08017092b60c4802a08066b9000478803408010bb003330801212f3b400022ba7e800040805ed901db808006080149912081c80180841e4300026480020f2440000c28383800060857d67000274800a08650170000a88096080305504caac8222910ba8024213837c002e12445800380806697000fb880100802831009678803e032f54000c0800a49065e2480420804d9b0007d080a0080015d3dc4d0800202161400100896ef500009c803c080b3ed0002ac804a368020001c080269b0018d8803e7b1e7400103ca56c00180808281004a7c801a0801fb5001058849e0803ed70166fc80400c1b84001e05c730000e0800139080014b018ced00fa2fa360002a,
  0x28480000a24c36c000c4a52540018080479900048c80140c381b1000004800a01ba3800141759c0008808000470800259046231000e0803c1f000674801c0804fff02022c824001f71c014008764150000c4800c0800241080033b01363d004608ad54f000078800e038f0c014e50d300001e08b14c0024120a7400140671cc001002c664009e0805219000b78840c0800463011a6080aa01b6bc000405630400027d7f8000160eb614003e2253b8009408165b5000270807a0338d400580802acd000bdc80200800f47077f3c80300801445001fac807095f3f4014472779402a2080109d028540801c080e6bd000168800e080037130d6b480280810e71004e9c802401cdf4003008407c50002dc802c0593b400840800d4f011fd480048965ec0032051ed8002a080387d03c514800a0800cb301dc408012bc322c002074552c0018,
  0x7e52ec001e0802a2f0cd03880080800aa94d96088004070290000608219130000b4804808699cd00014480240201b4001a0800bcb00b73880940af9500026081802b0003d4805224ce400044169bf801c603da4c01da8a39a8002008026c302d5c8801e08000df0a67fc800a8d4ed800501000043260908804e08023290075f4800a08005f3262b788024d08390002c080092f16ec28800610d7ec00221f996800b60265840126080077900d4508004080063d1f55588084080009d0230a080a40809fb3002c08813001ae38004a026bdc001e08b9953000068803a08003f50f5c1c800e0802d3b0014d881a208000b308003df024ffd03203daef4006a08007e1029580800624ca8c004292c9d000320315ec0072143f380054080008330cd0082a04ca2c0003a8e0344004ab220b8002808000fb02f1d8803208029bf0388cc80167dd708002c,
  0x802fe70138f0803c0800cb512100880080560c8004e98a63402d4080467b03fccc801a08060cd0137908082080a3b700c06c800e2033f00028067860000e0803f5900040c8088081773b00018c8072339f30003805cae000820a14fc01160800a63a335b080464b669c00200802fdb00fbec802813bf9c0114025e5400da05c1c801745ee430005e08001b70d682480389b2bd400b20801ec500108080b65ab20c02a0046024004601edf800060800a9f02e614800205b1f8008a08031ff00451c804808006d3080095900215d00c0080ac4500014c81a40803b2102197c808e0800df30284d0801201bcfc00207d5684001c0800d6900126c8006026bc8003c080010f042750800e1573240396827f0800169b7534000665a4b0001e02481c00480800139022f74803c080107b003e94800c056184000c3f4884006c,
  0xa18a8006a560d9c000c26493c0024080061f014a84801e03070800540800d87028da0807e0800e71061a34811005f5dc000a081cab30011d080360800b2d0017f480960801b2f03a9688008085a4e5000088800ab077ec002004f1fc00360800c772264f880642d8d0001040804f63005c38809c08000fb0182c080180805fbd000c10855c08040f700070880c008003470074e8807a080f827000184804e0800d4f0030f88030927a48005e26c87400060800139127aa0800c08006f700238880020f7b940018080521500cfec8124081752b001284800c082dde50002648014a6afd4004e0462d0019808005e7057a0082c8080c12b0004b080080ebca00006080152b01ca7480300803cc70011a4801c0804177011db48048080f0350001bc801e800c10002a026094007406a14403180641b4011a8b23d0002e0800d79004614801214f970005a0add3c0006,
  0x7e414005a08097cd0021c0804e0a7d27100000c8054226fec003237ad380010031ea80060081a9d50000d880ba08001fd07650c81e808080410001dc8006081c67f000178801264d21c00700559d40054108c24002a06d3f8000e3c8aec00060800cf10f7e40801c08d18cd000018802a13241400c2080005908000950a5ad10004080cdf10003a8801868f4d80042080273701d274807a0804ac5002800805e0803d2d02000480120c7e600032ccbb4c0010080011b037f2c80960853cf9000090813801b300009808002dd00b4b080fa0aa013700000c80301c9e54017408f265d0000248006080277f00ae788024177fc0003c080c82900085880c22bf5440060026a94001006af2c00140803e1d001e8c8054080cc230021148006a694d8008a08007eb00d6ac829a08001910bbfc0809c08040eb01e3e8840810cbb8006c01e6e000168cbac4003e,
  0x7fc0ac000a776e680038a878c8004e0801813010f34804e08001e70f938081f208003052eb55c81540ab9dc900000c800e283ce80016081254b000d8c805a06fd68009008033c1008ad88054082027b000cf080bc220268013608006a100c33c803008099fb0009cc804208003d71d79a8806e63157c003008046d5000c7c80960801a030adf0080600801a691834c080dc03d1b8028a08021b5000f7480e208024f50193b0816e03c5dc002a0809e8f008280801aa9283c0006070dc0003c08020e3001ca880e20800bcf030e1c802a023c10004e06fb1c002c0612dc001c02ea64004808063c500044480e0080110500605c8060080477d003c4c8060a6de34010e47f60801b608b884d00007c82f40801ad50433ac804c08042b5000384802a085dde10001088008c66a8800b2080025904040480382cba2400b208006bb0d5bd0802415b298000608025e1001d648024,
  0x8c9b51000090800822b320005a08081590001f4801e22a290008401b518007e02cef400281af274005a053f2800de0800f6b00362480ae08000f102d030846e080f8c90001ec80fc01a4b400260674f00072600e44006431593c00140d609400300814a010002e48046080155f057f3081daaeb2a4009e08044650013c0803c131f1800120817eff0002bc8070937dac00261961a8000408001e70077708012c3c66c0056080023901fca080160800f4d002f94809e08075d100038880b40800641028b108004080644900eb38803208008bd002b6c804608002a500ea48803c085e600026080d2e90003d485040802b3308117c819808680030001e480f683627000460808a2300b73c800c0804a7d000c6c80720800acf0037f8807e0804c55005eec80cc0b6604009008019b50d566c80d408009f728fa14800a2acfd80048080006d615a3880260802aeb039a948030,
  0x6a101c00660506e8003808128d7000508809c250f00009a08009f5249204802c0bb817d0000048010080083300aa048096080016100e238800e10157c024a0801e13002808810e5cbcec010a08018d7120e48829808010a5089f28802a02d294004812263400b6051238000608041f30062d4800a080044f012a9880ea0800047080042d0689f500e40c86c400a808091bd0001a4800c71e4940044603fec001801bd8400060801a7b011620802808045ad0024908008019e8000180809215001490800c0800a630042e880f62ded9401ea09f94801880a07c80094080009d080010d0e40c100180801afb02d81080080800c2f119f0080dcad098800b60800ce5080cbc802220f5980006081e44f0012e4803808530990000dc801e08005bf0317e0815c0800b8d0029a880ae080dcb500764c819852662400f4c5340c006e08023d50313188046080eabb0004bc80180f26040036,
  0x80003b0f45a4800a08005bf005c7080d212ce64001aba9d88001804bf98008e0802b4b01f79480c608010b1013e6080501800007363880801008037450240608018064e90002a080349d01106480542de8ec016208000e3011eb080a20804fcf0355a480147afeac00880238d40276080f83500151883783e06b8000c080032b305700802608040f70193cc80e2080004340afd080e40804db3000f48807e080074b17dc6c80020826867000b68800c0806557012b9080940d540800083973d8000c08008bd4310c0809a0800191080020900f09d00081074a400a2039398000608002cf1e222480ae127f90006008003550136f080660800ef9067a54800a04ad9000020800a1300cfd4804e97dff000100800665111bd080020800347032e24821c08030e50029cc80ea0266e002ce0abbc40014096d54001c1cf67400440c7e040010a64d9c0018080029508004cf008185000c,
  0x80048b025e148024040fc4010e080003508000c52844990012909c1c002201ad00003c080cf650001f8800c080501d0070b0807e1800005bfeb54806208002dd7d6530814a0803afd000ee480248bbc14006c08023ef0016848082128418006ecc5e9c008a080323501cc28806402db40000c09f5e800420800f4f00204c803c0807dd500131480ae0a1a30001205625c003cd0bf2400300a827c006e0809a610003b8803608011a70090bc802e1f31d0002c1aeaa8003a080f20900012c8030081fe4700008481b008000a708002bd02bb25005008001df0085ac815402547c042e098800020aa28a1c016606ebe00018027db000120803143066264801a0c390800220214a400060889c210000d8802a080079f02b6ec802008000bf05ea148012256bb0003601f33c0018080a6ff000c8c800606b3f80046070d1c00a4768adc0018,
  0xebdd000240800b29027c7880680323c8006a01f6ec00326471a00324080f547000158821a080319f08a08481e8080082313715c80a2365830007008028210443708026080385700e524800c0800107080061f00d8950010080025f2f3b14802c080f7690015bc80480828a8d000c0480a6452388002a080ce8f0056c4803802b3e4002e0814fef0006a880420800a3100666c80362bf2180030036318000c08183650003908054080cb710003788084080472f000780804e073ac4001425285400700803cdd00585c801204228801b89d049800eab85d04001c080020905b0a484500e406c001a983758001605c484000c0803d03000b1c801e0ef6b80030080e2d3002b68808003077800341009e00042080119b01530c800c080a993001af480680809b93005bb4803c026f8c001e0800f7f0016008072080605f013f948078830254002202cef8030e,
  0x9a38005a80801271000df0804008000c11b7ef080300802db500735080080800709089ec0800c08036050217288004082c039000060802654e4c400163616f8001a5ebd34004e0800239009758802e0ee0440072082cdd1000408800e0c628400420804e35002b888010080826f0024788074084cf91000050800c0807b1d00335880700803be300f4f88062080a70f00e0d48016196ed80044083cd2700008080a008398150000c0806e088513f00001c808803738c00247ddbdc001408008c300773c801e028b5800ba0800cf71f84fc807c08010fd012e3480ae0801d4b0076e084020804b6500eae480f00803b4500045c836c090ce0700003c804429012c0006382c70006a082905d00012c80080802c2f016ed480240236bc00420cfda00018082991b0002b080b805cdc0004a029ddc003a0800fbb0027d880083b91b8000c08a7e1f000050804808000a320e88080060b7a040022,
  0x2800007336f64c41a3041b0004814a14001e0148c000040032880000621a1c4002608000c503a078c024080038f0090a08010095c40004e080159b00156c8086063688001e080038b08006ad005205001c0800c2500f6cc80180985d40008080bf71002dec80161e0408003c6b28c0000663f024004e08000a303709880860813ac000c0801ab10009d4800408bd41500005480d8cf263400960806f830083d082ee08113e3003bf484e8092c1ab000014814e080093500c798801408dc531000020803a08000a320f94c803208012970392c8804c3dfcb00056080abd7003e3c80040802f81003edc801a080cca3000688800a28bb3400060fa578000e0808927007304806065e47400828040a800a20801e6d06294c80020802c35001f008060c50bc0001c0800595345e88803808007f72935a8802e08003b90d104c81f22dd6980002080097107cb8c8048081004900030481a2,
  0x80001f08001373791dd0048370ecc005613047800280802bbd0009a8801a0802cff00d5648042030250002212dc44001a08002dd0d34c88052081f633000a74801a291e00000a08274a50007ec8032ce118800289597a800f008004e12c032880f006e778004a390964001608263cb0000a8800608005a752e0cc80441dc72c0112080000d080050918ae01025808593b1000030859603160c00100849bad000054803e08143630000c88094a24f20004a04868c003a08000a7080038f0227b9000e1078dc002e0802a6b0005a080020809aff00ce3c800c0b0eac00101119e4015c0810229000bac80140804e5f0006bc801608000bf027ee880120813c7b00044480387eaffc001808003c767517c800416ebdc00140b19ec001611c868004a0aba3c00c461d274001a0800af1038978822e08000e308002510607650052687b58003008003973c42488024c34f8000fe,
  0xdbf9b00006c5ad0400823241e0005a063f6c005408007510d925480386cf7cc002a04bdc00028080001f0800167139c51006c0807cdb005a48802a08003550950c480fc0ad38a500000c80aa02aec800ac080abc1007fe080f602f814006827dc3401c208006df00736082044375d802aa0a3f3e700000c803801a06c006a047c40001808049e10029d080360802e97022d7c800208009fd8f03608024158e48001caa3a600056042a64008a43b2e000100255c00032084e1af000034803c080038b013a0c801e44e6d800520800e9b002814809e080021d0c76e8800c080110000408007131b21d8801e083f2ad0000848018080416b00063c800c08000a3059484801e0800ce5317ce880e601fbbc06e403108400780938a4002e0807af900043880cc080061f02a0f080360802f7d00b28c803242e8a000b4342a18000a08030a9020bec8048,
  0x22dac002c0801d7b03510480460333f0006e01ba0c001c0802fc300111c8002b63c4800160801337005a0c803c08001d300ebd4804444dc14003412de24002c084f3400040e387400420801025000ea080b0080028701250082340fe618008217cafc007e044dd8001e33747c004208017c9016788800c8a06c0005c5d9f8800a808b1f800341827300042080929900030c80201e13e40006080594d00338080220800e6b00f6b4801e0802d6100fc0082820532d4034208013572c9f8880780834f2d000498800e080c13700013480060801d53000da080282bce9000487c5d80000e0803a6701bdac801c080052900bebc803808dcf4022608b93b3000090804a080637d00052480a808c73db00008c80367ce820004e0802b3f01249c80121ec3a0001c0802b9700b2c8805608003c74ac7dc809c1c6b1400220800dd313bc008008,
  0x8004cf344a70801611406c005a086adb7000030802c0515d8002a0b7afc001c03f90c0024bef9bc005a2b8c90003808004b1011440801e0800709008674805e080207d000e28813e0802681000a5c85520891bbf00004880600801a870223f8802c080040906e270801238f65400580be71c00020808ce3002d088016100001108000e93c80dd00ba080038bc02448808c080d991005000800a080215b0021fc80140806d39004d4480663d4228003a94d1e4001408024cd08497c80644c0eb4003610ecd800240800133080026b072ba1000e080655300227c806a08005270159f08008043f6000783e659000ac4eec88002a0d9a0400620800815168280806c08079b70003b8802e8f054400d808007cf08c244815e1262e005b841c630000a08571c300005480440d9fc400941f7dcc001208010a3009078800608050350246b48038d48604000427d5b40018,
  0xb5a40006223c71c005e08012310312c080240800a319fbcb8843e03183c02cc080009703cdac80820800d3d05fbe0803212a624000a080009d02ce9880a40801c4f005de08022080011916b30c803604b8d0000208059bd0002d4803602e600000608023e30c107c802e0800185027a38804a080013d080085d00f74d003c02b2bc0088080179f00ac4480263ead90009c0cfe4800128640f4004851bbcc001c46671c002a294fa8000608001911d928c81f207c368001a080288100656c8054a4b2c400180711a40012080315d00e3f88052131034011002c0fc02b64d36e800660828ec7000d5c8050125b4c0066081e661000170805a08009a900730c8064089bec02d808163c90004c4802808f55c001e2701c8002c6bab60002808062d7000390803c192b28003208229630000ac807e07faf8006408000ef0156308020,
  0x805f350130388068082740d000cc88018080441702d388802e08040f70081b48194080b9a700aeac84a80802803007c748036315978002603aa24001020fcac000e046d00001008002ab0229e08098488d7000280803db5063ba080ea08018c7000d2c80900b76540024080119b00125480260802cb30075e8803407ffb0006c45a2d80020c49be8001c0803533081ae080e402866800a8080dd890007388068051e6800064b241400d605c28000620801607008d7c801204aea801b004823805f4080468d001a3080100800581009c908008081fad50011e08006081e715000b8c804608063d90103f880140528e0005808020771199d0800608273290000cc803e919678001e081a17700008c800c13ed1c00160801475002bc8801203bcc4002a2c85f0004e25089c003208230950007f0801015651001da0800f9504017c80380c2927d0000048016,
  0x80043f01434c8012d500c000320841ab300008c805a063f3805be082438f000e9c800a2af918000c01ce00007e2f049c0056412e2800c6586cb4000a0800f67499ae88030080628d002d78800808064f7001618802e52adcc000602a8a0002a1e408c00c808003f5058814800608003d701e9708142041604006808350210000448028020304004a09102630000388004019e900006230f9400c0bb8744008c0c04f40070080ef9b004d7c80a2283a880012080007107d0f483120873c3300006081b008075250029408104065e28001e055474002205a378001a0801d2100ce5480ca0801b9d02c730809e0812d0d0003d4800c18d21c005a08005ad020cf8804c080124100cf90807e2751cc0032081d0810002f0803602e9e4000451189c00060805f330003308098083cdc7000140805e25e27c014071b01c011e,
  0x85ba940030080035f30bd5c804e080d945008408800408007579cfe10802ccf54c8002a095087b00001482be08204cb0005f8802a0835a2300004c802207d0d00006572a6c000e0ac9eb10000088046080036d1638248020bbf8dc00be08004c1017ca080bc07bc68036c080159100157081ea0800b1501e00c80120805da9001cc880300800053045498801219f0ec00201520fc004e25b38800b801e10800de0803e65001584802c01adbc002e310488001401d7100010080008b0800407075f31002a93156c0006c4a7f0003618e1cc001e080092500ac38801e04e1bc00b082c484002e080015d00a8f0804ecd304400c6080055d154a28804808004d52e65d88026080bea900a4248048080c36500055c808808081df00f774800639eb2000380864c4300019080c6080ea7d00097c80a20800503a7b52080b408005d100aac8802a1a7644002a080158f0d84108076,
  0xd25b900340081b4750001b0806c080023916db6880982be8480042030e8c002808032d1044934816e081021700544880080800b99001bc880a810349800580239280054080027708009770061e1002601ff54004664b4c8003c080118108d63080080800059080025118e541006020740000240810ec50006b8802a0501dc006a13f4d0000208001150800517033eb5000c01b80c001205cad0000c34da58007e5f74e4003413b5dc003e080026b00a7d8800c919cc001b429f0b8041a080048114312481742882ac02f405084400920801025008630801808000f101c88080400800a2106d20080060814261000aa4801a080715f01354080120604c4003c0801273002b4c804e0801633025be8803639970400040806c3101973480023fd8b0000c09127650000388010033d0800421644cc004e08006bb2b6ff8808a1f77b4000e08037f103fcf8805a,
  0x800c7324421c803008085cd00d88c814a1ef470003603bf1401a4023f24002e08004b1299d008018080035909a3b0816a3d0f3c00c4080109d215cdc811a053dc000480811629000150801e080510d00ff54801a080006d0238c0805808001eb08002f502ca910042bcf9c4008c08000b50146b4824c498bb40088d763f400d827d16400080778b400121268f8007208042d301e524805e0800b890ac9f8803c302010002a29f9dc000e080c96b002ba0808808008bd00fc3080320800823004c5481ce0801697002a1080c008f0ac700001082344162580036ae3fac0070080374501ab5c80180800949063474800608005d50037e080e442451800120d4f9400b4080066508008e1002bd5020a07b67800200817419000d1880780804c4b001378800a08047e1002d848068a95a5400405c06940056082daf7000698811e081f733000d8c819802ddec002608001190316008078,
  0x8012fd19b630800c1c8b88000c080023b07c980804a0807af900269c800a080f60d0034c8800208016e501a4dc812c081d12f00024480fa0807a570011588282080468d000ad481f429db0c01849f872400200800a3112d304803a080e5cf0001e080127f5c6c0002080f0a90002f8801c70de800032089a0400d8080094d05b2948022080891b003df88018082c52d0004c8802408001c90081f0801e03729c001e0935dcd0000188006080017b0178ec800e0800dfd00b57080be4bd644006e080137b0163d8802e2944d4017608293000660811b63002864806c02eec400280665ac01804a55e4032690f370017e080044f0aa424805a0807f310007808026080618b00934c805e0800b15a34f888020666aa800240800287006b308028080019101f4a08012c9ebec0066048210009e081f1410004548004080085326baf480143b4a04004608019b1003828800808dd8800d2,
  0x8328b50000b4800e0800c5b00591880b2241d34002a01ede0003c05e488010e080281f024ffc80d806bea40044236cec0010080fa0d00018c80600813db30005dc806608085a90040f8821e08001df00b7ec801c080184d02a45c82be0801b410012a8800807c8e80042659ac400040285e4000802b0840018083aa0b0000a4806408001510800355057265002408051cb02d99c802a0800d4f0023888042080017f2f09c480b40800fad2c73b48068080a24d000194800c08021fb0009d4815002103400fcc75fac053a080260b0018388012099224000a01d820009008021b5002dc080663911ac00689109ac00821aa2a00146086a04300016480cc01c6e4003421a2b4003c08001eb083c34800c083291100066c80021a7b80003a0803e1d00186c80660851b450000c0805008000c708006ad0135e1001c2e0a2800240800727005a60802408c014b000018806208035dd004f5480b2,
  0x8002f50464a880160800b9307f3ec806005ba7c0072080010d010d28c014033ad0004e04dc44002820b7ac005605d2f8002402333000063d54dc002210c800002404b07801160efd04000a08012bf269a1880060800edb001344802490d5e40408223af400321041b0001208000a708004a302ce0d001296ac28000652921c0012082946b0003b8802a0801675005a048064080346901cb54815c081159d0019ec822201d0a0019404bd7801661a124c000c081a96b000804801a080023b79ae60800c08004cd1ab508805410e1a0001e08003f5059dc48064082bf1f000534807e08001afadd36080360a0ddc00800805363000aac802a3458e00060080070900262081c22aeb94010c021f2400140acf7c00900802fed08cc748010080024b09390c8056080ab710004f0815c04d458012074a0b800360800d3d036124804c,
  0x8039bb0065f0802808434dd000060801203ae24009c080008301c80c802a0a6b300068080cedd0001608012080b9030007fc80ee08000c101e5a0803608001e708005bf00b55d00560800133030e08801c080098f005d3080b4747648001a0800fa100356c8532a9cc5000260aa8c40016080187f00925880720801f9703de84800e0aa9e1b000008805808005db2e498880b6553f9c002a1b02a80210069458001c0890d000120800409142ca4805c29048c001e1a27c800be0800dd500119480120803fcd028f98801408286870003508022149e14001e35e650003c085b26500004880060800a5707dd3c805c02d064000a0800e957333e0802a0807b55002d9c801408004070114bc804635a4380050080357d07595885c839acc800029e417c004c080179b051e648008081fff30007c480a6741e7001c816062001d6080045d00b0a4801c08005b30200dc800c80fc64003e,
  0x800233039b28869802c64800100800a7b0527e8806608001e7dc5744803c087bf5f0000b4803208de000016080b3a50001d48038080065306ff1c802804d64c003ec64b980016080006d3e0a5480124f6758000e05c014001c0803b11022cd48038080026b080059500739d002812c324003c080012501260c801e2554800036080421f00105c810a08e40000c0358b80015c08001512baa88800a08002ef410a6c803e0802813016eb8814408079af009d10822c08004090118c88002080746b01b26c803c08046c9011b6c800a080f455000df88006081afed00042c8072080281b01bd3880260802f8101bc74800a06be6800120825501000e048072026eb00102080144d004d94802a08363a1000228815e2836f4038a02c378019e080ac63002dd4804808016cf002be4806008001cd00e86c803a088947d000048801808dfd8002a1e9e1c003602773800380c3c28002216e4ec001a,
  0x8002dd0202408004080092501d20880b008005154f7968802e080374902c6648026062870004601aea4002008016c3200a948076081642f000b58803e0253b40058081c96d0009b48078275c94003cb29f2c008c4ea09c004c08038d7003b3480f808004272d4cac8286080046901aad88060080061f014448801a08080e100966480840802c9f02cc8c806a08025cd0d35a880600801ce110d3e8803c080051b00cdb080ec080021d189ae880fc261ee002f40800a611169788042081726700029c801008004bd01037481ee08060df00ec98802402e63000460402cc003cd31bd4001225a718001a6e1b74000a2373c00012d91a6c009e080f5c9001ae08034080006d080014b039f1900780f424800300800fad001608809008035dd015e58803c57ccf0001e8bd52c001a0800e6b002120803c080485902b68880b20a7fa4500000c80380805c4d0037c48018080084100e564818009908c0016,
  0x800373051ea0807808045af020670808c08084af00057881ec0d58c0001ed6e8fc05ac081e2a10000c48028080082100750c8116080078b0023908010647eb00048080008308001f712de010072149afc0018af8b7c001e0811cb90003f080aecd25c40006153198005c080045508c05080220c24cc00780800b2903b58c80c808003d1003f0480060802507018ec080120814e1b000a0c8016126e70002a08005bf0167f4801a0314c8008e0800af30af08c8068080a37b00018480605a044c00760803a7903975080660803835000834808c080009d878f0c80040800b11008ed4802c080be210002ec80540ac2f401960804a410067c880d808498010000d8826c08044fb0058308024082bd1b000a28803c051e5000dca16d780276080049d2a18cc82f608fa967000020802a0ed10c0016080a65d00066080260fe8e40034080085952ed14800836a4fc000c2d2cd400960800757017c68800c,
  0x8005c90041bc800a12918000e6063fac00340801091146784800e01def00010180000b16ca1080c808005b3003980802808011c300519080446ddea800281be538008c0619c0001608003df0adfac801406269c008208003a9c21ac8806608001370205ec8006100b9000aa06cfc40022080ddab0004f880300801d21072768803220dd0c00a22fbaf003580806d2501ee40855a08cee2100001c800408006d3aa286c8014020e4c002e08e68000680942993000010803008006170889f08072c40364001e080017f009e90801205f534003c082caa9000124803a08013910187e0803008120d70042c0802442e658000e035e6400caa2f82800020e4ae400600800e3b0010c48052080021d01c020805c0804639024c28803a080017f019e9c807208000e508005d1016651001a03b59c00360800f6b23a490805408a0f8001602169c000c08ae73700006c8012,
  0x8000c71efbe8801208d30c00240801e0701c3ec803890c73c001e02dec00024266128001c08017cb0231c0807a0822979000244800a08008a503d15880900800be103b38880500ac8980024209db0003c01a248007808002cf00723883ac08016db23181080ae0800b9904236c800e080306701e3c8807c080005305d600808c0ae614700000880ee58c71c0176755ce00162081efdf00046480b80cd1ac003208001eb08002870260c900600801b73012968802e0b7d14004e7023f000060800b9306249c802a2c673000723cbc1c001826fa9c001a08028bd000b4880228a11c400aa08013d9005e70800408a648005c080affd0002f080288443800524304918000a65384400ae34ce78005a0800e210062f4800e04c768008e080002f26799c805c0800065080031303bbfd00060351c800f6080170f0068a480242000007ced484807608003350367088032,
  0x80151f013ca4801e08014e3051b58800202528c000c01c9ac006c6f814401cc0800c8900240c82e2080016108003d100ccd900a8080006b080052f0257e900422108dc001208009ef0f9cc08044080291103d928808420eeb000880e80e0000c83c9580002a0a764002a09b290005a0b295400300800be100901c800c13f7b400ba08008bf0072b08300080004f0682108024abd4180004080001f0ecac08042081285d0006b4802408007bb06fcfc80260803b2d006718811a1e535c044208006cd01bf3080483916e0000828c2b000120803c4f000ca4800c79ebcc005e0821973000108803c83c5e0000e1efcdc006004efa40022080018d080023b00e6410018080098906c87080a808001010120c0814409b308f000018824208ab22300002c8060080015b0190cc826408001b7018074823208007450c751880ce1e4e9400045af2ac002410227c003c11d87c0006,
  0x81a005000254804c0806917002e8c804808059e9017124810e08005a700a4888032346e1c001e900bc8001e0bb274004e0800f9505b0a080480800233080023900965101c601e57c022e0411a8009e081d00f000514800c43d7ec002a022a80002208000971446fc80200820bc900008c8028187914005a1942680026080123149912c8042b90d5800900bf258002e17c2ec000e60aa3000180815fa100196080a675c5dc0054080098f04200c80141f0ae4002a08001a30b9530804008003fb288f9080b60800751107c8c818a20b9b0010a080001f07be6c83c4080057754684c804a05a7c001960801fff00086481500801a4d04f8e480020d3850000a2ffff40006080033d0f24f0803e0801ebb006824808a076c4000180484300030080217300767080400e91f0001a08000b30800269032885000c089c19f00004c805808051f500254480149004fc0064,
  0x84fbe900018c800838482400244a77dc005408016f9000e0c80960cb848021c20d04000d8080024b0072d0819e1d6c0c00780416ec002408012b5000c04802208007e10031c8800608006df0042248006080046906bc4080420800fd909b7e480480800cfb00338484f829547c00060801ba70838b0802c786b78003615da140024d660cc0082080b8070019e080aa08030bf005edc80400cc48c024e0800d8d007070807002b11000265ae0cc0142d34a000002081c4fb0001c4802e4d3220001e622fd40002080164f0024e0808204f1640020090b63d00001c800c06d1540024080017508008cb00add500461c0c50004a0800599130da480c671f4b0016e0805b4b0124cc80b829d924026c182624000a080013913fd88800c4b87c0003c0800751002ec881bc0829b1500015080c0682ef0000e08017330015ac803c49c9640030,
  0x64fae4000601f040001275611c00664ae570009a08173d5000c2481281548d403de080035f2493708016028c140014099d1c002e0a0260002a28df34001226c7d8005c282fd00058056e80007a61b12400de08157c7000610802408010af001cb88004080017503af808048cc47d000120419dc0032a1931803ac08002832b32f0802426a438006e309464001e1d1b30009a0ab99c004e66972001c205768400360801a050de3908236097b1c00820b388000e4081d0ff001ae880200803a1302a3c8805a03947c00582b9dc400180801a8700321c804e0803a6d000d9880020842f5f000044800c08a434001e0831f87000530807621495c0098081531d0000d480ba0823c0500046081f60fcfb4012e080004708002e3066e79006a73e0240050080071312e31480040275ac003c,
  0x80004f0648788128666c6800722f7a0c00a20800443016ee0826e0894d510000cc800c37794c00083411ac001206d948002808a3691000078800c08000b3080013924ae91000253efac0012080042d07c41880ba08015f72f5154815608010a32283c880220b49e404460806ccb0128088040080295d00391880446b0cb0008208001e703b31c805c0803b1b00129480ba1af440002e02ea4c0006085751500007880301c09c800187cf1880032080aea700073c80a002f22c003c0859ad900015c8008097d740066b46df0009653498c004608129d30004f8824204234c002a0864cdb0001c0800a180000d78ab0c805a3b1228000c0967200026080689f000644810c08007d301c05c800e0802fd102386081c008005bf02b62082540847f99000278800a1b3c3c003608000e3054f18802a080badd0006e4801808011a1006ad48006026808000886f9080066,
  0x3b5e7c00240809deb0002fc80520479a000bc06c0b8023e0809f2f000354802a080078b05ef08806c0cd2c00006064164002a0801367001fe08002080ac9d00016c801c08010210056f4800e093ea91000038807c08001c11fb45080a203c294006c0800a630067a480f22d6d1000180802e1f005fe080120812c7700056c808255f78800120f7a1c006e9ecc08007008035bf03016882120803bb900295c8030080040705b93c806c080e13100010c83060d7fb0028c2c746800fe0801655028b648004138eac001e05e788000c08004c7003d80802419c2d80014cfe950000a080038b012ad4802a33cc480030080018d22c1588054080999b0024608038080091dc224508022090b7c00900b655c00023606c8001208043a90150bc803605c8d801c05786b800180800071020da8806c080061f14be9080620a0b2c00c0080648d00142c806a,
  0x931053000018800e0800281043174804e08059f301ddd0801608062170013148024081cb4300036c802c080d6430008a4800a080831b008190808c1b5ae8001608001c90771848014080dd7d000b7480780806b95016cac8040081cf8d000d1480d40800071080044902f8b503b8080031d1e88448296080e1ef000c50811851f9c000380c64d0006c0565d800423e09b4003c0800259080044f018155008802ce5c00f04349dc001408006fd070fe48052080035927c840803c1f2e28000808008c3046348801208010030aafd48070080928300030c804e08000ef0800191019d2900320808a1900030480240939ef500001c805e542cd00018028f80003208022391056d4802a08054550091e88006068e0c001c0764c4002a19ee700012080118308e53c80320a5eb4d000008804608001eb173afc812e0cb5c0005808004bd00489081dc08001b11590e881da061fac01263afc18013609ab540020d5a5c40030,
  0x807e2f000274827c080144d001f94801807207c0060080665b001d54800613e0b0004608047390008f4805a082487d000570801805ac60002008021dd1181e0804008024dd000660802413fe48002a0801e2b008874805c0829a070007b48028080538f002c94808a080327700427880320801ab909e5dc81180800b11436ddc807808002a102366480c6080047f006b58814a08000132c1fb48080080d811000394800c04838c0070080259f02ef1480fc05202c00a40fcee400540800b650826348034ccac8c003c05ef2c0254058714000c2d7e64002e0b9328001a025edc003a266d000060081be2900114081820c786f1000004819e154c000022080123100816c801a2a626800049f2e8000c00ac2000050a8aae0023a1e45bc02ac307e640052088a6d70000f0804e2b109400660315d8001808000e9d78fc880080516380010,
  0x2ffd38000615efbc0096d9c030014a12ac54014a01e7b800b40809145001a8080343b49a801e20678c401b075e97400180804e8b0007b4801001c5cc0012034980001e135924000c080028d26fe5c8042080b1790009d88030092aa800a206569402a63719b8009202d55c003609d15a700000880100800ce37a5ae880080a4f68001208192a70008fc805808041b7034a4c8312abf6000024258528001210a9f400aa080aa83001840802e0800259008f1c806004b6cc01ce080026b970c0880260d4b34003c08b56e70000648084080024105b64c802a0801faf0380d880307524c800120c691c00a2080076d008420808a3f6344007c3eb404001408009a30076f4813036bb14003c042c54002a43ecc0005418edd8003c1e7fe0006e0800f0b04267c80240801e9500e89480fc,
  0x8000c12d57d0802207233c010e081306d000390804a0c035c002a0821f3b00156880b40800751049700832a6fc7dc028e62b3f001200c09b0000a08026ad000bac805c0800955011c2c8010080060702c40c802a7a0cd000060801f1b0149dc801e08079ab0006a880428d32640086490b9800400a7538002627fac401241d006400a21b5820000e068e9c005208001012c33a080c2d2f22c010c021d5c00380800293023a04804c08001b1051b3480120800bf5455598821e0801d4b1bce24804c11a9cc029408149c5000564801423f974005a2ad280001208001a509215c808202fc28010a08000a3016654808808082cf00639c800e0809d9f0010a88186089ced10000348024771e9c006406bc4c00440806fa30004cc800407cf5c002424f60c0014080e66f0006bc81240800509031efc800c30747c0084080236b00d7348026,
  0x54a2c000560221cc002a037640001c1835b8002a0800119023424803c176a2400080d5af4000a0800b6f89b308805c1635a0000a659f6401160800c0b002f60800c08010513616b8805a08024dd007724801e08016250856d88054080a2910012508006340f9400301000240024072bcc003c081b0b30009f4802e08000ad02b548814a0aba2c00da0978e0000c08027b302d668801608073930002c480446fcaac015608a83803ac0800bc3004a708062080d6ed002b0c8018080034701a0d4803a080277703cb58800c287790015e4d3eac015c0567a4001e08051a303a06080300802f7500244080700d7b2000060812c710009cc800608013af000d38804e080f02f001efc800809d0b6f00001480180800dd30035a480a6080033d157b60801e4b1554007208037ab003000804e04694400440802cef01311480709d4f64001eae84c00008,
  0x8020fb000c7c80280386040014ad3bfc006a1a2c50001409639800120bd70c005a2b4bd002221212c4049208008e11ab43880c4080d42700168082649c2c880006083e3710000e4805a080bb4f007fc880420800fef09339c80420800445008bb0803c0444a8001808035a1029208802c08fc013000010802a085c6bf000104801e08093dd0064a0802208046430009cc800e080006d080032905fe01000a0801e131358ac800e08010c126ae90804e08001b101156c80d208047dd0004108004080011502740880300807fc9000fd88026080115900eb3c806c10315c001e09184b70000388054036be000480580f000360a255400060dd70800be08011c306e8ec803c08228550007a480327378c000640800ae505c5388006080a187006fcc8012080003b03d308804a08000b303920c8046080233501d298801a08012af23be1c80720801a2d00245080301fbfd0036a080025117c34c83fc0802f0b0096848012,
  0x80175d00112880140849ced0001308012080e23d002a1c801e58601000660804f3f000d94815c4cec1c031808048a100c12480d23d1f38006605d61c00b208010690478f8800c714e1000aa1ccd24001e09338000180dedd000040accc800de91524c003080afb4008008004b10543948016022200001e08009ef3254ac801e04dbf80078080366b00c8b8801e08483bf000054801211e248002a082d3410001ec8024080121d45713480cc0804fd9000fe480c029ebb400544bd554001a080010119b9e8801e080122b0705ac805404696c000c08022bd02722c80580800649003dd480600800a31002d2482c0080101f001b4c82980bf034014a03d1b8003817f698002e10a514002c0c8d6df00000480ba072da00024080c95f000898800a0c455400120f246000380c937000047fef78001e080040f03a1dc8038,
  0x8028ed08d8f0803a050ed407be02084000e408006f10094888006a2f84400180cd5a6f0000048016023bb00038080051567dea0801812ca1000220daba400020800f590ad048800408010390262e0809608001b10350dc8030086e09f00002480260801391076048800a08009070022ec80140801d410082648022080863f01333880aa080076d009244806008003fd6bfe5480a00332340018548bec004e0808ef70013f880420c0c3c00c0080006708000b52a8c95013a03c43003280a09e00296080025700640c804001ea5c0002088090001c0541f8006808027c100a378805212092400ce07bef8002a0782b400426c3a30003408000e9080021d06a51900204fe8c8002e080a1c300039c803c0800ab50a3fec805a1a22600084155b08001e08004e100756c806e2d5140000404588801262f0bec00b4101b2c01040838be10006148022,
  0x8037070004cc804c0807a59005a84804a019fe80010262ea80018080922f0015a8803e08001bb04ee4480040804a410150b480ba023af000261dc42c006408071690004d4801a283168000a0689640036090b29b000018803609c382f00000c803c080033500bb2c8066080e12900013880c80d66a800f40200a0011c08002ef021d8880a2306d0c00285cff7c00080800bfb002f8c80420800da30294808034171b2801761d269c013c13158c0282080c4c9002bb0828a4a5d2c00160803ec50010b080a409bdf800040800c5b12ed6080020950a4004e067780003a0e129400900803e6304eccc8012038028000608006f182158c80ec1f96340036080230b01d4f880540802c8100883080521b4404001208039fb00f4c8801a2e4d04003c0812bd50000d481120800f5b0065288002080227f015704804c02709c01080404dc006e,
  0x66b0400180afb3c002a08000f13d10d08044080801500bbb88064080e83100072080d46054c802520ee5dc00180a357c0004277d640006080292300ad10805a081c8f5000084802c7434a4001c297084002a08013ff000f48803c08008f9033e40803c08014d5037d2882600abbf8007c08137c5001dd08026d40344001c6ce724005408c5273000054800608000c508001330435a900840800107097fb081dc080026510cb58815015c92800d6080788300408c801e085c4e9000210802409bd68d000018804408016eb054040801c080016f5ad18880120727ec00020c4720000c0801bc5018608800a080040908004e10086ad00840816a330002dc801808024bb02e80c80660827f3b0000f08200a69df0007808005276cb840804e0812931001a2c83aec3ac280204037040005a08001670ba7c48046080c133000900802a0c671400663f7860005a0800e57000f9c801e029af00056,
  0x37e5380022084bbcf0000cc80081c1a6400060800c8302fa8880240c28c000220817645002784808608003d7069fd08096080035506e33c80060886d95000088803608010bb003244801601b72000080800f95002650802e08017a50043d4800e13dfd80010080ea19000af8807208000f1035cac825e1b1e18000c1665c0000e080430f0070ac805801b12c001208009432733f08008154cc000280801981016bf0804202d17400080325940042080048102496880360802fab023b0c806608000e908002b30174210040080146f000c60802c432d780030cc4688000c08011c5165c50806405a888000c08001bb009090830c0874f690000a8819408037010069d0816e632e34007e0800b7b003c28800a08fcc0d00003c8012075f60000208001eb04aac4801c080a1fb002e5c80660800bc3235ed880260bd184012688268001b60818293000104803002a344007e09eae350000088082,
  0x800b2902489880940805bfd0075308032080069d02a74c801c085a28d00026480060802fc309f8888056080446f01a6e480123f47a800f03646e8009a06152400060866f6b000198805001c98800a208013ed00215c8064078bf4003c080065505a30c803609831510000188008080026908005110063e900e8080094f1e5868801808006f7002d188098080022dc496b882fa082c5f70003ec81ce7c284800b4080766f001390824021575000a8abbcc00004091e20d0000188024080006708000e304b1b1006e08008db910ae480040a95ec500000c812c0bca9c0012080139f014af0801eab6abc005008007e10079f4800c3136e40016080634f000b10804a0800a39299254805e0803f6502b9e08030081eb150003c0801e53ce74003e095c78001608a8eed000054801a08046430106a8802207b09c010295fca00030080008306f180840a0507ac02920de588010a08010a317956480460896f110000a88020,
  0x75d568004c78fa50003e3a3e34000c09442c003a0800e5d009e588006d3f59c0024080062b002694807e080004308000977ffff9011c8052e0005403f388000c080402101dce0810c690d08002a084900300003c80200860a730000448006080628d000ef8801602754c00082070bc000c18c02c007c4f99d401c80389dc064208002bd00a54880ba351a8c005003287c004c8bc4ac008609a6461000010800607b4fc0010080096b03645c8032080044531da80807c152dd800320cf4ac001e080268300374881200807705000ab8801e080121d0088b4800c08b95df00001c800a08011d10084c08056047d4c003a08032cb00a5608048081aeb50002d08002080114001e080041900671080886c39c0000e080565f000c1481240824df3000594805033fba404900e8e9c01f42dc58c00760352c8006e08016930013c4802a,
  0x80058fdbcef4801e080041b170268801402b940002e08017410a323c801408087dd0001cc80de0801fe7001780803a0801475000d5c8026798d40008e080055d343e2480d208bb0000c608003d105324480240807e7300786c848e08001df02b930830a2432dc00064aaa50004e0811d35001b54806e32ad7800f0081d85700009880a6048b1c000e02e2b000060807e430062ec800c08023a70027ec802a08008330060e8802a03f9f4001e0802a6500b7c8803a095dc0f00000c803208009a9031b70801e08000c108001c104384d00760800b6500142880500802ce900e308802a2136a400160c09d8002608004457c1254802495478400340834f43000294804a0d43a8000608039bf049fac80d608000e5078fc0803c08034af0005e881e602943c022808010a50082bc80440f292c004801efd4003c2859a400284c134c0032024778001e0802cb7003f1c815419b0fc021e,
  0x17dc0c002abcd210005a08120d300027c804e064140006208002ef6fbf24802e08002a1029be080080802113109b5080287dc4c000323ef7bc04060801b3702b0b0807408003cb0063588016080060d0b44ec800e0800281080050b00e32100642b85e80030371508006008b17a9000018800c08018df02ec2080a408010a3006de88058080010d02bed8801ecaa1b40042080a3a5004d8882281eab1800c00803ea1014238806e08025f9003164800c087f35700007c8010081cabd001914810208000e908001a5261481001a5069bc00241948e4003ccd24f400120245c8001e4418a4000405b23c006673d74800ae02dcfc003c080a81d00033c824e2860a8038401c42001ce37e524005808001eb0117cc809007c28400800806efb00ef24804e0800f4f018aa8800605731c002e01f590003c08135fd002b98805a08089db001194802c080036d136bdc8064,
  0x82116d0008748040096bd99000024800c08009ef0147e4804a08016cf00620080dc08372d70000d880120800337327fcc8060096a1df00000c80b00a4764005464462c0124217d340018c71f3400620801edd019360800a0a517404768f0fe002920801a6917d5ac801e080094d1005c0804e04b29400020f01a0000c95b298004c0363300044080153d055c28800c080021d02b250801c08230f900019880540812f7700075080c0091a06b0000308072080089b1f752c802a3c75a8002c080296f03f9e08004080129700271880140800ffb001930801e080016f080034700a42d007087102c0014073eec01f23146a8018c09d1f000ea08016d3007bec82580bfd1c006a225708000608004810245f4802a314fb8001e1016f4007e522780005408002c5038f88806201a6bc0072086870b0000d080400817c6b000330802a919bb40002450cc8003a,
  0x2dba8002e0c408c00840828607000294804402305c00dc19281c030e4f6ac8004e07d4a40268080e4530003b48104080045d02e654800646cbe80034558f9000a2081302b001b548042080041920cf8881f84e5d48011c028ba00004080434f0015a88002020894001c0800a7f05b0448002040d98008808083d500dbd8800c0801181166e90801204be4c000e080246b0c02308042080259700139c803c37e434003a080000b08005812efc81002a0800b1b004c2c803e08017f307a750804c085da27000048800e080230b008edc8258080013d00c6bc83a8080023b40f904843e43f48000400d0b000038080321d024730801c08017b3003fa8801ac1219400463997680038044cd8000608098bf00a244800a080d015001d88802a081a6ef00063c803009bdfc002a143a00000c08016a90168d880cc080094f0dd430803253d7f400460800cb942cf60801a,
  0xabe878002a0800223084c74801e080a3870031d880fa82161c00020805713019f90801e080031d2e9bd4812489d264007e08024850386d081e2047294008808002770099e48018177dbc02d85ba6bc001e08003550240e0802a0c265c001c08000f108280c80080802b9903652c8060504bcc0180080288100462480540819d050023bc80a80800f6b00107c802a02124800100801079003d98802a080065300a17c80020800b57242600802e080010723c0dc8054080622700066c8006081a02f000090804229cd0c005433deb400f20800035054e20826a08040b70003f48040080dcf900048c804e0818f3b0013b080120800e0908664c801e08008bd06cd50803c0801e4f000828804a05e9dc005a0801faf01717081cc3a9d5801fa09163c00d6085e65b0001c88096ba704400249c86f400205f7c74000c01cf9400520800ae70074288042028f1400020412a000b4,
  0x8033830004d480421b68b8001e08078ad00972c802a0816d2f0002b8801a05beac01740d663c0322081d07b0001f880a80800b5d00c828800e0800065088544801e07b29000d008000d351ad708038081111700310080c466967801460800a67008b24801e080031db8b550801608000498459dc8012139020001494a9a8004e7ba204008e08030ef03a9808062080392f01a86c805e210900001a08020ff0062548070064974006c060bdc0024095102d000024808a0821b09000108806e083c0e500013480460800125080099b00e31100740800d850d2778801e031e140034b5f7ac00782fc75403cc3ac614011608046e501e7d08012040b4400460801369065fa0803808096350046d08112260d3c00f60829ef3000060830c082458006e0801f7b034d2480121923f8003008000f11c7a288018551008005402b5b000160800281083f7c8012080022d3e1cc08014,
  0x853e310000c880720d085c00100558fc00780825949000834806608da05f000018805a0809a4f0006248096045ac800c0080562f007ba8804a03407c00060d4948005aab07dc00100800305008c64805408306a90005ac80240801e1300954c80300800095029754803e0c7da8000c08efef9000040800a1bd134003e1ea270007c0800445a5bad88032081994b000b9c8028a6254c001802594400d40b85bc010208023c9005968829a0800089027dc4804c0801b230120cc80bc02b7d400e40806ae700bd74818608002d7080046300a871001c436038007e05f6c4003c080c34f00066c8134080048b05fdec816e0800ec3001820802203639c003c066b7c001208000ad0210c0803c08009eb018c18805408013ff008820805409b1c8b000018802a0b6814000e0800df33a1ed88042080010f08001a304cc350018028f34000a2487c00072ce481c00c2080032b01e1288016,
  0x800bb998cf68801010f4e8005a08059570003248072080236300a9e080ba0801c550012cc8054502ee4006c04fd94004e4900b0000c4e298800b639febc0012080d8370005c8800c0802f05022a50800c57dd3800041e49b0002c14a56800b4023e9002460803b710014ec81f808051250007dc80961dee680022081b7130009cc810a44c7100126a9c12c01560820f4d0007e8814a0865af700002c802886e3d40014022dd400100800a930094d4801e08033ad002fd080360847f4b0001d4805a08012710cd1108054082079500046880420806fbb00081c804e02182801140824797000240803cace228005408000df0172208048080101f0098708018080109122746080200801993004e20803cd405a800761855d40048100000b08000d33fed3d006ea5415003e8080146b04ce00800808039a10029508066080062301f70c8028080048b03b5ec819808184150001bc80b6,
  0xb75d00003205b894000608001b70fd790801008007bb049e30800c0504a8007a0801d3904a2e48078aeedec00820800e6b00477080f60802e7900ab54804801e33c0008080009d080029506be7d0018ab065c00f00802b97000764827a241e600374736168003a0de2c40030084f74d0002ac800c080e3fb00074480120800851008a78803e0801ddb09af4c801608000350449408030080015b00e6a0805c080fe1d000f88800c10319000ba0803edb00107c801c080011baa5dc480cc080055d002d6c81c838c7e4001a9407f80004100001dc28500803e08004eb002fe4804001f86c000e080013d19bd7880160b8e0c003c08007ed00f03c801408002c564828c801e0801a3f021ca0804e080024b0791b480a20800d3d002300800c0d6f2800280800101037cc8803e08034f100e1448240080d51f0034e4824408000e9022524800e08058f90017f880c636b77c0046080050b00ebe080480cf4b0029c,
  0x79565c00900801bd70014e482803a7e44015e190070003408127df00070880080802303006698804201bc8c0006bcd1a800580800dd30f514880c083a79800320803c4f0411a482aac3f540010408000b308000e528cdf9000608000e945d5ec804208f5d8000a092f1a300000c802468e1c40030092892f00000c801a082e427000b08804c081201d0005a08026085b25f000044805a0800b1b00b2a0801008000951ba200805408002e3006c78806e01a52400f60447d0004e08005e7c1888481b008016d9000aac805a8401a000d6080008b08001070683dd014008001e7420a24811a08063c5001180803080f720003408002f5080036d004f39001827a4580072080074b6de5c4801e0fbf2800561695d40076020b5001ca08008bd0038a4807c0802ee700b40c80ae08fe2df000018805408003a95ff7c080bab2434c007a0e7d880064060090002c08004a903c9b88180080102b004b3880dc,
  0x80002b080008305d8cd0022081f1410001988014080154109983080720a664c0232080002508000ad3aea0900e402e14002f4080e257001d5880d20800151016dac80262881e8006608612ef0000ac800a176d48002c08563000240805aa90027b88004080205f00552080200800a9f0217a08066c5eb8c00160801d4101a7d8802408001330664e0804a08025310012bc80360803103082a6080480800b2300451080c04bc410001214a104001e0807969008ed080480b4e2000a602ba1c00500800be900430c8060081737d0008ec816653407803de08096d30007ec8132216b88008c080001d2a8110804608006658d7e0c801408116ad0034fc80be080a5fb000a8080180803745000ab083301191f0000603bdfc0062080016fb525e080d217a8240016a2beb0000e0c0694000c08052bb00b98c801c0800779026d6c801a08003d1163210800a24dee4001a01a428000c0802063001c3080a2,
  0x80dbc700014880640396f000785c0ca0002a02ccf400aa4ee738000c080059fbda3a082b21a65fc005aaa6fc801b60822ed700008c804608007790020d080020d241c003a080c7bb002508801e08057130321cc82420800c770c330883186421e8001610977c001219c0f8001215cce4002a43a76000360808bfd009144801408046f9000574801c0805461000d4480201f1fa40058b0f1cc001a06721000280800239080032b00e46100180809af70060f08240084ac3f00003082d60f609c0006080062f01d178804e08006b93b654480780383dc000e08004cf0800623004551000c0800b89009248801e0b422c00367c8a100060108710026802904001a43a063800720807295013d3480083b62b40006080092b020578802a080561500aba48046d8ca980008080049d01ceb88018267188003002be08001c082d2450000c08002,
  0x1129f801da080134900c4ec8032222020001c045498005021c84800960801f4b0e009c801e0849f8d0000a0803008001cd08001df00b8410042080cd93000134806009663c100001480642289540170051404031c08008e900fe1c800808076330171448066080123117bdc0800a0803979005784801236e1a8003c08001d3126b708008d7f00000120800d1f0160dc804602d03000f208004c105db74800408003df020b44808c2d566c043608b02df00006080020b545c0072084252300026880042e53f0001ad354ac007c080024111c76c802a707310005a080e615006dd48032041f0800f08ff5b803460916bc007e080145921e4f08002080185500ad0c801801f0dc009c080139d01b4f4807602a5280042032d3c001a857d20002202eb3c000641271000300800a8b002430800e080296f03769c804608079b10003a88002080826f0004948036,
  0x8067df004db0801c080135d0e38c8804a8ba2dc000a0807ea7000270807408278b3000988801e36040c007c066ec4048c0800b5d04728c80a20531d8003208001a3206d04801e047108003c080003b03e4e080a0080125f44cbe0808685ed7c006a020d000002a4ad4c0066080842500617080360c914730000048078080038b0060348006021578001808000ad26ab18809608001a5080024b0900ad0040096759f00000c801408002950214cc826e0803109054408800e0826f210003bc8004027e4c006091b30c00605ed61c01d6042268000626942c00be01d3d0004a03044c00f409a52a300000c803208025bd061430808e08000537d96648242ba2210012407d2f800320800755174044801603553800080800d2b00ca5880040813f55000a20802c136778006008003c7905a68802220301c007a080006522c270803c43b8180202080035b080043f016d9500ae,
  0x80009513efe880ee75f354003c0801c4b0092ac800c0800449dc071c804808007d3001ddc801208001cdc69198802c02d040002808042e300ec10801e0808f45007eb4800612c168000e0806a7500eee4801046143c002a0803a6700dfc88012296cc4001e8d448800326396c4012c080582b005e4c810ec4d7e0022608003e5022c2c806206f1900028081d869000180803629dcb4006cbfb7c4000e0800d21147220800a25233c000805b27400ac529f44003c04d1e400aa0800e2f01feb8807c08002ef18c4e082720801acf0fe3fc8100029d24001e080085f0030c080180c7c50004a08bc17100004c802a0d31080012175424004c09d68c015e0340f000a60800269ccd0bc8390080397d01757480020806c67000340806a0801b7f001644800808dc7c000608010e7240cb08072080127900a93480223f1578008408001df02ee608008,
  0x5972401f8082e6e500084c84aa08068d1001080812008000e308001f71b15c1000e2a3fd40036c92af8009c279680000a441edc007408044a1000974802a65a67000460800fb301d8a4805c080b2630005e48054250a5c0006533be8004c5285a0000e0c64e51000004804e08036d1003b788034080857b000a80800608002f9117eac802008005d50f21c480125ca2b0001e268004000a021fc0000e01a17401200825937000124806008b01d3000044811e080329900637881220f551c00180804451007c1c803408000171650e48014418084002abaa390004208001850336648106080003d0e178080200778c0007e0d3e4c02d60808d23002428831e12e104004808c95cb00001c80040d82dc00240440f400240800fa1024a2c80c011a6b40044dcee5c00d60211800044080007f080045d059ff9003a080159703ae6c80de08000fb1685e88008,
  0x61938003009ffe610000188008bad26800120800c2f0056748040080727f001a1c8008094c5a500001480040807aed01509c8008d3f06401903102b4001e08006fb0dcd408002cc14440036050bf0005273fe24001252f12800246da640001407322800420800b1102acec817e0800e210a0f3880a80800c951acef8800ea8de7c005e083788b0006f081107e3fb003420800281490f6c806a080335b076ea8821e04592c01200fe68c002a02a9c8003a9954e400080803a63001a8480ac192bac001e08000e508001c9146a910062080037300dc4c801008004270236ac801a11a5a800040c50700042181e24000c08012b536105c8062080062f003e30801c08191e1000198804a2c228c006c0804e350047cc80b20802719001ff8807e79d964003002c2440002035168002e080832d00864c80504454e400340807a0500257480c0,
  0x121348003a080010108e40481040655f4000408035c30030b4846a08084a90006a080300800f7f43784080580ccc90003c7ec31800200a2006d000008801c0802047007da080180800d69080c70800e028b740016082affb0009d88054d6e180001a080f5cf0001048004080b28b00075c80c20de5c0001e01e37c005208001614e2fa08030081c04500048080980809947004330810c01f638002008000b3076688802a0800503149864803a0801349029e5080b40809f6100f70880a85b429801920801e2b14a1a48120c577440132530eb0006e01aec400c4080052f00407480e004a24c006ad0153802240801951000e90803608007b5075494805a0808ba300043080164e3834000808c89c0070b4f87c00860801a210022b880460805215013dc4805c080038b32a17c80220801b2f043aa0812206e3140226083f6ef000090804e08000c108001cf07ef6d002608160570000c881a8,
  0x8016cf066d948088080c25300036c800608000d3025e00800e0813d51000614804c09dadc04a602380002d0080ded10011208004081907b002178800c0800ac1019140808c0817e390005c8801c080016f01c3b0804808000b5033ae080181c68f0006807b3a0003c028558000c2e0e50005a10f93c000a05e12800185cb4280056446524005a0808c8f0027888040080988700019880b4080af43001530804a01e074006a0ff67800ce0800d4f01e79480309787e400160802737000f00802a0800335033f848120249a8c0494081d13d0007fc803a084bd3f0000f0800e37fcdc00b2080338302c5508012080006b08001eb1537a5000e26eb500040080078d5726d080740801c3d0025d880040800a390019e0802408005f3006d688036573264007e0204f000740800d55792bd8801e080652f00e024801808089fb00520c801c09c42c03320800683013600801e01bae40066,
  0xa64a4400281a705400780803a870019bc8024080368f0634a480c204a938010c080029500717081ca4596d40042080814300ac7880220a5d5df00000c807a17ce6000300802fdd0011c080a0081738700240081046b35b802ee08006470038fc80c0081454300044c80e408003558aec448052952950002c115408005a080ce47002da4801c080ce51007494803e080064903c3b08004080486d012588800c080005908001d309de9100500873a3b000050801c0800fbb1b72a8800604fc5c001a08749630001188018088aea70000e8801c0801253007d7080246a1b6800240330c00060407b8002de084529900041c831c50e59c024c08009050e2d64806034dfac00120800bfb004b9080081c5200002a08008ad0307f480120801a7b03ab888022080344503873c8006080065b46f66880360dfe54005a080102b000fa8809e9bddb4001208012df01245881560801c09000b5c802e105210004a,
  0x8015412b5a28802808038e1011ad880128d3114008a080041908005cb003961001e1d53ec001808002a504d55c800208030ef030f508088254220008c0801af31e7fa8802808006550230288008032f98001e0801f7500c5d4807e107db003e80220e0045e78dc6c00be085ca79000048804808161f90000d8805a08003290048b4800e08166af0001288024027a00008808231670000f080b450d04800200801367000c888010d1d9d8000e08136130011cc802a08015370013188006035da4003a080045d011ec88054d9d43000060330fc0020074be4002a080269f0243d080dc08024cd01b678815e0802e3f007114811e2883c0016a022fc401720801ddb000ca8820a040b2400509076c4000c080baaf00040c805a022fa800362a131c007008004c129357480080efe64001e080d259000850805a08009ef05a21480042cc10c002a5776e00026,
  0x58944002a0965e2100003080022d57f4002408007c355dfd480f408001f3044724810208008ef002ad88002a10444003a08026530009008012080c27d000bf4807a109b28002409ae8a300002080ca0804e0b00038480660800a8b006840801a1cbcbc046c1ff0a4006c0800bb786baac808c18c7f400cc081b2950000ec8280080187703c2c4801e0ec1f0006c08009f78b70b8804a080181d02c9bc800a0cdfb0002c2d28e8008e08ff34006c0866e53000054807201c14000980800295c3b530804c04e31800201c7a0800060801a7d1ca33c800c545614007c087d48f000144801e08000530d6c20801e45daf401400804c2101fabc825685240800501c0b0800ba0ee6f4014201a5e000d401fb6800ba672bec0028080085900ad94801a0804121000ac081aa07491401fe08003ad00f550803408006fd3375a8802a04d31c0026,
  0x800a570671e08030081a11d0014008070a71d20003808001612dd2d0805a024e6c0202080c9eb000e28801a175ed406960803491032db8802408019a9000910800a2d23dc002a0988080014080085149f3c0801206b42c005808002090800511007c450078080264b055b3c803c08025c00480806b9f000b04804e0800d3d03eb688068080a9b10014a880769f798c003201d498001c080011b55f200806603ff0c00080b97aed00000480520800095020580800e08030b900a2c480420800089080036d036921001608018b301cf8c805c080115f00151c801208004c159abf8803a080e9d7001a04813808009d900d65c84ac16f1e4008e6c228000780802ff900447080680806971007240807c0802c41000a6881460802291006ab481e40803e81001e848014084da05000374805e0d9e30002608003cb01e2bc8028081ac6900029480080802e9701cf4c80060800c410135e880120924f4000a0800c5f316ce08048849ff00006,
  0x800329006000800808e6881000010800c4ca9680010cbc028008aa28fac003c08003ad976d04807e08000b307491081460836b9900044c80cc0802b13000fec846003c60c0038081b3e900107c80460b8dd0002c0801a87000a4880040800655003d50801427ee180046937f5c006608007731a7b10801e08071db00030c801808067e5001884803cccc60c001a08005d10725d8801816a798007e2d413c000a08001a51a5ab8807a0337cc0088a2492c007808010a3000e9480e606a2f8005408033b903de70805808000c5044700802a0801ecb13844480ba0801c1901ab6883929c2d34012002e9b403461ced68004808008e10b2098800e39fa64003003698c007e07ed4000340979c80050080479900dc2880343bfa30003e080017f0298fc807c036f3c005002ce5400043e79e400601ff7c4002a07d8200020,
  0x232360003c1671b80012081580f0011b4803045a18c002a0800b2907ab30800c08000590b4bc880187e5218007e08089ef00603480c408004490187a4806232fbc0002208adff50000cc80c6080e4b5002df0807a08009e3052b948016080035b0ac7d0806e080f9e90002d48028083527500024c802c08060f5001d1480700792fc000e2aae10001c13fae80056080305501b3bc806a08000df08000f10a2139003249aa2c0342082c68300031082fa08005150074cc80c0080d1e30077cc803a0800c11264738805a0da3f4001e08028490008e880c685e054000608031f70017408036034734006e1a7338002808085cd0001f88042080139d009234800601d718001208829e500014480060815d250017b880920804fa50004c481ec0e0ddc00060801c810030e08016302154006608f748006c69da70003e080c5770069ac801001efcc00380818a91002894802e0800265210d688054,
  0x87dac5000048810a08012710012bc8004080067f036da48272080653f002a98801023e758002c08017f3246c40806608284110000dc803c1026ec009a080205f001ed880bc080036d0800581006cb10024090673f0000388028bf4978003619b3cc0032064ad8000c915830014e0800cf7001404809c08004c704f71c84460800119080019101e35100780c8380004c021288001a0800683016f1c801e080016f080028700f2f90036086efe30000a4802e080008b0fe97080149056780022029c4c00089ba3a4002862760c005a0800d810093f080740809215006988802808097cd0024a8803605d684009c8af984032a0800161080016f05c7010002080052f1eba2c801608027c10023d0802a10e5c40032c15338002408003e5b70a7080961450b4001801a90c0046b868d800b40803307001380837801e750013824d26000440807bef0017088010080027740fc9880e00800355023038800c,
  0x19032800360891481000094805e0609c002ee2c673c013408039fb0340e48018046b5c00060256c000520801c27176004819a080334101d278803009065d900002880183e6af800280821b7500112880500805563004018803a0801d23019e84807e026748004808bf380048080442301fae880080800599245428802a0b24d400300800af106188c80d20803ec304939080520801bd9008db481200805e7300e13c80cc53705400600802e1f00d944817645399802da0a6890700000c805408000710266ac80026017d8000a08015d7000b7c806208007c93c917080660809fdf0001cc800c0d3a3c002808000e9099aa480260800c9526b510801e080077901e71c808a3a9cc000040517f800440800f5b0e1370800c0815ce5001408804e9b107c01840800049080011503b155016a269c6000a00d03e0003008001f300f600800e08011ab4527a48136120cd8012e0802b4b001c6c80b2,
  0x1376ec0064082430500006c802408020a104ff44801a4d680001000800125720600805a080317f001284803c5cc2a40032086a00f00005084e6086b0c300009480120800a3d008080822e0792ac00f00696f4012008084cd005354803c08139190008a480220eeba8002a08002390302ac804a0800a6702926080040826cdd000498801e0832ee1000234802a08045a3018f488012964cbc003208010f118b9c080100803a1501836080600813a59002220803c0800f47316a588018377dd8002a0c9e6401860ed198000ca0efc000149ea268003c025960004e080227f08b6b4804608000972abef881b208012af0c566c81de08a388f000018811a080425b00057c81020835d7f000720802627c25c001c08000b326043c80200800fa123d76480040cb16c001e0800269007b1882ee08a5c7d0000cc800e080070908d6e0804022ce6000142d50080024085420b0000d0800c080afcf0025a88018,
  0x843c4008a41fe1001443eac2803424a13f403060822cc9000188801008010b142478880cc080015b1defe080d2080010f03c09c80120c7f380036094068d000024807e08000290e9f7080300801f850075f080a40801b65000ea880762a7d1c001402632c00220803d370502b08006080064101f02c805c03379c000a5971380002080120d3a8574804608002f501d658801208037df006a44803c0ddc94004e080094d002a308086d33354004e07c478001603300c009c3a677c001ecbb308006c28a430001e7589f4002a180000508000655717a1401e4901c40032080241907abc0846cba6108001408004c7005540808a0333c4023e08051b90149708014042c380028080476f000cd880c6080028d03105c809809a9cc003074620c00460808fc90005d0804208007f7031b54804a0bd298002a0835ee10002d480180811ca700034c8018,
  0x43cc2c031a0800a6317b550801e0804c01008eac807c15a0d4001e08007c307a7008072080319f01bbf48006080006b075570800c0821623000168805c08001eb00764080305e1e6000220e3afc003208039cd000478813e041e0c007e1b13c0003c08111fd0001d8822208011d7227e94812016ec8c005a2162f0004c0f892800021e878c001608023b1001d2880740840ded00052080040800251008bc880068df99c002401c86c000608008bf538ab8833e02b034004034d07c001a080045500e3a880d608015bb00108c8114089a70f0000b4837a043300000a08018071d13fc8066a11f60001e03f294000c08000c708001d305dfb5002408002dd0176c480260805d0b005908811e083e62300018c80962c1090003208071fb0071cc80040c02dc0002080091d016ee08012081d7910008448024083d8430004b4805a4e31c0006c0802605000878801e41751400b4,
  0x391ec008c2ef994008201a8f800780896c730000188066081ecb300120c80140800a2106ea64808408089570010248030081e26f00139c803a0f91f800e6a3918c0064080055d01731c81b20800239009e60826e69b31c004e08002410800443007819009208016d90164b4801637ffc8007a081413d0006ec803a50e29000140800655003f988036087182b0000a4806c08008e9cd1da4801c08202ff000384816212f70801ee0211cc007016a01c013486051c002208000610344a0806008020ef0e6520801808009a900453080500578b0002a080028308005ab00a4cd008201e0a8005a01b53400740803119002ecc80dc60fc84000208004bd0079a0803c5e5ce8004c0807e73017910800e08002f94e85fc803c08002bd067e2c806c147c4c039c1351940022084b1430001388074779b400046080a4d100687c804e080040f004248803008000a303a458803e0822769000734810c,
  0xc4c870001e081cd230005bc804e5340580096039314003a0bec9800020801ea10008fc80160f9be8000c081f46f0012f0800808000490d43c0806008005ab1ee800801e0804f67006cbc80a219c580000c08063170027f8802808004fd13813880500800c5f001738800a080abc500662480080805eaf0005b4801203b870000c198868007608041ef0054e48038160bc40060094201f000014809abc86680036d1abac0038080006508003050242ed0058080089f044db4800808041cb006f7c801608000df2be000802008016b5034ac0803a082fc6b000894802a0802ab9013188801a18c20c0096080909b0002a8811208c4b37000054808008013d9237df480460802bf9039f78820a144684015c0801ac9012744822e08005ad08007d3002941002c0802fcf001b28801001c368002608027190f0c34801e0800fa700eb40804c08043ed00175882e2080771d0063b4805c282d840042080016701182880180815d570013b88022,
  0x73d78002208012370016d4802a0803e230010e0802a74c8140024080022d024084806e07cb98012c080059301439080cc0800cf113a73880d2289244003a08000250800035a34b210030021300007405fdc80082068f04013208004430ea1508278138ec0000c9f5db800a08424d800380809133001108808e080080f4ac2bc83807ea45c00d20800abd3688b88028c245b8003608008ef001bb480240c2364004a08009f700c160808203df7400b608090530012b0804008007ed009e10804a02bc6c009c08033350029d4801e528e08000a37df1c001a083d6790000e0801e08056ad00d7ec800a085f797000030801204ed14002a0232c8003c08004630800611009721004e02aec4005a95f9d001c808001a508004c100ccc101920806cc7000c6c8020080018d08003ad01873d00ac0639cc0450371c7c010e080020b06b598807a4de93c007c11f0c40026,
  0x16ca280024080017508004e1014dc10014080425303c988801e2487a4004614b59000bc087e0370000988036080f6890051ac8052081d1c10001f88026156c8c000a0944a2b000018809606a494006c0800049080014b058765010829f604009e08019db03e70885bc080020901c7a08008b1eb700018080def1003da0803a100001d7df49c803601c680001a080273701e1cc8184080927d00126c809008092990002f4801475a96400a208004550fa828801c0800469008880807408005810823188024080eb5b00293080580547200042032bbc00ae0800e5d00f240802a862fd4001a08017e1005258802809db480014080468d000dc0809622031c01cc04329c012210000432181f880f4082f5010006308146092d74025602a9a8000e01fe4400660810b2f000110804c08002c508527880f2082465f0000948010080276b00075c800c0804fcf00459c801208010852574a8802010af680090,
  0xf7c880058080279b0006d880140217c0008e10000bf096d5c80de0800623b11c9880200808b09006128813e0800805051dac806002788c007e40031000240800ab500827880349657c0000c08001a3156ac8803003b928002a080034702b194801a1e8fc003acb07228017607d75c0384080079f3837648010100000dc5fae4801808005290363848012080048106df8080a804a790001808001c106b400807208002230287dc800c055104002024cecc003c4c4324004e08b8837000050801c08016bd0030d8800605655c000ea29f500064080594d010cf8801a1833ac007801b1c40022080015d303c6080c808018490e41308088022980014408011590031c8807ed0824c0104080c11500019480420800167b0e550802813f1a006a205dc24001a0805e2d003248803c026d10001c2e2ca800087327d800a808040f704bc888088,
  0x8017b303ea30802603ee3c0066080fd550016a883ea0afb34000608002bd0aabd88004148ef0002008016d900f85080220803161002e7480b40854e63000054803625fbd800060d5edc00065f55c00030080028100d86080ba022f8c000ca7187c008a080285b0009c08056080122b003fec81080805d0500a13c811a0808fef00073081026fa9f4003470029c006e0807c800cc01fed000e2080017510e99c803c19d4e4003008008bf0031bc80060806f9b003d98800828ed18001c080d67b001680801e08027d100cfe4851c0800301036474801808007f709be14804408012b3007b348012080629b013690802e08002410067a480b0035c3c005a02cec0004e08103bb004ea4822c9a4f1c01ac0801b590012c48016084234d0000488074080009d6b4fe0801e06cdf40030038b24005e0800e59011ce880620512fc003414a9fc002008552d90000ec8042,
  0x800d8516dcc08022080052910a5d48002104a0801d2080136901f20c800c08dfa41000024804808023c5006abc81e808420bf00004c817a080fe95002968809a08008db0059f480084839dc003c8b9f6c0012203cf8001e02ca4c000c426e5c003a08056e7000b40802a0b31240020080026b019b6480044c4664004208023e30139e080180cb550001a0ae5bc00c601bbb0003c080199700203887120800a670015fc8048081da6700054c802608001df012c8880161bfcfc009e0abcb00024086f83f000098801620493c002c0800871009a54805808021350013bc801a0cb8600066059e0c000a0803eef000b40808a0da244011a08044ad0304f880360801d4b000f6c802608006a100c340802408035d5000fe880280829f2f000648803244f4f4001001c7f4001a34a17000040838ce90001f8802c080107333f430802408009c717961880221ae944002a,
  0x8004490055b4801e080102507c3588072a927e4000405288400fc10467c014a080001312b010809002019003120800e27003174804a08165ef000bc88022081cb0d0003b4808656bd68004808015bb02081880240800e9b0a7210800408000f1035f88804a099d35f00001c80a022cecc03c213d0300036080006715c2cc80180803b0300266c80a2080079dba72508034080021d0db258803808001c141e168801e082214d00037c800a0804bdd0006a880140f93a0005e080006d05d2ac806008080ad00180c80025f95600082c128340050080019104d134803608030290297d0816c0801d350a86a8801a08c40ed00003482560800107080032902cdd9002401a2b000180bad20001408f1b800b2080050900f294800808478df00004c80a201cfc005200800a390033008050080010101a1a080580808d23001770800208007550461bc801608118a3000d80800e0c7304004c2649fc0030bc6b740056,
  0x8002e30873a8800c08094450083d0803808001070235008084080068301116880a00803a6d0112c880b069413800340801a930dd130803e0c6f63f00000481ea739f2001dc15caa800c00802d4d0537c88048080d34b0001588064084bd63000090821208021a1007b7480d20b1274f00000880283ef4a8000c08006cd04b4e08018b74b90003c0d75f800386028280060081538b001658815408006d92030a0816a053cd400100802b9901af4c800c080c3cb0001a480d2238110001408002570d1b28801c08007d316d2b080b483c7a801640cd5e0002e13cbe400c625abf8000c32e92000440f14a800160800161080055d00d0d500260972f030000208048031330005430c328027008001191b93c880d60801c9900c90c8002080214100fe08801008005152d1338804e01f1c4002c08083690005e481780870beb0000fc80181c5dd4001202df0000024d5ccc006c,
  0xa944c0054080e6ad002de4801e0801b4f1485f0800208011f5005474800a2499d8008c08026d50290e08028080152500a5f080020851d2d00010c808e0801bf7000bd08006569c9400201222fc0096080181300630880dc478a40000c080030504a9b8801a082f1f100049c801e080151f01493880640a4b5000120821a0900107480180800db702f51480660802e85026c70800e080b8f7008c6c80dc0800de705b2b483560806dcd000650841808009a900aaa0800c080924100c0d8801a080035f004ec4807ece9f9800760c656400660800a934b51608042080094d09ae0c802608068e101463080541414480012080258d01f75c801e08072cd000a7880480fc7180016031b0c013e08000490800061972b71003208321d300092c804e05537000280801e710029408002080138b001c6c8060de020c00040de09c006e0800617009fb880ba2f69d400c0081e27d00187480641ed854001885ffa40012,
  0x855f85000044806418b64c0006080577700b79080600801b9119f41080c20813997002f5c840c08000075ad7dcc01e0daa48002c080b7d10003408018080007f121990802e08062d500060c80140875e8300005c8076d445a0003c084646b000048801a1e807400460800fb52d145880ccbae790001e08004a3bfd624800c66dd94001e0bab40006c080862f0001c880a208002f902118c808027b75c004ec7896800b208008270205ec824e080033d2ab37880de0803871017ee4803c8a6664039c0e0e1c0064080010d6e985c8008322004003008045530011bc80be5b15080066082c5bd000054803c08005db00f87c802408001999eb5cc801a01f4d8000a29a0b4003603d0c8000c29757000908b52d0005abb728c005608002cf593350805802b0e0002a0800191037cbc806e08012970747708034081ea390006d8801408000c1043be08010080a22f00df808006,
  0x800d8b35d090804a080a8e50025ac80b20800301035b98806202560c005809e677300000c801a08038a700247082981498e0003e0800251117ac48034080f4c000620e230000608019c700fcb48038081d93f0002e48012082c22b00007080460802dd30016a4800c083bb0d00029480da28ea580036114b5c0028080062f1bb61c80200800757004bbc80f440d964000204a83000220805e270007a4813e080158316191082d208032350214dc813c08012292003dc82e40800611004fc482260358e00030080135d00d38080020878f4900008c800a08001a30270d8804e080737f00072c800c08089b301197c800812883c000621200800120800a3900505c80280811731004df48042307860002c03bac800160803a1500315c802608000df0382d0803049ac5000224fc794011603490003000800167036b00803a8ebc2400240385d400860800fad0047a88042282f7c0018,
  0x804d51000ce480360814515001a8880080804d8100ae68801e03c3dc006a106428003c0817c6300072080322045840042040378001e94e604030a05bbd8003803b638013014f56800080800013309968800a080134f001e3c80120800083423ed080060860781000084801a5f587000c0d34b3001382187a0031c08322ab000168800c01e6f000660811a25000e6480260802ce90206388028a4d7c8009e22b6f4001c019fd4003c0a9e9c000cbabb5c001e0ecec8002628c894000c0a4a4c009a0801f9d006a5080381f5c2000040800fd1014aa88026096568b00001c80a808002330800463010a55003001f0240024081df7700021480280b925c006008000bf024c8484581f85b4001c214314006e0800359012980802a080022303ed4480ca076f38000801fe58004c188e50007808002ef67b0008048,
  0x128d7c001c07d154007a9b6f6000168f76b400ba0800a9f0c300080680806c55002b1080040802f45000738801a36ec2400a801c43c0178444c8400ba05c34000060800fa30038f48032080116f295db0800c7957780006045dac00a20818ca10027388016cd533c004e08412000c20800a9302d184807e0800a39027ce0816606d38c012c339594025808004b11316dc8032080259d007c28800c0800d01471ad080520800151011e748002080022d028e288024939860003464702800260924c2100001480fc080ded70024c480d208072770002b0813281b31400880800d0f59e9d48072b3584800a2200a6c002a0463e0000c0800607009d988056021b9c002208030a90006a880c6080063d00510c80c806a5dc00240be88c033001faec0040037d94005a080103f0011a08032080a3790001b482500800a7f0da19c803c,
  0x8169df001e6c8018080035f01b414800c0a3674005a028398004401b73000b408007d30f5498805a1c921c00240803e5703e21c80042ecefc005a08004c7006d5080b0083ef450000b080180802947001c00805a18305c000c08002e700c90480401be4cc001a5c8780001c128c58000e02c35c00060800089042f2080dc0802eb7006e58804a03062c000c76cc0c076208008ef02e71880280804205001548802c080025f070bd0802265eddc00060800097754800802008000c108001eb0206c1001c625b48001a082f4a700028480960800e59001d98804e8e126c004c01a97c00060800f7f01f578806c08394bb00009080ba0801d6900e0ac804808003a9009a7480140820c9500044c8084080019902354c80129cf478001c058680004208007d300222c802c080062b00245c8018080181d01a1ec803a1e6900016a26470402080850a4023a08016090014b8806e,
  0x80148d06f8a080240439c80056080118111694480283cbd240030080073701dab4804a2baeb8002808001a301c9c880240826b000c0174f30002ac81bac0008080224b0f42a480d25ed288007808057130002f88304080650b000330800608197770015b480560800167aab3e880ea86d94c009603c2180024080b9510080308424081de130002288026079ad4004c080bbed006714800e08002e797cb5880062a1984001008000e301b7bc8060973e84003030f57c001e06a38000483293d0002608152330031ac80700687540080057ff4011a080041901b35080340348d80006b3a1ec000e080040902e100806677cdac002e08000fb0441d8801e0805cbd002094804eaf1d00002408012bf00295885be01e4a4026ab18ad800320800425004594800a11aa5000142e33b8006608046330010dc805e5db1c00006,
  0x80215f003ef48006081297d00187880300802867000648801e1ab4ac00060804f09006000804a09011a900001c8312a0e818005408022910021e0802808000890578708012080da8d0005648014080080f0087dc8076080429d0006788054155970038037ba3000a2080642700a424809a08050d503655880720802be7014d3c801a08010210151a0801208000e90800209043505003c4bb56c0088080092354227480d2080d4e30001508108044580004e0800b570279fc80787d06f4000c01f0bc0002080346d05e528800a080024100afbc803008000f1080041b02b8850096080018d08002ef00dd8900300836aaf000168804e080540d0008f4800c07c3bc000808037df000544800a0801669007e00800e0805c87012b5c80840801349000b9c804608000ad08001bb037ef10060082b72f000a50801e8fc24400680a1974009c080007103a9e4800a080006d08001e7073399001e0326f4001e0800083043440817602a7dc000a1c44c000300800047160f208060,
  0x800565013a488088562cc8005408000b5050520818e54b65c003a080017f0168f08014081e5b1000f28801202e63400a00800d811d69ac803608032f9001848801e0dd8a40078b047d4003808206650000d4802e080568d02442080140215c800b201b3fc02be945f78013208003470065048234240d5c002408000294c58c4803e033bc80082b6ec74001e08003fd027d68803e36684400549a744c0024080007102479481080803d8500230c8174080375d00620c802a08001a302c950800a080edd900024c808ab4b388005c08041cb0053f0802a08006550034c48042080018d01560884920800257048b84804008000b53ce4b4804e87b8f8007e25ab2c001e08003d7159060805a080001f146c4c801a126d4800240822cd30009b0810c080006d0227e8805008021a104fd38804008006df08506880780800bf5001368805c45fb9000b40802e25003718806a080538100d0d48030,
  0xa582c037017a744001ac7a3380018080076d0032a8809a08001f3037464801218000034ec000c06c1a6598007e1895640062444ae80082082950300024c8020080013904a57c8024854b0c0054640ebc001c08072cd00588c801208002d7005a78803c080042521c5a08054080b443008058801a0806139018a248142080006b08000b3039f01005c0800d0f045878826a085c2402d0080023b008b34815c08008510097f48034896b44000c58d3f4000e0882b17000080802808005cb002a90801e080006b06efac806608003130048a8802a07af7c007a080030100566081d408086e90039688016080ef2f004ee4803608000ad08001c904a0a100245f76a800140811905002e10802e0800ceb279cb480140817e31001054800a0800649002f5880360810237002514813e08011d7004770812880c7a0015608000650ba284800a080017504c4a08012080080f4458fc800608054eb018bd0805408001cf610e78802460fa800014,
  0x9d2a800781b9cd8000608001a51c6ee4803e083e39f000050801e8e718c001e1ad128005e08003d7007c2c80da0800d01004f58801208307f10002bc81da01cb5001480817549000180808008007c3010180812a0aa61c0020317a2c001c08036af0004448018052e84004e12f6d8006c080325d00db30800e4c4fcc01603aa244003637663800601ab608007e080035b1060bc804a5c4718010c08001392875e081aa09fdec001459b27c00240805bfd00220c800a07117800da0803ec9006c2c8114080064747e8448004080001108004494ea17d433274d4c000ea08051a7002aa4800a0829e790000d8801408035bd000b50805405aba80006381d04000a08003370074e880420801475007cec801e080038b6c8478804e080031322b0cc805c08116b30009ec8022080006b179a90803c3821b8002cbc0140002a0800301033d4c802ac9ea38007e,
  0x3c54c004238acc00014080329f005fc880780801f51001748801c0801af300699080060bb64400245f957400780800c5b46e4d4800cbe8594006208009597280308018066c200042080095f006784803453b554008449bda4007e080baa3002fd0802a0d7a6c01020801093069ca88072081b64f0012248254020d8c008a05420800ca080045d003354801e080033b0054d8802a080283d00a8e480a209369000500e809000040824d070000a8802c08161e70004f0804605511c000c105744000e0853e2500007080040804adb002778801a03319c00280806e93000a2c801e08005ad1464d8802403a800009601b8f40038075b5c009a08016330949b08054083a199000108801808011f50062b880b6080605f0046e484a208007d300c3788012da74bc004a0800af3005090802a143a4c00220811ccf00058880560803d1b03fd3c805812c42c005a,
  0x943e50000a0cac74003e08015670232c080a00800065080064d03d98100f60800c6d0044f4800205bbd0005a0801871005b0480820390a802960803f9102099c800608002ab4503e0801808002f5005bd0801e08097b100073480460813c21000318800808a8cfb0000288324b216b002d008002511969108012c87ebc000679f480005e6c6c9c006208098f900cd0080160800059080006508f395003c0801471000d74800c029b2c005a719f10006008002690cb9d08026085d1c70000448090198064002a0944ab70000108058137460005a08a131b000024801e0800649002610803007887001200800cc71a661081140801159143808822a72079c0136cb9208001a082a8b10000a4806a0243600030083b32f0001808182091d4f300003481da0c0ed8013803077800480800b470a725880a85e48b80016081410d00054c8008080e83d001a54802204a988003808018d7002dc88022,
  0x854fb000881e3a8000c20cd146f00000483400ff4ec0044249cc4009002183c026407c8a4002808005cb0503f4805a12409800121f9c140042080254302946080ae08117370020ac80440819a0b001144806c0800dab03ac3481540c8ebc0014172de400243a8a0c001c080c77f00018c80141a1754000c080fb75000e8c801c05aaa40006307e300006084767500006c80360800359016188800e080c9890004dc803a080008308000c1487309001e059b8c00180801a69007be4804a0800277008b58803608097d900822481a208002830138a8803c080002b14dde081e808052130013d0811208029e30008948336080048146ee40802c08190c1000cb8802a0801fe1100e8c801c0800407080085f0037450192080e58b003e58806e73396c00ae08001eb08006230088010010080149f0556e0800cc3eb68001e080017f08005d1016a7d0044080043f02af948034080151f0a58f4801e0545a00002080db110005a48006,
  0x80181300b4b48018352be400080802be7004a2c8006209fc0001008044a100306080240881707000168804a08041590331b480100800427031704801e08038990013388018080045d005538801e6bc6ac0026c9175000580800e5726fe8080860787dc003a428700001e313d34001288572000da0800d8500df0480a60800aa9002fa0818e0908523000044821a081523b0000f080840a5798009608002654513bc806008061f1000f84807209e99d300001882d8188f0800a808088fd0014f880540803ca7004bd0803a0800fbb02880c8036086a48f000030801e082ddaf0006e48018080cdd9006ec4801402dc64001e08018eb157c60802808695570000308024036f4800127ff5b400020807d8d0048e0807208003fd0186c48036080f971000a70802e08154090002dc806e29c79800360801511101c0c8010081a4ad00017480140313dc000a0802911001dd081040c5228002a080c56f0006048012,
  0x80f20f0043ec805425275c000c080057700a2e480f206ce50002a08796ab000044801808007ed38ce3c8040081ec4f000da4802608004b10ff280804e1cb154022c02c2bc02882316cc01200803c1f00c1d48030099704700002480065d99300086080300101009c800a080077907ec908200080010715adb0803408af78003ecd55cc006c748f04003062cc440054080356f000bfc803602df80001001a8e0001e08013d5008184806e08073f30153e8801008043af02776880a20807b0100285c800c0800cb90f6e34804a18b4680054355df0043808001370156e081d8080005308005d5068431003008156f1002e50800c166e48002c0b2ee0005e01f95c0038080227501cf1c83300a3b1400120803e05007f90801c0802afb000e88802c8c7fa0004c08001390800287086179000c057ff00012,
]

theorem S0 : RSFrame.seg 52999732000000 52999732997950 0x410400000110500114000514510400514510514514114114100414514414414514104104504114114014514104504544554155105555551555515555515555155545154555555555555555551555555555155555555555554555544555515555545554545551151515555555555555155155555555555544555555155555555555555515455555555555545554555555555115555505155555555555555555555155555554155155115555554555555515555555555555555555555555555555554555555545115455555155554555155155455455155555155555551545545554555555155555515545555545545555555555555555555555555115555555555555155555555555555555555555555555555515554555555555514555555555555555554515555555555555555555515545555514555555555555555555555555555555555555555514555555555555555554555555555555555555555515555545554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999731991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52999732000000 52999733000000 52999732997950 0x410400000110500114000514510400514510514514114114100414514414414514104104504114114014514104504544554155105555551555515555515555155545154555555555555555551555555555155555555555554555544555515555545554545551151515555555555555155155555555555544555555155555555555555515455555555555545554555555555115555505155555555555555555555155555554155155115555554555555515555555555555555555555555555555554555555545115455555155554555155155455455155555155555551545545554555555155555515545555545545555555555555555555555555115555555555555155555555555555555555555555555555515554555555555514555555555555555554515555555555555555555515545555514555555555555555555555555555555555555555514555555555555555554555555555555555555555515555545554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999732 * 1000000 ≤ n → n < 52999733 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999732000000 52999731991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999732 <= b) (hhi : b < 52999733) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999732 52999733 RSData.cov b hb hlo hhi
