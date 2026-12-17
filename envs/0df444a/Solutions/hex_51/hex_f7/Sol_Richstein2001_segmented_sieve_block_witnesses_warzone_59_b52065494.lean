-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065494
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:15:11.822187+00:00
-- url     : https://prove2.me/submissions/e185cb8d-7daa-4da6-8606-8c95357e7e59

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065494. Every even n in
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
  0x80013324bd98800c0800b9953c390801e77215c001218ee90001e194d2c00d21d9e7000a808079d9019dc08016080291101bdec801243e270005c08030a9000628810c2ae9a000d20800a850fbbbc80261a7b5002640838f7d0003e8800a0b1c9c000e080008b098218807c080028708006f1006e410020165f8000ea29ef0c032e080cbc300075081d615c0a4004808018670136b4805a01cde0001c080a91b00037880a26584ac0048080006b07e5948060080844700408c800eb61508001e1d9f1400060800f59010330800608055270027dc805808012d1162474802a08102590008a0800e0800ed127548c800408053ff0008c480300800df3003a5c800c03b52c006c155bbc003008021a1000b4c800c08053db000a8c804802f66400320386c0001202fb8400160805e21014c70800c080300d03bd48802406b2b00072080020b2de82c803208002d702d3589628,
  0x800065029324801879c664002208a94a10000188114074af000c2080007103aba48082080492b000b888048080020b033c48805c0807d39008f8080c09ad50000dcb4f7c800ea080acf10037d480b008004ff08cabc813608030a3000a68827c080188f001d1080028140cc001c08058df008214800e081760300195880460805a9500252c8044080170f02c294806037129c0034057864003208035e700089880a8080021d00ac48803408000430e2e008234080babf00082881140801e07000c308122041a64001608009f71a5b00801408001f70426c88030be07f8001c01f5c0000c0804c5701a56880261964d40084080428500c9f48018033904003c5ca1dc005a0b6bd80012040864000608a44d700005880600800137080020b01b3e900060802d4d023c4480900294bc0010080789700c8dc800c4512fc0050115ed4006c030b7400340801b65046824805603b3780018,
  0x3ea30000e08031a90006d4804002f6c4003ea000280046080166900a104818e08000ef4e215081da0803029000bb4800a0bc6b8033004c3f8001866a6f800080b1008002808008bd1fc818804ac89c8c003c0268b40022080055d003f78803203ee3c00163fdd8800180800f671bec888018080096b015288800617685c003608000d323ac6081dc08007cd012b7881020800b650024ac80f6b09d3802ac56f6e003661150dc008eba2f88003c7a58c0003602846400060801d710036488038678928004e3cc94c000c25702400045df03c0006080052f002c10801ec41cc4005a080774b0001e08030ad2bc0000608002e3472404802c3d583c007c04eb7c02c60802e03022a188070080007f05266880060805437001374805008038a700042480342718b4008a08012af1f5630800808010e70041c0802a,
  0x72b14002242f8700012080142100114c80a20803280074080378d0159a0801e080f47f0001f4801c080156500677480480ba4140062122f080028919e18000c080000b152610c014080c4bb002eb880520828ebb00081c8042447c60001e88439400d40805a01001d74819eb34d000022080058108f814801805964c000c08007cf0103d4800608000a30800337028de9002a0803761002d5480380800595006a84800a0432f000d20adb8c00a408145430018a480420364a003e8049cb0002aa0977c003c081b00b001af4825a07d1d000460806b570003cc801e0801e3d01c6088044080013924ec8080169868ec001e0ac7b800080800fa3083158805202e4040006bcf8980002090fc4004e0803c01000a18800a046f74001817ea640038036724034201b880000a40b9b4002a329a48001a080657d0119a4800a,
  0x1db5c00320800283170d10803c391d78000c0800a1371bbe0803c0800e090028a8802808011a7028e48800e020c3c005e080101f27ed00803e204f1400b8080032b1f7244803667e8b8002a080050902f43c80320919ec10000108004357a08005008204bb0001788070100002b739c68805408000610800139077ac100e0784a000244308b38032629c2540352080048b154128801201cfbc00262582a8000ac9d1640008080e4310002748046083b977000108801403a040000c08002b31159b880360805bf300046c8010074ff4001208164930006488054082eaa10000908050080163903c83080580801edd0007808014230b1800840802bf30012b0802e08002513ab84c805c080052f2728c4806c0801855004e8c823a1df450025808034190004c0809a08043070021e480a824c69c004808006cd0839c480504193d401ae092f1cf000030810a08217ed00007481440800923145eac8030,
  0x80123101976480260802c3505299080120b5e340006069ca0001e08f81a3000034802208011fb068460801808011a503c33080140800d8b011168809408007e10085208020091ee000760848c6700021c800c80991c000208015f710bcb8803c520060009001b680011e0800b99003d7485d6080cbb3000e58800c080031d0c2880802008001c11815408064089962b00004880da0800e870029cc80160314b8008a08000650da034800812e86c0048080904f00f76c8004715e8400240f021c002608003fb0226e8802e02e47c00140816547001c3c807808009772014ac801c30fa1400023fe1380012080326f009c64801e6067b8004808371d70001288006a6ffcc001e08000e90245e0801e080033d03a82c803608055b10085a880fa9db30c02f40803cdf000bf4837a0816f6f001108819c08007db003510805c3b8e5800180b17e8007c08008537181708014ab21f8000a,
  0x83ba17000130804c0800dfd007ae880ea33b0f40092080070900fbc08042955774002408020b10cc8bc8112080392f030210801ab3eb4c003a0800dd3001ff8803e0802fdd001f7c80c60800b5100346081601ad0600018b8b8d0003202deb40094155574000208007cfca9d20835203c1d40252099c8770000188060250638001a7589ec0046080043f00610880080801b6b0186688018a148c8004e37d174004e1a6f2000180821ca10004d0801033303000660801c090f01a4802a085d3a300027081040851f8000cb2a3300094650d180008284b28004608002e3a37dfc8020705b2c001008010bb04902c80060802b31022fe0804494ba480048080132700ef7880c40800e6b01c20084aa059814035008022b70785cc809608001cd021fe0800c08bce3d000088801c0809a25000750802a0808483001b54801e080025f423c008008080007f3a82b0800a,
  0xb42238005a01c494005408016af002424803c0825e19000594802c080dbc7002d94807e0e33e000be081740700048c815e25242801a808046df00c438800208002f500535c8046080085d00d90880a80a22e8021235aea40090080575f000e3c8034080591702bddc8030080176301c11c800892255c001c033e7c003e08000c5080044301e3e900043581a0001e0809b9f00018c807260e100006608726e50000b4800c080169f19da54807455ecd40114358bf4009c080a80500670c80b2058d7000d8085e2ad00024080140362c8027a08025f90141b480c0058b9c00020800727547d20802e0803445006a448054ab99cc00260801cf308b5108012046c3c004021c024008a08008335f101881560feb5c040802406c00080318ec004e075710002a080021d14ff74801c95649c0026080015108003df00f32900ca08007bb005ab4800e0801a2301d9a8806c,
  0x800eed018730811201c1dc0066080020904aee0802664f3e4000c08005170052fc8006080036d22015080220802875015da48006080136908e62081d60bb1fc034c0801247005f7c80e60be270005a085570b0000ec80240800371033cd480360800115039098801c08001cd618810805a0800bfb4fefb48048354b7c007e0800b1509fe70800c03d5480008032de80016080049d05735480748fb1a401a80803127007b6c800808000831b3014800a0801567045600801202e9d4000e207dc0006408407e90000488204086a0c9000150808c203b78000a0438fc004808000131d469c835a080204702a480830626d8340014093c14002a2a04480006080055d014014805a08022bd004588801c0800125cb190080380ad81000880805e85000780800c01f09800260879740036d74fd000600800c611efb90807208002e71daa3480b4080d06900011c805408011f500237481ba,
  0x39ca8000c01de20004808003d123da508020080dcc70002f08036aa815400e80816e43001914803001986c00c25e92d0001208002815258148106248640003e08003fd005a448078080188500293c809a080006708000c55b5f6100480d0890022a080b3e1004f04808208198eb0008888044080030111063080280800061080007f053a61005608121d5000cc480100831e590000fc8062100210011850df6004202786a00006bfb32c001a0804159000be0801208002f974f6d48018102a1c001e25fbd0001e0800aa90035448058082841d000d5c80c608001cf02ce0880927cc4cc001c7c5a2c0002080377f0017d880102c5998008c08000c508000d3071481028c0807a7d00ded880140b42c001360800edb001fec8002b5375000a00833b63000090801a034d8c005e08001bb0610e0800608000b308000fb02646d004a137600000a870354006843f0f401902b2da401d6,
  0x800cf724f12c804e08019970eec508102086835900009c803602340000488b63b000fe061dec00ba34780000600800ac1032b40806608107770051148012044ed000340804a89025f3880ce084407b00003481f80806557000b9c8300080009501f34c8004047994009c08009430858cc809608021b3001b308002c7834c000c08116ad00061c800a0800bdd004d40815e04ca5c003002f6e4003077d74c003a0c4830003808049730012a0804605163c00120818100042160a6400660ddd6000206551e00006080046920b38480280809b8d001ac480fc080e3830013ec801e03db3000120815e45000414802a080082317f3b88144444ed000da080017500a84480300801ecb032b7c800a08000fb080015d0165a9004410c3a000160e43cc01b60a2e5802b40800b7b1442e081660801b2f00d53c80200800377055f64801c080be0700024c800e62428000c4,
  0x8025cf00dfa08010080244300b580800601ea140050314e6c0090081330f00046c807c0a2f07300000c805c080e6cb000f64831021e394002c08043cf0030c481260457c0007e3faedc01360967c800601fb94800bc08009ad01dd208010080580005c52bea800040805ad300c3c0801808001852065b08014080c9af000e68809a0800049080004f0846cd003c0801849007d1c803228fc78033464647000c808011590324e08016080061f0264fc807e080e09500070880120800dbd04869c8056055da8005e54d32c002418addc01640805491025a6c808408016450b341480305c335c00ea09b8a0012c173728031c0800425006bd0804e1f6e240024080534100084c802c027034002e08010a5003888802c346e2000b4198e1800224f63a400c60b9c5800620efbfc0072080023900d900802a080037395718480541b7d14007c,
  0x92f294004e08039bb04bca081fe08018eb1879ac852e082db230008f88028099925b00001880060801ad50b5ca480960800065246c00805a099b64001208008dd004848806c038c70002608001071f6a0c806605a57800360801b6b00185c8094080e94b0008048020080112701a14c804614d1c80036d63f140018095f61d000024804e915d2000080802a5501dc30800408013870c4548801e074afc0014086474d000074800a116cd0000c08001c9080035b0206590024080762d00f4b0802c08019b5037ee880280808023000a3880a80b2c08008407f590012208027ef001474802e080058102c1f08044d84ce80064089340021e08c214d00008c83047d2c44024c22f344003c080102514579480e408074dd0009b4800208005db296c60806608040df019e6480242ed3fc005405b1cc0034691f14001407398400300800db729214480e208039910382b080c208012df04d23c8006,
  0x80618b002f50800a4b5acc001449a29c003074b544002a0812a630005c0801601ac4c003202a770004c0803d2d0027d8805a08073810010a48020210d0c0010081eef90003cc80060800e715c2b4880322ebe5c006454416400ae080089f4f0950804a08012530385ac801c08000c708001510fae25005008004b105459c804e9e82880118080069d1f53a881740808ed3003b1086fc080045d007638801e08038c5010c2c801a080f30b000128801c0802a13005bb0800208006bb0360048030496dd4008a053c78000a46062c0080100004f54e47c802a08003a1270f10800a08003b3106ecc800804f01c007c0810dd1000114800202417000220801a5101050c809208004c71b93c88024080062f19ff00800408000b505a9a88080749ae80024020bd000700800db70548d0804808004fd0960c080200340000012081037f00343c804e08080c90008c0800a08006a3007a1c808c0808d37004ccc80cc,
  0xc1d238011408040f7002eb080060802dc5007adc80a812120c00a20802ab90194d0836c0802fd100f258803e0800b15007d6c800c0af88c00ee7c2288000208003010a70fc8076602838001e01b2ac0012080055724bb98805008036cd000c588004565e9000bc0809c670021c880480800295119dc8803ab6e044001208007450269d080260276bc000c081abc3000f148022066b58003c1a8ad0031e10bf9c001e08021e5001548809801fbb800300bba98001276a69c001c0801a7b00126c800e0573d0001251acac005808024dd00093c84ee066da0000408008210d1838806208089ff002ffc8006108e180060084deb7000038801e0bc9ee10000048024024914004e0803b4501a9a880180fa198002a32612c008808001cf0a3e6c803c7bab240098080016104cae4818c026a2c000a08045ad00ed00805c021868000c,
  0x81f2b500093880460800c31003b4c81200abcb4000615a29000500854bb30000b0802e9c389400260d1a08000a046224000208001910ab95080480808d850004a0803a5342c40068054f5c002e08000b5053ac08030082cccf000060801a8f03fc00240773e4003001feec004c02391c001e0a5030019e080076d0042e48032080002f0951b0812c318728021c0800da346508083ae04ec14007c0a58ce500000c806208078a10007d88034129c00001a082f5bb00067c80180801ee30ea884802208010e70023e880ba08038cf00f534803856453c000a0803f8b002ee0802a1d4504002a080276b003d9880628007f400100801ecb000a2c801807556400141ad88c00288d6c54001e0802fcf0025508026080aa950091b48072080018500d3c0802e9df224029c0978bc700001c812c0412240034077b1400200bdd84000a,
  0x803bc300134481d40800dfd02009483b68a08e000121d5d2400640800b99001494803608121250007c8804e080102b0018248032083511300048880040800cfb175080801408127a3000928806403e4f00026026a4c000c06dcc4005a168b780030d55d08001629346c003207fb08016e080074f156ecc80ae0800281014ef08076906aa401340803bd100053c80220800529250068801a0801f0f000f14806608002392c7268801208a0313000064800a0800a9f06f18080080788f0006008003a901265080a608021a10007bc8138035cac004208000e503c5d081742b090800540806b5f012f608008264470003a081248b0004ec8026083816b00059080e2080955f0061ec85220806673005088802c0800fa700ad50802408024d900abe8807c3571b000322aa39400302a2a4c004e0802d8900139080a208001bb08001df0172b5002a01a738000c086320001e1847a4007e,
  0x802897000d0880c2080254f001b7c818a0834af5000360817c03a11801b04f10a8010c37e450016a08001df1246b4808a08031c70056f8803c0801183200c90800609272c00520800c0b207f60806c0801cb70020e880780198d8000c080109d0ac080800804657000404c4b50002a09a28400720807aed000318801e25d87401a0019814015a728148002c080121f176d10804c08002d70054d88008838a6800d22297240022080499700066080960803b5f008acc83c8080e81b0001cc8106080063d006ca8801a083229700045480a00801ae30020dc800c08000951e378c803c7418dc0026444ce80072082c671000074802e03aab8000e0803cbf0014cc802408064ab000b0c803608004ff484c78802a1968f4003602090800401a29980026081d94002a080010734b8a8808e080236b09e4b4810e03f9600176060904002a0800097052b208016,
  0x80c18d001784803c08047dd001edc801e080009d08005930253790004080064d0031808008080280d00211080101f6bf000060bad5c0036150f780020080247f0269f8801208000c50184cc802810001a5080694802c0801a2d00290c801009a7340068080026b0211fc80120e6618004e0805f2700185c80040801b7300b1848060148914001408074b900c644805a5a1378006610ff7c003c0804d59001b1c80a851a934019e080044f0038c8835e08005fb168414804a036d48001608c72d700003c807a08005c91fc5c8800696dc4c002803d3d401ec080169f017dcc81bc04af94004a084ebc5000068808216baec004a0800bdd066c20806c08003a901f5b88058060588007e678c3c001808002d702d984803808247a3000d64802408075d1002134800a0802209002760801208000e302b0ec80920a2e19d000008807e36b38400a8080691700aedc801e0837beb0000b080480800043080010d0de0810004,
  0x83ae650002888044087e60000a08008bf008034802c03923c001008000bfa08b4c80720b02b000740cff08002a08020630847e4803008002cf0069dc80be11bf98003e07a6bc001c0812f7700378c8030066bf40002080003b0aba40801c080201d00aba8802a08011ef001644801208006ad00ee50804806d380000205615c00ba530b48013008003471c0c0885de048bcc00422000007262988801209e6e4002a082f5e10000508046080475d000474812c080184d1d766c80082a61dc002808054fd02631c8002092ae910000288048385628001208005db05a62c807608000a351b5c8800c08002b3d3df1080300802c170097b080141892d8009079742800280802acd001998801a62ae0c00f69f70880088182ec80036089229900005480920cd708003008000ad0f53a880b8037a8805dc08002e708008f90050710210ad9490006208115190004dc8048,
  0x800581032e0480280806f7900255c809002c46c003c19e65400a80800b57019dac80da92cb7000f0cbfd500028080eec9000240801e0801675029db480ae11e1b8005c08006d32fd61081da11b45c00060801433012010801004ddf000660800371021e4c8026080552700237880040800853002d90803c08000713fd00880067efaa4004e08004bd0679b080544f078801e808069c5003db8825c0692a0018c0801087166728804e080988300390c800208000e908001751d8919003608000b50327048022080029502ad98800c0800e0901752080500800a97002a8080e40800c071053b88064080022352d490803e55254400400800df3006e1c8036080128f0ab8b880f0025c08002c4c1050005808119e7002b20800e084995b00004c806c02ce6c00e4080029500fbcc811a080545300a1b082bc083ad030004f8834a0800bcf011e3c813008004b101beac800205564000300812815000160805218da1c002a,
  0x618080004080f0f1000e708002080359b00a76c801cb4e79c002a186d200002432dc40028095b0a100000c80206b16d4004208005d500719880cca720d00040106ef001a065567000c438cb3800c6080008308000c5026ff5024e0800d4f005840826201f0bc0086080026b00967080120800ed142bc9c8066080b8c1000e00800a02ff4c002a0600a80006080263504b03c80782902d4006c123abc00840863e590000b480020836b0b0002d880a008000610332b88008080065501bf58800c0801933004db0801e080052f0061ac8042080a11b002ab081000353d00092127ce4000456d39c0014080202d0336dc801e0800137ad8f00809a0215c40032080127304c59881f6080135d0031ec836e0273e0027008002413cdc40801c08003590e1ca8800e072a54000608080ab000aa080180d4810002e52cbb400440800745486c4c800a0804717000c78806e,
  0x73d0400140802ddf03db64807e080a141000400800408177b50023588056081066d0003f4804c0822dcf0000cc806203475000dc080037701633880125db484004a1cf88000582655f0000608000835d43a4803814f3740088109a6404f40972bf500001c81500800c11005f0c800a08016e50078d8803013a4a8000c080018d044a90800e0801e010068e4804608009d97fc4288180047358026425adc0001266270c004e0800a1f020d00800218e204000a08026f507a808801208120b30007bc80320a97e00054620c98002e080002b05849480260a4f39b00001080100f8df00038080037700b180808401af08008402c110003c080177700153881500d7438005e0800b652702c484be080049dc668208022a933ec00120800b8920686880a80241c801382f14f8026008096650108988006035224004042623400060801f1b09f6608014,
  0x801d350d01908078072b80004c0237d800f63c459c008601a35000123820940046107640007a080aaef0008bc805a02ed4800a60800a9315eba483a20803ad5057828800c0257d00044088df910000c8835e1220c4015608006112838008030088beeb000060801a110bdc001008001cf1182fc8054080222500c90c8032080017fb46dc08022bb323c00028531c8002407bbb000280817acd0001e080300803299003300805014cfe000b87c37d0001e02e0ec0008864aac003c0800ceb00d73c801228fa4800422ae1f40036080050b007a48800606c92c0012080096b042b98805a08039cd014584801c3b86d40048b3c5ec037208003e503655884204c5b58002c711e30001e05adb4001008019a902cd6c802c610a2c0054a51cc40018080fe5f000134807e3c4898000c71a6100016,
  0x800e2f0336e8808808035170205f881380320b80122080b43d0023ec80fc08033cb000ddc801c080f2b9000624804202ec80000c08001cf035868802608000710400e4803c18c884002e088307b0000488042080d2e300155480181f4b8c0068076b94006008005db2c806480540a0b4c001eaf02e0001008001850954008078223c5005a60807dad002094800c085efdb0000fc805001fe2c004c08035c3035f64800e08015bb0041088016080a4d5000204802608041ab03ad6080520800133080018d00d4dd009c0800329015aa4800808687f70000c480600801c4b002c0c801210cfd00208080006708000df02e501011406edd8001e08ae9dd00008480020802f4b0104c8801808070ab0068c8803c081a2310014b0807808019a300530080400800409128580801a0808ac7001a8480461bad400026145934004206b11001620800a850017bc8196080008905a900800631959c00260db578003408060df01c2c08068,
  0x9d978c003c0805f9900099480100811eed00456c8056076790009693d1bc003a080025fb6c8b081280766000066080060709b924803422200c003e97e5b004d808019fd155e2080ea0800d55141864805c080139f00c1ac800402669400420800709029478802c08089fb005b10801257d27c006402ec140008040e3400762ebfd8002c0800a1f0df3f080c402a258028e0801145003114808a0b0298004ac4d26c0046080163d0423a8806251c52400060800a3d64da38801e020794007046169400081a313400a6081f85f000630815801e2e0001e3a43240042080103f041ea08030080006dc5dd00801c368c8800360815edb001ddc80124cb858023a08003970430a4813e08000e5013c68803c08000df050cd080140802921006ab88030c879e8001008045af007428801a091665700001480640800047689214804a080083f00546882d0,
  0x8ea80900004080100232200018cbe230002c080c4c9000418803c0800d8702c960800a080036d14b254804408009050d22bc805808003011a2d948326109b380010080018515d3f884e2aee6ec003a1e5670015608023ad0dbaec800808037df00671c8046080aec5000fa88020080341b00a8e880be08000d32ca4d480260800593003fe0801e08001c108002ef01ce5d001002511c000e0803f4103b7f88034080002b08000fb462301000c071ce800c8085d1450000b8800c08004490388c0804205f71c003a080403f0258188006082e8eb0003b480600877c290000b4802c080896300089c80240801499002c248028080046900a4c4801e080f925002c10801e08000a708bf7481920800cf7155250806c080391d035fe880080800c3116f1a8807c08cc88d00003081f208023f90006cc8126080854b00102080f80ff1d000340801c0900532880720812475001d3480b608173ff0014c881a8070998001408008bd007b4080824a505c001a08005110cb228802a,
  0x801543000e60803a08018c10055d480204197f400a2366278073c08151970009308038081d07b0008c0800408047fb003798803009569710000188030080398b029928801e08007cd06a5cc802c19e364008a0824acd0001f080061fc054005a067f1000345647f8001208005ad005afc8002031880002204a9c4001807e2c40096a3f1a0000e080152b01e31480b208004d50758a0802a10c1dc00322d0c28004e1de354005e2360d001280804d27000500842c08009fd016978800a080121f00ebbc804808005290b877c8036080c83f0018a880682660c801d808008c3067908821e080cabb005b4c801e09a2f870000208046086dc1b00018c807e044ad8002008001b1014438800a080134500369c800c0800f531d84c4801402a35c00460800d8b004848801a08002570498c4802a080169f0164908034046338005a0800fb304abec800208008230cbe10805e081bb1d0002f480aa,
  0x80118100305c803a03d230002c3144e80028080042578c2e88080086a1a5000118802a0fd6dc000ad9c6e00012081013b004d1c80027d83a8000c02672000100c8dc00062d2fd240042a225e800940ae5d0003e01dad400a804340c0052171c6000c899feb0011e08001cd1006bc816808005510376a480020ba8c00084050a9800ee47925c03cc1055ac000810bbb400060801003002158802e0800fef0413dc80440800329004c6c804608001b71dc718804407ec70000c0800053080010d05e98900dc0d3aa000143206a80034080014b01cb30802c0800359009d488072069274002a0800a6700a040800a0800c2f81a8b48032067b68000608017d500355c80f4080d0c100375c81d60800e950e06988150093f0800400806e7500916880083a76a8001008002d715e418801e08011ef2de51480065965b00038,
  0x3f9b0001c5546580006bc6f1c000208007d3002cd880540859a0003c13074800240828ac50003208070027e40000608001e701e42c800e0820b970005a88016a7700c0032080144d09bd58803030935800060810c1f000c64802208b4fd90000188008021bd80040141be8000e08003df0dd5fc80cc080136d00151480b204b870002c080e1830010a880be027b1c028408041b700250c823e08009ef00c2b880bca0a1e000a206878c009c09ccbc00221bf2a0007a133c1c00fa08002bd010db88092658e5c000cac5c94003408093b500fa5c80140c7ebc00ee080037300453080de0800281008ab48006080010f019848805a0802acd0141cc8078b974a400500cad8c008a083472f000290815a1e3b7c002c0802e6f00061485340801f8500233c80706800340014080040700632c804c020c34002c080ec1b0041a48030,
  0x800dff031d14803a080002f08000491cee710042a98ccc002c0804be90002ec8016080625f0167e880a808001991596a8800c080016701e90080445544080070080856d0002e8803608007c901689c808408059db02ec5c82a8140c6c052618bb080032c24a7c00223ef9a0001a080008308001eb09202500700800065080010f0249b5006208000b50b6b2880420940dc004670aef80042092aa3f00003c801409141cd00001480300572d4002a1794b8003408008ad004d7080440642f8001c4329f0000c451488004a0847f69000134808a08000d30133108028080040f1df5e0801408008cb27a3d88028080be7500295880420800d8107d9dc8072080004f085080c08a049d7c00180c645c00440820027000374802a4beda000b8a1271004bc0978d8021605f46c01320804e7902659880260b6944002a0800dbd1c72a880ea0e524c00540809d9f006f5c80180800c0b00187c8066,
  0x8002f502ee60803c4ca6e8000e08013f313eb6c803c46f9b4002a0d4140001e37597c0094080767300048c80146c40dc001c25e57c000208030df0062f8802408de011000010806408009ad0d53d8800e1fad64002a08009851b33088006080283d0015f480160801a050231c0803808001c900881080100802921000570801808000350d0680802414c868004e080e9a100063c800214bda8007e0800fa1006d4c809aa668a8002604bb0c000c563af4007852967c003a4c6b6001dc0cd858037008015bb008a18807e31e51c0018080011902972480ba08011e702ec3880da08f92c029e090fa1500004880bc08000e308000e90109010028080002549a6108062080160f23636c802a107a980012084b54000601faf8005a1536bc000a080023b11d2a0800e30535c0028080018d06cc548096084f8790001388024080051700e1c080540801b910eb788801a,
  0x80cd5700337881406a5d78001008003fd0157c8813a3cf2fc0048080094d006f9481680808f2d00172c8216080033b037bf8832a0801645041d04802e1ad5b800ba1c2e4c00a208020630044d080600801c2d00129080363d734c000c080275f0450fc803c08023dd011fdc804e06f678007e085a4c001889586c0008080017508004ff01bdb5006c08384310000948078080b26d004dcc800651e8a8000408002ef151500801808011ef290cd080020340dc00220805dc7005bc88108082790b0001088096080137b0d2d14808a8375e80014267f50001ca16bc800360803259081e048062313d78001c0804783007a10800c0227b8004a080022310f2f4807e080065b0076488040084be93000108808c026ad0003c08009a34e7568803c01f6c0022e08a482d000074835a0803bad007a30800a0800427d43b2c841408001c90800653007eb5006c080157f108084802612c550001c08002f90564d8803c,
  0x93b8c004c06564c00080f4afc0082202d4001e21ed27c00b4084e8f300010c803a0800d2d4a2620804208006400481559dc001409af0c5000014801c080e3fb0007d481140800745004b54806c08002592047bc801aab6f98003c02ee8000340351d8004a0827a37000094804e281758001004ac5800900801ff3003c1880e60c5974007844bb7400700810da500015c8018154734005a081495d000378803e18491c001e080016100c710801c0801633007d588014080074b01d5f0803611bec400160da658003c080003b080061f075901071a10f224008a03112800141071b0002260f6840026032b00002828cbf0007a069bec000a0800ac138e9c88026082573f0002b480060801855014030802e0805bb1009e4c80241ecf6c00e03795ac00062c2ae00018080c88d000ef0801008005ab08f250800c,
  0xab649b0000088006080734003a0800c0b002568809608022e101a154839e02285003a808006ada696c0804c082d74f0001688018084d51b0002e8801208c07a900009c803c0804b0700fd74800c5d5c1c001e080075108abe880300e3e38000c0801c4510e93080060800dab3fb75480180644ac00241615d4000808afec00060800b290021108028080bedb0020a0806c080145905e6088050084ea13000058800a0857c9d00006c800cb97d74002c7949bc004608009f7cf8ce8803815bba8007c08006b9002910803635e91400448550d40018b7be3c0058080026901655480aa9a5b68001003bb9801a00801b8300558880961ff2a4004c080ca37001464816808001af4f205480720428700050081e5cb000610801208004cd21853c808408020fb0006c4801814caa4004814803400160803f0b00f678803c0801549003a808032154c0c044e080a43b000d80804a,
  0x37ace0000a0840abd00006c800208069f700f328805408fba000900807b1900020081d20803c650009548200080076d00350c80540939f3700001c8022080060d8cd810806642624c00082c06d4000a100002b06ee80800204822400820800c0700688880b47c35300044081a459000b788016464754006621d7d0008a080468b02565c80080800e5971ee1c80040b77ec0020080137b01e124800608000b302000880ac0518400032081ac0f0000a4806408000a303be8c82ea9a58c0005401b9f803580822d690004f883200801d410ad668801008018b9039948806001a748000e06668c000408001fd01ad0c8006032748000e55cff400ac0801855006aa480020800c9d5ed4a080c602948c00220396f0001208026c9000a2c804408fab53000014801c01dc4c004803b5ec007a08b2abf000098803c1a2fd0006c08896d500002881920800e095c615c807e,
  0x82d79f0002548006100001fd596e080183b249000340818011000ac8802c12d19000640800d0100cd6882ac0800f4f0165f0801a1fa90c00540889c0300004c808457c07400480805d31003db48042080156b05d17880040803199000c908050dbdf70000639baf40052080003540b000803e080035b2f866c80b2081911500096080080801843001f108028081c171001440808c025ee80016080d58b0012fc804408005fb0115c4807809b50400060bff380006052f1c0016bf67c0003e220c64004c080016f08003f1009b6500e001d8f4001c06056403ae096e241000018813e712cd4004808089ff0003cc80aa01f6b8003c080247f030380803a128454000208836ab000038804c21f1b0000826dda0005a832abc0006180000d158860c010080002531d580839c077a48005601b5e4000c080c02f00104c806c14b0cc00645eba8c0002,
  0x8066290207b4800654dec0006c08004a9030858805003029802560800035080006733299502c4d1319c008c08003d1003fc4803c02fd2c001608121f70001688002080491f000bb4805808006d300864c802a0f795001321b04bc0336080000b080065b1d0101000208006650041bc802e01c860000e080067f160054804e08021b3001108803610219400064cba3000520805e570021cc8084d27c8c01e808000c12e328c800a08002b3007b60807a0800f95001f1c801801e8ec0006028030005a01e04c00060831b850007308064085db8025255590c009610dc280134157150001c08040250009d8802a0800107013b54801a0a3af000668f305400280801e070029048014081865900049c8018080091d0eef94805e080006508001af058801002a08988c01040c7f2400b2080004708002dd048b41038a080230b0bf13c801ab06cd800822a3d5c0002106c700042,
  0x127980006008005271c3bc0802408082c7011f58808aa8dfec002c080cfc02bc6ef43c001e08000c11147c880269bac44005a0801df5019b688052192ffc001401eb9c0060080189b0040b48610080127d039e7c803602cf400014080017501ae5880048306100018081e72d000ea080120808551001fa4802636df10002e08a12e700008480120803ba500b6708038750b800028082707f000090805a08080470002ac800208031a90093f8801c227dc0005c0801591008f48801e246e540012080385f0056f8800a31f83c00a4080028d96bfec810243b81806880f57d8007e776634001836e9ac0006323880002408001bb0257e8803610e8dc020008004eb003c6480ae2b0d500060080090500c530802808017d5257a60800233d30c000c0bd9f4003008004490800503008115002e08bae8000e073dec000608001a3020ea0800a,
  0x80110b004110808008007db141310801e08010af00517c802a0a2dc000d0072f60004e0800e2f2cbd4c8024090b40d0000548006080044f055d70800c08013d5023058808a080003d171ccc81040a425404621eb66800e47625f000040802a650097c880060800241392cf480080800511003bfc8034083b00f00003c806678d66800320806b0501bf74808808d30c001e080a0df000af8803832496800640801e0106dd7080360a2855f00000c80565b81b80028b7c1c8008a0806f85000eac8006020a18000e0817a0100085480160800b7b0091e0807e04383c0026083bfd70003588060080079d0ffd18868e0935f1900000c8098026c4400602322ec005414bebc0006023de8002208004a900671480124a8d100006081034f00123c803c09c27af00000c800208254f500020880220806df700090c8018457aac0018333f840012188ee0000e080010f583c3c8022,
  0x334ec0032081300f000268800405dea00038080f1d5006790800601c9b4003a08267e3000ed0809e0a0154000c4cd3ec02a6080d34300217080280800269d9da0080181e7830009c08001010254b8800208017f30408148016297e8800300803ec500316880264330dc0036034970009004e850005e2954c4033c2d8214031a081c9f90004188018212f680024080605f0234d08018080011b03b360800a08004c7042924803c3787bc001808016af005c6480260beac8006608019fd001bd48034080002f08002cf0e6d6d00120483c0006097a100012c06d6980296080028302685480b464d7640156c21368000c5aafd000b20800923002934801e0d38f000380800293011d408018c456100010080057712ecd080c20cb744033010b164002e0800b57009270800603fc3c000e0717880012080024100763c800a,
  0x396c3c00300800ffb01437c8048083974900030c80300fdc5c00320805e2d0028d88718080274d002178802c713990003c771bf80016080a39700675c803c081014b0004748030080064900690c80202c2bbc0022080458f00039080ba080143b1d2374817406b03400600800259044fc4800201b670004e170f3c000c6f458c001e6ecc6000b83d6a7000720809d27000c5480320800be9023288802208002090218c4801a0802849000cb08072255f04001c03492c000e080585d0021f88004b0e3b00042019f4400cc0a1b37d00000c80142d36440036047f800042ca8cdc007e0806971003a008172080467f0305c4803c228e4c045608003550093d882e801c248003e1637bc000a080006108002cf0e4409004ab4c524004c07353c004a3e4db800a808004ff0213588030086027700020880700801d9500139880740bd6e0000a,
  0x4e8a9c000208007510c3640803604ef44000608075d90134988070080045d006e8880080804e6702294880a097231800020449140006094fd8001804d818001e08610cd0001ac80dc080033708003a100ddc5003c020fac0032081053d0018c88010044da8001408006df0122c0806449aec802360800cfb06bb1c82d6074fe0042c08010e7037a18810e0c7db400220876457000108800801d948000a475fa4002a0632d000060801f390038348032203440002801f830003208009550025b48028080114500216c8006086b96b0000308006183774004e033af8001e0800455859d348006080003d3a89c0801892ccd0003e0801fbb01d86c800408046d300d1dc8018394dac000cd7c3dc0018421fa4002c2b7b3c0018c6922c0006080e37700328080063aa0cc00180800ceb002084800409950bb00000c803c0a64c4006c,
  0x14abfc000c1ffd9c002a0889285000040800c0fd0d80010080047f00f2588054625620002c08016d30017a8800a08016e10100ec8014080637f00181480240273ec01540802a130359f480d808092a1007f4480020800095080010d1e788900240803f65003320800414dac800120a6a04006e08040b10122c880460806e7701098c87fa4cbec8001208000a308000e9178b1d001c08009a900414c800697c53000184f6440000e086d75f0001b480580802f4b002454801808004070be5cc80440803c8900edac8076080380b0150908090080017f70557080626244ac00480800529008cec8022080d4050002e88018080025f052128802014cf78000607c934001608000ad014df080080806917000320803c053368008e080125300d08c800833f11c005404760c02681851b405400848eb90001d480d8080959f008a848002b64af0003031c6d0001e08005030166348022055a100036,
  0x1b8dd0003a085647900006c854802552c005a4d0ac80432080033b006ebc801008033ad02ff7c80120858ebf00003080420d3fd4000c083bf750000b4803e16b8a8001608052eb01065c800808e077900002c803c117cec003028e574002a098d5d70000108034080587b00922880680356f8001e08001f300cfd4800aa9f398000c1488900012049bb400180698dc0048054ef400260800f430013c0804808000a326ba3080a846372000520349440072080035f020088801e080435700c9b480180a7552100000c8006058ce0004808006472935b0800e01d33c000a07a16000a80800137492930806c039198007208008ef2a3b6480540262a4003608015f731b90080060801183004a1c809808031d5007bd480c08b519c00060339b8080808013570010f88032a19ef4002e080003b08001330409990068080029301413880220802dc70007148014,
  0x8001851d809080820f1434001e1414b0005a1ceedc000e186b60005a08210b30008e480dc15078c00560809a57002888806a01d4cc003204fd5000600e8670000a65e8840090080038f08a60c809c0809f230023dc8018080d7270027b481f4559c94003c03e59c0010087722500003c8018080109d2427e480ba080d973006db080020802f4d00068c8046080005919e90080ce0800259029b8482be08010850025a88396048c1c000a0802b5505e968802a135d440018080c541000204808cb60f5c0082bb83d80032085cfcf00013480425a19a0003426548800ce02ff5c000a0844b250000488054149be0005a0c470400060800047080033704f86100504c5b0000b44344880006c23474001037689c002a0376c8002401c17000240801231000dc88014d5ab20005a14555c001008014a1008ebc800e,
  0x80244300f210801208006ad014ba4807808000a3080075701988501f4036d9401060d8a080060077868000e26149400780800c5f03d564804608353930001b08074080079d00f4b880520800c9530159c80484640f40008097a54000a59b9b000e01197b0016c33979802840388d000589fd260000802f870002808031a9001d4080720940ec002a1732f802a8081df27000568808a0802fc30014bc801008090850089f4803c08011d7014f7c80200801d7d018d6c80960801ab908fa2080cc5a4dd8006a08002a500792c801808003350282cc80300801159001884802a0398d0003808000c501d1a08036322bdc015a7d9c40003e0859daf000164808a027bf0033c08004e10800611006269000443aa90007433dfa8041a080037301682c804608027190007388006089f340026204190001c080018d01141880180800bb9004db88012080efc30003b4801a,
  0xed268003c070db000cc0884263000038800cb7f3e0000c0803d85006668803a0a2b34003c2e17240018081789100023480aa0801acf001538805e080023b03ceac805c080094f00436c801e080033d9d1098802a50b90406e8080572300111c80148f8f0400180821fb300031c807c0804a8700719480540844b5700042c80385868f400ba08030a9004d38802e0800829003264803e0e657000e20802d3b001b9c80ae9bd990003008006b901185080505031100046080016102781c802608001d34e4b08800a887ae4001e2bbd98003602d3b4000c08010a300b9c4801408011fb0159948004093a95300000c80cc01b56401880801bc5066f14803a289f08004402c6f00148080977f00b8e080500914ea700004081e40818a9100067880b0029b1801da0894bfd0000bc80a80459d400be08000714bc738800219aca4001c08001f3078834801e080041b00df208048,
  0xa967801cc08001eb121920802678289400068a8f08001c0715500024098f3f1000018802008006fd004088809601c0ac032805438404ce0800a853212d0808c086f39b0000f8800c08001330c92c0801608058a9000cfc801e0501d80048036d68001a08006d398c81c804008021a10049ec8008043ff4002a09c0d0001e0801763004d84802e080dabd002238809e01b074004629ead000500395b00006080079d00d924805408005d5003a94802e080001709c4e0804e0b73b4002411397c00360918dcb000030817c093f28000a08008690668f48062080015d86ce00805429cbb80198026e48024c0875f6b000050838208038ff01602c801a080177b000b48800a0801d9500087c802404c914003c40e804007801a784003008013492366dc80180800c4100150c806e09bf9801180801efd031f08806c033ae0000c01a7780020,
  0x180b6400cc01cdac005608001af08001cd04b939001808078d9001328801203ceb4001c080110501962c80206f9554004e080089f013f608034080a529001d58803c02e440006208008f907f51c805e0588c0002608b4540024049fc402d6080041b17dd00800604336404e605ac6800300f1898000ca07270005e02df84001e3da8c8002c081468d0002e08016080024101d8ec800608001c10532c880960800577002ea48002082ebd100018880fa0eecbc00740cccdc9000004802808022870265ec80060802c0f0ba24080060800095053e448078128b44003c0800097080047f01c14d00260800c07003d008028c6717000180823fdb000a808042079f8c002a0843c9f000528801e12dd4c00140800907968bc4800a4a8530004408005a7008558800408004a91538a0801e080446501379480061193b800420812f3100156c80a4116f9c000408311b30002ac8026,
  0x800665733c2c8006080035f358d28801e080169f00e24480d2080107b4193b880b0080010d144f3880c605b0fc000ab7ee08000e198c34007008008bd008f4c8030082077d00015c807809a618f00000c8024080010d035754800cd7de1c00d40887b9b000044806406018c01e208017e90915e880ee0800f2528d4fc800c0800859d19eec802c90f914008206811800f208012230801ec834208008db013e808012080048b00b09c80348197bc000e081268b0029c880462a4d1c006e08001011d01d0804c072138003863099800c60804a0f00034c8004a60c2c000604e9780086080c81100257c803a08001511fcae8800c05115000c826e82000ee1aec4403860df208002e20796c002a0800049c77fb880022b85740016081731700094880180801d21002e0880240800cb3072720801e08b4269000024805608005d501bd28803c4f790000a008015c10c15c0823a,
  0x432da4002a0800277057be8804457a8b0009a0800551174e4c81b0080473503e96480540801bc5002e74814001abcc0054093c2c03161be34000aa0800d3d00344c8052081258001a0805e8b004aec808410d5340016239760005408012b30122b8802a08001c121c7bc80d208b7400030335b20005c02dde8001208019450062ec803421134400020801e3d00b3a880780701d8002408029ed020960801e07d2cc00780ebedc001017ad4400781f869c00321a30c005380801951002fd0808c0802d3b00e7b880340488d0002606647c00cc0815ce500034c809a08106010001388018080032b082968802608000a31630b4804608004250672f0809643cbb400080b4554002e01a1480012090a2850000548056032288000c08001e7657430801808013bb028480801c08003a9214728815e03a90c000629278000be,
  0xc26fd80016ce0bbc011a034a880044081c13500023080180810e170001a0800a7100c40018080337f0096fc800e03ce000058080009504a97080bc09d2e6700000880601a57080076080139302bc5c840e080534502f850800e085ffdd00022480220801849004410804806bee0000c0d2cd8003e080033703658c800a0341b8004a1477cc0024080881f005dc480248c927c00cc58e8e400240817245000f8c8022059c1001200470d000c81ea660025e37f91c005a05dcd000de026d7c0124080b1650029dc808a080002b15cd6880fe50f71400f608cf03d000050810e038914007008001e7d009a480020ede30000408008417b74b880c008002f9017778800c0801fe103789080420811a5f0024e480aa08bd1f30000588004536a3001280803cd105e2a080060809ba700f694800a080022d0ada0080c208162c50005a48016049c500012,
  0x8006f72a2604807408007610cdb94806608001af017ed0800c02dc38001208015430e9444800467b864000e08e41af000010800a6d4e1400720362280006bd7f44003c0801529007284807a01fcc000ae188bf4002e0815161000528814c095e01d000010800c149ea8001c080017b40e06082e20800bcb019014807aaa259802380801ddb00868881dac727440092080019108ba60807852df50004601e924006608c904d0000488060081929b0000a8801a25e58c002e22af88000801b3e8000acd38e40032080002908001337f6181007208028670408ac801201dc18003c08075eb000a00801c08002a515fd98802c080247d000fd080c608040bd00ae7480120361c001f80803217004a508186080134f02cd5c804808168cb00043480760801d6304bf48808008f9473000028801c2e8d50002a0810c3d00297c819a081daa30000c881e404eb40001e0e5c740086,
  0x8000fb080010d016da10086099b0b500001c804c14abf4004e070b60008c09b06800520800329bc5c8c806208013af110fe0811a7da8d4013608096fb002580804e081135900072c80923da0c00018080275f0edef0804008009fd0075908008080061106b3008144246db803b2a49afc000e08a299d000098800608000c508654c800408018d702ba64809608177d3000d68805057e7c8010c080097107a10081dc0800c5b00600880060800101044bf48018070294000a08021f5006ac8801e08006bb94c32c8068080411500658c802a08028c1013868800a03761400360811fcf000dc880aa228cac001808033a1001dbc802e08605800b026d00800c404b690001e0840a6b00003c80020819583000770804c080013308001370835c900740e7c100046031b2402fc23248c007c08028df0009e48048080025f00eebc80c20d0f000060080008314e940803c080021d08002dd01e159036408168ad000300801e,
  0xbb0cc00060d8638003c083d57d0000d0802402da7800400211c800360800ce300321c80202e0cac01c62fbbf000140806fbb00a6a8800a08f5ec006018702c00c8099b34f000014804e08003e50222f881c602eddc000c30af2c06e00b28bc00542bdaec002208008dd0080588024951ed00020292d90000c28ffb80024080003509757080a601c46400061207c8006601b0240002080008b06d258800a136ecc009c080094f2219c4800c08008e15b1a84801205c1c000260e4e2c00240bd196f0000048040083cc3700063c802a01cea8000e16b1040010080009d01b9cc803c0b7ffc006c84db6c00c86b5d4400de08001eb008480829408308ab0000c8800a585d2c003c08001b116adb4808a468ee8016408018b90025f0803c030008001c0270c000060a83c6100000c802a,
  0x80ef1b0045708012c3b5f4001c0807db7000e1c800c0811da1000d5c801e08006550754e0801212bcac00720801391274ff8808c0800a6f0ff5c082e6080a72300315c802608007eb14072880165fdbac006c08011f5000c9c8032080102b195740802a08006fb0175f48036031c00002ad7855c007605a840001a1f79240040080fe8f00035480661d39400126080f8dd0017f4823408016b50d84d482c608000ad080013d0e770100600803925020d4080280800647007950800e0800a8b00fea4801e1905f800cc0800e9b0322008058026bb000660925d4005a0800cf1001dd0802008051e30003d08090080207d01d03080720812a37000814802a1ab7c8000a0d505400e40800de5004e3c8384085b84018c0802441002c348006180001339cff0802607594c003c0c086f500000480de08000d3335a70801208008a514fcb4800c89b0f4001e25eb3800101d7888005a08002813a38248008,
  0x8006fd03d03880f008001df067518802a08003290c4674804203ce100030087586300009080aa0e36ec0036083410011a1eb62400540800095060c8c800a08000f1114f0080420804f0900c114805a080511700e6e8802c080160f001e108016080085d5e80e480a20b7000002a18e22c00606b916c00e00806a4b01a44480fa0a522801dc080032b013d8080660f106401d22e809001b8069fe0000c080050b02f82880fa0800059080007f096a8d001e0800f4d1250e88020515038003421b310003c0800a81024fd880260801eef00a18c801c08008a5463b9c801e2b9008004e0800185080018d00bb7500ba07129800ce0800139080022d024645003a0800f31001878800c080546b0003c0800203b94400ee3dda60000208107950005cc80342d59dc00260ace98002a01f7a4002211e170002408001010838c88044080ff710010c0803a0800ddb0174e4800e524c5005d0,
  0x809de7000d3080420838d25000124803a0802ff900049880140805c7d0100f080a2080016103d5dcc0c608003592cc500807004086000740801ef70363f882702734e8005a0434ec006a0803901000690806809f800006aa7ed4c0054080051b9d88dc80120223e000420805a85006024802c06929c0208080dfb70002ac81b008c605b000024810e08052c700220880080802063003b48800a080014b059b5c8056055888005a081599500172480b4080004f127a2c80d6080013908005d101956100665a1ac4017c08ddb400ee0312c00024b5bf180024080148d00db3080180bd90001aa080006708000e902e6d5005608011a7054100801c08d04c300004880140816025000e208004080026b3d2438801409f230006608006f700884c807205be400222080002f0c568c82c402599401380bb61c007e3455f8004e0bdf040016cbdcc0000c901a88000608010690081cc80ea,
  0x8003b301b0b88006038854002859a0e400320dcdd8000a082e1a100057c80200801979250c24801e346c28001222c1b4001033c8340062045e80000c0800c9500b3c880600eaf38001255b8fc00109ca56c000805e8c4008e9b1d68001808002834f01b880840802f83000f00806208021c1000724801e0800d01144200801608028670aa1cc801826a77400420800aa9005fa0803c08001cf01a29880120803dcf00078c80385424a4002208000a70221d0803e02c9d404362f90e8032408092030007208048122f1000061e2274001408a0ac0028080051700d0d48008157a8c003c0800d8d400d2c8006080020900e87880cc10fa20009a1e06fc00501724d401060800dff0055808092211b8c0064080072700468c805a08005bf00ee20803c0801e1317ab88801408000ef08001c1014b41001e08009ef00ad84800c0802291007a8c807e,
  0x83faa50000448058557b8c007832eb0c003e0998d61000010802202b464002401c56c003c0d0a040090080f763002d6c800c08001f300fb7c806203f970002a2b57b4005e082d2ef0000c0808c7e99680196081196f0012fc810e43b2a001580861a5100013080120800e2137cc0c802e0800c890058b080361fceb4027206d220042a04f38c001e05d15000380811a0003c487678009408004813a0440803817c53000600805e2100041080120810e4900106c800c08001cf460c94803c080006b08003ad06b65d00160804d2f000330801e080035908004b1007a65006e072a18001c1fe1e00012080139f00acd480380271ac0004087c0c005a08004c10079b08002031de40028080075506050480cc0307d40026080a43b008fc8802e08003052cbd94800633a470009c080188f0b78b8812c080001308000831627e1002a08199bb000324827c08002a1005dcc869e,
  0x803dab0008048072080268f00ae90801e0266f4008c0820af5000094800c11d06400180800d55097a7483d808ffcc700001c804c0ca53c00381ff2d400fc047e1c00c00801697008c848004a6920c002a08000a70fcaf8803208017770fa064800408057a9000bac80240320dc000c32b29c00a8080037304806c81fe0aa19000f8080011b1b8360804608063d9000d1480600832da3000084805a0809aff000ba080c8cf70d000300a35b000a63d73640018080044f00a68c81b009f77a300000c80ce0802e5b000c08803425cef0016e08008ef001b5481940803a4b0005ec808401b9dc001c2e03a4002602b700005a24773c006401fbe4000e0851bc3000098800489d4e0008c080038b005be8833004e538006408029ab079da080560c7de400301b037c004008125090030cc803208390bf0000d080660831a3b0001848004081e0890006248038,
  0x807a5900021080200801d71066df080403796b00018080321d003900807a080214f10ae3c80180c0e337000004807c08135a900081c81e6081c57900040880f808007bb1ddad8804e0804633000ab48058046e54002c0819ce50002fc828c770514015805cf5c00b8bbf79400980803991006fec80a00281c40078bb0374001a08005c900e4e880162b7a9c0014659d7400d008005d101f464800c0657b4007e081cab30005d0803803754000d8082e1000400588f0015830e1a0000a7a27ac005cbf5234005a0812a51001220805208000f10596f480120806023009498828a106c24003a08006bb002cd080142da468001e0800a3d06b1f48196bfd9000242088495500004480f0c85d2c002a08097f70001a8804ea9942c008208006f7005868803c084937300015080120803bf5002634805c0801127001d5c800c0803a1300241c8022080006d0213a88042,
  0x8000473b2968800c707ee0006e0582c4002215d2c0002a1be34c002c05bcc4004c1ae9ec000e03292000040b69e80050038cc8009c0801e1306c100805a08010af0013f481f20804bf7003ad88012081fd27000424804e080074f00adf8804608010c1001f14801e7fcb6000140800f25376f58800c084a68d00032080640800a85004d5880e4080021d179a90807a0803d3f008e9480e829cc7c01c40801c8100b9748208051c54003009ddc40006080280d007cf88014631a20002e080812f007524803808017c90808cc803a08013bb115920802a09bba4000e080ae49009e50833408017ff034f68809c08225050000f0801208018771047cc80480800097033504802c03356c0042475f40002830ae30000e080074b09199480421199500048019f40005a044e4c00b283e0c800f820da58000a9e50ec001409ec5c0046,
  0x8055a9000b9c800608001c1007ee880460800eed0085a4801204eaf800080827e8d0001188004080074f1019a0800e24cd2401060efbc80018080065b3200888074080008908005cb019fa100220821bb30003e481c80800ceb2d0f3c83d82d6f6c026a457488006c1d21d000025eadac0030059d1c001e207290001e075f44000a2d1a40002c0301b800124bc1cc002a2603f0000a09ab9c00600800b9b0192e48032093d78004822e7e8004e080169302a47c8004019df400380868def0000dc806c03ae7c005408002c5077dac80421d3ed00024080102b01b0988028080100300b8c88054085c627000210801808069e3009120806e416bdc00c608287e1000b18807c0815a910006c0811c0801445077f1880ca5b415405ac0806553002bec8032adf8280016080c7c100015c801a0800a810651f8800c0827c0006008016db02d8808004,
  0x4a0e70004e2c91040046182a78001a2c5094007c0800065080008307d6dd005a08009c7001908801e0810b9b0000e4808c08c098500007c80240800a671d5a6c807c2b422c008ca3397c001608407a50000f0821e04fba40064080267b003c9c802408002d70072e4837215504000f8080259d012730804c0f23e8004e02cc1c0050240634000c0800d2b0bd01c8042038c2000040813d800141b2570001c09c0a800300d39c800b6094cac0010080206905be5480740821229000164804e049c18003a87aa64000e08004810fb698801808013f30039388022080224f13b11481a40800af10237b484b2080010100dc4881860abf94001c080c3110032c4805a0801ead03fea080140235b8000a0800ffb03da1c812038430c00020907db5000020803c082d9190007e880300800f29001018803c01ccf0000a0803c6b0006cc8020022f340024,
  0x8571c300013880ce59632c001e080946d0004408030685ae0003008000a3064000825671c124015e219e9800f008beee5000038802223eb54004e080011b0d0278802c08468001f2022d8c033008002570109e4804805125c001608393e3000480802601b044001808551ff000034801c11552400382e2614000c081b56900008c80220800115cac500801408025cf00c6288006080024b237ecc80160862909000060800c269b680030080175d01d6b880441a2160000a082987f000d5c802a08007ed3ec0e88002afb9440010080a943003cb48054080012596f59480060829b190001e081f839a83000d2340bcc00ce14005001360800d3d002094818608013f90768188072ac0e0c00380bbe7c005a080076100569081ea4a793c020a0808f9f00ab488002247f1c001e0804ce7000928804e223d840010080002508004c10ad8ed00380826b6d0001348006,
  0x80067900a8c0805c25fe2800760824db7000e4c803c080164f01ded4801208091db008280802ad28afc000e080485b001a3080f408001d308002ef01bf4900567db1fc00180800e75158da4806608001bbb7278080940aa3b8003c0813b0b00012080567bbd34002851fcb40062080d2f10005208058d20ff0000c0802a8b000828810a0805e6900afac805a080048107d6f0802a21ef440004080041ba8e604803802478400b29df4a000420800283024d1480bc08ec41d00005c86b8080001d0fdfec80120803b390089d080260805957000d7c807e164348002e0800d87001f2c802c080a321000ff480400810b5500066c805008000f1080036d06259d000a08006f10040e0800e08004250d5a5480420800581004700802866c3f0005a01a634002a0215e800320800ffd086204809604d37800400917b8000e52dc84002a08028610007a88064343aa0007817aed000180374400054,
  0x9f85c004208148c3000368800c085bad5000280800a0800ed101089c810803182400440cadb03000004806008033a300112c81960801d9f00d7e8804a08001c15b5364804c7f1acc00b008021b5002e048102653e7804c65926bc003602d120008c0f29c8004c1e1d100002080399b000a54800608017d5009320802a0796e4001c080254b0008f48056023ff8007c080092f01c29080ae080661d00de84800808021970058848016080020900feb8800807a2880034082a2770000608062080175d0188e4801c181fbc002a0806f9b00a050801e08082150121ec8098041d1c001008000fb0220148056080160f2936f88036080d4270010c481b008006ad0760848034080158f0fb90480320556c0000a01cfec017008007db3abd6c818608007eb2353c082be02419c01fc080191b03762c8030d1c7b4001e08040250006f0801a01d23c000a0811221001e48800808000e50a2ae8810c,
  0x9464a801b4ba129003fe0c4d7401b60c779800720800b93007da4802808038cf0011dc803018b94c003008024cb03dcec8018080fc01000d44800c11607c00b00bdcf40036080035f12cfe0802408ab96b0000c8807008001a3080024b0146e900b01f8a5800eaaa4634001c3a6a4c001e08003f1ac6c50801202eb0c006e080008902fa1080221a798400d204492800bc080050b01c750803408004cf02d888801e083391d0000fc8014022da400160800b1b00145880148795900148080be27000300807e08023f309b57482cc080386f00533c810e080041b024fd080100800e5d2dfc308020080e567000a7080e808001cf19f9e080ae1161fc0156d75b180072080d5df00528c80ce083aeef0001188004080035bbe0bf0801e062a5400c8088112100007480240800fbb00f15480e804ac64001a0800b11010e588022085e1dd000084801a037900002a08029e308b13c8048,
  0x800b47046b9080daa068bc0054080238300388c801008339f100057c80327a6a5000660fcb0c00040806a750144cc805a08128cb00436880cc1ae8f000180800a8bb019c0807ea9efcc000211c24000281bb61000260807f39006f648042a5a6a0000a027c9c007202e278001803e3880066150384003629bec0001a08262a90001dc818c08002bda35674832a1081a003d203385c002e0800c6d06972080063fd284002c080e611005194804e0801a17000c20801c080020b09b98880441569a00018608210000c080115f001f888004080096b078c9080780803929018d208042098ab1d00000c800e08002b3012b00803c08007cf047af880640855d1d0000c0800c0801105012b88801208009a30a0a34806008000c508000e537d13d00720f83a0003c2ba38800246cefa0001a1b998c003406143400120820fb10014a0806c080083f8b34888068,
  0x1d0e8006e2c701c019e080cee70003d08084083bbe7000298801c02cc1001320800cc700354c802008016eb045a4c802836f90c001808028bd0015fc80267a60e0001c3e73a8006209481c002e37cf3800ea080a0b7000f0c8038080102500188c825208773e1000020820808003470297308014080204d0845d881e41fdb2001f2080010d5b2e1c803c0800af3014dfc800c2fb7c4000285841800100800f172b6b78800e080228700121480060800685008660804808000ad080010f07cf91004c0918f13000048814403dd70002408029650a96f8802c869450009ca47908000c080021d044200803408003df64cb7880b0082298002403ce5003fc01c41800b408012df000df080720800f071040fc80100800cbb0017f4802c0803167000634803404effc000c08001bb00c444808c08001850310948046080074b02fd908012080002932a924805a08000f106b238804408fd4bf0000108160,
  0x8000592a86e8c02408000e908001eb13d01100660491c4003cb5f824001e080fa990022b080321c7b7c001c0801f67007524849e9953b8000c5106000042080647500381c800e0c39e000a0888ea0006c0800cfb0038b8819a51e92400342951040012080010d065fb880c866b4080018267088009a080012502559c806808003d1003e1480a00800a631eb0948024081186100192c800c0808ff90010a480200edc6400340fd134003044c8ec0012080df73000f788020135878001c0800aed4ec780805a28cd64012208000f102a6e88072115c3c009a080135d00165082483e4da001420812b990011ac805008005a7784f7c80460455d000c208834b500002c823e08020c305ca9080022bc864007e0cbed0004008001c10b0490801e08a0cc00620800de70063d081fc1f08d8003012d1b80002080064703c884800a0d50c0006c,
  0x8007e10693f0800e01afec001208087dd005f50801c01bd38000c480a80000c0809b17001308801a0810df50048dc8024061664011226ebd800200730280018080332b00375880a8087b211000038803008a5d9700002883420f1abc00105a0b7c003608064ab000498807e08231a30001a480e69bbdb002c4894a580010080008908003cb0225a900240801f910aef60804e0866c400b6080038f557378805e08004690326348018833ab400560901b37000040803a08000b30a3a1c80620800251196658807220ae5c0010080011909c0cc800c0800fd90019a480020813e97000248803a08001cf23e5fc808408010210d6dac8078091b74d00002480240b21c40066080015d044058802a080314b003c9c80440801085001f84804804714c00400802443002604800608004cd005e5080440530c8004601a514003c081f04b0002c4802a2614b0004208001e7110d3c8026cad7400004,
  0x8226b70000b0804c20e8d800543fa770004a2a7ce4001009469b300000c81f2261eb8005c08002830063808028080137b03e010801a080042d2ddfac802a0804c0d015b48806a080016704577480a4a3b07c012a0803dcf0255a880540812ec5000b10800e137fd4004846bfa4008a029ab0011815d02002940804c57000858801a08035ef0330d48058080501d000c248030080226700fa1480140a84e40070085314000208016c30076588006080d9a5001edc806648ee7000480803139000ac0807e0288d400d61bdab8000875092800422bf0c4000408000c12d35048062080043f02a6988064080004f06d29081ce0802e2d00f53483fc086bbc010201e618002a081268b001074807a080013707ff90804e0806c77003ddc828055b4ec0008284f9c00300aca8c001608000830ab1f8801417ce10001e08001b71043d4809405b2b4001e,
  0xb7dfe00050080755f002e4080a20b8a44000a16a988000c438630006c5e6a58033c08019fd00708080f88a3fd0000658094c00c4080002b08001c90be80d01560f95d0002008002a5018a3080289e7540004a04776401d808b676100003c804a08000b5053758801c080622701e330808c080a24d00036880580800305059718802001d0f8000a13a5bc005c080082700ba4480f4bef4dc001808016eb0f2e74804408009f50ce234829e08039a10087008080080031302ae00810874f87000a808027770055a0828c080149f21de48804e080365901af7c803c3c747c000e01b1d800460808ddf00798c80080812eb300130c800c08039af01af5c80042043e4004208007790493c88072108e0400b608006cd019bb88198080474b0003b880c00627c80058028a58003c08017ff10f890801808001f761a34080bc0800dff0dc898816608006b90696e481e208000df0529188054,
  0x7a1f0002a050124016421b34401ba08314a500012082cc0818587001ac8805a0c24cd300000480780bb874002818ede40024080260b00129c809c08003370059c4804a0804d3300ac40803c1ce8f800a8149968006c24c7a0006c7aeb88002808001d301543880060a59fc003c0802635002e44801402cdec007606db60000808017410041f0808208002a100bf7c80c839245c00220800511285018801801b768006005ede8001a082b7c034008006a1003f9c80ec080016108001990104e5002a0803a03060068809a047f1c006004fac401da02430001c8080008b3cb4f0812c081b713000618806808005170061e88054080cabb000920800603d12c002208002d7080058100b3710020080792b004d3080340800d8512814880020ac7d40036073828000c07ac60000a0800d81002db480201c303c003a1addf800320803e65003214800a,
  0x82e57f0000e8801013b4c8002a85d70c000e08004c10383f8801c0804801001ad08014080914f0015f8801e08002415e894c800c08002931d4bcc8012080029500b7d0803c080b449001f888100032b9800a2293f4c027e14c7080066080051b00535c8054080244d00174480045fdb1c002a7c80a8001408000c7450c40801e080962f000dac802a0a123000d80850341000080806a08006538b11e4806c0817a35001f148032bcda100064106ae8004e08022bd081b64835c0811fcf00015480220803d790062d0844609a0fcf00001c800a080079d3d569080500801369237c70800a0ace9c00361aebf000060807ba10005c4801a4e0950004c080cfcd002c8880fc080044f251880803c0c14e8006008070f9004098802a080c8e300012c800208478f3000070806c08040f90070588018080300d00092880900801085002ca8803c0226d0000c10000298a69988016080bc03000684803cdb38ac00d2,
  0x8131dd000180815608744dd00003c823008071db00413c80280800f5309a68c802002864c004805a92c003a2db160004409f448013e08001cd008c848270080156700335c82fa024368009008622db0000888004772320001208185f5000744801808355f30005ac80ae05bfb0002c7079d8002e08001bbcd15748048080006708002690382d5000808025cd0046c4805e3d84e002960296ec003c01ee14000606d5b000186c7f40000408081310003a8802a2da01400300f503400240802ba9000dec800663e9d000445800d800706f23b8055e08904c02220f46c8001e080025f03d824801ea9ddf0001408005d5003098802278fe64003008001af1a76e480140800ffb319c0480c60802965004f10805a080238f09bf14801602f310001a692ee4000c24700c00120802b3f05af80800608019fd0009ac80120870601000070803c,
  0x80125300cc28803c08023e303fc40803008045550164e0805221e1e4003e04dd400024080047f05a028806435f9d000200801633000ef0801208016f70405c4805a0a3d680028281dd8005a080136d00210c80202a2354004c091246500002480ae080068500c1e080fc08079d50038e88056080219505826480ac0800fd300516c80d4080112d1e16048004080020b08b824809608006177e8f58802a081b4af00047480260800a5770434880360802f0b00aeac805a082c03f00005880d008044ab0462a880fc083a63f0005d080ec08048ef00ec38814e220aac00480597fc003254086801180801843001968801e08038350497c4819a080082125e7d88060080011b0800727012ef90004025ce0000e26c15c009c085aa3100009481f0093f3a500003c813a08007c3003118800a08068c5002cf4804a0803bc3002050801008013ff12f2d08038080003508004430d480100400800bcb001f808054080021d080026900d159002a080002908000a309494500c608000fb0c3f18803c,
  0x80103d01738880060800125019ee4803207c288006a0810ba9000264802408005ab0049d4803e0802a1303ad208024080c311004e888022682764000cb9829c001a0e7568004e051014005a0800eef001c2880601a855800b21cde44008c08001bb010ec480840806791003d34843e503cc8006cc0b8a00036d2abac0064082968700033c805c0f56e4005a080046302ffc080f608004937fd9ec801827b204000a0803bd70115b08060082d32b0002d0803e0b6e24008403e74400d2081ed850000888036464f84007c03a5b4006008111170037bc805a08029a103e3d08018029b20000c428bf8001208002bd00621c801e02383800420800c31009c3c80c255f6a0002e2c340c00425397c00018b99190000601d3c400e608031d503a948811808004194f2228831e0eebe402246e4f74005a08077ad017e30800c,
  0x8016150fab1880a20f1d64003e05f228003c08005ad7d04d0803c050b58001299a65400c402ef8c000e08105250007f08030d31350003a08660a700006c801e08030d7001f208060080008b080010f06552100307419c0002608017b9055154800c034a54004e080016f0ee0c08030110b60000c080de410040d88036039c1c013681c33001d0087054f0000d0858808007cf0025c081680812323000110803c0800d2b00f968801c0c75c0003c08011690103988030080201d0019c8801e0800223008304802608177610000e0801e33649400360849f4f000038801c0806e750069008002a10a1400280a4b2c00020d2c3800040800293005e20807e0819aef0003e480ae08003ad015d98807e0802b99001f14807e080008908000c1367b3100300802d7108127080de080007f3cc4a480260810001000238809008000fb080025f0a4b8902b00802ea300a938825a082376b00103c80a66109f80264080006708000e9060ae100fc,
  0x80148d1dad2c801a080041b004f8880a001c4580048055e4800120b75ac000208012d10c1870804c0809d550010988018079fc80084084fc0003822a8d0018a080d03300078c80c608004c7b7c99080022823a4004c080001712e904805008008bd05c7ec80540800b23006c7c82ac080c55100457c8048080e22b0001cc83c0151bac003408050c9005ff480120800cf703c7f8809802f7e800100802267035718803c036090000e05f944006a0254a0000c530868003e08026650017b4806a08f906b000018800e08040f700a20480c40be3bc003e08003ad005078804819ac1800160801105041a9c80060adbb0007a0801237002434800c082d2c0094080008908000b5073fd5002a16ccf800080800595004b0881600832ee100085880ec0811eff001ea0800c08028db0006f8807e034b1400220800779049ab8835408005ab01ab20809008096fd000600822808000616d8b7081a4,
  0x803307002810800c79ec880018155eb8001e6358b40028080d2b3001c8c805608002096c94f0801c9b90e8000208005e700f7dc800a0800f5901e8408018019e30005a2fd504002009c0a40028082e45900074480480811cf5003b04800c080019902e8548056083799100020880040800359063630801213e42c00bc0807621001b1c80582ce7c400240800d01214494802402c754007226d3900054021c18002008030d1054128801e08005c902777c8030086be9900007480246dbdb400d0088045500002487100800f2902112480a208044a1000ee0800a0a2654005608177b500116080160827e5900021c8030080062b0038dc803e07e518000a074cac002abf5a7000301ca7f0009008023c902055080bc234f0800243a3610002e083062300039c8056080293f015ba88016083d1930000cc80140d895c0046080033d00a1e8801a4563ec004c,
  0x8081190042a0806a080005908002cf0dc975005c0800313010d84802808f604003c0802e930043d480200232cc0006573c800036236e240018080def1006e8480a02239d4008c9c009400640801da5005c648048082021b000bf480c024c60c005c0811333000d9c810020000057e2c4cc11c0aa3a4006c0d59dc0082080003d2428c881f4c614000118085b549000150806e08019b11f9bdc804601f48800060233dc033608004bd2df690808408010f1017a78801a041734000c08030950051f480362bcbd000184000002d263a0c0180800f4d44b7f081020814e8b0004c48046434040002c080064d0086188054246dc00022788f040078080040f0a40ac8012334578005a08048cd000ce480728fa8100314080010d0684388066081a0ad002344855608000df08000e36b20b1004816dd60006608008330034ec80080800bc301849c800a0800fb31c7a3080120800161086a24803e,
  0xfbd38003408000a7080022305667100500814b850000d08010081075d0005d0800c02140800180800269027d68801ec06a740044041b3c01a4080550701d5e4840c0807d3b001f5c8254080668900050c80dc9628a4004a0800107080010d0697910024080046908006df006b69000a0801edd133a4c800608000fb08002d701bcd9003ca6b5d0008c03a318002a080014b019f24800c080063d008dbc8036081154f00040080161a511c003e0b5e880058080a543004d5880320800151012494800abd6690001e08103db00102c80121faeb0001e081bf4000c06ab6c00180f1fbc0060237bac00020800115ceb35881a2030f0c00541506b406e60800bcf00d9d0806401d5380026080178d0045bc801840a7c400120800c0b010ce880b8080029300ac38803c08002394dd480800e075d34000a080026b37a43080e00800335007430801c080b5ed001ab8802c08001b100cb008022080491900596480ce,
  0x29abc00a008069430058a48026080137b008a5080e4080037138fc48822608000df1a99c4830c08175d500030c81ee0276e8006a080024b0064148012080427d002f7080061f9d1c0008080015177eb64808a0a1ea000901b4940004e14947c00661fb48800b804108800ae08002a1cd9a64801406e054002408cee3f0000348022080254f024ee8801a080ae4d0020fc8052080010151d38080120a90a40018084811300005480e60807c8100b3e0802e0800eed005f9480f2080004f067160801c02ecc8002c71851001c8080011900e50084b0a73da001e60801bef0395a480b208002ef0183908030080092f002670805087f9b000288336a000786c5070004e08019db00135c801a080183b0044e0800604946c0030080062f76a17c801008196b7000cfc8054035484001a0832653000068802e04d6ac000c05d6b40014080048100d1d480645692d4009e,
  0x8001d30d0114848a08002b3005598802c08000bf16dc0080180805209001790806c0802395000898808aad63b4016808000d308001b107882d000c080120d148dcc80120ae0b8009c08005f33648a08096079afc00300802e9d00c1cc80280800fe900240c803001f734006c11f1b400240805855000444801e08000c5217cc8803c6bac9000180800c075b51e0800c0800d4f0a9998800263055c006a0804a1d002970802a08aa33500003c803c08006654ccee481340806da50022ac8568080195b0055ec81dc30043c00043eab940020713c2400040803c1f000e6480240800f7f4ca0ac800608006551a33d080122bb174000203f278006c0803e33000790804808000671e6b80806408005d552f4b8804e08000a318c96c8054164a3c003217f1700028084bdc10000c0800c4b2b3800620829b0f00055c80820815113002e20800608007c9001e0c800e8fc9f800a2080062b002dac800608007eb057d288126,
  0x800191554a9080627f86f400f048ec0c014408802b700002c806a100001789c970803684c5640044084444300007c801223e26800540800047165a10805e0808003000eac802008028d50b1904805e162af8008050f6d8004c062400005c08000fb10b69884500330580012080417b0005cc801e0800257014be8801c0384f0001808005275332e0803610f3140024cda3dc0026080009d031ee0801c080017b00d548803620eb9c003c07fa7c00aa080095f3ade30821608f0e4500004c80a00964c6500000c801e080041b84a0688006ad48ac0006080096b04a5b0800229c774001c0800aab005a3c80181800017378c248008080556700137c80420801051001030804c080518900efb880d208018850071c480bac0e400014c42dc58003c09f910007082c7d000120805c89000d74808466153c00120800503056dc08020201680001c08006a308a2e8806e,
  0x80023900d930800a26fa0c0008080021d023554802408011ab09deac800a0804121002130815e01f2ec010218e45000fa3035c400bc08137fb00062c81da08001fd009910800a343eb40128080de3b00265c800a08000e51c3518802c0804789022ac0806c0801ead00d498804c08062a5014f1080420cb45400120800679021be880480800871001d5880560817edb00015481c00800dd34b6b648132ba517800ec07f85000cc022408004c23a000000e2501b40010019794004410853c022608024fb0406b0801a07dad4000a08015290c39a88038080006508002ab040769000a0800cbb00c8dc80a41951dc003c493394001c0255240056024080004c08005d10052988108080425500577883f8569f0800ee0abb1e500000c8008080a099000d848022080ada1001908803c0800097080055703774100540800d854cc2188038080169700909880640809e47000ae0800e29d274009a,
  0x800e3506711881d208013af24c7ec800e08930a70000f8805432dec0001e087b8c00a2080076d4c214081200801d8900c280828208003a1004f1c804608005b3005970801e126bf400600800595006054803e080040900a4a8803c08008dd8c150080b40787280030080b33f000f28807c0803cd1018cc0802408004b155b108805a08007137c536c800c080464300f90c80307f1afc005c091018500001c81ae0802b7b0bfc888134080457f000410801808db600076160e6c003c08501400de080002939ab0080300802f29005d60802a02fde400ba45cb58003c080307900762080e607ce5c0052070b9003a81d5da0000e08158690024ac800c883ba4005a0811129000e08804e033f5c0058080014b080027703a7dd00080ff3dc007e05cf60003a027a44006003417c005410a64c008c0800ffd3aa654807e08005d100d5d08046a6608c02dc08000d30d4ea4815e,
  0x8007610070e080c884c19000540801421001528828008002770cfd3884d0026c9800300b4fd2100000880285bc8480006080458f00669c802a1016e8007201b12c0014080919900e624800a40702800624a58ac0030200000d4498dc803c18453400ee552d2000c002ac60018008000710800083037861000670902c00027591f0000c0809ce900eed880180800959a9836880a62dc2940056cb2c30018a1000013ad20a4840e04de2000020802f75005b848090080e8db0042dc800a08acebf0000188020083442f0000c88040019ea8002c080071304f5508006080575f002984801c080026504fa7c804e0804be5036e7080306ab15000ae6e8e240008083932f00006480120800ae5001640806608016af035854802808007ed003a5c8002cbc920003440def80050089488009c032960009632a2e4004e0a0a48005e081cfdf0002f4801a,
  0x804c2100036c807a0803379014df88222080128f000c4480dc0800ce3143c64800c0800c73022bcc8024080044300b214801808005fb0bfafc803036f3e40008080008b080011902482d00643f71ac003c0801bd900714c80ce0828c370003b0806414545800320800989173b4c80e40800821054d9c803c08008ef366f74804c0815dfd000a5c801e3c34b0003608001cd08004190083dd015e0801a7b000b48812c6ac370013e080045d0090ec803408000ad02dda48006080018d257dc080480aa730003208004b1034c9c810e080b98300019082be2c758400c0085790d00028480820749d000ea080411100cfb4801e01a460001a521734002808013871f0014800ec98f000040058c80009608001b700b2bc80de080d4c5003a68800e01adbc002808000670befbc8072a8dd280224080166d001400801e08cf14004e0800cb92f0c688004080146b021360804808000e977d450800608016330070bc80080801f39005734800a,
  0x856cb90000a880121f419c0024230e140054aaa89400240803a87003c6c8014041404004008003c70b484c800808013df005fb4800a0803a4b000b4080c608004450452dc800208020ff001810803a8833a4001e08000f110d2808048028f50000c1f8978001a12bd8c0018059be4008a08001850bdce0807008004a9b87e8083c208114a7003b8c810e083fe6b0001a0813c08235cf000078801408009e3001f40800a082e0a30000b4801808028510c891c80180800dab7ad4a480025d1c18004608011a703edb4803c021f84023a08011390c7bf08012082cb3100011480020800fd30cd5c8801c080501d008fd08014b14e38015008001f70074488060080092f0aec68805a0723bc0028080012510ae8c82305c671400522db4600006080109d0056dc800e198658001009753c3000018801808043c701d6e8802401a760005c021cc8015608022e5063dc48198080c5a100042480e8,
  0x1327c8005c08070f90003b080a89feec0002e0b2464001843596c000808c9bc900001480544e6c5c006c3da6ec001212d180005a0802c0f01ca8482f8af664403b68c69f0006612449c001e2332b800100802903000828801a086457f0000bc807e080134f00179880160466ec000c081fe61000e9480ba08019ab0041a080660af5fc001e0801f39020808800c08006d92bc5c080366c123c0002271190001664f74c00380801655003fdc807c0269c400da07f6e8007c08025730041d0804e080175d0049bc80505bb4ac000ac474c00048249810004e0801ae3011e8c801a08008ad2561208024080035501dde8802408005b331259080d00800e8f0659d080240800e0902083881dc0804ec10192d0804808024cd0058a08858158810000408002e301633880320eedb4005808059e9003f0c802c080018d06800c8006019a500004,
  0x8012530034bc805408011e70db12c80506ee2ac00cc0800a67003db480180800be9437134801e0801625001190800a08000c1b86b9c800608056ad001470802a8c56a4000e01db60002e0c9d74010e08001d30f1c98801208007bb00c6248018035ea400f8084df9b000064808208000f13e166080800801b59001a208010080503f002040801408002c505037881a4080977f005dd0801008001f7051810868408033cb07ac2880900800a7f44938880020f6dfc00400800377006b4c801e1298580042031fd4005a0805197001e90800808001df008800800604258400400adeec000804b0dc005408a84a900002c800a08002bd009078803c08023f3006c3080060822085000bf4800808030d1007f84804c03624c003c2d94140044074aec00060801ec5000890807e0cb9133000004801233071000589245a000480804c15002eb080020bdd540054081ac5d000574809c35821400b2,
  0x800239009194800608081c70003a0802e0393b4000805d8fc00340800af106534c803e0852ba9000250806c08003e50800841004ee9000c080fa070010a08006081a23f001e1c80165e5fd80036080614b0038948006080040f60d83080620b3b3400160800c890d76408062080090701e134819c0802309031ca48026080838f0006588232080037132efec819408001c108002e3011ee5003a0801ad502ac48805c710b40004e080267b001afc819c097f44300000c803826f4bc00300800fb500352c805e08143c90008a0801a0812a2d00043c809c0308b400ba080022d00e600804e080164f0c73c480160806a6700052880260813e8b00028480345e5f24005a66cab0001208090b9006ccc80420803c71001bd8803c08017f30275d0808a080dc7b006dd4805a080069d02b93880240800acf77f520814c0800581006a188004080033504e600869e080fc61000814801008001a304a88c80380804b31000c4480220801867001f508044037b28004208085e10002fc8034,
  0x57e010004408006b94b4028808208016c32aa05c825e09f5280020080230301f3d8848a080028d06438c80200282ec004e080100f21cb488016027a2c000e0802b7b000c10811e08072cd00165c808c08127d30002cc800416536c003242d370003c080388f001e68805e0501b4000809a3eb5000014804036df14003008009770037d480080815503001964803c5e02a4001e080233504e638800ca62a3000ba08011450013f4800608030d7006e9080281d5200001e082988b00009c803c84fa14007e08000950b5ef0823401ba3803c00801583004f6882b211ef44001408017a5000fac803a08004fd0f3e288008080008908008db019d49003c4fc9a000482be5f000fc1e48e800100800059bb7448806202f9240034436ee400660821ca3000fc0802a0800bc30417b4803615c180002a034bfc005a0802975000e88800e0803c1f0358fc80060324b00012,
  0x806697000f54805a08002f9024fc0803253fb54023e08008c30346e0809601ae2c044608006df01ecc880340c26400006082a0e300021c801e08000ef1c0bd88032080040702b714801e036a8800186aeef8006a53a4bc01e2080403f00367080588fe62000440800049080040907a7590046b5b3fc002c0801e17001454800c21c55400280952deb0000248008083907700004c805208045a30464b88072083bf1700008481323598b001bc3d3548000e01cec4008a080061103ea0880ae080095949c48c801cb31e34004408000ef08001b10694c5013601b4e0033607e8340038080031d446c14801e08012df0f2348801e08003c002a4092c8003681c13c00ba0acf58003408020ed0097b081ca0801d53023d348028a2a65c002c2805040022081c393001230800e06a354002406bda4002e4e8af000260802813027f648066080132704c2f88064,
  0x827c49000870802c48534800302718680016082388b00009c80260809c650001c0800608010bb16fc94806008001bb0b7cf4807e0e9f48005203b8a40024093b940024081767d00093c8014080a43b000164800603787000480805bfd001a80809c0b6398000a080483d033ccc80c808000e3080035f0411d5000a080114733fb108020080b07d0014f080700d1130003820510007621c9f64000a08055a902b218800e727a6c001e320dd000a0080003b080009d5ace710032080884300028c80523df188003207870c00400bc61c000c44affc005c56fa440150081123700052c800a0800a8506e2208006320d54007e0800ffd037758800e709b74001004950c0002c51d48001c02c6a00008079d500042c658fc00241a94c4003a084c519000210809c08109d50006488030023bc8001245630c003c08e09e700003c8054,
  0x1f210c004e0800089050f00817e09f99c004e08006a30145c8803c08001150924f0800805eee000100818400014d6e4b8001802f438005a4f2014001808020b109708485f805f85c00300805b1f00132c805a026280001a099cd400120800da30321f8800a0f63cc00140800053080010f22a505007e2f0ab000c40800233057768801a080020b02024c804e0800301080062b00cea9002e080d199001ee48078080006503fd8c8254051f0401b005306c0016371a7800300802ce1001a588020299cd8002208037d500ab24801a08005ab01be00800a0800d2d00a2b480120802bcd023088800289b66c00e208000350800095120c0100149e9e18009408000b3035e50800e0808851010f248028080020901bc3c800c01e17400ba08007e10609788044854290000408005030170b880de08016b5010d648546080089b0082e081f208011f5012654806e019a20002808008510078308030,
  0x87863500012480185c4fbc008ad54f300016080033500fa74801a61ec100060214bd0003a080962f009fe480b0055214000408001190c23ac8006239868003621a3d4001a080103d022e28800445186000d2b3c81400060800233080055100d65100560802f83019504806c080072704bdcc804828eb44001e080e329000b60801008350e70003c0803c080121f04abc8822808004eb2f761880fc0327000056076e9401480f2994003608f6cc1000018852e080069d047cc48002058688003a23aef4002c08f051500004c800c080045d080052f00a46d001c0800c952e8cfc8030083acf300003c803008007611e6aec8002080158f031cb8801875dbf80006d2af64000c0817321000d6c807610c18800680df558004e0803d43004c0c8012080b6ed000e3880300c1ca8002ab9c404003cc27d4c001802410c0040dbeab400020802a130d93288066,
  0x824ec90000f0801ecf042c00440800167127d2c805a0801979003118802a08b86bb00001480e8063fcc001ea23b58002a085c2d500027c80240800a67cd887c807a8ab6a8005a0805461008dbc802807701c008a0800c2546b270803208064f1000e74800c1d8324004811480c038a08015050950b0839008033250004f08094080001f267f7881100ea9c8003408000d3080041b02fe8100180801d090c8d908056080037300aafc8006080068300ba68804808001c1080038b014a69007006dae80018091c4d1000018807aa1f9140064080097112663c801209076e1000048800605ee24000e08038e302cc50803c08001b10202b88004080043f05dc908048080349d00fa208042c401940054036dec0024080556701593c803c0260ac000c08022db00273c800870f3640034080218500a9d4802008002b3028e34807c080085d0d38b485c0080226301057c8016080006708000e309b88100120800a8503a674803016f6bc0014,
  0xa3f5b5000008816e08006fb11f83482040800b110829fc833008001a504397c800a7600200072270da4002c5279b401ba080002b0800053086b51000e08303f5000074802e6203b80050080a74500bd88800a146d24005408045d901fa34804e08002c505b8c080481776f0002c03e03800340df890002a112ddc008a08000ef028ed8801212a7ac001894dae40062080172700fd7080f048dcd0003a331c8c001a08008710171088046022a34004a28c748003608025d900192480243e237c00165d6df800a2080775f0178d4801e0809073008fb880962646b4006c04f9d400ae080085f003e28812008042d303cdf8841640370c01901eaa04003c161c7c002c22eacc00424fd5b8000c05857000a008000e902fc1080080805b0100cec08042473e4c000608074b90012708030080101f4dc350800a78093c0066,
  0x8004550b8e5480060802a6b001230804a10000b501505c805a0b58505000008802e1ed01400120800167009dc880080830eb30001188022082b95100009c8006b851c800120803aa505e2248002159500009608003ad027d1c803c080035f07984c80be0811bc7001c20811601b4dc03ca0800b15001ce080e69db7fc0066096f87f000028801e0801ee3001874801c2b30ec004816a10c004808070f9003e4c81041bd444001c080010d4c28f48012024ab0001408005d11cd7c881c61888ec000208002a12794488060080015d5c85c8804e03964c0006075430007655cbcc003e080876b0005188208082c7b90001c881be01da4c00180546d400120805cbf0003c880581f28b8002a08012c1048204803808000df01619c801063e22c001828dc1c016e166998000601b24c002a021f180050080bf8700116880820800ddb03fce48012080015b47e32080d4,
  0x6d68f800341c8060001808039e500201080b008004bd0039508018080df870002e080402ab2e00050080004736da00800a115674001e0822d5100045080325bea4c004e0801fd302b9d080540800d3d00210882440bd780002608003731aead4800c080094300269c801c10d3f40128080f8b700373483c6a7d968002808003555247a880380801ad50853b88034074820009c0802ff9004548800608019c702ddec80260eb7500070a0ac700014080146f002f48800a08003cb005dcc8024080026508002ef02252500320b90780022080169f00b79c804e0816735001e188024080002b063c60803608000fb16a784801408003a9012ba480dc4d1204020a0808a8500030082ac08006d34d36e882360813b1f003a94810806c43c018a070518001a02a9d400180fe6d400120800097086c9080a0081666d002fd080200824997000d90800608076850042c48084080007f080046305341d005a1c98280076,
  0xa2210000e362c2c004e0835191000098802808021e905572880780801c19043cf880060800d21028f2c812208038d500042880105271d8010a08010933bd97c81860581d80048366b3800de85040c046008006850090b4810e08000b35badc0804208037f7042f54802608206ff00053080344c2d68004a10ed940076522e88009c9d9830000c08aed010000788018080308500cb58800631bd5c000e0801381089ea0804e080d523000304801626e398006c08003470b6dc0804e024f5400080800fd9269ec4803462d41400260802ac504ca6080ac5adcc801a4080024b08002d70120c100800801ddb045bc08048355b10000c0aa128001e08775cd00002c80780278fc002a0306c801fc08020e3000ea0846a042de4001ec5b970002e1a93dc0002044570004008006f70084908056083f57d0003348040080040f00705c80921108a0000c,
  0x8026d5001e4481200803af3039efc813e2c26a800040eb2c000065384dc004e08002a10079c880901800011705588802608cb0a5000014805801f704002a0802f4500dbd8802c02e6f00046323ea400125cffa0002a0921540024b1eff400200842bc003a080007108000b522ba51005008016f7006d10803c02b0e8001c0282000078080118308e7d0803608018df00daf4802a2b023000066e4114008408000832e905c800808037df01147c80223a57f8003202bd9c00c61f89c80094737c10028e034f74004a045820004c4e517806000ca87800020a26bc0048239fb4004008079f3000ad4806e080181d000aa880065057740030080059f3a6cdc801037a40c0002cb61c80018080c27d0001d8802201fc8c00c004115400541b4c74001a08003297d5ca88058080013736bf88800c,
  0x37c974002608001b1108cb88036bb08ac010cc5721c00f64fc0080018283ba80002087549900002c8102228f50000a6888cc00240802d6100eb44801a080735b000b008030080083f0024a080280833de5000210805c0800e5d011fd8812c0801d3502bc40810ebb366400040806caf0009e4809c97fc4400068f158800480336780026227194005e08036e90042c0803853b5b0034801b1c002ac11ab3801b6c83ce4003c51c604001031737c0054714b1c0006080037701d1308032080cc6100012480280806e75001584800c08001b10c4a0480780866b8700012c80a8050a6c0032080071f037c4080287a9910001808031210053408030077a60001e0801d410074f480665a3648002a0801ce107e1148038080d021001ff4803425437c002613b6e000b24afe74000c080074b00783c802a0800bb9092df08386,
  0x65941800660800f6b004d64809e101650007e080051b05f1c480662ff288020811005800cc97e2a0004402d098000c0804465003bc0802408001a50b07e880300805f7b007088805410a890008808010f30011a081d008004e10047c08148080007f07f53080140800dd5010748801c08001f39431108020976030003602cf5c004202d46000223d790400f001d034006c0802b6d0010bc80600800fb503a3bc802c085a7810001348066067f400024a53098003a08006070030e4802c080739f01bb8c807e08003df09a670800a0a1336d00000c80020800935006a18809003cf58004c080002b08001d30fee21020608076f10024bc8046142098001e08016c300534c80ba465138003608560ff00005481be08001af20005081aa1ba6fc02c40973adf00002c805205d57000140801db308f9088016080496900a28480300801af300146480120805243000e5880680548d80082,
  0x62cd30019a08515c007201cb58001808002930148b882b803357804380804c2d0191d8802a02e964001c0489e4003808011e7010b34802e0805e73000870800216ce7c002e0800329009270802a0381e4006c01f86c000c0807bb30166d480321005680016080004f07edbc8038020804000c09eda4002208008f500381080bc6f85e800ee080002f080008905be3d006616a61000b401f1e802f001e3380012080420500c93480520803d21002be080500800c7300304081668c3e1403c60800dc7427488803c080221b032a30805c08004430d2488801e080189b086e34800cb68e1c001604a688001a08002c500cf1c807207e5600004080083f011f288032080041b01c504806608113db00011880282ed808001e080010711a7ec80720499680036094e840114081000f0028ec800e2809480018080042701a188802408005150051d0807c,
  0x1fc2401b43f92f400080cf53c009c08009fd01a104804808001a34446d4801808a938700001c80100800b470029f4800e5069c00004080020b08004a3020119005a080061f008d3c80720ef0a0005608feb40066084a5800160801dd7006c9c8020080d39700122c80360803c1f000610802a080ab4d0073b48082020d780120071fb8019a08002ef18fb548040080336b050f4c801a19f1f00042081bfd30004fc804c083e7a30005dc806e2d6b0801600aeeb8019a080f41300061482bc08061c701308c813208006bbb692c8806606aaf4001e1000049171d8080620822ed700074c802a24ac480004084a729000120801e083476b000354800608004eb093eb880840802921003ff080623ee1e4001208061f1002b8880b414c0c0000c7065980004033060000e06688400720801639003860802808064210042f08080a3327000b408773e300011880360ba41830000048136,
  0x8016390060b4801a0ce770005a1ee81c003c08005abbbed24802208066d1002fa0800e080173300ae1c801808693e50000ac80de946a7800960801d4100632c80c608001c900bf2085b64ef3b4002408003f1024d7480122fe8480020080017b080026906ab090040080446f006af8803808000e90800185042839003a080017506a3bc802c082494d00010c8034080031d004a7c804a30dcd00024080215f00339880225a88bc002a080d597001590802c0808df5008fd8806008004459a4e58800a02d384002a04749000300786900044114c680036c92a44004e073a000022080042d6c17348114080214003c080ba790008ac801e080c311009f60802c160018004013bb28005608025cf036e248058028af402d808003cb0242d4841408001e7060224801e0652d80054153c1000240800d8703aa0880460801c55000d2c801e133aa0007e0c7ac4003608005f30035888086,
  0x49d580018080076d70c848802029939800cc01cd20001c16702800b401da00012e1e4c840024081e97300008c8012080122b002f38809c0800239027a008120080017508005db015c41020408040eb01d888831c17da8000141eafb800100802e790082c8801e43c0ec008a0bfb38000201ef8c01a88f6724000608006fb0061f880083890a80024083f92f0000b080282542e00036080004308001073ae5ad000e0804555004ef8801c0800fa1392a608012080051706927c80d40802c9f0957f480300800be93f9f2c805435172400460df14001b831a630013c08009c7b2774883e45b9290006cbc7cd80006d2bc1c000221eeb8005e080036db9d72c806e3965f0003a0803acd00098481680d13f400f607e4200056214ff400240b831c000a57c5880072080401b00a4ac8038080050903099480361930a8000a,
  0x63b9400de02b54802d008000650800509025b4901d019019800220858b7300015c80020800139052c10803608014750089a48012109e40003c08076b5000358800a080063d0047348006080033763a008807a0841ddf00044c808e430e4803361d769c001a080003d045b788072081a0830007548012d81d3000100801eef008d30801807e4e000426deb7c0020a7330c002a08456970000b88010084c5b5000048802a080010d03096c8072080769f0016b082ba080458f00039480f01d5ffc00300801f510c3e7481ba084bb8001a0851aab0002b4802a098f800028082fb0d0008708002134adc00886e4f6c0056080002f08002e31277f101081800007c559a081e6872b3c00ea080050300a340802eab22d4002417819400780919ec001e0800265006270803c0804fd9000528805408103c3000ab080ae080030100cd5c816208005950664b0801222a93400081ff9e4006a,
  0x36684008c0805053000364801008d77400320800dd5076100830c3c70e802ee0294f4001808004d501b58c803a0c0738000c0c2910005008006790024b080340814f15000a08806201ab84007808021fb00089c808e0800529002f28803008002590c0438802408054eb007290804a54340c001608001e7028dd081ee082a7f30007fc802ac544a0005208049df00033c80de08000ef114a8080180800bcf001bf0808c040ef8000c5684200046080083302cb148096080051508005d5003e5900b40800161144600832003dcc000de08008e923e00480a0b1d4f400060800943015ee880566655c4009408001f702d054813402e75c0018062224003c08169cf0003bc813e0307b80138081ec590010e8804008030d10022c880420a0544d00000c806c09e195b00000c802a0800f170509588024181f5000b4080bbf9000528808c08003a906fd1080580802f51030240802c080467f014188806a,
  0x80750701a37483040301d4004421c8d4005a080035f45819880b40634c000220802add005c04802608005ab07c030804208024a10028048004080496300240c800c6ae9fc000e0e041000280802bf9000a20803805b790004008000f10800161020311002c0807d5300d61880100803d6f0015a8801a083426d0004e480100800293075684805a01e4b000b608336370007cc804c20661c007408da11d00002c808a080254f00b830812c26dda8002e0407c4054202250800460805471012d44800808006830a75ac8078027dc4006408016e500129c8038080052713d96c802e0809635000288807e0802c57005c1c80120e7858003e248ca4007254ed88004c08052ff000b408018c7acd000241450c8016222e60c00fe01c9480178080016106235880180800c0b0974e8802aa156bc000e080179f1e8588806c080021d1173a080103b5f8000141313a8005e,
  0x80110b0076d4807808012d10311dc800e33ddb000060367040070081543f000e7c806c0824a4b000384801e08003130ae6f080360821f730001748012080148d0eaa80804408027b3008ea880967e09140018916ef4003008014a109ffdc823a6373280460080020908004c701a329000cd4e6b0003008000a704ce30802008003c702c050805479bd48000a08d49d70000248056119218001008018d10abc488036120fb40006031bf00018081f66d000ae080300800139b6d240802a69ff8400321486b80024031c40001e0800445006e3c801c0922140054080346d011ba4801e01ec180008080103d011f08801e0800c9500b504808408024790134b4801c080008b080010f049765004e2e92c000540802d1f000738803e080fe270001b480c405795400080802dc70008a4802814cc040084180000508000676f47f5013a0c4d78047206f954008a0803f9100fb408030218460007a,
  0x96aa280084080011908001bb0b4e41003c0803b9f0186a8804e0850a2f0001a48108080160900528c801e085d5170002a0803c02efc80008080658f013258805856920801620801a1100d2cc820c01ebe402c8084b30100003c809e08015cd07ce8080182bb490001608998b100006c8026d8035800282fad08029a08009f700282c80e60802d07008a2880060816a0b000db4805408010250022dc8010080001f08000c54b2cad004408007c3006b2c806c08000957372c480040801f67007be48038080aed10001f4801c0800101191304801a1c82f0000401d02800420893dc9000024805008064c7003db4805a0804c8d00259080242bc078016008000e5127ae881680802c2f0023b8807e08000c701bc3c82340800427010c148048090bc4001a903ad000180800083075a6080123d99cc0030091b7c0054080121d3bfffc801208003730caf708348363e8000120804bbb0038548036029c3000244198a80046,
  0x8001f305e218800c085ecd9000030801e080281f00621c80120800e59002850805a08013af01f02c800208035dd000718801e080f35b00262c801c9512940012080112d0089a08002083e3a700053c802a08017e90b80b8802e080074f0370d4805cd6dfbc003a035dc0001818bfd0000c44da38001202043c001e0cdba8007a080094f004f3c81120806ffd013e008048080009db658f080b608ee1c004808002f900533c801008000256ea0b480b608002834b5858806a0300e4004208001610290d0802628b8cc00780804159002df484560808a0b00edc8810e10e32c0060080a9a300040481b00800cf71c08a48034cbcc4c002a434f700086726f7c00640800ffb000f84807808000954ba3a4802c179ccc00120800af10223d0801c0800b0343ac28801a080051714f23c803a0d7df000240404580006084388f000144807808023dd00aaf4801a08009ef0030988004053a900024,
  0x4004f00084cc8968004e1eb1340246080238f00e1a08072080025708005b30083850006c0b11000580800191013200802075ecc000400b4cc0008a08001e70171b480c68c6d600062080021d047e8480066556f00094080654b0139088066096bd9700000c800808003ad006b7480a00a2804001e2e6290002408001d304a9b880921ad49c01c60817edb000318802a02d744003c080f65b00012c822a01d608012a7f8cb4013e22cab8006208045af002dac802208363c5000120812803ffd0003408005db6f30d880200823afd000388801008008c3012f7880780f5658003e080038b5e937c801c08000e908000f141a6fd0006080b53f004c388024264990006808012cd0b9f80801c0800cf70c5808801208001d3107994806c08009250046a48060083c7b10001bc800e08002650359508006080354101370c807e17883805047bb12002d60800f7f02d3ac821c080011501ec94800a,
  0x800241080028300c419004008006b9136e78800ed282840018061edc002a0883e15000068802e0800053080015b6dade5006c085a89500006c8020080e57500085c8078080025f02c434802207155000500801ab1006710803c0803eb900041880a80f12b80070081393f001b188044080006b080035f02d4a101d8080024b01887080f0080092f002eb080741356c8000c080c39d00017080300abe5000181a524000060800f4313063c8070080116f00ae0c80e6a0341800a808049df02bfe88064bbbcf0042e8b6b7c005a080441700d8e08046080081507c34480480ea99c001a55b7d000720841605000344802a02b0a800580802ccb012588800601ad0c00c208009430075e880063fc89c00340810967000924802601d1580006080281b0027ac807c080296500c3cc8042080008b025050803605f364003c080030181d80c803608003350d5a8080560be2ec051605f7f8005808042530011888014,
  0x50298003c0801e71003990828215990c0032101758002808005bf02dfd882f4315e700014100978005408023d50034008012080120d3ca75c801219fca80072080090559aee481000a896c00f2080c8950015b082a41139e800388cdde800040d2e700018081604b0003008032080b053000a0c800a080014b038e38800c0803001003030802c6749d8003c3a8b2000de08013f93716e48052080016f08002090207c1000601c40400208c15cc0022a55670002c10700800240462700030080082103e7508048085ad450002e0803c54b4f8003a0803a870149f480201b70fc00280aac4c0062087d1370000e08066040d3c003a1072e007da03d8b4006c7fc9d4005a0655e00044080c0130001888006080f7eb00030480781629640028080249b002214801a06ad3800c60804e4f001abc8004080bf5f00204c8026,
  0x800137046d748054080a17500021480640803865003b348170033f04030c080016700c29c82620801e490012c08026adea3c007021fd2c0026cbae78000408009a3009540803242c964004208696bb000098802208bb39300009c8048080298701f4ac80245cebe4004807350c00560800aab035e00806008285350001c080d2080024108005db00a0ad009a83f1d800060854bf90000848012021af8005a080032b0074ac800c0801237005f7c8006063060006e01f16c02580800c31017944850408001af29e5ac8010080755f0004ec800c0800c25026e14806e55d678003a080611b01101c800c0902c40014082eebf0000a48066050048000a1b76d4001a080040f14f5f0800409f4f33000018803008afc7500001880260801a5100d4e4805801c704008c0896419000034800a08003b9013fe0804a0a44f400b20801855003228803679290c00060d59300014098dc80070,
  0x47e3000487a9300009a0805cd701dd2480540802e5b0005f4807a2690f0009c080110b4951d8808a79bfa4007e08012230240f880100801a8903ef5880c202a964004608041590105788054080050b004d10803e080150b00125c8040081744f00018c8006139368003608008f914b47c801808020470015b480fec5c770008203789c041a9c2e9801b008001b707c8488036080092bbb2bc48068080156b0ad81c800671ba9000280801ead01c74080c80edeb000480800acf3689e0801e1bf904007220bf00008a06a30c00841b3134007608000c5012b58804e080026b00f4ec803e0801a7d0054a0801c080091d05bf68800eaba934002e081da4d000e1080c82b3360001804ead0003609fe3c00428fa6800006647ef400940800515003b6480c20802c9f000728801209cffc7000014802808000c108004cf039ef500260a4fc800060289640108,
  0x800049080020912698500020800377059d70806c0287a8009408002bd29edd0800e08009850034dc808a080001386470080781a441005fa2c31ac0052080011508001cd0222a9000c08034ff0029a08080080bbf700142080280800ae7374430806008004a900d8f0802a09bc9400120808bf70015a880360813bdf00041481aa080ce1500019880a408003f101355080460802abb003eac80060662580018080512301bf188056080064d0816a4805e0800083034560801a08b33c00069e5ee0000a01e9e4004a196828001688c854000c0e0004001408257b900019c803a825e88000c60c9c0005606ccac01600816fff000bf4808404eccc0066080349700048081ac1c7d08009c02c4d0007208eca3700001c806c0802bcd00dd5482d02fb264000408001c1448a3480680801669283cf48004080013d0800329073ac50012021ed0013a080008308000f11592850058080b37d00131480600ad1b4000e,
  0x800abd18d440800c39c528001e1df3c4000c0800fd901ff74803201c4b00040175830004208336c70008dc8018171a2c00020800b1b95b70880222ef9a4004e080e54b0006d88128237ce802640806c9b00154080ea080011b08003a902ad1d002e84d9b000180807721004da08030080013d015c00800244b8a4006412660c003c08001b7219c3c806201d518001608023c900510c80ce038950030c080013d00d86881ce34046c004c080006b02ed64802c0800a6781f6ac802e0350d000360800761005e14801245c360000c08c9e8001e080095501ab748014affcdc01a2080041b0ee3e0808c44ce8800e4080210d08ea0080220441fc006e080ae670001a0803008004cf076e808040027c00003008005ab3a10a0801208000d31a20d4802a08001a50bd738800c04fd70008c02a598006408002590105308030080024100d410800c08001d3080052701b8890042,
  0x80008b08000a3334d29013408000710800295060f1101480824fbb000960804e10754405785267d4000a660c00000c080062f1413d880089adb5800c01fdb7800ac212d00007808001bb991350802a08003b3004a7c806c0800c31030a2c800208006b906956080065ea164000c080006b0466fc802a08062ff001f8880366e49f400060800a6f1f86d080420800c110369ac805405ee640040d1ef74004208181a90002408008081d00300031080840ef3d800220800a4905baac80540805e310006248014080179b0d88d480f608182c9000a888036083559900005c8666232f3000540802267001e88804e08028bb01820c812408305cb0008f4801a0805ed900253080288ffca0002a080009d08000b58121cd000c080232903669c800e06cd280046bd20ac008408008e94b61448012080141b00fae08018093ca75000030800208b39f300002c80180809f910080148124081389500065480362f8458000608012970051cc801e,
  0xa4c74c001c0800b1500452480980800d030d0514801608001b708002bd016fe100320800d7902b85c801c38f28c0044080017b1c31e4803a321618003208014cb0014d4801008013eb0833ac8018080014b08001610b74d5003c0800b5d02523c800e080044379a8c0805a047e3400b23bdfa800180454c8003808664330000288076046c1400a203eb980066d6a124021e08001fd037d90868a0800d210021dc80dc083643d000084801e089f2410000d8800c114450008088f5500010080201d0396308006080015108002950662c50002080038b006580801c080035507e888800ec20ffc00064b9920005e04c86c005008179290005bc8006d7cff8000a25371c002c0821d97000124804e08002f500ad30800a0837b730001748012161e0800081c69b8001668946c000c0800581bfd0fc8026080134500f2a8805808026c300a5a8802a080022300db2480b60801c55002ed88058080148d0a23788090,
  0x801b9d0b805c8036071a78005408001191b97e08014312cf800c03ba8c8003a08000d31076f4801a1def30019608000e304b11482583a3efc0012080083330a710864a7975240006080c1cd003a90801608003b321242480300433a4001e1fbee80002100002b080008324a5a50004080033b523734802408113330023dc8044080094901863480103f7b24008c08856a30000348010121e0c00360ba0d800120800397006b64802050302400246372ac001e0809bb700a5a0801c0801b7f06229880741f36400004080439300f198802008005293d56f8801e05e13c001208c5480006019d440022b1e7d80006080092545527480860803d9d0014b080b80801741003540882a0285c40030080018d01a414804608000c111b980801e080006b03f69c8068c7ffe4002208077710009f080740a316a1000008802836c708001808000c7037548800656e1ac0044,
  0x805c0500122082e286d2b4008e26f34000020bf3bc000a0800281069f18801203b8bc003e0293a8001c08004bd875cd0803c08000ad119fb8801407265000520afd7c00020801025013c58802e08122e700012c8002204c28005a080095937858c803001985c004008069970011dc80240800061024f54803c0808e75005334804a1825c005d603422c000a0e7c00004808019db139c50800c0800c5b02d2e8801a0800a6f057cdc80041d6ebc000c02391c004e0802be7091ae88032ad8034003a7f4e5000660801a0300141c801206d560003e17bfcc001c0800805023d0c80200ce72c00ac080008b01a3dc8080080030501618c803a036f60002c0804f070018f8800a091824001e0805cdd00e508801a08007c3006dc480640811baf00083480300806fbf00033c8020750fbc0016085831900009080480bbaa00090384fc00006,
  0x80040903aa88808408093c70001e080980801bd91124b080160801bef05f5ec805a258810002415844800200804ce102df3880600800b2d6bc6a8801614f94c0026153730000c17ebe8001e0d8ff4008e080159704d5e082640802ba904267884aab0c3dc001e068688000c287df000440806a6700030880520809af3000b7c803e08001070406a880061781d40006814a50001808001b1096d408006023dec00240800013080005319f745000a080079f006108805c686ea00006080a1a50061848016080c005000618802631e86c005a0ca348006608003df107d04801604815000060594e4001e081726300139880aa295a140064081b1cd0002dc81a60274c0006c0252c800480801307003688800a0801163000f3c80120941a0005c041bb800540801dc50014c0800608009ad0066bc8036b517e80054081631b000b60808808003f100615083f8,
  0x80d1ff000e1c800208001250233688028205e78000e05902c000608088430091708082036ce40078080309100408c804208004a908ad6880ae08006bb00627c81220807271017e4880f0514798005e0802bcd04242c801e08016f901ec60803c08001b1085ed881e2080017f06d2f481ec186aac037027c51c001a51d258000470e3f0003c04a5f8001404f6300006b608fc00520800029490f208002c20a64009c2e7e7c004608000b50358c8801e085c3d10000cc8174080015b00f12c80620494f000060eaf640118080368f00243c805a0275400060080e2c100258080080803571001e70801808001df17bdc0801c08009eb0144d8814c17185002640806217016ac8832825a56801280800c890016e8809a18cf24003208123eb00139080120466540012193538003408007cd45a740800e08024d9000814802e0d8b58000c3591300024,
  0x80006551cd2c81262b5420000e1dbbac0016137838007208000c5018ec480cc08001f7293304804203fbb800380240b800360bb28c005a08017bf07e0988148060b28032608b07c0064080657d00075c802061ae04001608011a5018798805c080110b00b20080180801d5d0034f0807e080177b0056bc802e0800acf0a7b9880080800a21221048803c0807939000e3080405a1e900030cc3210003c0ebc08007a27047c00700805c890007ec80240843fcf0002948020080187f000a9c8006872770002208024af006c3c807e950a30000209a0c4003c15e4c4000c080229f047e9c801e08001eb019160808a08018551521c480e40804e050004dc80783b58f40028080063d6e8f8c837228b36003f208023290031c48184d0c86c00560abc26b00000881000800a130030488054080fc9b000120800e0ee814001831696c004e063ad80016,
  0x806b930092848010080035f00fbf4803e9b3378004e0804021000974808a1629c803cc0807f31000fa0809a0800cb94df7cc800e08227f5000950804010443000f2024ebc0136082388d0009c08050dc29a000060666d40028082134d0008ac800e08000971c002880c6c2ba54000acae198005a0d77fc008a0801499022ec0805a080078d4be484800e08051df02def0804627cffc013a03a330007e0800e271b6cf480120809247007010807683688c00620800e1d0156a08310080316d002e8080d8080061f01d4f080a201b684003e3dba70002a08002930f35cc8018080071f050eac803c04c2ec01da201d60001e39aec4003a0800b6f002fd08008080151100ed2080280800b5100b970805413e9d8034a080015d03a93c8042d281b0003c1c03b8003a0800e571b19d4802048263c005808031c703e49c8018036e4c00320801b7f001b20821a,
  0x8000e30106a0800608013af00a99c861003297c00f8c9403c004608277eb000258803e0733dc000c0800bb9006b848010086405d00003c800e029198008a08004eb0884d4804606d0f8006e0528d400160802f6f003a80803808000431a405080dc034878001e0fb25c002608bb831000070807e01b334001204c61001c0080017b1dd990817408011e7130f088300080125f021f488008080040706b678808808002e70094f880500803d030005d880060325dc00b8080420701436480300287dc0008080445304b2e4808a08007570450f88066113a64003008d483d000034803618feb0000a7d130c015069afec0006100006d0a263080060801c4f00fa1481222436a0000ccdc658002408002813d288080243cb128001208320e90000bc805aab3860004808040910017f0808a97d6240016046e90000e0807057003ed480ca080115f10a220800e,
  0x80ba29000ffc81800a6b3c0020178a4400f6046a78002202a8ac0036080452b000b28800e21662c006406cfb4001208016eb006630802a080035b035d9c80920800e5d0057e8811e081005d001bfc80ec0800907006a7c803a936db0003e0801517004b648030080368b002c2c800a10230000360805cbd000c3c805a02da20007408251db000238800a080045505ea1c8056031b0801801eb6d802dc08072f5007a8080dc97957800a8081a94d000108805a8b38cc00c080a2dc00b63f6c28015c0802755008b6080760a4c94000e08030fd00bd08806a04044c00240860a610001ec80081cfea4003c080019900c784800a080328d05d720803e0805f330019cc801e08032cf0186388046080005908002d7037d1d0018ce3a3c0054080037711a1a480200800c95001d84806a080014b37ce90803e08039a1000844802e0a5a080150080273502cb98804e08031030287f4803e,
  0x7f5a40002e08014590533dc808c01b52c00ba080302300069880640802e070addf0804e049074001a04904000900800bf50021a080ba2eb5d400040865b1f00006c80c65aaa28002a08001150156cc805a2c7a50009608033a105ec44802a01dc700050080c90000a8d987c004402086c0046093c41b00001880fc0801537006570800e2973c400e8080076d0cbd548002080013914f9e0810e080042d00606480ee08d3dbd0000788086107e4c0592080008908001853586f900680800593410cd880121a9254000608945800061bd73c004c0807f33000bf480480ee79400020801cb50c7b80801c0823729000b2880263ffe440040234bc400e0080193300097c806a080b0530037388080080534b014d288010053478002a080021d08002590588cd00360803b710050b8803609129cd000024801408a494b00005c8142080015b03ca5080f8c8830000720800ab5005c7482a4,
  0x810e7f00036c80ba234d9800ce17b7e4003a046188001452b1000076117e34005a0800a939fa1a080bc0801a2f072a488268080018d16432881f20cf7d4000c308b2c0042080016f13be88801e080399500e40c800e41e7c0009008007db0247608204da972800e4d9eb90002408002a500ad788006080034709d264802808011c300165c80262142a0004c0430c8005c08006491f0f9080827ce9e4005c6f65fc020e0800557bc99588042082bbc7000b9481340802287008104800c01c39c0022080448f000450805a0234cc00aa18d208000c085ced5000050804808037f70509c0802a1a75b4018603e6e000300800a2102a2808028080033d004ef0801e080215b003c548030080006d0286a4803c080010f0800139048e7d00f2256c88006c911c2000b2080490300f57c8018a214dc00422095c801740978600302aa567c01ce,
  0x802c690009bc829e08046790004c880320cb59410000048018167aac00283ba00c002a080006102a7e0801a0e02cc002a12b8e80052100001167dbd480500803263000fd480fa08001f7008460804e02204400980199340004085c0890000548002952568007c089e50003819d2a00084080535d00bc188058083848b0000788012072c840006063438001a08003e53fce74800c512d740046080038b01aa60808c09cc580184080021d008ac082280802cef02c5508026080095904c874809002adf4003003d30c017a081928900221082ee0e9804000a08001910e7540806c08042230012d8803e363d3c00d00800577005f7c803c0aad24003e08000ad0800287040e99001e2e63b400360810df50017b0803c3f25d8005e066f240054080032b01c3bc80500802f57005d8c8028063c24005002a6740102080c8cf0017c08030151460009a,
  0x80728f0009b480540800fb34f05cc81b00857a3d00009c80380800cbb0015a4800c080018501196c800603875800221804a4004e090c180012037c8c0074080363b06420480301903c4000c080b08d0044ec8024027ac4008408319310007dc8016352ab802226c915c003c036e34002008029750440cc8190024da400621b2b28003c08021fb002260866c080157d004d788010401f2800328dd22c0040080cd1f000a2c8006081598f000d98800c62ce20002a01cdc400080320fc007608040f70228308008086f5b70000808072081b36b00127c801c7e1a94006c2d7d9400b6053020005e080b8f90001ec8008080036d84239c801c080079f0156e4801e0800a8501f4a080200806d270003a080d808004cf009e5080360ecadc001009774d900000c8020080118300193c80ee08056170014b880c22035e4003008006bb0d7ce4807c08001757e5afc83ec,
  0x800f29003cf4803a080f5210003f082cc0e9c18000c08009f703854080fc080175d007b28808209b79c100000c82ae0a7206f000008801809ef68004c02682000240801fd300f4c8804408da70004807e1c000460819e1d0002f480261a6bb800820c360c00c04e6ce4000845703c00be8c6418002a808a4c006208bc4c5000040800c38fff8003c10000652a21b080dc080fbc3000558800808064f70007e8810c080047f080051b00ad710170072110001e25d20c00360ac53ed000008802e08015d7001c8c815e0cc110003608011c5004fdc80160c1668002609c214013c08001bb3dfd9480aa0a7c00007e1de384006008006418f9abc821612fe1801360803bff00969c806c04a10c003e0312c8003a0807cdb004584801a080a7ed000fd0806a0bca3c002411eeb400720804b8500363080e00805f770004708268488ca00036,
  0x981dd000a00802ccb096030802a0800065080067f03492d000c0baabc0002080377f0344c08030080277f0036a0800a08002933944f4800c0f9ef4009c03e094006208001cf08004430091e900ba16d1c401c20800419038b4081e60a42cc00e80801c4b00606c801e080668b00e418806608000c1077a848036157a10021807d6800240080008902260080040803ebf03c7988056081b811001cac8040080017f080045501875d00060804f070369c0807808005ab27d8f08014080aa4d000d488064080033b0d96208122b5219c00180801e170016c4800a39d7e800f80311080006d4ec4c002208002811adb58800608ee6c009032952c003208109e700050881d408037f3076160802a4e359c020408010c9008aec80480fa58c0046080baaf005d4880186b20f8003c080011b2a504080300800c310022e080c6762ec4006614cda801201214e800a208246400d8080052900363c8038,
  0x690e4000e0904ba300004080401a1240000208006d31374bc800608003e516f7b0801e45ba8c003ac7d700000c0699d800440959e0008e080614b00c9cc8036a00608010a080033700709481c608008290caf9885180804f490010e88070080010dba3588821e06715c0064096190f00000c8002092afff0000208036034b440040080009508000a701a4e5001208008410d1b50800808002cf11ec00802a08004bd00628480180800da302aacc802208035990143b88054080109104b090801a0ed9ec00168f3130001408a78d50000288046080090701908c8080080081513f7e48028b9c874000608009a90068a08044080d2e3001d1880ca08603d900006c803c22091404c20800427003e2880b608007cd92fd1c809c028d0c0030093464025c08016e1012894803c080ba7f0039fc80300800b29020d3c8188100028d0e7fc4802424116c002208001cd012d088002a66624001e0312080054,
  0x80163d0014a4800a94e1e0000815e05000c01dd43002aa0814d55001dac80060803f790011d080448c87f80052080af2700120c8014080020b007f9480340802735005a9c806c080037300704480661ba5900318082b89d00006080d8083c700302084a6f3000064803c08004eb0090c480360805213002768805e08010c103a194800e08000f101ea70800c026eb8007247169400040801bef17c82c801a0c3428005e080089f0655bc80d20800a49001f38801e0801e2f002eec807e080031307746080060806d7f0004a4801a08007eb031e2080540856981000058806a01f3ec002c0defec00183ced5c00180800409bfdc8c80e467235c00f408011a115e79c801a08dd8804440461c001ec080ac610018c882ce0818bcb00015c8030088e62d00012c80080800eb729239480060562d00022080d4b1001bb4801e08000f1080020908b591002028de30002208007e11e4b8480120806fd70163988066,
  0x581c0001605652c0030085da3d00006c8356080602f0009c8805a5a0b6c0024027bbc002e08000173c6690800e0804a450005cc802e0801615000a3880b41ca5b0001e37a3c4001a08008e11c7320807806a270002a087bacd000034805a03b5b80048081f9d90015288042080016f080038b00e98500d60800b6507450880860800313004e8c8070080062b02e20c8048090e74b00005481102a181400880a3764004e0802a6b042f60803808035dd0076f080880830b630001e0806c08008db001938814408117a900018083a40a0b08010c0801d1b00372080120800727007ddc800e0598a0004608056ff0006b480260bff08002e0528fc000e255af0000608e812900003480d601a898000608004d5255f9c81100307dc004e0b2df0000a49926c002c0801549290d7c802a080d37b005a10814a08342e900055480720a9a78005a0800a2100287c80160a2a080002,
  0x8252a70000d080120800949061874802e0800493005d90800e080069d00a24c80460800bf500c2b8803eb883c4003a0800755006b28801208003b30c0864809844cfd400661948b80076080031d00c384838a02d318004a0800cbb0062ec804ecde8f8002a7ee3bc000c02bbdc001c09efc4001208042f10005a0802a080a5c100123c8024081604f00063c81b08378f402c408647510000e4808c08068c50002fc807e08098090024388018cea36800180b2b547000008803c0eda70008202f67c005c05157400100800eb70047f4802c1142b400060800ed10109f0805401a6780006080023902ea54804e08046b10012e080ac0847d190003488020081abcd0002488046080265300abfc80140800d6905ceb483341080b4001aa41928002e0802a89007dc48132080013d1272a8805a08007730130ec801408005db011b84800c08a15ed00001c802a04933000126a202c0006,
  0x7aab000fc0800241124a4886cc0fcca0004e0e3c44003c080004306ff3480dc1e6b640044080052900b0cc80840800e27090be480061db5f80022083a1d700009c801210d5b000080f5fc0001802d310002e996264004242483000060809319002a6c801208000fb080085f00f901002a2afe0400300810523003f3c807208003f101e6488038090dbd500003880f00252b8000a1c377c0024080010773d1cc8006080260f0e6910800c442c68004808016c304eb288036037b24001408108050009d4804001b54c00bc0800407075724803a36cb280042047cc4001e08000972ed5988012080263f0011f480d2274c80013e0804291000bf4847c08795d900016482465f1b80000a080007f067c8c80682f710c00120d2bc800460d449c00561a21c000100800b4700786080300806209001bc080140805a9d00180880163ef844006e,
  0x4b2a18000205baa4001e0802d65035408800a03a14c001808164fb00018c806c59d99c00780863c5300017480140807efb00910c803a03a5c0006e080042700adfc800c3943dc0010080004fbd4194802a08009250f6e2880c0a902d8006e042794004c7a724c00600803e8100efdc80920800a67005f0080220809a750001bc804e0800f950010208032021d4c008e08004450425a0804208002f901c58480141ecb0c001608020ab052b18803c080789500ea30870a06713c004c06ec94026608028970d30a88010080673f0171d880020801a87000fac804286869000420802011000a548004081dcc50008c480244bbf94003c08000593f0ec4800e29f318004608000d301c914802cb39ac40024082ba090008ec805e08045ad0004e0803208053db006b8480060809e230002f08078080064d080d80805204679400fc080044905d99c802a0800d2d0512d0812c08099cd000fa88044,
  0x8cee00006082684b0005dc8066148128007a08007edb31394800a08000d329f1c0804208004d50293c480ae02676006c28fc0e402bc02804400540800a8b01b27c801e08009853ac680800e42ffdc003c080040f00bb7c802a2e34d8001c08093ef000720806c08000c701e8e8801408001f700a820802a08085ff004154801c08030ef000744800833ade400360801c2b006998800c08039a10407c0801c026dd80006080af430008f4803c03c8dc00180800d0f00fd448042589a70001e0bd78c006e080205f000ad8806412711000ae507a2c00200ec8f400420208f0000c086b77700015880063df79c000608dd31b0000208078937e10004602004c00260a14d9f000008812c57b080004c080098f083418803e0a2cec0018044314002809573e7000024801e080018500e910806e0800565027644821672c448063c08007090ea0708004,
  0x8077ef0009c4805e08010af003d98802408008a519e24080960800641089d3c80200802da9000664845c26499401c818121401362d3c6000385694100018085100001210e0440094548a6c006603a338004208091f30032048002049de0004e17939c00161371a800e4080132d2f1b7080068abf1c003011d2dc001208024850e5ec080ae01c29c00ae2ebc78000608276bf00011480140801cc90f2984802481874c0064080dcf9003f84804e0802a5f0ae168802a08024af01d4fc822a0a4800009c0800d030ce33880780800101043828863008008e10021288028a68108007207a784001a798530000a4615d400446db88c001e08467db0003f880fc0801f7b0056c08018053c9000280837a210005408006080028112ba0c806c04512c003c0801d530982448026080112d011788800a270984000e08003472f8c788064,
  0x8004e1003444803e4fa1e8011408017ff0687d080c4080045d4ceb8880387f1b8800220fb82c02900802c5703cf64814a2138600390081c549000d4080281cf1d0001e0800b2d00147c80060800a13a6eb288038228118003a08c1db1000054800c08468d300006c80360803b7b0006c08050080002b06c820802e172d1c0090080a60d00381c805002155400240800f59002f8c80880803d1b0053ac808a0801f49002e0880600802ff90018788006080a5110022ec801e0780f000020805c29000484804e180000708000c12161f10198036a4006120800a3d00246480429a392800ae080f859001c3c804623d3f00002449464001c0859c2f0000cc800601a6880078930678003808002390fafa880040800a7f00270080180c7cb0003822666000465e2e94003e0564c800520fd46400780803e29000504800215dfc0004c10f248000c317a300026,
  0x80040701498c810e080654b008a88803a2b7214007426a2ec00100800047c3c27c86c6080349d00c570807a080263b001aa4804015dcd40014099b5400220801e4906d9b0801e0832e310002f480180803f8b002d84801e0802419011e0880787097880030080102b461748800e0e146c0010080534500e754801226776801100258c8001604878c00141db57c006c080096bd328a4808201f9c800080800eb901ad98808e05eca4000808068b10029748114086fa4004208001851bbb60804e597dcc009a080024ba48a1082182de62000720b4ecc02380800977213dec80f008ff3b300003c802008067310006bc8016080039708c1c080923f6e840066056ff000dc989988014003a478000c080c97d0002008024061738001608017e102f66480380a032400881b684c001a080019902c948808258875c006c081bbf90017948084,
  0x352d8012408007270eaf6082641d4a0800140805491000490800c2f9678000a2ac2c400061c8c48005ad28304005408080f5009084802608008bf6850908052166bfc005608016390460008018080a24d00b390802408004270a1608806403bc40000c0958bd5000018805008006cd00bbe8801208051df006fa480de0803e810054e8801057952800480810d2700052880503f64e8022e02e6540552267b18007806f338002808070ff01ccc8801808107530004f88018475308000e09378c700002c80340359c40006080222b03d158804403c7a0001e08009850024bc800c038c84001c09e10c001808025f9014664804808011a71207bc801e1824d8001867c728000c082650f0004b0801e081199b0004748072080001f2169908018044a0000180800e27001ad0808a0817e390015cc802608148ff0004d0805e08010032f70b480120809bdd000690800e,
  0xad8a64012008014cb22263c85d038fd9c006e2b4fa800340802b9902bc80802002f2c000425315740022058308008c0c3ca00094b5b438000c080024b0145e0800e08003f100af0c801014bb3c000803e71400060800c0b0c0fe8809c20e730003a06b604000208005d1002c088030087494d000058801001d508001a0801e7100790c80460800239024828803856b738003008003fd019dd8817e08003cb086f4c81700804fcf0055048460085ee550000cc828402c414004e023488001808acd1d000038800a0800dcd2e097480061470a8003c080003b118500802a08003d70c7f44800c03aa9400b0091a8c00280803b9b0024cc8014080e70d000d84801208023b10008088052080023b0a7634803209aab0001c037d58000c080017f33b94080200800119080035f0245010010b48e20001a082263f000754805a593368016c08002ab0077a0835c,
  0x9dbb4009e080006508000bf026369003c0805e4900eab08016080b683000354805a08007db4ef4b080982bd74000180801fb5000c10800c08007576702c8802a084edb700005c801608000d308001334648990036116814000c08005e7004d1c8002506870001c80e5a800440805aef0011f0800c0800737002558808a74862400100802a6b00315c818c02ea04033e05e15003b4d34c78000a092844003e080c8e70012e8804008002ef0905b8804e0f3c0c002408004090a6df4805a080021d06ad40801808118fd0001b08098194a2000180ea550004603048c0054081631f002c348038ce008c000a080d09f000a6880244e65700006080115f136adc80322e96400022081f2dd00018c80063b7450000c0801d8714e488800208035b702572c8064080052f008784802c08000e3010294807208131e700143080e8080359b008580800e080122304730c8072080015b080032b01a78101000800823478980816e,
  0x8f80c900003083f8080001d2270008016080438b001554801e08036ad002058819a02e00400360809d010099f8806002c998003c193340000a08000e90800175010be5000e080026b38819080ee0807a7d000534804208033ad0423f080560678ec003c0266140042080f1a5000118801208020e701ed24805e08001bb0bd0a880064f9fbc00e00800595057d34800c691ea4005e08007c300910880026a6e0400480800617012194801c08001678d9dd480729336d8004e080341b001d34803e08000fb062a4086040800107080014b076609008a232d0400b00802cb3004f6c81ba08005570dc2308066,
]

theorem S0 : RSFrame.seg 52065494000000 52065494998012 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010404504010515515415554005555514514154114554501555454514515114144500545550505554054114155504514404454515500545504114114505515454454555555504555155505555555555115555555515555555555555515455145545545555555155555555555545555545545555555555555555555554555555555515555515555555555555555555555555555555555545555155155555555555555555555555155555555545555555555555155555555555555555555555555555555555555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065493991808 0x0 D0 7676 = true := by decide +kernel

theorem F : RSFrame.finOK 52065494000000 52065495000000 52065494998012 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010404504010515515415554005555514514154114554501555454514515114144500545550505554054114155504514404454515500545504114114505515454454555555504555155505555555555115555555515555555555555515455145545545555555155555555555545555545545555555555555555555554555555555515555515555555555555555555555555555555555545555155155555555555555555555555155555555545555555555555155555555555555555555555555555555555555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065494 * 1000000 ≤ n → n < 52065495 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065494000000 52065493991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065494 <= b) (hhi : b < 52065495) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065494 52065495 RSData.cov b hb hlo hhi
