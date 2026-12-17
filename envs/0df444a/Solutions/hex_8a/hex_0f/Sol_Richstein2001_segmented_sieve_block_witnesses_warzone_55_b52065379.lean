-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065379
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:37.631771+00:00
-- url     : https://prove2.me/submissions/b94195cf-f133-43f4-90e9-654b70ee4b29

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065379. Every even n in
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
  0xb8008000207824400120800c3110f6c08018030dd00088108300018208014d509871480544777cc066408113330014348012080061f0331c8802a080a7bf0005c4800608136070027d88014089d5890000a080940828e71000a98800c08038a7026ca08050080094923aa00801c3689e800180b65c8001e1b7044001e08003974b31e0807e0800b5100ebd4804a30cad0006a2165940048055794000808000b3110e94802e080076d1e39c0802c1c2e78002a1190a4000408010390122f4802409e99400680869e40010552abc004403ca940006080bed90010c0804e0800d3f02aac480240506bc001e0804a5d003460800425ef480024080181d00ea908092072ecc0040080c277004adc801a10db88003a080628d02073c801a033650002808007572331008048080006b080028d093211003608000431c98cc8006080006d080035f028489003c080102b0304809604,
  0xb789f8003c0431e000460800071080043f057cfd00923d879002640800f0b0269d8809604508c001e0800805018a40800a0b41ec00440804bf7000cbc800c0b9e13b000004801608028bd04536080180e27d000140802c3503ff288046080013302ae94818642db9000e604a74c0246080033d48b81880840826ccf0003d0803a6b2434000c166af4001e0800199035028802a0802acd009edc80242ee924005a0802c9f000ac8801e0805c51000834863e0e8640004204db1c0036087e5ed00017080160833ceb0000b4802c0800cb3306c9480220911d87000018802c08330a700007080344be9b8003c0800a135eea50800e020bcc00a03a11cc00180800e2715248480480835b9f0003cc8078174804003c080160900d2cc801e01cd70009c080076102dac8801208006df0ee07480680803e2f0007dc8028080a9b100ab9c80f2080644f0009d080301dadf0018c0800ac1008a088028,
  0x29093c000a080026501c980806e02d42400340800eb900aee4800204b248002408017cb033310801208008db04e0bc804808006a10264448004080fe5f00033c80f8094d5c0078084a9d500005c801c0800ddb013e8481ee080013301244082d063b720045608052090003a4800a0800095049620801a08051cb020774800abfbc380020086c143000178801e01f80400249dd2cc00462000003bfa03880200abce80064080003b55e2408018c3921000081e2e000010080114500a9e0802a08012411357a4800c01e7d4009c082d0401a601bc10000c080fd19002858802808005c9018a08808408013d901698080540800e213647b8800e081c8710002a4812a0e1258022e8870640086080057701bb0080b4197098010e02f294024a0899ca7000018803e034364000a56740800182499a8002408001cf159d20804e10000290830dc802c0801a4d006484802a,
  0x17dbd000c6040374005c0802e0301cdcc808a08000ef010378800c0339a00012080161b00338c800a7f6b48002c01b83000b4019f88002808001b7080028d0105d900500813c870003288148088af470000788104080046905f1e08034513d98002aa3620c00ce8fa63801443bf800035202264400ec87d78c004e0802be7000c3880240800755018aa0802e08c0dc003032ad440050baa42c0096ac68980052080089b0053ac803608007c3a183688012189c2400440808b21011774800a02aaf8011c7c66f000220e1c84002a385f68000c080003d174ba080020800e210321c4805459280400965d945801301b739800021219e400d201e680001e1e93f4004008000ad080010d030e0505c403ec7c0144080e6ab00590480380802b7b00be9c807644fcb8004e080373f001194800c0bdfcc0008,
  0x8005bf026bbc803c05223c00247f4e14002c0860be300002c800a0832c8300039080320c8f24001c0da13c002408002dd1378d4800608000e908001fd057f61009c080005903c43880c626ac8401a00860f07000034852c08007db95d72c80ce08a6147000038800a080dd5700090c80ce6a0888001608000250800905075925001408002b3021de4801c923e5c00cc08001af080069d00a465001401ff0c007c0800de7011d54807204deb0006008016db003270802c4aa668002408005ad01975080360800665003ddc80160800e27064158804e08001d307c0d48026080004908000970851b1403a0800511003504803e0c3640000a088464006608002330192608002080d06f00185c804c2209d4019808000a3080079f0254dd00d2036b7005520365c400260804f070026808010081c391000120801a528ab4001e0e2db0002a7eec84006c080029308002e701776500541d3944001208005110b1d58803a08001850202ec805a,
  0xcd2a8000e0800cb90d1fd48004080078d380934801a766160002208d8dc00202f51d4005841e35c00f00804541001a6481880801e490243ec85aa080083f85018880200804b5902f678801e080023989338c801c6e7594002608350e70001e880460a1d54002a080044f1172b88036080015b070bb4805664fff0001808003d1026f80803c0800e591aea0880121c1c0c010e080008b6431988042028f040024033afc000a0807187000af880180537d8000643485c0006d72260000e01c094006cbfe37c0088080aca900276c800e084f7530000808096080eb09000274806c04879c00d00800e6b0010bc84ee0802cb3000a008258c8fc3000580800b65314ee08018080021d0112508026083c2fb00017c80b20802a8b0009c080980800ef9003bb0802a0803607000434800c08085fd009ebc805408000ef08defc8046080c12b00891080021c6e34006408007cd9d85dc8054,
  0x1aa8a000186b57d0004ab4af9c01c07ed9d400726938880008078298005808010c10643988098080079d007808806c081436f000d7080160265bc0030080009502cf4c805c03b15c004225aa9800545049800078080121d001f30801608062dd001d04801a07a8f0001e064ec4007c43932c0018080100300237c80781deaf4007a08004931446c8806c080016f08002cf01313100b808002390345608080082672b0000a0851408114c5000348825808020fb030f48800256fdbc003a080045d0087f08026080059f02fb0480780801979009a64806a0636c0002c0443f8000a0805e07000da48020080020b007e2c80161c9668008c0800eb715c370802a0805171000e1480240932ec001e1414780094080006d113df0802021ead0003a050e2c001a1ce90800b807d838003c08000c7269e8080180801ec504e690803808023f90081208034,
  0x886b0900003c8014046e74016c08018c1016824801a080013d010a188018028328001c0801d890129608188191690002e06f9b400800a26ec00f423d66c016e09fd500488082e0bb000b208004080006d03f738803e0298cc00420800599009bc88034080260500135080248a94c800420a5c0c001a0800b2300325080280800b5d01f860800e080546100dcc4804e0802c230016e8814a2e28fc00760800bcb262b18800830c058003446587000f212d1a4001c0806817003624801e0800b2d00f9d88036080848b00a704800e0800907916370803c07cef8009c0807ce5001120803c08005bf07be68805808053150007388006080045d020b44806e432070002a77d5bc00360807c81003830801c01f3c802940800af10017d0814c0807ea7001f48805408000a70b9090800c293a880022d860cc0044028cf400280812eef00140482ea080abfb005e2880c4,
  0x219c240062080159705fdf8803c081f9210001d0801008042c502a630801a080454901f0f480342ab1cc01a011f03c027a1bcea000f84f9d9000a8080dea7000220848c069d78001e52d8c400162540a0000608005f32687ac80306753b400020800067130330800a0826a4002c08004a308005ad00345500602b04e4001e0805b49000f28800cc6d610008e2a8214006005b464003c1f5504005001e17c031608001190dbc9080180801e49004da0804a622774000408017b307fcbc80242c4e4c00666261f000aaab1e7c00dcacb9e40048096ae3f00000c804808000c1033b7c80c85a16f402f4030c8c000402e92c003625db98003c0800d7925e1e0805402c1a80074564fd000221d70fc00028463980036031154000c080e609001d9c804e085b77d0001a8800a080385300381c800c,
  0x8088d30007a8801e08012b500a99c801c0801369002574801e0898fff000018806008000b30800427040939009e08002691e8bb480940800139c6995484ec15fcfc00120800fad006768824601b4a4003e0809bb7002830801011619000920374cc005a2f822800a0118068001408003b904b970804208012df0466f4803c080010d00fd0c80180800139020fec803a080029501e45080140c8828003408002e30075008024080002f062e0880080800bf5001b6880600f03580054080128f0154c08004080164f0201a88026126c2c00400b1f540026080474b0028608006dbc49c007e08033ad014a38803034f47803aca3cf20000c08532e50002b880b004e0e8007808507a70002a881e408018fd10083081f80802ccf00054080a40801c550009e8809c082540002a080028300b5cc803a0800ce304f9c8800e440cec0082b1e958004e08678b500003c800c080042700f9548048080016700a2b48024,
  0x80a5f7000f10812c52542800160878040032087d51f00003880060800ae545eda48046080003d080045506b6710014128ab80094080e93b000180805c030e08003472f6600278086b4f50001f08004096e0b9000018801e589344000208463f3000398807c08026c9012b70805601bae4007008016d30164dc81140ecfc40036144c30009c08009a38e65d88032bad07c0066c06f9800280800e4b080ef880cc0804205012e40838008038dd026840801819f490009004be3000184cdbc0002e0800167854c94805a0687f0002a0800107016134803e05aca0003008073810113008084080027715a9b880a201d834029a0ab68000a80810ed900013080180d0400001005fee0009805bbd0003408334f9000048801408032090009e08028080017f70b4b08066080009509dbcc8018030bf400181114d4004e087438004e07caf40002,
  0x806b05015b1c816208018b30015a883f204339c006c081c883000094801608003d1009a508014028cd8000607033c004605a690004e080309505d27c80020802717001c7080183854c0004602106c00c601a028001e08002e3009c84808a08000bf1730b881089e9658005603a084005208006f7010e18816860ade80038128dc8003c6f41c0002a038464001208009ad6d8568800c7468f000fc241658001c080006d10000d3029401001414e4980046080ee19001af4805ac0cee8003e28e14c002412e78c00900e2744001208000113ec65080c602b844020e080095969ea4880721f74cc000e01a4b8004203e78c002208004090a626080b008c4ab700004080700801aa716dfa0815ed737dc0102029da000100809acf0006008032080004903d6f480d60803bd7009810800e080a463005fe4802a08a3a030000808198,
  0x8c2f380012080d195004e9c801408135c500058480249751cc0034560acc00b408000290ffb7c808005ff6c02b80807b19000bd481140818d3d0000dc801608005fb0042008074080e2af00239880040800b898ddb90806e08414e900031c804e080097700eb788030c005680112076eb401b80d21ac0024171b440034089f50f00003c801806cfe4003202e7e00006080007108000fb020c9d00225e779000180715e000065194440042080092300fc3080b4145de8054e0800f59048124804608001cf45aa40803c0dfb7800540800cc7013fe080240802821014598800c080008b104640802c0800ef904cfa88012084248100029c80ba081f213000470802e080719500f264800862de74009408085630003fc80080801f49000f7c80a208007372339f8803c08012b33937d0801e0800cb900508c8336080115f0010a880601c4d38001015ac08001e08010b10bccf48060c5c9340078,
  0x3b1380006021a34000c296ee400160816897001e18807408017ff008930802808000e515ca208036081edf9000324804a19a7e000040b0da800960803383000cb481c4084958f00005c808808b07910000b4834a08019811150008142080067f960ffc81b2358d78005e0b823c001e130c20003219a80400060816fa5001850805e040f1400a20800593238950800e1acc840006049478004c080024b06aef08002056d34001c0800fad2d594c805a18c90000680802267001c10805e0278f400b6108e48001c080eaf500015081d008ee06d000010808208001c1080040f01cd95041a080020b03184880f202f91403340850e870001d480180fd404002004fc5400540839c5300034480100ca6d4000896ce6c003415a824001208001af574758801aa0046c004e08000ad01cc4880524e6fe4000807865c0006080059f020ed88010,
  0x56a2d0000c3bdbb8002c425e60004008010210d08608002149c7400424837580160080ff8f00295880061406ac001808064f1005db480380bf114009608001c912a880825202818c0192068c480004707730000c0804c570008e88066032ea40008a3523c00220805e390004f88090083e08001808005bf0035888038089815f000088800a0a590c0108520d9400380819b0d00028480040506ac000c08238670009fc801e0800089036d98801a02a4cc0096080854f0050c8801c0800611009750803e22c2ac00ee021ca805b80a1238003c080c5c3002550804e089364003208002a500b63080780800b7b02a80080540349780030577408006007da68000c08029f3046d20802a1a902c000c0800f070e24ec8006080031d07253880b408016151f66c0813e0328dc00100818e63000f6c8114357744004a,
  0x27fbc001c071b74002c04d7d4048c0804bcb00037c808425871c002209a200003203aedc004c080177b2bd7fc80984f6e0400ba0430a000880800fbb264db0801e248d0c00960802203019d58801a08000470bb2ec801e08031390008488012080ce7b002a04805e080015b02d58880a808005f3003408802a02ef44003c09c64f300000c803220736801fe0800d7900caf4803a0e2ab8000c108ff0000c02eb780006080091d191ff48018080062f7a8a7c8122317168004c33e460008c08136f1000a78800c01db30006414e1e80024082993500042083da080615500b224801c08091c1011ab4801e0800e7100e208811608006df297fac802208003a902b2188032080a3310005fc80300cac8400588d19a4008408018fd0075848026080118302c24080d20801a2f1618048396024df000ac080007f57bc2880540825543000930801a0800c9101192c8016,
  0x8008534a7ea0803e0803b45002ccc800a08c5a6b000030804e08010af007f4480500ddf54000a08011a1040b00802c3dbef800282f4618003c080043f02e3208068081da3b00137080b80800ec301e06086a2082d69d00030c82de08028df01dfe0801e02c56c00361f193800060800d550121cc802e080058122b870802a2cbdc4001a3049e8002a0800a930b8a9c80401e03cc0008d46adc001208000b33160008022056ed40018090d23d000024800208005651d8fa8803c05f690000c0804b430044c8805846b978000c0802983002af080483a72e0000608002f50128048036080059f003b5880c8c279f8004c080e537000f00835604ee5c01b60800f29000ef8809c3757100372084a6a70001f4802801d4fc0084080236b023afc804e08000890b4e888030081bf79001d28801809cdf800067b225c0002080c179000488805208a33c3000084801e0821580032,
  0x80730d00080080d6081948100075c803e080014b00af288064081f26d0000f0801e948e64008c08010f100c74c800402f24400500801e01000a24812608008f9013fa8802402db80001e080056545793481c008000e908002a502d48d01b608001f704acb8804408010fd10ecb0800c080ce9300764880540802755000c7080640800251007638801a4914d40012080177b0079d0800a06bf64008c0caffc003c0801079025f9c8022561b5800020915ebb00001c800408152d7000dec802ccfbc5c0030a428c4007cbbbc6c002c11dcec00c40807d450012cc8006065d60000808044f900d81080fc623ab80294080003b08000e30a28f101620800c7300221c8196354e40006e03c2e400640800209023f6481348fc7ec00dc24cb7c003608002392547f080800311500022088b6db000024800e8b20d000280825c4b000120805c082d01f000208801e08099cd004114801c1233b4002a,
  0x5fb29c002c08028db0020b48036097894f00002081a2022bb4013408191110002a4808441dd5400ee0803b5300f5d0805c72d14802a60805fb300029c819e0802a9703c3b08016081108100014480060800b6f0019c8803012c378003c080002b086ac080206c0700004008001f7286f80801e08396e900015c8006410d48003088dc5800181565b8003e08c8e7500002c807608033fd0807c080c8080021d015ad0801608007cf29c424806857d03400463c1f9800d408000971fb080819c076c08002408004eb4aee008092081e87d00023c8004087720700005480de080013701150880f028d9580020087e90b0000b8803a08016e52c6f64802608001af015088800a1a978400741d828c008a080008908006bb03c9b9008808000b556d048811c08001c98b30a080ca08009fd001a1c80a80800acf5bafdc809e08002652fc74080dc02203801e039ab4800140821ac70000a080540b22243000008803c,
  0x80c11900042c8032a1882800e80f47b8003c7bbb5000d4191fc801200809467000b1881b00806217011a38806c08000b3080010f0181f10034254f5802900803ebf00050882b2080089f00569c80880dae1400369d8df8002c4d0a10001284a18400180dba54000a0800089034e4880a80801f750095b8801208002330563c4803c067854000201df0800160ab774006c080012508001cf0163a500420802ab90a737080060bd69c00903557ac00c0044bec011c0800829001e7480cc08305cb000184800a08246dd0011a080060803daf02dedc803c9b93f400620aa40cd000008800c03bd400004080087103e53880600359e801b608f184031808001c900a0748012080065300e148806e08040910454dc804801dd1400285ab454001a0800425090088800c02ddd0004c257a78000c0800a3d364200800808000e9177d1080ae1bf14c01d8,
  0x125ac0001408043a5001018800a080555b0016bc8072081d5b700042080c64ab2fc008c031a5c001608015d701eed0801408125db00021880d608000350b7144800208111a300098881ce0800ed500b9ec8024080dde70063648040082bb590000fc80485f67e400b00800b23007954803408007510315b480300801c2d013c2c801201c5d8004202a09c006208001df1419108174081443b0001e88288080042751df4880100802db500e388800c0ad34000a20803d19003e7c807a0251780010487d5800a80966d8000208029d501861480f00808b930001cc80220802ff5047c1082c408020470074e880b005cf4800fa060dd4001e0806901006af880d207c41c003e3c9c68003608004ff042b248046ae6540002c649a48000c08000df6a4ff0803a080c2bd0032c480a2080013905f5c8800c04b300003029d42000680805d17013d50806c081adeb0003c8801c02b5c00012,
  0x800b4703be8c815808023e30013cc801008028d90067bc804208007d327ad588068080603700030880060800e750077ec803a080011b080059f0174490002080023b008944800408059d101022480300842ac000605cb8000020804c01002684800a2b9e18001208002a107a4e48032840d600016b70da4002a9cfba0006caaa1680018020bf8004e080143308aa44802a0800425469a588036094b32100000c8096080006b5ce2908002083186b00035c801c081205b000dbc806001b414028a1c42c003301e9e200022044964001803f744000206399800220c7a64001828695c000c08009eb07fddc804a13c958003011ebb800e208006b901422c80320d3e4000229293dc01fe1e3300016e0800c6118a8b4803201bac000340b740800201c3d78000c08016b5053f0084c2080021d014ccc815608009ef001b508072061d6c0016,
  0x81f7db00074880420800059080007103839d002208004c7009cc080063b7504006e08025d901c2c88130080247d000a3880065e374c000e02def000b40801345013e5880188d9f58055c08000ad079e0080320dca1403480801091008da480341175dc00200554e4000602efb80022080052f00ee44808a0800133798f00801408296ed00033880100807b190006a88060025938003208007d36855f4804e08251ff0005f8801e084549700004c8016080114709fe1080440807f330001e8801e080024103e804800a0abf480024080317f03bc10807e0803703003a8c80360bd7f80056080702700092c800a080268f0b737880380806f4d012868805a802154002202c82000080800a3d00c7d0808208002c5005bbc80500806085002614801608002ef005400805a15da640008c3932c00d208000a70d0f28800a080655f00134480d8029b8c005c092edc01f849236404386c0c440190,
  0x80040f027c788096085227300005480d40800bdd003e6c831e27159803ea08013190049848004081cf9900078c8038bc2834000a080001f079068803c08004e1006900800c193158001218d65c002c04152400100802395004d94801408009a311b78c807608008278f07188006080018508001d300fffd000e080af27000f70801677676c0018080b8d5004f14801a2f7380003c08089950052a8805e09ed72f00000c8008080e1e5000ed4802e0800557012ae080240858d8001a080024b08002a1020315001208019c7000bc0800a47bc8c005cb326e4003008051a700c1e48016080a82b0008e880301116a8003208049e50122cc817e0323e8006c080783d00231082e808004cf00468080b446fdb8009e034abc0148032934017658cc6000a6080cc1900101480500777740046080009d080071f01aaa900320ac64c0022085b9b70000c080026dcf6400060853059000190802208015bb0024fc8032,
  0x80402500a3c880b4080016f03765080360800c776a2594809c08009c75c7f0c80241aa2dc00389096c400520805aef0076b0805c0800fb30188788054035030001e0800617cae754802e0875449000048808c08219a1000080803a89ea4c0080080035507ae048022080b3cb001a28802408000b508002ab07ff81001e08001510853a480a40800a5702922480060800455080064d007a31002808491170001e081c4080554f0009b8800608047fb032dbc8006080015102a200803608004fd00a4a4806411d60c00cc2f6bbc018e0800e7141e858802a0801597000af48016d02648006e0d321c01c20b304c700000883acb39e20001eb66f7c003207ce4000e2571b9c008c0803f3b028d5c809a01d2b000240806db70143e8802008aff7b0000688024080c1150008e080222412b4003e08068bd0004a08012080018501e5e480581ca6c40020081ab4f0000c480dc11ebb400505e4d14005210000b507be708054,
  0x2380800bc723ac0000a080277703f6fc800c0804bf70008648006080001708000a7d6012900d4119da000760a4d6c005408028f705ae64806c080031d06ae84802608010a300aac88022080637700c0548012076bc0001ab0d7b40010091dbad00002480241a16fc00440699ac00160800dc902bc50803e0817aeb00092c801e084c259000038806428dc10002a080f21d000894803c08032cb015b4c80bc02c1d4047e08000bf0ada9080e49ad41800fc0801e17006f30802a08006fd061734803621e8b0001808003df09e580803810b950003606f6d400060cd6d800dc03bee000de5fdbc40030cce3ac016875fbf4002416f97400240801e9500fe4c801411ba5c00180814aad000a6c80725e7288001808001df067748803c08002090b66808060040840003609a6e4003083d5ec049e080abc5002f68811a098494f00001c81c6,
  0x802d1d007474803c0809de700040c8010075a5c008a080296f00ba60809e080d2e90001cc800aa699b001167521bc01080316fc00063baec800100802635004338809c08000e54742d08266033d3c01f00803b1100666c80264fe74800cca35760011408016250109b88004080c8e700015080380800449027440802213529400d22e0d28005a0800b5d074ba4800c103df4003808475bb00044c807004656c0006121f50009008008ef04ef9080068722a400560dc6e800120852dad0001ac82861648f80014103d000024080a4cb0002c8804e03f60400340800ab50058a4800608006b9040c6880260801c4f13319c80160800f4300f690806201f294017409471405d08e43b400241940e4002e54204000260bbe8c0004081331f0002ac80c608001f308e62080140b80d800040804c5500d3508030049050000c,
  0x8088190021408030080a6cd0009e0807e32d56c002e3d7028001202706c002a17cb500018035e2000480800047050370800e0e0d640028254214004e02c388004e08002c518b334806664e120003805bd3000889aa460005605026c0012080546100acf0800a080bc33000594801452fbc400040b4bac00b0080170904661c805207492800da191f840142338b5000c8080152b005780813008f0a0005a0bbc44002c080191500203c80c03f032c003404ee04006208004a3d6e5988172acc16400c85d2e4c006c01d96c0066080014b0151d080e888f380001e3f13ec00480253a4014aafb96000e00800151080016105a22100e20439d40036840ff0002c080004f04e30880660b31c400288dd8b4000e0d1320009a01d96400aa08000610fd4488006,
  0x28b70000300591a0001836761000420238ac004007e18c00b0080078d444134804813e5bc0028082ad670000fc803e0800c8321673080be03243c01be7500080012d069f4000401bf9c001a080006508ba4880a607410c00740c8cbc039a08000ad0409b081a410da7800f61e321c006608000e91b30f0801208005f300a2b4801408022e10029fc80044231ec0008159884001213f6a8007c080fc73000c908038080291100220080d2037b940004080b39b000ffc801a0827e270000e080708af0c0006208008bd51a6c480de08002e700cbc080d00361e0000e080013987a61c804808010e7001624807833c98c004e197d8801f0a05048000e0800823105b84806c08021c100823c8070020b44002a084158d000060801a10cafc002a0a3aa80364080030109411084100392b0001606c5940002,
  0x8942f700001880420800061080011b3dc5fd05a208001d30328f0803001d510002a30c10c005a17f398001031b408000e080c25d00052480d01785cc000802a6dc000c0449440040080026b1b46748006066cd8003e08404d700010c811e0801a2f0015c0820075c740001605a6fc0060374bec003c08ee80d00002480320808b570112188042901bd40054080020901166c810608050d50030c0806c8eba68009083f3e800b0933f38002e0803aa500045c802c9d19a4001804dca400f03fe4ac002a0801139004eb080760804229038c04805a0800b9900345080560800101190a6c8018729e5c00060801f97001558802e0d8ec40062c8e0e801c005b15802be080152b004e24827c081c8350018b4800e19e51800701cdfe800f80800dc70511d8803008046b10005c88130086af7f0000488018092cf2b00001880020801a2303cab4802a,
  0x1131e8007ea4c884001e0ab3d0002403995803760801ef704bc6c83d408000b3080010721da55001e08017b9002b488066019dbc0016080134f00a800801e9dae14005408008230604448060080007f04c83c801a0807a930002088016052cd4003002001c005c080044f30e05c804264066000240238a800d639690c002a0e29c800302dece800540f2f7000120800119cc8634804a092ae89000038802208016d9008f94803808004b10af42c801c06123c01b8080334100499480e4061ea4009a08006f1016b00829c0800281006a5884180805f270005288008081b469000368800607477c000408002878a0d5c804208400f7000270803808f9800034080ebb10012788030719d780032080336b00053c80180823461000094800a0744900024080667d002f58801408002f93152e0803008132f1000a40800c22e4580004080006d080014b0622e100320654d40082,
  0x800b470055f0802a080cb0500039480580800b29002c4c80120800607015378801808008290112f880200801d0901866880a80509c800100f9ac800180a9f08000c08005b306d9808012080f9cd000204807e0800b9b0209a0801a4b8efc003c08009a94d23f480820800b93003a5080e008004b1070f1080a214b75c002809b2bc000e24e9c0025c0498d8024008db59b00001880500805c390009c8803688b3bc00280805e9f005a6c82fa08c8077000078811a0801cf9005bd480449171ac00640801709000dd4800c0806f7d0008048062081b0e50000c8802a0405340028080004704b81c80660807a9b006678801842cf18002c08045f5000ce08006090d35900002c801e0805bd50076d88036080345700087480120863080064080010701a040806e08783b300008c801c08001c90bdf6c806808ce855000044803c02699c0012080008308000ef0350c1005a12230c006c0808fab003a648024081dacb0000ac8012,
  0x411c4000a086f28000e2b1e940028080e48f001224807a080092fa3aea8803408256ab000270804ea26cb4000c080b2c70001bc802408002230076bc800e0291980016082069b000084808c080357d00093480be080f403003ac884a4080177b049dd08008080017508005d500d0c101660804d29000aec825e147768006c1433a00014080036d46d5d8801e023c14004e2e89200030126c800028025b9000320a948c003c18a61c002a080040f041f0080040c5ad8004a0800be1004a54806608012b5003c288004084ef050000308014287258001c60e310009208032150073ac80520800f4d0f7f08806c019b30007442a178002e08000b5080045d03c6cd0044080019117617c80b472427c03f408000bf014f6480d208003c72807d0800815b3c002c2080109d0089dc802c0813feb00025480d81666ac003a0800611361440802008002a57ee98080b408cfa80024,
  0x5998e0002a086622f0000248008080e4af00062c803408000b30a488c808a08032f3000b40805c03edf8002a01a3fc00f4039ffc01040aacb404e6080280707ad08804829804800100800a67007a58805007fa08008eb48d3c00200802bcd00352c8046064d400006085ac7700003c804808007cf176b2c801e080769f008e9880a213ece4004e080151f0d8a98800208264e500013c80240800527130eac800402d7d4002608000537e30c880ac080586f000b108024078168004e0863d7f0001748038080260f0da4c4803c08070f900d154806a08009eb13b2d0804428830805fe0ed7d4021e044990004c30cca800020818c17000134801e0807a65001328806c0804679010900800c85cdf8001e01c3ac0030082090f000154801c0800805128c04800e080f7870028d8803a2b500c002002602c007e1d4208005a05dcc400160243d8000e,
  0x329b64004801b40c00060800b1b14e8c880600881d800766af32c00507a599400480800e71012bcc808a08043eb000bc8801c05bb30002c0800bcf942ef8800410b6f0005a0800751025bb480a4081057f0004dc8256080020b083b08800808005cb010c8880f62d25b4000690eb6000940801b8303bd1880aa06850c00de0814651001ce8801e22b2bc0094080ebab0066b4809802bd5400900224e4036c0800a3903325c803a1f3f98002a04f9d4004808001c11ccf44800c01aba40006080020918c720800c086aa8000209ee04000a0802467030a50800608004bd01e30c83068d46380270080224b011d48800622074c00060e02e000c00801c9916ef60805c08007090088e88006080099b020bfc8012024b98000c053660002a080116900182c80700800b1b01a79c80740396ac0072145d60003008010fd02324080d0,
  0x1ba998006c08008db1caca080140801b651723e8810808001d300be8880580abb2801fa080274d00704c8264080059f0d5a0c814a080457d000988800a01ef3c0044043bdc00227438c8002408006a3022d40808401b198011c0805dd7011f008162917aac00e804f3bc0044be48fc004c036fe4002408001150155048012080667301a160801e03330c00240802029001cbc801806aa3400d81ab82400560800503c28210805e067bcc008674748800240802f41001c408076080067f1c71fc800c05ccac000e5c8ba000180817207000130801010fc50001a01970c003a06c9180014257a8000ee133fbc00a80d818c015e0f696800c008003730ce518817e0a784402762fd570002008021b3001df08076728d0c007e08001b70644e880c008051cb032f2881fe143f3400260804f490036408066,
  0x1ee9400b499579c002608003ad03f688803c08001d3008390805403f6f800180366b8000a0800b8d55afac802c08153e3000acc801e6a76500030080033505f2d0803a0800eed01a06482cc1d4b540024025684004e01a2a0007e08012df0041748022063a20002008005ab0f4ba0803408017b314c388809e25432400640800a9902a7ec800209814270000108010080271702aed080240800823033cd8801208004b10044c480800368e40030085e76f000274800c08006f104919c803a115ea800d205259c0024080150b065b5c820c085b1c044805220c0170080031308007c30075dd003c0801163000e5c801208004bdb499e8801e082e6ff000154806c080413b051544801608000c708001670182b9008c0800ae7004b50800a7faf1c0012080963d0003d8805c0c1520007608010c900350480980801997000f1480760e8038004209d4eab00000c800e08196f30001d88028080008903c6788018,
  0x68e508000408001d30331b08066080002b3f177c80441698340048244654008e5a531000de082baf300018c8032263ff00208081a78500126080120830db500009c80d2082bc9d0002e88024080018501cd7080140800935091108809c030b90005401e3c800420cb164004e0805cd7000548806a07895405c0163ba4002808005ad9f270c80621577c0006a08071fb01763480080802aeb0087ac80160e1570000608af43f0000b4807808005db415cbc802a0b1ae0007a05618c0006080036d0141e0800a128e140008080030512ad8480600800e2f082a5c801e0344c000ea080e90b0012c4800c15de5c00a005d87c0008080071f004264802e6a4838015c0803d9d0152108188080015103be60805808018d713ec9080a20846cff00024c801808010510048fc80420800f7f025c08801a08146690003ac808aad1c50000c080137b008ae8802285fefc051c,
  0x108d14005a0800115080013d0d3cb100180800869401160802a080010d080033d0466a5002003381400520801a1121af08801808001cd08002410087d9007a0aa4c400160803c6b02c98880140e725001ae080027712d74c84b2080060701321080280807303000360803833d8d0001608002331a1174803e08011a7001d48802e08002816970bc8068081466500380c800601f310003a1a156400240800ffb00101480380440d40048080efb300013c808809ae49300000c800c08008a514b20c801e0ba630004e080f2b30014f4802001abe4000a0801a510025808014aa16580048244f5800c00849385000068803c5e1770001c0dc608001a0822bef000224802a22123000e4cf8e18000c08003370050f08084118d7800341c6d40007e08214cf000b0482ac6902f40312080bbf900016880e02de2880028080028d0800301024df9000e08010fd3108a4800c080175d0029cc80301eb50c0006,
  0x80010f0c5e98801a1ff004003a095df81000030800c0d5b880002a3bab4004c0f8d6c00aa1316a800a60809b450001ec81b80800ed10055e481ae05733000a8080001708000b3238f8100020801f99003104801808002410c6554815008027170006ec8012032b28002a0808b090014cc801c082643700006c80445d972400b20804e3d0008d0815808028ed02d0e0801e080170f001384810208020890f622081cc50ae88005c074290001609279c300000c8090081b3d90002c480180800a7b01a13c80aa08002e70b1a00803008005fb02dbe0801c0803437010c3880142adf40008e08549af0001a480e005980c010c08003df007b548048a63bcc0014080238300070c81800ffb0c01d80800067080074502c0c500e60805003014c08802209abe4001808395ff000084803c0dae8c007a08b66bf00002880ae080eedf0010fc81b4080160f05fdfc8080080577d00a984804608016bd000d688122084d3350000d48010,
  0x801741059e7880526108b40014080044306c8cc8052d2d8480084081d69900012080140581780028082dd67000498803c080402b0407708006a5830400ae0801d690da898810a0802d1f03d234809a0800133262e00821c0de2b8003235eaec00b4080c7e1000f1c800acc3c780006100002b47f70c80684c1e9c003c0802a83006fac825c37f95c004212af380006049d7c0002086d3010001d880120800469c346dc807065be0c00da02dd7000be33ab6c004e08082430111d880b00804a230110c8811e0800f3100f38480b40adf3400e00e7394000608000a70c3208801601c29c00500800a1322255c805a08840802c808085a9001b18802c08001cd068cc0802e080010708001df0105e500421ac8e0002a083493900015c80bc080265904ef34817e20bc6803680801d3f001f788004080229f0168c080180800107010a10801411a388004808192b300153880a0,
  0x562b1400661d1fb8007630d5fc002a0804ce1002f28800e080220f00df64801807dfcc004c080078d0106ec8038086324d00007c804c080013905f94c815207b4b80142021624033808037d5003b6c829a0800065070fd0803a0801445000e1c801e080007f0ed000802c0370d800300858f5b0002f88004021cc000124ee994003e1472e0011e080089f88539c802a052e30009808f1e000061a104400040800a9900696c800609aec0008008792fd00004081180835e7900039080420306b400800800aed01639c801c682be400120800a850047d080600c4c5000240385680134080101f00fc40822808001990221508028080757700b9a0804a27f4f4021c0310fc022010e54c002c0db2740154086e729000114802ad30d40001a080013715aff48018080bb4f00358c803abef9f8001e09851400602b6c8c00aa,
  0x8005db00d11c804268b1400080080048b71bf408042b1af7c016e30016001441c12e8003a0800f6b0d9b248048d088340006029ce8000e081034f00014c80120204c8001608068e1007974800608009a30033908018085c1cb000120803008ae40002608008ef10c124800408099c70019bc8036212b80003647885400c008054f7000cfc845608043a5005b3882760275ac001a021ea800be376a04000808372c50001dc80480801b370127b4800c0803b8103aeec802e0801eef002208803208051970043dc807c08039fb0081fc804e0d50c000c60293ac002a3f06600014080749b00d7c8802a0856435000164801c080051b00650480085117bc00824c6818007408000a3080026b0202f1001c08179fb000dc88056459ab4002808000c7080025914585500680ef584000a8bd688005c02552000ba08007cf00931c8066080015100f560802a0802291001274806c,
  0x8010c90019a480a808039bf0046a481a61ecf700018080074b003140800a974cc400660db420008c1e87c8001c06be5000540519a8005617d58c017413bcbc000c206a7c0030108074001c0802a6b0016ec803c0808c8900032480de080169f03255080d408538802a40800ac1036480800217e90401fc3753b4001a0800e950027d0809a0917640006080119b0048f08036c3f33c006808290230000a480342774940030080e3110003cc805c04ff3401aa080037308005cf00820100401138800008080017f3dadd08136037b2400380c86440016080243d0df36880029ed5e4005208018df009fc080502c6a20004093df2000aa119984014e08021a1007a108296085c37500002c838808028490036fc801e0803d85051408800c0d7460000e0c73617000004804e02b02800423710d4000c08001bb2124c48004,
  0x800301004bac80640800409005664811a5b6770001a7d85ac0034482f0400de080122903967880300802c590006a8806202d88400289e631c003c080026b05b554804e3d8750000e88186c0012080606b000eb080cc08005ab002d58808a071e0c014a10000670544308210076cf0012608005f30107ec8010080089b00288c83ce080433300882880400800c6d0091f88024080285d0019e0803c08007e10025c880120802abb0110dc806608007d3af6278805608832510000dc8058080006708002a50305f5003c080085f027d2c805c04aaec001c2e9074009c0285cc001e08007ed0d35c08044041d6800100b28d8000601de44005689dbe0002808005ad0c4b308012080a729006f3c802a022a88003c08007c37283a0808408024290302e88012080036d04536c806e08440350002a88040080489b0028f880a808015b50307f8804e08172750001a480200809cbb001b64806006d34c0010,
  0x800e21058c448078053d6c02180802c41004d8480fa080002bd95f6080a47a7c98004e82ea4c0022083c24d000048803208004cf01027c808805e3bc001e08001f701399880200a42419000008808827136800508f1bd800be36e10c002008001cf15afcc804e156dc0001608002650189fc801202f31000484583a0002a1bec6400021c5d480058080118d03241880aa08008f90019fc80ee08013070018d883c00802dc50017e882ee44dfcc001e08013d503a4d08008080055106e30080ea06f13400ac0801fe700ea0c8032098e96f00001080400a125000fe0bc6b4000cd5e81c0022080007f08000b5032359009217e4740058080a15300024c80621000007a00000800c08000c108004d501e129002808001c903f3d88062096ab402560803c970005b880ec080aa4d00187080f608019510c8b7c805845b64c00a405728c011e18621000b6448e14000c,
  0x8005d10139ac800a08006ad4d3d48800e08064f100190480101ea3d4004803c414003256ae68001008223e70007c8807201973400300839ceb00030c803608005ad02d858801a0815b230007e4804e02204800640800239027a50802c08004250171e8801c0807c81000d20803c053688003239e0a4004608027b3003a98800c087a20d000060803e1ac37400c41e6edc003608001f7999e70840a080080f0288dc809a0800a815485988002080c641001c1c80100804b25011d3c800e0528b8009c02ef9000220ef3f40024080033d0061bc805a2d951002ee01cc140096045858006867532800060803a6700134c801608002335c8f20804462f9a8002208003b3009bac804a7713400010080006d03f360803259ee1400cc08029a700f664828c1bb99401d00dccb4015c360d9c00120b509000402b75b0002c3069280022,
  0x728220006008006852b08608006a69254004208001c100e1f080440c46e8002e08002810add8480060800c730032a08012114d8c00e008000a701bd9c802403652c0036022e58004217f6e402a002a4540048063b7400520311d000300800209135270811601e80c0046080008311f2388314039d1001e0080085f003a10810e083b97700028480041303d40030082411f00012c800803eb640022067ed8004e0800757002ae4802a2a4f08006005ecf8001a0800e7d004ff4801008002c563699c80180832ef3000084809e080575f000b08800a08142e10003e4801e08008cb007ab880065fceec004a09e4bbf000008804c76194000243359e8007e2aeff400a2130db800141f10b000100804d5100117080b40bdca8007488ef20013608000df0ce8a480ce08020b101187880a80c13580438080236b03d43882be,
  0x80bcb700072c803270c2e800483d60a8006c08012c100c950801e0edbbc000a100001f080006525fb61005c080b99300903883880802755025428833c080033b00a02080bc080076d0033b88058080032b0636a88006082dc1900006c804aa5ee78000a08053ef0069cc800208000fb04240081120941b27000024804e080387d0015c0802a0800301015774806201bf88006a100000708000479c08f5001a08008290dc6a0807e0287bc00282fbf5c003008000e31f7ea4802c081507f00011c8052047c88007408002bd0b90f080180816207000160804601fe9c0026081abe5000ba880060800607086cec8042080008b08002e30379a900960824f5f0010ac80ae14f570018a4015bc016e05628000740801273008738806c08089b90013c082dc08001e708004cd00a499007e03875c0238084172500006c80b0088371d00007c800608bc98d0000508048080094d2d06a08028a36710001a1ab244000a1299a8004a0abba4000a,
  0x7c7d5c010219aed8013832bdf802947894100076053d54000c0c9f3c00de08003a1160d1081f40801b23185ae8800a09840c0068061894008206de6000020800bb746936c8028080052f1524e4803608006a140eae0801a2b721c00521651680030021228002602e49c0052080100f0029b8801e027b640002106d0800580e7018001829a378000e0862105000214805208dc4800d401d81000ee100002f2fda8c806c052dac02460810d93003930803203e684008a08370b1000058803c116240002e0861b7300009c806ece552800a608005810800593002c4d0116852590013c080258d0031c8804408085f9003550804811d100006c10676800780807dfb001a3880ca8584d400c80b7aea9000004807608071690004088002091088d00001c80221c33e0002a08000e508000f101c3a500120b49180096,
  0x806a2b01f78480723835c0013602dd74000608118a30008e880c80800119080015d01e0c9043808a5b6f000028816c019fb001d65f39cc003a0ebad0001e0800de50af0d480a2080055d007470802628fc3400060832e390000f8802a40e9bc002a092dceb0000108010020bb0008408001b119bb58800c082223d000090802608092e700c8b48004080044900a8b4801e14a300000e0816565002be4801608036050009d8800e5e8bec000608000490f66d0800a0a8a5c0012080169707b828801441f7b000540c63c802e0080130d00373881e28d05540246080050b08006bb004dc90046307fbc00da0800649002878828008000e50106f8802607df84002261d3580078080052708005d50060a900241fbdb00038080220f001c00801e3c98b4001e08012b500834880220801795000f0c801809bb14000c080130700219c801e5bee400090080072705b1a0801e0801c0901104c802c,
  0x989311000018800c08017ff078d208026aae8340028507a140006081727f00112880260800c9507090c802a08003e500cb68807808019fd0017d88196086c2530001a4832023558c00b80803d9d00171c80262c3000006408e668001a5dbd340082024600000c08029c3009768801808001754e1248804a0813a3f0003bc8004080008316b39c80080800fa3026ffc80b278556800740800c070055c0801c08002ef080031d015349001acba6bc003c0522d400100800503003dbc81580b41fc00d62ccfa000f8081246d000d70807202d3bc021009339400ac17952c045069726c001471160400a07bd25400482dc51c000208538e1000268802e4119e4001a7e0098001208008ef001b7c802e08016ed01a628800e0822f9d0000ac807608046e5002ee0803c26e3c8008a0831cc90000cc8032080100300c8b08022080015d01c22480320812acd002e588012,
  0x2074a0000a27ab24009c08007bb014424802a08019db0027008066daed1c00a4034f64007e0231b0005808074150018c0801a080062f03431c80f008003370075ac81920885b8001c08572170000308036083b61b000054804401c46c00280ad37c003008023630a773c803c162174003801aa8c001cb358540024080033d034c44806608000b306d3f8805a080166f0012fc802a09ff900006080dbf7002b14811a08005cf0a875080080802807002360803602c47c01de08038d5042c4881880ea9c800100800b1b05d25880721171a40066080028700727880120805a67021324806608016eb0033d8803c080006d1badd08024052e1800b6025934002e08000ad08001f7019261002a0802da9003bc480260578800024080080f01472880780893595000038800a080010d031f44804e08269b100022880600909d8041c08015c5002620800c0823b3f0000988024080043f0084408064,
  0x3b3d540026080010714e4208034080017b080018d013c99001a0803491006efc817208007cf10422080a408021b50015f8803c0807b71000da08012080357701589c80460800295013830800e72ac3c0024080102500cf44808a190328001008049550046388026317bc4003a0800cf103f9a880303c27a8005c08227d5000500808402213801c856be0803f4080582d000780803c080240504aad8805023cfa8005808231670000d8805c0800a7b33f400805202eb84003218d018000a022f8c000c0200340006401dc0003008078a1000660801a080624b000f7480300822cc1000be4806a0812cdf0006488174086b50012e7bb8cc008201d0d0006e06a4e4008408008bd112cac807853ceac000419c6a4001883bfa400443e1944010c0800dab001ddc817c08005db02f2848204080013d028dbc801824e7640034a831bc019a08016f70061a880cc,
  0x86523300015c80360800d21002ce8804e07e93c001e08003df05be0080140802cb7001bf8807c08187d90007208032080571f002654803c019774011208507f500006080480800eef167970838c0800137019268805a0249ac0016083464f0007f880209e6ea800346d84b000500811a55000e50800ababe74001e03ef400080c45c40004609ce4df00000c801205e290002c116d98003c0266c000b803645000b0080ae61000bb0800487bb3800c808067df000c3880221e3744000233f470003c083f4ed000098817810795800020fa15c007005e9ec001a0800a9305ff5080520803a15005454805a08000711277e8805a080696b000bdc801402f4bc062e039480000608006cd071cdc8032080d06f006130801c2d67c800180222a8001a080ab5b0041a4801608013272559188192080092f002c1c8024bfd12c000e1df140000a,
  0x8c1d2100002480921ff0b8003408008bf01df4080062a8db4002c0a894c005a08043e702ee688024080dc7b00196080280827c9d0005108054080bab5000768808c365050001c08004d5007788803c04632005580801a2d03b91081fa080006d3595b4803013229c00520a0d88001408002f9097ff080420800dff2051d4805a0485a8003a6bf994002c7cae3c000c080f06700075480640c42240012089ac4b0000188050080314b00abf88046819024001e080021d0abba08080080055199d5e0802a60fbb4006c1f8a2400dc080004f56e35c808008037c900200c8010080350905bd1c808c0800f4d002024806a0803b0305dcf0805a0804efb0294b480360800f4339c69081be0801a3f000e2482dc080043f0d1e4c84480805cd10019bc801a02d9680054080029306ded0801808000a70800115023a81003008021c70006e08076084234002408136f900383480320802a130ac2b88010080040f7862e88012,
  0x248ac013e0800b99224da8817408011fb01b000807808041590153f08030128730000c02a2b80026087c14007e0de7f0004808001f300e740800408010930019f884100801a2100ae68805406fd7000220808d5f001b84800808000ef331e04808e080017504458080140c071800c60807fcd004a74807c065e4400180983ac00560808333007628801808076df000b38800414214000020c29a9f0000048022080de41001f08801e06783c0072080092b009e28805001b068005a0809ef5004d2c800a5537d0001a080217300256480a0080030500b19c802002245c0036072e5000541f8598013009c4f8017c080a91300101083f408008ef00ad5881dc08536e10000508034512b98004e1eb964001e0564f000020806305002354808a0802b8d0016588084507370001610608c001433e48c004635bcb000b01d82b00022,
  0x15f1800072b5f71c002407c59c00660800301005358801208030950196a48044869c0c0052075eb8008a082888f000114802402319c0062025298002e0800f0b095154831a2f7388000c089efef0000b08178080002b06978080e008017e900fec0815a0800c830302dc80143105ec00160849c6d000048800c0d5ea000300800da311e440805c2c3588000a0803d8500060c803c0753540008080028d017be48048637c1c00cc0802bbd02681c8160080215f004d9481520875de500002080ca67dbbc0032130fd8000c081c6db00029080121d2c84003c080017b0bbea4800408002f50093fc809e30bf30007050e4d0024c0800a97530d48806c0268e0014c02cc080024075dc0004808052ab005d70802a02dff4002e4d04000002080010d0288d4803a080a7b10001f88002081391900292c80b81672d401400804de102702c8118,
  0x71051c00420800be901379880542456e0000604ac14001e08f3d8002a0854a5700008c801e042dd800486a3bf8033a08031190912b4803808027ef086f448018081254b00016c802a0800e7100a87080ac347ce80096080204700fbac806605b5c0006c080bf80044080571300442080720ed87402440800b1501cbcc82b21a6f700006080aa4d0005dc801e080a9390001688032080013905f4ec801c1461fc00140800aa9022ce4802820496c001a0800acf206000803c52dc7800300803d4301f358801007b108000208083cb000604808208005d1009600807a06614c00ac61a4b400540471b400b00807e410012dc80cc080021d080035f03b405027c96d30c01322c4ef801f2098824000a0381c0003e0801d7b081fec800c1a1dac001c0810a83000744805c08010a512348481180802d8909b3648030cbe74c000e07c5d00088,
  0x83b929000420809e080003d04513c800c065ac4002a08567730000b8802406973000540806a0700e368804e01c39c001e080006b08001b704ab91003a2e21740068081c45f0002cc802e9b5230000e0800239957f4c809c0a14183000014801208016eb03f87880600b9db8005408079250024d080067b7e7c006a25afd0000208139db000fbc800677b100011e092f94002c30f9f4000a3c4f68002a08042230055148002083be5b00020080340802e6f065c28807e1000025160d6480b61d04500048080a10f0009e08010080003b436980800c0802c2f01bc78801266860400080800d1f3d3fe48048080141b04b2e482bc6ac49400362cba4000141da1e800a60822a2700056481bc08000ad0376ec83660238c8006c080de4f0036f08084158418001816f8a8002c031be0001008608b30001808092971c8c0054080b7d1003164802410f5740030,
  0xb644d4007a0801979060da0801008000c10ae600803206d31c0276080605f0019f081d84e2700000c0807a1b0011e880380800b992ba408806c08004253b5360805a143c2c00ae09aac3d00001082f843e4e000ec0803b39004408802e0803b5f01dab48054080041901137c80540800e6b000fcc804e0acf80000e080040f011614800408024f7007494804a646708002e09e2ec0042355a28001408023f3007ac08012026524001c01fc5c005c0801ce1006704809c0369ec01f6080247f0ec388817abf9184008408000b312323480720df068000801afd8000c080065b725080802414d6880016a207d4001e08070ff00fd5081c22bc8b4005c0bae44016c0802fdb018edc830c082a997000774802a080002f0ea150800e082758f00045480420800c91234970802ad86614001208098bf00c4b8800c080159b02b4608030b0c840002a08022bd0226c48046,
  0x83977c01fc034d340174080357b02847c81fa08d3fb500002881e41353c0000e02c05c001608006df00a758802a08001df00a31480026cf3a000540818883000178801e6b6d8c004808024fb019fdc800402067c0078080c6cd007e9c8096080006d0340c880c8c11978000a11eecc00360946680002080170f02308c801c08007573788ac803e0229c0006c5fc668016208030cb000494808a403df000a80801ea10137c0800a08003df01d58c80841ec8dc00bc0809d2d00077c806608006f1009a6081540853f53000078805c0800043080008b03ec81401008005a700d0e0800c080878f00f618804808004a3011b388198080025f08923881ca04480c01e0080454100056c80644f4eec004a3006c8001c032460003e01e50c002e0804e8b001128802a10845c005c544edc002e080092b007aa0801815ed9000bc080059902c858803408010fd04d7f0801e,
  0x8000e905385c801a01b79000100801bd90476d080d401acf8000c759890002808000a70382e080aa08069650009d480100a42a400fe0800337080042d00a5110154080230900286880062eb0e4008a712728002c0835acb0000d08048080067f1b2e00803c03cf08025c70e0f001d605ba9c0006080399500ae2880540804b070395f0800401f4e80014d927c001a40ea0080184bb1610002a01e72c0012500988001e08053f300b1e480482158140014055994000c080069d14a83c80a00802e7f00372c80440833d9f00021482a0080628300032c809a08577000ea4d53d401a609e290003c08432df0000e88010080002f080006506c8b90098083c371000098806c081afa50004108016083c9a70002348024080158f173364800201aab80034086250000227115c0006080009507fa80800a08032d100585c801808023bf001c44804e0248a001e2,
  0xd4d8c001608001f305a9a8803c02edd000c008002770228908006080957500038480261a4448000c080016769f5008022080108707ecb485ee46c1a003cc08000e908001370391c9000608006fb00e4fc8008202714000c08001bb0089e480120800e9b001df080240800083822448803a083a42300009c80263c1928005808088a50012a88050190178000408009e30043508060176f70000e0800f594417dc803c0800f6711a214800c19eb6c00180227140082080358d008af0802408011d1038178800819bf880094ab2f7000201597100042ca1d9400ac057594002c03914c01260801a7d00641082e808037f30004a080d056bbc000480803f5f000390808a12c74400780800943164d9c80367cc440009c0800c9509625880121225a4003c08023d5002fc4810408015b5122abc803c0805fe7014efc80402adb2401be2f4f10010008287510003f08036,
  0x8003df127f748054080183700540c802a0ac80000f8080077303cd9080160800c4187e6dc8032119180003008050c902c620800a09683e900000c811c0807fed00304c803c454acc011803b2ec04d408039af04adfc81ce0800059080007f104a79008a0800191080059501ac65002009307150000148012080a5a30018d0800a0287f4001a25fc180004093360003e08034a500aab4800a080a1c5001b3080262bd95400109bc1b40122341620005a2bf10c001c0801afb02b88480080804513010c848030103e04007c080271703993c817a0af2a8003e0801fa50ccb24868408029f300175c8004080ab07004bfc806008002d70056f4804a21df480094080094f4b73b0800208004b16ce59c803c17ca940024082bae90008d48028c1a99400620800c6d01eab880102bfd88002408033b9001ef0802a099413b00000c80380812235002a7c808801cc44004408003a1501efc801c179db40014,
  0xa006d700000880760800527029004800246bcf8001608019330688d480540249fc00960801039091db88128283d7800a602dec4006e0804e1d030200807c083298900004882e808ae6df0000a881dc208d80015a0800209028a6480f0447e4c000c08136250002ac80842a702c00a8d7d2f40002cdffb8002408001af0bc4d0803081c89000720806c73000764805208012972cc5f8801a06be54000c55b28c00487e3fd4002e1bfb70003e10e124002e0811401001878801856fb98002a6d3af40030040b0c0044080177703b3e480e40810f330004e48228080085916bb9c81da080016f05f90085be0bee2c00060808563001b08803407a6d0000c04fba800125b27ec00560b3cdfd00000880460800119080042d01d275005609c72ab000010800a080cf890023c48030080028703f33c80600814fad000aec802c83e33c00161ea968001e,
  0x3b03c049e0c6358005a5b5854002e0812f05002b98804a03f844002e04e1380014c5ff3000a208001af11f41c804c726c9c000c08001c9953d3c803008114b9000d8c80180800133080016f04623d004ebc133001200803229002910806ed5925c000a080012508001f305a0c1001403a2080070896688004808036b90004c8800608044db01ce0c803604fad000080802eb10109a0807c0800a2100361880240d21e001d00278c0016c0800b150b638881080802ff9006168803c084259b0002a084ce080017b1d391c80021658c000a8080011b0af5b080460221ac0026080043f02a0f8800a08001bb17064c8026080483d002d58804811ee280054080800f000200803a08053810148a4801a63ce9800540818f6100119080060802f7d000fec803452c95c00140dc9c4001c081c94f00072c800c0802f0b00d14c8002080008303fdc0809c08476dd0003b8806608001010672dc802a,
  0x80017b0f775880260811c0f00067c80a81112e40046080031d00c81080360800647501b04806c08003a10060cc80540c4a64008a08c869b00009080140800af10022a8801e29a4c4007608006f7b3fe208002054e8c001006548400cc080038b4d247c809e0808d5f00c5f8801e089a1c007c0801e3d01322480140800db702a1e4800a0810b950015d88038787a08007c4135b000600800aa90d0a7081520800c5b00904484ba08167270000d881e608023e300f87c813e029b50005c0811eed0000e8800608011e700148c801e659b90000408066d1004f0880320801021002ec480060803bf5001e28801c08041f3001080802a045a7400440800ec30012648052080042741a000807204c5fc00441f8c94001e60c4180034080013901d91080140816b1700131880c633ae7c000c080132d032c2c80d05c2d3400e4156bac0020080310302a11c811a0738b802400803383018ad8802a,
  0xa3a48005a7863c4005e2b1778000e77e634006408026270b2cec8042080084107416080140a1fd99000008809c0800cc70017c080be0800a850568ec833c0806989001b3c853403e27400f00b22b40014080cf5f0005b4803c08003b30085fc80341617cc0092083b8390001488036082fa5b00032c80100808ad7005e5c801a28cca8000601c3f400ac0806f3d00213c802659f58800125ffdf4000408009f71c7e8c801208030910027d88008c305d8004023c86800140a9360004c080b4c7000a688050092bf1b0000388022036a14003208000c108006d90188010172d05d5c01f2165dc8000e0800eb90330ec800a0800d0f00dd88802c08001152b0690811e0801e4d0014f480bc0801b3700244482ec2cce14001808046c7005d24801a080063d0382c0801e0800f0d010a2c80b40e018c00a208077ad0009e8800c01c6c0001801cff0002a09cbe40052,
  0x800a63ac41c08056080033dc7025c803a0b0b2000203deca0004e080149f0360f485b0082b54f00033c82180ace5c002e0800c91722568802a0e60ac001a081c675000bb0804c080094909efb880a80808357009c78811a053d8400600494940012bab010003ed88a74001297b610004208e9dc000608000430429a08058080349700129080200802b3f0016d0801608001f7117fe48066a2be9800300b4a3800142c5d900058dab380002a081133b00186c80140800aab0017e4807e0288b800600800e4b1bd2e8804e082ff57000494803a0800097107598816a0811d3500040484540811ce9003174815802a8a4001e08309190004708028189180009e0801bf70b60b480644ff0140032080065b06e6d880ee1b44dc004a080025101cfa88018080a3c700c4a88004088d6a700003080020e921c000402c2440050091fac004c1977b4001a,
  0x133ea40046080006d6a43e8800802f668002847f148004808000a3032a78808c04088000220804cf102a6b480540800251484e54811008006171a51e4823208048b900bbb081c20810c670003b4803210fe98001c0735f003ec8d0ef80018080f91d005b58800a0cf474005c028f64000c080b6ef009944800608000a702a028802a019dd4005808051df000594803e194768001c08874000b014a26000882af7b000680cb500003a0d64dc005a3f898800e403f93002064f975c005e080d4f5005bc880d80bc6e800b408023bf0bc97080a408005d175eca88042080678500100c801608029030037c881e2047b64014808001af048ef4800c0efc34003e0245300054080148d03dad881da0808ee7000d3c803c08055c9000d2480be088500000217c15c000608002770b8f10800a4165a4003c08004250106448012,
  0x1a51a8003c03a070007602d3cc005a0800d79075090807a08015910e063c802a0801c2d043fd8804808003c74b3b488024c42c50001c41d258005c173a40005e0801319262404809c080078b08cba484c4c1f3cc0106080154900199880e409c630000241516c000a0800557004d888074080005303ad3080607f04f00024106378003c080a1050007d0801c080d643000318805c2f4680002a01a65c002a0e90a800060818eab00017c800408004ff0032ac801a08bfcab00005080a8988c40002808cf9ad000030801ed954bc0006080d73f000a0880aa0804c930004dc80f0080f8e7000214808a6452e00076d4a51c006266f050041a080006508003770387ed02528804380084b25bf0000a080028d15c3b4808a02cef8007a08017d501c2048082080025f839970801802c280003608017bf00411c804208049190159308036080b4c10004d48008,
  0x8043570122048032081f9a3000100801808000df32e610809c080022d022748801e0afe2c000609b367f0000108012081365b002eb480c4080763300c7d48212080007f161d80802a54013c001c0800bcf004bfc80604e4eb4007208001af080062b00879100e00802d1f009190822832dbc00006d61f3c003c08022730acb5c82160800d3f00a03080040f6bb80006648b94002c080222501e5bc809a74e11000620807489000dac8160312e4c001a080730d0030588022cba2c40042026010000e38c71c002e080f2bd0001c880de080742d000b048096041370013808018b914e6e08168080085307317080de09fc9e100000c803c0826e73000774801a0c1a98003a080028d0137ac800e5dd71800240915100048346c0001f2080085d01312480961730f0021c080b4170003c88072082e37b0001fc802803513c0102082caa9000780800c0800ae5002958806e0801b4709fa0c8012,
  0x8849a7000090807808073ab001140804ab3060c00280849ff10002f4805a3551e800060a15ec00a8396d440056080049300826080181c1e10005ac911ec003c2086c400120d9c60008411c2a801241d4f9000060829fa100021c800c08014b1021ce4801a0805615001c2880cc149c6000dc080067f04540880ba08a14fb00006c8056251c6800120892bcd00004480960800acf3a93d8825808215cb00012882dc0833c1d0004d080060808ac70063748076080017b2b0d588006689b8c00e062110400400214a4001e046a1000a808000e508000fb31a1010014080358f0011f88004095d59b000030805406d33800420800d1301e81c80127219800008080439300041080ee080565d000fcc837a0841cc90002608040082c7a300006080080800043080018d09a1510030ac3d90002e1f623c001808001f70551c48024b64ce401a408095b10012b4800608020650329888012,
  0x80010107a750803a080df730006cc810e0803ec9000f00802a635274001a27c3f80048044e5800360812e6b003c4480ea08033c1004078800a0964e9900000c806806df7c0150081036d0003dc80100800065b8e1bc81aa0800d85060bd080a8080a49b00252081be08021b30255ac813c17af8400020803e2f00956880de0800d3d002944802404d6d4007808000535e1a64800c080032901450c8082080136700b7d88024080d43b0016b0807e15cbf4002403cec40336028da000021771fc00b2080191b01c1b880120800137113c1c8008080547102cf44803c0804fd9001e4c80722232f8001e1777cc007008c271f00002480300800cb900204c80741cff64003c03cbfc00cc08015d7000be4814a0800c07006b60804c052d58000c08093b300195081bc080150500103881c80802a2501e2588134080028103004080420ce08c009008010870c05b48330caff7c001c63f21c002a,
  0xaf668015c2b68c000ea08f1ecb0000248026080043f5acee080160c627c0056056fa80040080146b007cf8806e10b9140010096ad0b00000c807a081b7bd0004d881ce2276d402be0c9dc000a803abd000240ea248002e33df1400720367c8007208018d9005b1480507cf97c000a08023e300495080d4080b38700042880f0080550700860881f808016d925f22880040800305011d3080240763f80050056468000409a620009c08011a10103f880420802c9f07a16c803602ca1800067f63d4001a082b501000118800a0800e870b0964801808026150010d4800e0808369000638809010d01800100812409002928805a4d7dec00fc0812e770003fc8096080015b080039701a40100fe2f743c0220080062300579c819a0808351005750801008035d5000450800828c0a000280801e4d000b1080120800a1301de5c8098080dc75001ef4800c094ab4008a,
  0x1ee1000a8080268f002880803877f27000ae08089b300301c8160112e8402be08062dd0050e88012080015b00b3c48026080e8bd001a388010025e48006c0a5f30007a08102170005bc80300802f4d0a027c808e08050770013e0806e85bd6400240801931007bd480540d8de4001e022f78009c08007610b91e080b808027b908b1d081a008a4ae900005082441bb1d800260a3e7c0004083de4001a02a3e000420af09c002209ade800380824db100045880100d612800200801723002bd883f008018670024688064080a8b50010e080363a51bc011c080025f00985c8006081bc77001a30804008022a30b8a70802a080aa59003ffc81765f8550002e080035903af5c80260803b9f000aa8800a080657d001074803808001753e5bec8004183984008405ff6400a8b5899c00ba1b3db000eacbb824011c08b9585000044805a1e7a90001c,
  0xccd17c001206b9b80020683db800780800f5348e2a8800a06a2b4000608001610368b88036080101f076a94800c826ecc009c0804b3100765c801e02814000b40819283000f78805c03b4e0004e0730dc019208008c306e42081f20570bc038e080001f17eda080080808077006e30800c08eca7d000028801608018070149ac80bc0800101021a34802a0800dd500df40801c08a4fff0000788008d64ab8008e05c3dc000e08036bb00cdc080540dd078013c0800859003960808c8cea9800060808a19011b34801c0817e37000cb480240800f2504830c801a631708003a6015840024080650b005cdc8248bf8e74005e075fc0003008004b10a46a080aa08028f7000604803a0802a83059328803208003a100618480180248e40370ac7d9c00f8081d813000a64802814ec2c003c7e0cfc000e0800ae7025c7080c67aedd400100800c5b011ed4802a,
  0x80071f00cf38819608006f70037448078382ca400061f1a3001021142f400aa0800e710412b881e408020110018f08012b2cd3400147bc9ec0082036240000e08006a30345ec804c08052e5010be480960385e0003208007cf0042f4800a03c9d80018080429700112880380627c8004e0803341001d3c808208399710000a880fe0800191080055d01b04d03289eed64000e08006650b59c08010252ba0005ad65bdc0108270e04001e0847281000060806008034550005a0801408004cf0105b8804816e6c800100808189001998803816d228005a1c68dc041e0801ae30021a8800e40139c000a080005908003130390190020082f011000808802e01a8ec007a080741b001d68801208000ad0641cc805a03ba100034080079f00673880800237f80040c067380062088aa4b0000ec80100800b11004bcc81100b73a4004e04acc802fe03a3140030,
  0x3b181c015238ad7001b641cddc02342db1c40018080006d12d0ac800a1ad82800b60800ac115c82c80040fd26c00720800ffb024e40801e08001fd068c64805a041010005a080d2110004a4805a13e64800021d2f540016100005319cbd880a8d83df80036081363300050480140d8244004208005ad3e977081060806e8100060c812223ad0000ca01c9ec006e08113ab0002b0800a0692dc008a338fb800302120280068021d48001e08032150017b4801e0800943003c40804c08004450108d882d20450f402a60ffcf80058080aced00091880180801ddb00a1e8801a0487f400ac080015d0f4c2c80180801247047bec801408004ff0bdbd4802e077ad8003e080941300de4c804e15a400000408043af0003d8803008139f10024a880b40504f00002172b1c0018056ef40024922c7c006a02b7a00044,
  0x6f7ac0003636692c00069abc0800186ea4b80018080201b0008a8802402146000220801b73033ad480b608afb41000050801c04ba38009603d0bc0036020820033016be40002008017e129f1808030118e2000107a3d00007426aae800826d914c0036075e88006e0805ebb000f0480180808a5b00dc348040024a14006035b98c000214dea8007c8ee7e0000e0282a4006004fb940024332ee4005408002c50c8984802208636a7000030802c49cc18001e07f4ec002408000b504f00c800c57f454014a11c858000405a24002540202d8004812b13800340806b87002be0800820fdd0002425676800400800c890247088002080010d080010f01937d00a60800821024c48800801d528000603ae64001c30d26c0084228624008c0810edd0005848118,
  0x1e705c0036083d65b000228801a080c349002eac800ac03bd0003808002a507edc0809c4ac15800120800943111f448010081810d00045c8008186374005a0800377013a00802a06308c0024508f34000cd3022c014a08044ad0019d8835e100002b3c9d5c80a40cd490b00000481a808031ff0622bc81c4b1c6ac011e08088cf0001e08032081a9a700035c80700801357060da48008080e4c7000244800408002ef0067ec8008082e4e70001b4804e79187800180802ff907d9a8801c938f100050080396b00f59080701e2d900030132ab00012080cdc015c109be400541355dc003e57bf90008808001f34833c080089f3190000a084a94500006c80200b926c002a08026dd00137880ee0800cf7011f1c81c20800b9b040038816808319db00007880de08039dd008a6c82f4c84b7c00022a3f5000480806e770006208010080293f006f00800e0801d5d000e848012,
  0x80009d08000d305df7900a4a74bf00150082d7c70000d081d4904498030c0b3b70006408213af0000a880de0800d4f0030b480540802a97000a748024088421100009c803056289c003008011c300198c802a32b998003857dcb801080d1198002e030ef400660800061083d60802a7356b4000808006d35e2464800c1ad08c000ad22cd000307820d00018080006d08001013e430100e00801319001dc0800a4a8d3401920800a75002f5880a408ef34b000040803ac67824001a6bcbd8000c0804be30046008022080b9ef0005f4804a0801ac906c5a8805e08013d9025bb480b46af3d401140800a310021cc8138080571f003f8483ea092818b0000188014080b40d001070800c02cd28005e0806e030007ec805408011a540fc148006080024b21f9d8802a0800ceb0129e480083e07bc000c0811d0d0000dc802a0a55a8005a03eeac00483c733400ae0801b050012c8800a,
  0x3b69800100a0398003e08126f700063480d2d99358002e082fdc100054c800208036b90011088028080305b0506b880c00ee488001e0800a850038c48066b69460003608045310009b4800c080354105d9e4806e08006ad06fb8081660803f650024e4816296b010004e0804177005d0c8002535b5000060330dc000c055ba400220800251012bb883f20801aab04deb4800a08fcd0001808fc40000e086b2e100005c80160801733152bc8805612f37c00dc0800ae7005b2c8398919a9c0082205da00032916414004e08031910005208070080002f2fb2008008c7a6b000220800c5b004fd480300800d3d002e2c80143405bc001c0801e2b01bec480600803a670011648092737cd8003c08000d309e570806c1e8348003c08f051100004080ccba0d48009610000251d097480580803db50005648050080fe9b0002bc803a08004cd70f1288042080036d0070ec801e,
  0xcad4a800263bacf400286b2074003caaab04002a080ed59004c8080a208001c109e5a480380fa21c0018dac15c00600201d40046080030107c83080320812b6b0022c4809004b7dc0054c2a584013808043af001ff483f403ac4400c608004ff0bf040813a08017272c552c80360800089080009703152100180df790006a53ced4000c080059f2f30648002080fed7000440806c08013c3007fa880180812f91000148822e028cb4006a045ca8001a08fc6c001e1b8248002808021af009a08801209946c500000c8030049674004e08010af0188b880a27ff65c00ea080629f001f5080e02b89100010080011b0145b0802c39a208055ed55a1c0010036f84000c021624006c1ba59c000626dc00000808002650338508006080103d05a02c809a36cc3000ce151f64020a0801cf902e90080180805e750227b0803c,
  0x800aa9011de8814808017ff0016688006080011b6caf2c800e080050b1cc210802e38ef5c04aa9c4ec0002abc754c000e0800083080016105e931002a082e30f0000648012080052706f5f8804c08518a5000240803801dfb000360a50a4001808015971d6d8c802a08219410000a0806c0800841008dc88034019e6000361b9e1c045c1b8d8400c0398b5c003e084a5210004008058080202700ee50803c087790f0000d8801203c12c004a2f3ba0006c65f8b8000601f91c003608000c74ca570801e01de9400460801cb5055f0880020bda4dd000004814401ef4400340800223006e648032028690012613e3dc035208000470866408176081b38500046c8034060b940008106f7c000cb0d1dc00a00250bc015208004c104f1608208080003d04c5f0804a029a8c006a08233a10001388006080b92f000a44803207fe580004aa33d00144,
  0x3364b4031044f10c01e208006a30028b8801e0816c99000a6c80220b37a80002080b30300894480665a5fd800340817cdd0002a08018080121d000ed080020800565006d2480e40801e8f009184802a080576d001090803a02904c000608025730075f0800608005cf003714801e08608a700007880d4d5f2e0013c2e3398009c0800fb30047d0822205094c003c08005150e6d84803208007ed037eb08004257f58004e12cf5400e6097039b00002081ba083532d000084810a10b6980190c56958003c080014ba45b00801e0802bfd0008ac8044039374006608008c34bd610800c5ec3e8000c087d5c90000408024080023908003470100b9001c08000c10153c0802a0807703000294800808059210008ec803c0801f490f7324803cdb1804009a080047f005ad881400bec18022e19f654004608005f3006090800808001af077b40801017406000cc08022250bd7c8805408001c10bda20805c,
  0x26b5800120c71a0700000480065bb178000c080011b00c94080a808000e3177590803403f22800260c2b9c00820c964800b00d14f800180800ab51e5108803c6890f000180805a6701bc8080880460b0000e0848fc00104b8bbc00e00800c1101c3dc80160271f80116080e4a900019c8016080051500729080720c192c004204dc2801343c9460022c17b968030e08017cb009e5c8172ce68c8002a0801c55051b4c80060800067026718801a1a065c00b4020164005408037010025ac8024087e81b00004480287e00e400360800c9103cea08024081c4470019f8800e08004090818a4808464ce2c000a080561500a320818803b45001600bd9300194058628003696a754004e1000017dbbd20803408000970248b8801e1aba040026090508900005080ac7023d8002a0a0314005408005cb09ee748050,
  0x8039e5004564816e08004cd03fa4883b425f3d0004808009c758ac008036080121f00cc4480044e2cac000c0800593017c64804e083b7bb0004f88014b53db0000c095d6790000288004d9a4f0004201e8ac002c0800d8570382c802e35a9a8002c081ca150001008042080001f6fc73c834808000b30b1274800a0800b8d0afed88008104548008e2f66c4000e080061f5b3190804c019b18003608003d1006354805008164400040d478400420808a19008820804a080169300596c80100befa4001e0d3b9000060e964c000c0d60d4001e08021e90007b08042876f84005c0800dff0038cc81a81059e401da080229109909080f68c3064000806f3a400120800679006a9080340800e0900295880aa080145900292480246d1f6c011245f61802602ecfe80148029d78007e12a95c002602aeb000a03dd25000d4,
  0x88052000ba080857b0013e480040e0b5c001e0962ef900001881020802af10007bc805a080005907d550806c08002dd0592388024177c90003808119e1000460802808001c997581080200802e390047f080349a5f480078080035f007128801808020ef002cb880a202ad8c001402ecfc000a16f008001251aa64000c09e034000e0863b001360bc544014603a1d801800a1ec5d000008818c080030100e560800a080009701abbc80147d260c000a1d745000a808003d701260082ea094df710000348054930e74000a080aa3b000bd080720801c2700759c80600845f53000054801a059428005a13e6ac0010083593b0000b480203910f4001c081d5390004748012080029315a36880361bbea4007403d94c0040080991f00578480c83ebba401de0825d6f000168800c08032090038708096083cec300018c807e08590530000d8801e04fcec01dc,
  0x804e4f000870802008049d30009508016081fd4b000804803608004550cfb88801808009ad328d88801e09d11c002a0808759011448801204ac64000606be38005408003299f120080200803fdd045040801e0801d75063e2c805e6c4f98004a20126c00a6035b080006608e2c0012080022d008268807a080a0b7000734815401bffc000e08003b9080050b00b3010004088816f0000a880c6a7100c01f80a633ef00000c85580801fe702262c804811f8a4004421025c002e08096c1000648802a1f9dac000c1494b400020361e80024052760004e0836a090004f480180800449017cbc804c080028d237cb4800c1492a400148fb22c003ca99034000c24aa84004e08000fb029770816608153e3000594802a1afe50005a08000bf06b9f4804e080003b08000b5175e6100600800fbb02aa20813a08002ef0eff548060150bfc03b4080061f005a2c82a60904ba3000028800c,
  0x801a7b017b50801a08fedc004e0c36200042080024b080028700947d000a764628000c1bb070003e5285540166080041b3eb908811a06bc9404620800fb5038850807e080006d0556a480140804627000c1c800adb4188012213d4f4003a65f700001a0800101080013701b615000634f6c000640800035093eb8801408011ab075cb08040127d1000a40831a4b000068800c0202100072080037100b23c804252a0a8013802fdf8003a08004c1005eec800e0800a9f019cb8801016d6b8008601ac6c0004c178ec001408000a304eae4803c32bfe402d60d45b8007e08001f314e8bc801c0801ead000a5c800208117ef000f5080042725380042080001708004190e00c5007a0815eef0003b0802e0a9ddc0006080224f008b0880380800a630f1018801c0802719003cc08084698ef804220800af101853c81085efabc00060805e2100d978800a084cb11000234802a,
  0x8000a308000b57c60e1033c080031d08004a9007ff9003e070d5c003c081b9110000ac804e0801d7b0020f8800a08001f3009f248014080062b0052e480843dee6c008a17e940001608d5e630000248254080912701210c814a4bd43800602e5268002806a9380012a0e96c0062146720001808263690000b0809a08000e3063ffc807e0800b2901a100801847a1500002081d02300008c800a1434a800141cd81001bad344cc010e080001108001cd8b8901034e0800139022eb48042080102b0025e0802451d12800023e4cdc000c2ef5dc002e19afa0011a07aba4022e020670002004b290001c03121800d408036370809b08042086367100002c801e0804fbb000890802a08009a30016e4805a4cf3d8000a026b74003e07c5e8000608013072e576c8018080427d042d94801e080615b0080608016080063d0ef4cc811c08007f7028e6480340253140012,
  0x8006df0035e8800c080071f466b90805607534400240c218c100000480188f408c006608190d3000500800c03002800060ca66c003c0804b2500ee5480280800683003bac80480942b400140800ef90047cc803608071db000ef0803a12d8e4006e0b01a0000601fb8c00fc08090c1000b5480a80897c0f0000bc8130080325d00168c803c057d2c002608021dd04544880ee08043eb0103bc82d21b4e28010e080481300100481ae080116f0a893080547224d8000608005951e300c803e085f297000100800627a7740040080b9f9000864800c08014b100e79c836c02448c0002080017500a18080160800577053db480060889c8000808069a3021898802a037d0c008a0800c6d08b2b0810e08003f50101d4801003d7dc0014048fac0022ab946800ea08024dd000b4c8038081c7630001b4802490b2f400ea0831f610005a8801e6c79e400ca082239100115881ec,
  0x1a1e001562cbd5c002a01d620006c08008591ce968805e0800ddb0011c480420bddf80012080167500221480420814321000ea0801a04a95c00ee81f450001e1bca8c005a44bda0000208021d7000c948054080077300667c805408101bf00047c801e0875a150001108070080015b0152708044026a6802826bb26402506caa4c000208040b1000bc08022080022d06a95c80144087f4001008086d700768c802c0801c81003cd4800a03bf5800600845efb0000a880060804c2d001af4803605eb9000d841cb2000269bf0fc004208a274b0000d08072033fbc005a080c0d300023881a80803a6300073880a80800b030bad38803c080152b237120810403e2d800ae48827c00420802d1f0039f880280801505002b98848c124ef0012c0800ec3007d888008020b78000a08004a90250a48038080224f011adc80242cc53c00367511900034,
  0x20138001c938af0067a080164506259c800c08a3f4000c10b4e400b20800943145578801e0801af30121ec8032080189b16a968805e76107c003c6e05d4001a137a40003408008211872a8800608000830689f4805a080009d08000e309c3190020c0e888001c6dabe0001eb74df4001e08002b3097db880180800f7f00f0188038080029504b05880042ece00003808001bb0e9870812c0800241080074b008f690022b9c04c0042080025101f410842608016d904c5548086082808b0002c880d2080625f01de7c801804a92400100804c6103603c808c080739f015f4c80240a05dc001c080a6f10091bc8024080275502748c8024085512f0001a4803e4cfd8001320258f400cc080bd6100550480162656f8003608001a50223d48018521b5c00de080380b00060081860800d21390c0c817666da38029808008e90102a88150080599f0025388038080002f0602f8c0120b957670000048042,
  0x403984002208004d50b25d8802a0803b9b041d84803caf31c4006656c2b0000c1f92d800d222926c0038081cf99000104803a034590003818a36000540805b8701577880a0a22d1800a2d338e4002a082fc7d00036080448f7668000a080b0050013748624084559900011481f208017f300fac88062080037100aad48066080008908004430476f9004808032b300cf88804e08008210091b4802a05d8f8001c08000ad080061f0357f100020800f530031f4800601fc40009a08002b300753c80080820fb10006f4804e0800fa100d5a080043440e800780803541001a58801a08002c5080074f00998d00424822d000120804337000694802e080160f017970806e027b6c001e09dcb0700000880220e0e14000208002e358ac90801e7c9514002808008153eee9c801a0880d53000050801e08000711463ec805820fc94006e0806cf5000308801e70bbd4009c0801d3500256480ccaf28cc01da,
  0x653de8002e093f31900000c800c080afc00a80805f27006c9c80422cc430004a0802597000c5c80a608007730021f080861af41c0022080085f4420e08080080002f08000351d8c6101061abfd4002a08004e181960080240815f3d000ca88072080b8b700015c8032080ae05002ed0801008001cd0348f0802a0795fc00500800cb50048d480d004842c000802ea1401180f680400420963d8001a0803991001c84801c05e6bc002c05884c001c080025f0921e4802604ddb0001e084dbc700027480160a98a801e20822dc300007c858e03b09800587a29c8006c9787e0002a0801ff314bb0c800608124cf000180802c0802cb70017d881240505e00038080a2a90018b080de036e8c00160803d43002ec880060800ac10031ec80304aebcc00b6089c719000050800c31f3e8000a22fd64000808002f9285e74800a0800329b956e080260c8ebf10000048024,
  0x800161080036d01291100346856c800e0080002908000c5128bd902e2082dd670000a480fc3e2e74006a660378002025b0f800100801f4900dc98800c0223800030bf96a000b60369d401303f67ec011408011ab001c5c80e00803d97000eb4802e209c70000c0802b6d08e548801408004550aadb0806408003a905cc58800208036ad000e8c80426fdd80002a0afe6401540822db300078c804408245dd000514800457416400540800133338a8480c2033b18000a080890b00176480020800ad904c6f0802201d88c016e5af150001808005095368208248080322904f73080a208003358ef75c801c5ca35400120804ffd0103b0807808008153f26408054c1af580006080027701d7cc8050084cb05000064803608032f300c6808300081ad31000580801008001cf0b70608038025e700054045d780064080007f0a428080b00825def0000e084200800b8d002da0805e05b9740026,
  0x800be101243c842c08021350063ac806c08236030001cc80480800115016acc800a02b9500012153b64000e0807781003410802e4450d4003605c718001e080259f0c8c7c801a979028000c0800b29013be08028037cb0006608001c9080022300870d0012607320003e0800e2703626c8030080f2c02940801f9900210483ea20fe280004080eadf000300804208001cf08001f300df75003608099bf0007508024080005909ae18801a08016931f1cec803638ca680010407ce8001e083ab5f0000b4806c15ca2c01ce08007c30070f880020800e5705f02c804e0803c17018b7880540800d132ea0f080a001bed000ae30e16c001e08150a3000a6880540801871001f508006080d2400384dbfc4000a0801cb50015008038080062308179080902dd330001c0268980014080024b00cd90802e08010b10043ec82780802b6f004dbc800a0800a578ddfb080080807f6d0007a0806a131184000e,
  0x4092800040a61400098080067973f6d080101086f0001e08002f500891c80140800f4700643c803a01c428002a08000e908001b100f475005408004a901524c800e0800445010a00802a080065b0286f4803408000bf134c3480120817c17000d20802c08007090022a880780529880058484998003c0809e23000210801a0800b1bbd010483a8080018508004c7012f4d027c0802467000bcc81080800137080092f00c13d000a4596900114a634e80030028d88007408005c9012da0808202517c003c02a78c001808014a10169d4800e080042d003f88803462cf70001a0810409003994803a080296900d8a8803608000c1080016121450d00241af75400aa0576400010a04d600012080913d0008c480620e495800662656f4024403395400240816add00072c80180bb734002401a3ac001414336c000a0bb8a8001a6d46bc00763989e801160800d8b00175c80cc,
  0x803d4300082480040800dbd3489e4804208000ad05deb8800c08000bf016e90804e25a2a400560ee8c8004008002c5080059f010f0902840802333065aa080100801a93000900802a0bdf2400021a433800520800277006684803284b860003c080020b080032b019479003610411400601df28400940800c95109e6c822e0243d800c805efd8014218231c00ce080abd70028b880a20800925006554803aa16b50001e08009f71e0114826463f7a4009e08053470047508088080004f08001251b6cc1004202727c005008db503000064800a083cbcb000168800208025130bea24806c334fdc001808080a5000be4809a0800e35048318805001b3580016095c7c006208036af018c0880c07bc89800185178880064b2344004ac0811e4b00165880a206847c000c04ef7c0036080bc030019608022b58e7c00960800f0731a91081140c781802d60b9c04004a,
  0x2f98440002b2a768001e0800e0905346480421754f8003a158ae400320766c000cc0801d9f005ae880280800cf1753b8880420800fad0aea1480060801051003738800801d078003c0807c3100094080340802cff001758809e0800c5b0060c4808843c40400060800883008d00801e0e16fc004a0800f1702efd080a008013af164790804808008ef008520813e082a52f0002f480060c4fc8018c0819d170003c081760f895402520800bfb8442d0828c08aa980050080015b0160a88034081763b00033080385d1ca0000c4d5fa800a80af98bd0000088024080028727d090801e080af7500037c80300807d1b0011b480240800ec3003a5480040801025009324801238a72000540800223a6a4d8801a080028d6be8c480120f5ce000cc046e680070020fe8001e023ed40024543f6c00140804bb300314c80400800e590047c480620805563001ac88262084b0b50000548290,
  0x78cdc000a08004c1d73238809009027cf00001880420802d3b015ad4800208071c90002808064128ce800360801e1700234c8036cf1e600020b69ea0009a2a6c2402163a55400018c4f530002a080079d00735c8036080dfd5000150801eb0fae4000c0800a81003624800203ddc8000c15a1e0004c0802d430152e88050046d98003a09b6b9900000c801e08008dd0038e880ce0808cc5007d44801208007793fa6b8831e0fc79c025608000c5073a70802a081e6d900012c800e1896e000e20696cc00d42a63c4004e0805cc30239d880f4080036d02ec5080c2080142126ff2480422abbe800040220e0001a022eec001ca6589400960800b9b0040988006080b50d00018c800204242800820830b21000294802607a6f8005e080beb7001f748008c6eddc003a08a618003633935402f008000b507bf8c84e608039e500a790809a,
  0x8c1c85000080800408012b9015618801e080214101860c808a080036d03c348804ec007a400a2a8d8d80044080011b015ac080823e550c001a0802c69000b08801c0802c930045f0808a7a8f8c001e701700003e2a70f400161d3b6800380803f0d000a2880400800b0301a23880a4080474d0006a082bc0811f6f001b4881380801a7b002148837a069dac00520800655004620801e0e0fdc004405b1bc004e038e400034080050b276168806eb019a400660801b470008f080a0036270004e08021b5002814805a026520007a1f93f4006a028908001a080051b02807c807c24f7a4002c08049b5004cc48048080092305b8dc800a080696501f89080b008000bf09ab508018830aa000220802a2502ebb48054081d4050000e4810408d4c0f00001c826a080008909ac188198080062f0bc348809a0802335000c9c816479af140046080206907faa0802abb6d7c0008,
  0x1e5c80028080024b5e25b88086080b3090056b4801208007577350f880b208005bf015414812205a64000540815035000e688024080004f080015d196bd1408a03d8bc0022744b58007e0971d3100000c844c2ddc1c02860802e850013088036080103f0e8df48056228ac000960b0854001008036af0382d480660800151162708801a0a235c000408001fd029fc4801e08001a300e91080ce18a0ac009a08004550038a080da09969bb0000148058056e4400840800bcb37c224801424773c00940645fc00365ffef80014080024103fc7080103599d0000201b4f400b2031fc801280800e170d8d18807c0800119080017f0d8841042808017ff118670802e5ce434004808004450175d480960470b800120da79c00c0573f3c002c1e4e4c0028816a44002c08009a90173fc802e0803ec900be68801402b7900004b26668000c0806d310084308008,
  0xbfdfd900000480a605f7a800080cd628000408002cf24c000801e0800c1119dcc4805008008bd01027c810c083951d0001a4800c377cf400080648340054056d040046080fc970001b080440b4808008408000c10376a0832838985001e8080085168b00080e805f070002a0667140072080051115757881ee963c04007675dd70000e03c7ac002411b084007c080a4ad0039b4801e03f55800263cd9f4002a080c0310001888018127c48001619ad84005c08059990002ec803a0800fad002df080020836cd30004e4802408006b9031bbc805a661630005e0800e75018e4c80620814c750023f0814e023afc01c2672c900060a2acb0036e04ea54019e0801a210204e8802808006f10356b8804ec2eb240020117604000a0abc78003c08004450033c080782ddb9000ce080030101532c804c080754d01b3fc801a,
  0x879b59000038800a0ae57c001404dbcc000408c0ac007a2c7b2000780801855010f30804e08001a594890483a20806b9f00053080ca0800409691d7c80a80669240012083d687000618802a17a774002402d96c024804264c01de0ff960003e0805e8500c124805a962c5000c011393000240801b0503a4f88034080089b3102008006022d6400200840ea30001f480223af350000608211bd000c6c800c025c44000c19410c002c08133bb001e34802812fb34002a08013930103388080022228018c138220018608088d3003adc845c089734300008c81b630d6f000640800a7f07bee88006081207700042c801e03ae6000060804eb5001644803c0c6804006608ed10001e080018d055f5c801e080a5cb0004c88044082e3f900055080b44d8a780034027fc000bc05b6a8001608059d10008c4801e082737f000120803e,
  0x416ec8000c08021f5000f308024186f48002412e34000565a8e1c002a08000ef016f4080240a0b02b00000880221eeacc007ad18340003c43047800280802d1d0a76288062080815300bd1c80ee01cea800500801b3b0f732880180802ba5000688805a0801d5d003acc802401ab9400a8080050babeaec819c080def5000384800e01cc18003a0800fe9026d24803c1b047400da080015b01fb08822e081c24f00016483b2082d07f0004c880361a2044000e0800815109180800c08000b308002330b451900582563080006080973300167480185368a400b6354dd0004c0815155003228803c080074b0663008012080a76b00240c803c74978400e60804d51000728800c0d3180009008008050066e0826a080b2d30002ec801c090ee1d00003c802a0807243000c00802408048970004988098023ac80066069314006008027e301196c8046082aef3000bd08060080953900ca50802c,
  0x80031d00a1e0801e082785900067c802ad5c4700010081c85b0001b08128080346903a0a080a8080026900b330819008001371ab7708006080146b002cac800c08018fd001194801808032d101f5b4801a080194521b998803c0804f49000410803408000a711b968801a08030c700a4bc80540912f40094080c39500029481ac0803bf5002074800673ebe000a00801d23172fe081460801f9d0c95a4816801c96c02ca2cda1000dc779448001202b464001e0802b7b0010088038080f5d100419880600800d8b0fe16880f08886e801020846d3b000074802806126c000c08028db094f2c801e080078b01bae080440ad978005a267ae4002e2b7448001408017b9021aa0802814c250001e08012bf07cbe4804a08062e9007f408138080063d3af1f080f603aad4000a08003370582f0803001fcb000064d6b5c00d208023830090c080e420854800ba08001d301806c8336037cf80258,
  0x174510002a080ee810009fc802603959000e40860bed00002880ac3852f003b60ec42c015606c518004c04d940000c1d6298000208002f501012c801e080103d25f5e88022590364001e08047a5002118803e08009e30047cc80400801733001b9c804a08005bf01e5988010080062bab2a188030080c091000e5880380a0bd0b00000881601aecf802700881b03000108803208017ff0009bc80b40303bc006a531df8011c08048130038f080184ed3c00060080008318f08080180313f0000410a2f800060fce4c00320839a4b00006880361d099c01cc1b5934011a33b8e0004e1f866c020a051c90009c0800565011b988026028f94005a3c93b8005a08004d500eb1c8006080051b1dc31880360b5f3c000c08022ed0007e4804846df74006458811400b603eff001de0573cc0174d32a8c0056,
  0x80007f08001b703b3a10036080ab11002d0c805697d9d8004c0804eb302e41080180800053080031d097201000c095e98003c0800313006bd0807a06596c000a077a780230084d6c300012880100fc0d80036080194512408c81dc039d9c001008005cb618444802c0800493080085d004425003463ab3c005a086df630000f0802608058030013dc80a008024670145a4803208011f5003ec0809c08038b7006bd8803c08002f9006250819e2cbcac03b21987b000120ad544003c270714000c3b0e2c00544589ac002c4c8094004604a13000620800b8d005fb4809008029ab0020cc801008000f1a4e944800818c0dc002a087d48009a03cedc00380800c07036ed4800a44fd900014231158003a08004cd10e87c807808127fd000114802c08006831d992c801008005b300ca8c80480800d3f001374808cd6cd7402460fa1c800c408019b100567080780802e3307a5208018,
  0x125040001e0babac00500b9ce7d0000048012085cb01000040800c47a668006408000ef19ab20807803e730001e06468c00326f133001e6080138100849480368fe70800280803209001f98800608002e3aaa0b4806c0800abdab5c0480d40ef9fc02f808004bd085ee480300408cc001a6dceb800040802d4d002370802008308b7000550812c08065c5005348833c5ee5e000160810d110014dc8012080022ddb5070807e14046c001220eb900014080031302a928801296742c0016415248001a08055f3000d4c802e080da1d005418804eb5a39400a8080cab50001a4801e08003710ed300801e08008bd6cca148026080058f004558803484bf700048020e80001a080690b000374806a0958963000018801e08001a50827048050080077308f68c81980800b65003f2c80a6080033706eca081a01c28e001fe05de8401aa4b6ef0003c4fd918001c,
  0x1ad94000a08002ef018d508006b663c4001a0720500088100004f057a80803008024bb0199e0800e0811ce900128c80161780980012081387f0022448044025c4c0022076a28009e080366b01a9fc808208019db015c7880f201f6040078ae6bfc045420a504001201cae800a80384d80024080067f4c83f0806008015410b8a1080e603ec74007c0e19b400ec0800a2132a794801e140cf8018a0819e9100123c801808018c121ce3480241a45f4000e08022f7000a90801608002391148c480025e9f000012b171b4004608005dbd957b080262181dc009c080239500dde4804c08018d7080a0c810e0801229003138806808001910800425025529001c086a5df00003080e4591ac8012c226410034a082bf550003448292080065b002b98806c08004b14f06e0801e0806647002ebc807204c5c000440805b3d0022d88012a5b5fc002a16e7c00040,
  0x32c5d4000c01dd3c009c083514300012c802c081309f0000c480363f88580006cf03a4000608229130000a0806408014a10f4998803208007ed0a7e7c800a080018d08005c901c3e1000e08019a9011c54800ad540b0002c02e9b800060812fd70006148006095380005241b77c002608074e70009b080308bc3900016b3a72c0020080103d0e456c80c0042fdc001204c3a00010485700002a080152902e464800209b8b800880ef118001e045b34004a08017e116e50880c0080d6bd000cc8801e04ea9400100801b2f000a14806608b620005c0a69e8000a0800a7504605c809e080315d00050882320803c0d00e0dc825e08079f70019c88026080215b02b334801e0a243b9000010805a2869f4009649ecd0003c08301fd00060882be0800de500265c810c082179d0002f4800c083247d00012c801402f29c00fc0be42090000048094019f8c0020,
  0x8093f70006f08002080024b367f54800c08000c708002590caa2d0030080010133142c805e081a5cd0000a8810e47739c003008000672c4abc80381b63ac008213a0e8029008001af080062f017289006408002dd009300803612e9ac001e05ca7800020800821986e94802a3800002b69170c03415c558007208001c100ec948002020e9000900818ccd0000d080cc08026cb011368800c080017f01892080360801c130044b483e20801f7b09b250803e1a91a4000c433c3c000c08fa1c004c8e9f2c004447902c00160d1f88006808411350000b8802408000290bbb20803a095d83d000024800c088454700003c802a022bc0000808006ad057ad0802a05d134008808034bb00dcd4802a080102b003e5881860800e2700df5c803e08029a7004390802a0252a4005402dcac00a616b52800547f8180036c0800ab507d1d883061159d4008c0a18340072051020000a,
  0x817c57000144801e04885800740800955001fa08012285ea4004e0800f4d55b4a080a808001a300b210803c0409d8000a1d0ba40042080016136b4c080120801ea1149214804401e2bc001608009ef001db88012080bc3300279c803003bf34007408004eb080052f0044a5002e423420003c4ee41800ea0800f950b54c4813a0cc4a001ccc54d98019208bbb4005c142c6c000c0801e2b0e8c04803608073bd01a6d8801e2757ec003408004b10847ec821202bde003400801fe1001aa0807a14b484001c083788b00057c8002080d7450034f0801219879c00460239400042080007f0550bc80186a39140030080035f503fac807a2d4298008e080586d00063c8026080015d0194f0801608000e9080012526daed0006080020919de08808c08004ff005000806404ec780020081bc5f000088802405ca7000fc08001cd08003d100dd690034284df0040808013f9009cc08018,
  0x800cbb04fb1c8246080a3790001d0800a9d4f94000e082c3a500008080280804a5d0425d08014080011b0c2e2880ca083bc3300003c801208003c708005770096910050c927b0000c0bb3780018080016103da08802829f20800180800ffb023f8880c020794800680803637007b08802e0802417001d4c809e080c7fd00040080ca080889300e664813808000f108001bb06909d047a0801a2d000d08823602be5c003c08012530030748028a5e55c005a080029308003ad01fce1001a0803ebd005e24800c0801669000b44800c138284002e367860000c1b41e800b6080380b0037ac8054080043f1accfc8022080d3a5000db08038080249b00598080160800d1f1858bc8002171070005205540400ba0802b4f00cfa88068329ed8002e0970a40014082d8d70001f4805a08028bb007c10805853b08001f40808ef70032d8839c9270e0004e0830a40124080cde700216c81f46599b400522808300036,
  0xa1078001608000650800175445b6d004a08005e7007f88805201cc1400080804639001f4c801672517800260806ddb001c24802e08005d1014970806e09f94c001e0801849019088801808004c1083c78802208003550eba34800c0803c110064bc8222031038002c07f610001208148310001b4806c080051b0143fc82566a65d804c8817d58005615898c003c086f51100013c8042163450003607d344000c08013eb008b9c800a0807019003b888032027254003601d13800101a3808008c080036d2183b0801c3a7268006e053224007e080224f000f408022080cbc300015c805408000c702811c804859e404005608004b100a2f8806c086dc07000040802e0569ac001e08076730020e880240800e6b18a1a0800292065c004e01b1c000460800283c50a6c853a0803e110005408006c7410c005008787010000a48036045238002a080071302ab0c800c,
  0x2bb6000780819d590000f080540888a0f0000d880242d21c0004e0800e8f02b614804868156400660800c4100ac688486081f58f0001a4800ed18ba000b408003cb08006d300846900280670c8002408000e3068a60805c0803e81001e88801e0803ae100587c8012080032b7bddd8801808ec7c100003881d26438cc030c080025701818c8014192b0c00360802a5500542880224f140c005a0800871002070800e3b2a6c00820800b7b18627080740821547000c8880181a8af8002e0901d4003817205400900807d630001dc805a0800c1103a2888004a0b21000381b2a40001e09a0f400720881e000b4050af801180800f4d0eeb1880bc08011fb002030803606a9240064080162504818c801e56316000ea0366fc006e0829b93000d908066081201d0001f4807c0ce79c02ae0800bb708b7908064080ace70017e8805008050ed0167d8803a08223150005ac800e,
  0x8045410005a080080ef5700022080a0e50011348008080156b0010f48028080c365004ca4805404d49c004a085774500025080cc357d28030418f450001413a5a8001e080024167a11c804c080016724c8f4801208001af0b8770804208065c50009cc80308f937c000608021e90c9b408032064d7400be0800829408d2082e4080100f018a4880343b61900032080033d1d15b4801e6602b000700802c35002a908008b028e0025c8ce158001408032b30549408054830c3800220804adb01d964805a080138b024d20808c0801f7b009ff8817a0800c2500571c800c366f5c001c080018d089b5c80260ac7c71000008813008009a30364f8804408045bb01a770800a041514001808a05c100006c80246e5c4400481143fc006064d18401403d684c00c00801c4f0043948238621534003209d8e0009608025010013b4804608143630028f8803808000970bfca8804c,
  0x2c122c00d208003ad00a66080962fa03400d0080a2af0001a4801e11bbd8000cc6a8c0000c01ed38000604239c000e0800dd301430080760d380c001e5f7d68004808096fb0005e88012080430f004554806c080076d6bb944801404bd3401cc3c189c006802b6ac02b60719700122057af402bc0e99ac007a0801b9d0082a0801e08079910002e4805208052eb004140808c03489800580809287002aa8802a08080a500a464804402524c001208004e100f748806a7b9c3c00c810045c003a0803e33000a208048363570001e0801a3f000a74800808008bf001a5c806c08009434f25cc817a03d50801360821b3900008480060800d8d03f60080a45c2168002202a69c00440812b23000bcc801608013af090cc08038080463300665085a607a254013cbca8040014026b24002811d294002a08002f50e6ac08030,
  0x80ab0d001b1c805a0517e8006c0800e2771e1f0802208008c300851480960621c00050082c6110008608010081675d00090080380f3df0016e08012b30b0f2c8018060f5c03940802a5508b61483b6080017f0800359013d31002209447cf00000c800608004c73449a08078adbbf0000c080013d02be4880025a0bd4001c05c3c4002a6d4d4800bc080848b000df0802a158cec001e460700002e084e2b3000384803204b640001c0800061080017b1105c9006edaa2e40022349878003c080049d04959080429d8684001a080007f01c5088010022c68008036357800246954500010082361500069080180800049030600809007e7e0010a391c7c002e1dae700002080f9b9000d9480166f36c001e80804c55000c70809c46d158001e0802195004dcc801e080074f64c0408126081511300019482e20c9ef000b2080012598fa3c803208061cd00e2288072,
  0x80010f01d3288006b9eb24001e0800b15681510800e0802a2f095a1c80420e27f000220805789020a8480200806bbf00d994800a0801b4f04de68802c279a0000780933d00030081843f0003b08006080507100870481c20634a00630046c4000600801733001000800c0876ba90001b8800408002a50133208012081171300018c80060af3b00018064980003c08028bb03736880b608000ad08001c1123705005a08016c3002c98805e08037f1022dc4812e7598b0003408005bf018c48801a08013bb0231dc80424ea9900010646770004a01ebfc002e080076102dd20809e14047c0024083aeb50001e4801008004071a4fb48162080074f01309881a4ccc03004d4080002b080003b117ee900120801da5002304803e16d708002a476bb4003a080014b08001cd0319210014080624b0003e880ae0800b65002a5c802421a96c007006bf040002bf2ff0001808000e5080019101a201000a0840abd0003cc8098,
  0xabc6f100000880ae026f6c00a008001af1b999c80aa0803cbf000568800a088c0350000cc804e0206e800320240a4002802b494008a1d75a0003e0f81ec009665baf800a8a37d0800160800fad5b4b2c8068080044901a08c80729dcd7802e60c22a4022e260be00182080055d00be84800608003fd2401308004092067f00001880320700fc003608006a3005b5880c4080121f008e50801a080012508cbcc800413065c003801a144000409eb8c0056080064900a190805a020a94000c081999100013c804246d5000004023448002408014a1000c908014021b98006408008e95a264080360804a7d00180c8404138cc4058062679c003c41f9940038050e04002e080067904b07880360522840036053970000ebc6a7c003c0ff77c004e080253100410080220875187000114800e23af200064,
  0x1017d8000e20008c001e20dc400096080233500566c81f2399790007805c0c000d208068d700ffbc80d2030bf80010dad378000c080015108001d306f54100120790bc006608006072751f080360802f7d003edc803610b8580002088d307000104800a08000c50800355023461005a215afc00c004b71400b008085cd00023c80a20801c8d00101880cc0801d75026d1083a81ed2a000120804d8d00a4d48028084287b00048c801e081d4ef000150806688fdc4010408000e30a2544808e080051b1b2700806c080011b080074b014f29001ed1a7a40032080aa4d0006688052080008315f1a4806c9f56dc00680253e400360811351003ad0807e080014b0178dc8118080142102c79c81b2080314b0013c082da0738e4002408fd5bf0000548062296980002a087634b0000c4801c0800337008f6480480941d0d00000c801e3572b800240230a000ae08001fd24c93c804208000ad01a40080bc,
  0x800557080078b002b090024080038b089d00805a080109101d4fc80547eb5a400860872edd000038805a080317300173c80ca0800e87025ad08374080039743991880647af6a0006c0800a7f0024488008080004f0800161051159015408557cf0000f0810406731801600827725000918803e0800f5b0b49a4809408014e7017d848008080013d0a139c80540809a6100021480120806d3f015e688078ce9ab800b42071d0003408f0b80030868158003c1d98b0004216f794002a0800bf50820c8803036361800360800b15003b94805608023bf0153e08036d4a58c006a08002575aa0e080fe0800b8906ac6c80d00800b2d0f34bc813a300af000d008097870035d0806222c6940148092f76300000c840a0d17c8000613a65c001e2236400054510b38002e08bd34002a080024100a398804e08010a51c8bc48042c85db800240e8f800044620878001008005b372ac088060,
  0x803be100048c807216fa10019a1620d4007e159080025e087439b00004481864fe158006a082379b000a8c8090052f1400784a3e5c0104080277f051f64819e08006ad1bd570807899a760001608003a1013614800230f730001039b3d0000c0804e5301a298800c0800529048ae0801a0200b400be33c810002408029ab03f738804408003f5012760803c0bbc78011a6c888400ee08006fb77fa1883e4be5270002a0800fb3002544807814768400120cadb8002a08000c12b9cec8072193530023432698801e208000471e7abc800a08105230002d08002080576101bcd480422672c80006458114001250bf7800240802a6b0075b0801e0803aa90006d4802a081b0310000a080900800185080059500c64100cc181f1800060800af10540a4804e0800527cde2808006040bf4007c080a69900399c800608abb2d00003080ea08017bf0035c4802a,
  0x6ed604020e08002e704aa60801eca9644000e69ca18006cc3601000067c4a0400100270b40032b81da00010080243d002d00804a082d6d70000a481e607b020004608002ab005eec8012d8d77000140801f750061288028080d9eb000228805c08000bfcaef40801c032a480092089de7300002c8010085477b0000b4800cb87a2400260802e2d0263e080760758f4003e03d4c8001608003a9044ab4803003b57400e60da02000720800305a516848024080026502ed74812c080008959b03c82a00821de700016482b0080004706a20c80140800b65003ebc801608000c503046880060231fc00369bc130001a0eb7ec00520800da312fb88800c080127d07d34080620801655001c0c815408044bf005154800c08000df021b1c800208008f903d538801c08000710fa980801208030010488dc8014be328c005a01ec8000340800241080032903d6690014349e70002e,
  0x964e5d000020804608000e5080013d025b9d007e0c4758005a111dd4001a4048d000d0080ea8500165080f286c224004e0828169000a90804608169f10002ac803e0803d21003ba88078080df55003628804e0800359004ba480240d939c00340803ad5000e4c805c023aa4001c0801051001e3c801e080043f05d66080200802011037a20800a0a1cc4002408000f105e11c803c08352c1000234805a080007f08000898bd98900480800d6900ccd8802a0801f9d0049bc85a60813c21000798816808aecb9000048801408046b10029f08024b43c080030081357f0032a8800c080eb3f000710802e08361610000b4803c080051100461480140807dc0012067c100006090c44002e0803565001158802a0862bc01c803d8cc000208001390800469020a8100a80be990001e08011ab03469480181fa804003ab06c10005a035cdc005a9c0108003208006df11821c8016081d0230001c880c6082fa550008348068,
  0x407c40048080009508000ef0dd16d002a08047c300b100802a08252e500071480262ece20001e0ca72c006a08002cfcb5b9086ae080052f00564c8150080018d1f2c54801408001eb0207ac804e08105670019d080580809cbb0001e0803e08008f900820480120800269110e4080c608002f5984ed480480814ae900053c8034080615b000d748066047d900014080654b0008d88024769580000a02c9ac003c080f79d00030c80720800c731bc2d0801208006d9003fcc80aa04e8d8001e08091c100139480060801ebb009cd0807e0815443000c7c8024089329500008c80286037a4001e06c48000025f8874003a0800869036d08800c1524f0001204d634009e0d82b00018080f9cd0017e0802408000d3080026b0a0779006033a6480024113a5000e402141800160f297c0096082050000e0801877019e34809a027de0006e2b7a7c012c2fb70c0408080089f02a13480de,
  0x8006bb0108f080200800199080033d032051003c08004d506d088820a0313fc01660800059076ea88008a036e8007c0b0fd00030028f5000544be5c800aa024c4c02620800cb900879080300802a9d0707d082f603e4f40034038cf40014082df0b000b5c804e08252a7001018801c6de00000020980bc00300e6b9c000a6e49d800d829bbd8004e03075c00204ccbdc003a08000df08002b304d6b9003e08021e514ef548004080e25b00080480f0ce79cc005a1212f000f2080043f02590482a01952fc01188d7eb4001a037e58009001f53800520801bef026c7c80b408073850028d481048d295c0258247a3c003a0801b23142650807e083522b00036c800e0c10d800284053180050080048b004478808e1b75fc003802033c001622fe90007427363800640806731001aa0801a0271f40004,
  0x823ea30000d8800cb3aab0000e0205f4009a080bb3d00240080502d5f60001608031c70347c4809e0d46c8001003db18004a3c466c0016180000bafbc488014080282105ccb0801802f9c0004002a24000142a70580054026150006a9dcbfc004a02c018001c098670005a086370f0000b4801809772a700000c802c1ec66400040808f8d0039cc806e18c610002432346800cc121090004e1180640016080010d08001a3033b29000875ec98007608016ed00feac80420805a3b005a18804208069df00ae2482060a8ff8d000008837038cc580326081cf8d0000f4805a8b68b800183e8ef8002408074dd00142080120c737a70000048046080107b006ff0805a52d3dc0006080001f42e4f0801e080ded10031a48024080057702c91c8024bb371c00e6064c58001608000e5049d1c8014080221b001ec48046080268f0083588024,
  0x1c3ec00180800fd900e55c801e083917b000180803c13e5b8005a0872dc700002480200801efd0041b4800a6d47000048080043f0a5c90801208006adcb9364800c08054c5002394800208003a965b4b08028080cca3006de0822e3359ac00d82a2d8402700801ef700732c83f00800aab5c306480260800dc701d3d8802e21e00400920882993000028804e08e3ee100001c802808023ad0135b4800c08000e30bedac800e58ba7800120801ec7001c548096080071f3ec7f880301baf580012021ea400540803a13000c2c803c01add4000a8546a000065e035c00740805da30002b48036080658d0047c0801815983000061553cc00160808f23000438803ec7960c001248de38001c080030168e380800c08001250800295011419004e080552700069c80f20803a51000668809a08247ff000b6480800807621001d14825610e7f8000e0800d03001da4857c081ea430000ec8036ae4b580010,
  0x800eef017a40801e0800c8900214c800c084699100014c8018080094934dac480063d1c30000a08039e5002514806e08039bb00dcc08120114e8003b4080047f0072388168335248003644fcbc0022111eb800fc08157b70010e080c60807d59000e34801e1fdfb8000e0806c9b0043f48034080208915c65480080a15e4003008016f70968d4801e080636700084880160839abb000234802a08006fb19f428803c2a9c90003603fccc0218c5b58c007811e1d401fe2b66b804b6080010f00e68c800a140d48002008a4db5000088802836d248002608032ad002044805208052a5009708806e080035b30bd5c8034082877500057c801408015cd001114801e080abb90003808118462c30001a0f5d5c0070545ba40012081276d000438808a084b46d000444808404034400120800259009168807e12abb400060806ff7007170800201c024003408003b308003d100d8e5003c,
  0x80062f01c284800208004cf28e1a0800a08010af0012fc800208c2ad7000038800c0342d0004cbb5828005008001f7008ae8800a2409b400ae0230b8005008036b90093988006080013d080048103677d002a080a10f001af88042080fa1300032c80960ecde800160299dc01d4223d4c00748c200c013008004ff080089f00363d003804f77400c4081112b0003fc80c01299b4020a0800065080060d039f9103060805b1f0002f480020801609031420803cb66f48004008000fb1276f8800e3b26dc0048080258d00a0b4804804c79c0016230f40005408000610d84f8803886ffc8001e0800fb50031548004080109108462480020817ae90000a0800c0804553011768801c48b25000800800dd300199080cc02ccd800b4080341302b130808e173214028801b11401561c87080018022068001405aee0000408012c100b05880500800989002ed880160821d0f00009c8026,
  0x460c8013a080314b004d14848689409801aa08002695b1234800608011a100410880180a0838000a08034910013a48036170328001208066e30223448002080017b070880803408001c1080044901b7f9003808003e50800443003d19005408014750667008094080092501a2f880c608014e73478bc80200c9c94006a14ffe800668e0fbc000cab8b7400c6052a5800680404380094083e36f00015082d001d8b0059c9c2af8002891b25800682325b8000c0800a6101f940802404e548003c080392302bc00805e0801619208cd48024080bafd004fec80021c1018002a085551f00023c8012080038b084b8080700496e0008c080c775000358804c080266f01ea50801808906110000c0801a081ff190000dc80040801835101a3c80060800b9b0034f880bc07a6000010c3fba000140803c5b0044f880d208000950e0a1c80f4080511100999c803c080107b01c11c81f810922406f0,
  0x8006df07c55480320800095035ea0802a1317ec000a080cd67000dc880d208016b506eb8c80c808006c512f09482520590e003420803a310005e4803a08068d101f6f8803203f32c001c16bdec0084080157d0026ac805a08061cd011c1080800cb230002a019ab4001208001c9278f6880100624d800080800fbb0060e8800a94667400300801b2300dc14806c04080c001e080b9f90002a0801e31f92c006e080015d03e1c880100801bf7004cf8800eb3971c001008022850463bc806c0aded40066081cb49000a988006c29bec00a427229c002826790c005a1381b0001808002dd00a380800e019c5400280801ee30c315c80426e9fd000d42f76c8001e25b76400d0080139104ae74806008006f100acec800608002390adac0808ca03a48003608004190080ec8190021f3c0038080055100b7d4801e08006cd099890805e785184007e,
  0x2453003cc0802b55003028816e08011c3001c3480340dba2c0066081b4d90018a8804a73f4d4000408040a900078c8026279ca000042a814800680abb07d000008800c0803d750386308168041e60002a0800cf786834c803a1b0af80026080180701b7fc807c080075514c76c80067a9c2800561b053c0046080120d091dd080bc080474d0003f8800a0983c400060800a8b0072a8800c1636e0003c0800065080014b0cdb1900480924f5100001883d40800c738ff7b0828601f44c00a26617a000022b03c40028080d18700045c804803cf84004208006112d3a98809608150f10000b480b64d7be0007e2cea740054027854003435e3a4003602b5a8001a08000adce19ac80120fbcb0000c0836a61000658800a03e34c004a080217d12d07080460fb4840084152cdc004a080fb930004488094ba834000ec08025190133b88112,
  0x801b7f0045fc801ed70f880008081231900075880660801ec5038f0c801608002810104d080b40803d0302188880a80800c892328a8815298e7d4002802cb8c004a2e32d00022051bc40054189b6402ee24ceb8005008021e50699f880421563ec001e01f2880072080aec50004cc80fc080043f0119bc805e080009708000a31fd911001e0822f9d0000fc80500801613032fe481540802c81002afc81689c9d8c005680d230002e08008dd01cee48086080056500867880580802e1f0401b88062080079f0c96bc81240815b0b00027c804408002f901b5bc800a08004e1030b10803e023c84003a080017f08002650155410050080236301ca208094083ef80086080029500a784800c025e9401000812bd10001a480c20a8290012a617784000206fea8003a0801a89121ddc800c0800d79003d7480800c304c0016023c40002c0830299000328806433666000b408054fd0007c880a4,
  0x801c09000bc880040802a2f000ba080360801bd10019d4800c080020904d8bc801e43b12000142c7b48001227889400483fbe54024cd09a5402da0832def0000d880560b8abc00be08000ef03bf70804808012bf002580805c0804177000ef8806c080005908000c1c613d10040257bb000560e176c004608002f9080044501051900080f16d8002a0e1eec0096080549d00944880042a76e00090080003d23508080ba0802cdb016a04805a366dc8005a08001d304d064801e080028306bbc880360801db700ebd4801e1d1240008402fb9800129d752c0018b45b140066081a9ed0015a8804a030f440040080004f08001c902cc65006208022850080c0814408ce15900003881bc08001a3186040805e20330400625e6b40006c0804f910005a881e604f79c0118080010702fb2c80302b017c000c0881d130000e4806208016f9000ef0803a07793400180800a974b8ea4806c,
  0x110be400280805d6700207c80f0080079f00f0fc800c190944004a0803a5b000c88802808055e7031a2880380834b1900008881ea080a0210001748038271e4c008a59a04000420f54dc000a0d5e2800140800ffd0017008004080010d010ae880b00817a4f00243880400801d3f0096d8802a08001a30191048050081caf900008c80c0080022333c78482a616cad8010e08037f1000f8c8210043b1400cc577054003a0800b7b1fb3f0802c080b59900afa8801cb26080008012d180000408058550025c880300800a4900f1f88024080059910c1d0801808f5d5500006080125a48e400c006c8ac007808123df003c9c802a9a42680072080011b012c0c80d208008ad001bf0801405195800520800371006054800c3dbd74003e08005110b857080460800139b2803c803208002950ebde080d00800035052a4081280ed970008e01f73403206db53c0034d17dbc0002,
  0x212000072080065b0146b480ae0285400028565bf000c2934594003a081eab100124881400ba2980046035e4400360800119031e00803c079218008a0eac2401380800059080009502a5ad0042080601100078080ea0800b2d0d9fd480380800359bababc803a0805cf90011b8800208052c9000334803a08000c701cb3080060800823334ee480800802c770a252480ca0802e370266d0838a4017e4001412a8040004083319f00090c802cbdcc7c000c4e4c4c004e0802597001760805408000e30976788048026c08004e08006ad8da9948052a3ea6800cc0b38b000ec08045c7008918816e0800ad93e600c804005868c00bc080048102080c80d86de3ec007e08003b90497f8802808004eb22603880082bc41800284623180078131a1800aa245ddc00e808004c75bcbcc8162be5570004a08004a9140a0480c408845650000fc802a08000117e540081a6,
  0x8031090059cc80600892bd3000064800408099290003e480080559cc002408091c901192480ea085a059000268804c0adb50006608000df77694c801208006c50658e0801e0803ebf0042fc802a0d8810002a6d3bb4004e051ae000e0078d60000408009fd213ee8806829d5680084d780000036080108525cb7481d2080002f05acf080740802173037c58863a0800683002934808a03bb80001208e7bb300003c800e0800067270f4080d2080b5670057ac801e022ca0000608012970070948028028f8c00200800dc70035448034024bf40024080134500ecf4806c081f369000ccc8050080099b015d0c802a080017b1c4878800a19286400367413d8003008016e502d04880240825e8500012080680832867000250807810316000066bc674000a0815bef0000c080ae3c8ea401c4082b2890000ec80240a0793700001481540803991002274809862e54c024601a53000d8,
  0x653444001e081746b0008608010022f800050080206903b3e0801008000e90918c080800800b7b02c8c08118080decd003ff0800e1672940052043890000e082c3bf0004fc80060802f7d000778801008000df0b0ec8808c08006f70082f080160808945009ad4807a080092b426af08042033acc000c032344012a0800049080006d280aa101ec08012b51a095880d408004ff00b42082980801c45000c9081bc08017e90d7f8880261a77dc002a0875f8000a0345cc005c08189cb00068c805e08036af000f90806008001cf0800305007a110030359a900012081c225000564800818696400847e1594005408019fd0225ac80f00800b6f006494809a126618000e0800aa9008c6c801608016d91c34d0810a4eeddc0022546b580072080032902a054808c080f6df00450480180800c41001e44807009b61eb00000c803222fce800060802a2f06098c806c13e22c010e08001c1080031d04668902d4080078d03414082d2,
  0x8631fd000184811a0800f4d001580801c24ffd8002a086eaad00006c80240800a6f02ee3c825a1c2c9803ea8a2e34001c9286d4000c0800f4300186c807808004c1100f74805408020ff0279b4803e01bbc0000a026a84002a080011b0501a8802608006df00779c80040800755008e1480143c563c004c0300fc001e0800e5d008d188012b43d14001e08007ed066ac880200800dc94f8ff8809a05c7fc00920812157000190809006db70006008056ad00037081ba080661d01fb54801e080220902178080300809841007260805a0800a6108ee54809e14acb0000c0804e190007a880120cba967000004803407b5ac002c671bc4001e01bb18003a0802ae3038ba4800808000890800139035c3d001c05ddd4023c080184300d2148382080007f080015d05f7c10164080201100b58880a8071e480016080014b47cde48014ad017c001204d51000762be60c0126045378000e,
  0x1800013280ec080127fa30400c80853fc031e0800557c71050808a036494001008115ff00042c80180804255016164800e01bb30004663a76400060801231042648802a08001cd08514c802a0e991000200801ca50287b080040808215003678809c0327f0003c89af48000e3458a4006a080062302c5688080024ef8001c080dfb70002d080ea0b03ac003201dba802ec088bc15000060811608042f100035c8016080139d1847e8804e08000592efbe4800e132cd000040d2228001a080047f028684800a080095510d5808030080189b01d9a08078097530034e02c10c021c08034810285cc804a052ac8000608024df002d348066080085100569080340800a850715f8800804e688001c0800209080050900e1c100026c8dec005e080001f08002ab32778100082b2a70000601bd840024168b4400d808039a7029dc480220804a8700d51880bc58c63001fe,
  0x4fe068006a245c64002a08031ed0014a08026d5fdfc005e12c6a8003e080289f056d7c8060024a5400040d9e6c0024080003d080052f0d2ec5004808110810001bc806008122c90006e48428080184d02aefc80a8084cbe300008c83cc792c0400ee085b4b1000258804a027f8c003a08018c723df6080480800469191610804203161400620800097080047f0623c9003c067630003c080b91b0030b8800a0804831001ddc80180823cf900051c801208014d51a6df0803e0801871189ab4806c080011500f97480460800b3f00e3d0804808000a30af5c0802a1ec0cc006c1b534c02720cf7700114080076d00599882d6193444026e0800281b0eb00801e080892700720c8044080023900af64800405c58c001ac3280000902f8ae0000a0870feb0001448008421a14004608002cf972510804428c468000a08000970cf3b48036097e99d000018801e10611c007e0801b2f17b6508018,
  0x73a894004c08738c700012c8096080015d010b30800c08004a3d1d7f88026214c9c001815035c009a649b1800900806187000f4880380800425149ae88006080061718d9fc800a0acb18001e08011ab01bd44808c081f11d000efc804608000530800061654289006e0801a6b115f9c803a0617e80138082dcf7000228805a0808e910104f4846e080013752dec8804a0826a95000524800c070bdc00400820f57000e34800e4825a0003008356e900064080ae08004a908005cb004b1d00362e7fd800ba08372950000ac80047bf12c002c085a1df0000948046328668000218e44c0012080089f066b30801c0802b270029b8801e08b4ac002008181ab00097c805a146078002a0387bc0028082429b0011648042080f40300186080cc0b95680038080011b08004bd025f5902a0c47b4801ae0807f5b00207c81dc02416400220800d2162c1c0823c0de72800780809c97005038800494f35000a4,
  0x8ce2c900004480d22339d8025e080201d12409c8076020250036208010930849d48010195084000806518c000a12832800080819499001888802801ccc8001208033b9019314802a4fcef0003601d9040006380000374dc68c014063a10004eb8d68c00880804c150171b48042046e60001e15a0a40032080123100adc0804e080025f8a27f4814206cde000320812a6300071c807015303c0030085b9c004a0800a935fbca8800a047f34004e0800bf50205c8805008006d901e8a880c4088f50002a1955dc0050071804017e0849ef10000608012080001d0c5634840e0811ccf000ea080b6080010d00fadc8276047d38001208014b1003a1c801608024df0499f8802c092b2a5000020802e0800191021ad4803e0807a57006508803008007370087c8803a0801b550f9d5c80320728b0002e08001d301a3348018080050309420c800c02457c002c,
  0x8009491e3b4c800e080074b7d8148806c085f6a50000e0808a73a834001c2b7784003c0808a410004d480180930e1f00000c80c61ff0e002d008000613cbf4080446794f800be17273400ae08002d70065a080600954600138082a7a90000f0800c081da190017588026bf84fc006408006cd01fbe4800e05f6f8001e89d56c00f608154d300014081a20c1f2c002c080ecbf0003748048097c8e500001c80a60a9d5800980801a6901ee68804c08001a300fa80806e08004e101d9ec80b80800d2d00948c842254119000ea0802e5b0027dc804c080016f010a048044057a54001601e4b0001e10b6fc009008015110130148008060c4c000a08088930124b080420739140050080064700239c8066081ad430006e080b806a7100024080006708000fb08f68900960800905002454800808066b90190cc8082920208009008113170001c88062021584019c08007f706ff9c8038,
  0x80006d057288800c0800b03002130808a1309d4001403d57c0090080bcb90068bc801216b3b000660c4a9c0004081a2f3000ef4802a0811ca50001688026089b57500001c80280800329309654c00627c7e000060806c9b001734805401c6bc00380801b3100600480780801a4d0b3f24801e04b37000589d51e0007e080451300084c80785eda0c0042050cd0003e02dcf4001c07542c0066320c10004204358400420800907004878804e0801d750c53ac801208013811fed9880540525c00018084e7a9000030806608003a9620f34809629ce080066a11714004801e41401340808d8500068c82dc03c82c00e416a5b4004e080229d0b28b880b293a8fc001e08093ef00d1e88074d8ac10002e080146f00963c800825174402643ad23400040800511563acc80ea0c312000060800b2319b6fc800808001b7031ad48058,
  0xabffe0001c0800295018f1880180800bcb0d825880300805b4900124880545798d000ae080187f002de4801408012df00455c806a08003f1810b888074080005302b9d0806c0800eb7001e08800a0801f7b14ed7c81dc0486f400c40800a3d1ac37c822a08026c300077080040807aa5013cc88024a069200044080b99900614880300801cf9008a98803c08001a308002d7018741026e0502ec00e6080008b0394e880d24602dc0118080481900069c801a0b251000344d30280032053f5c00042bf5240062250a1800a2024614000a08006cd00bfa080420543e400020b3a58002e080016f0d998c80428d0c780038a857c8000c081be5d0014b0804e080018d02e75c80f440944c017609346f300004080220378cc072808049690006dc800a0800cf11a7828800e16cafc002e080067900dce0801e090de8b000024801208046b10006c080a8798150005c025ec80058,
  0xb3d00000203dd9c00040801df90347f48018d888a400325705e0004c0a88280018058d5800482e2138002ad665cc0038246784004608044d7030d9880060801afb0074c48012763ff80020081ee4d0002d8807e03e2c400707878cc001407891c027c080038f3d59c48178021f5401aa09922802a0080e203000108801e1174740032081ab9d001948801e2f43d400700801181001e84807220d0d8000224b314007808002f9bb1b4c801e06f388005203c4a4008aac65c0007208001d30128348056041c3000180804e95008a80801201c6ac00960804fdb02ef7084540af93800fe08000e5bc19c480b82c3b14005070de84003c09146c00280800a1f0ac49480b607884800c010ee680100080011b080015100f769002c0800b650121908010080031300dad080480803b890065408050,
  0x8047cb000388805207038c03b6100017f11d8488126080151701cf1c806a08029750021488008286ad8000a059ae4001e09b1d8000e03347c001207fbe80022080017b01c4ac8036033198004a08a0b9700001c8052080541300633080240811435004998801808055970279a8804408000b50672b0803a82eeac004a0801367001c88805a0800199738e3c8040080036d00e154805a0c15600066803a5400020800a85567970805a03971c00820800305053f58809e08005f300d7b4803a08002c501fea88018080009708005cf01ff9900260801b9d004984801c10b9fc0072092eb001520822045000cbc81ae297cf0031408001990296c88034080064d01c5c0805408040a9036f78826c0cc5c0007810abf00010080124100b6d0803207b9bc000a081e2a100007880180801d35038e98800e678a4c00103876e40126,
]

theorem S0 : RSFrame.seg 52065379000000 52065379998056 0x410400000110500114001155100000455410454410554504001051150055050414514000504444010044510410401414010110015540001011410540544410410100141055414511410044500410154550541450015405140411400411044410514511000010140015415411540100144410415154000400410410141050450501410555450514555115504114551054414454114414555504054010110404414145514554554414015114515405510454554155555551411551555514555554555555555555555555555555555555515555555555554555555555555555515555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065378991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065379000000 52065380000000 52065379998056 0x410400000110500114001155100000455410454410554504001051150055050414514000504444010044510410401414010110015540001011410540544410410100141055414511410044500410154550541450015405140411400411044410514511000010140015415411540100144410415154000400410410141050450501410555450514555115504114551054414454114414555504054010110404414145514554554414015114515405510454554155555551411551555514555554555555555555555555555555555555515555555555554555555555555555515555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065379 * 1000000 ≤ n → n < 52065380 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065379000000 52065378991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065379 <= b) (hhi : b < 52065380) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065379 52065380 RSData.cov b hb hlo hhi
