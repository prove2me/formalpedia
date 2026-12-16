-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065198
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:15.332488+00:00
-- url     : https://prove2.me/submissions/97dc08a1-b4d2-4ef8-bf97-fb729ec3dab6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065198. Every even n in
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
  0x8039eb00250c801801b9ac0028080065300bdb4805cac4c1400100a8b4c006c1b972c000208000e5050ff0800a0800265633d14800e1000053bb5ce0800408457f3000198805408006fd7b2a908050122090000a7ec054005a080abfb0039d88002720bfc00a60802cb3000bb8801e6b169c001406cf5c004608001bb010248802a26d12c00500305b4006a08000130dc800864a0800c0b06343c838a11517800540800e2f11a89080100c9ab000125f424c00243576b4004a081b101000310801208001cf03bccc800a08000610309a880200314a8000a08031b106ca14801e080008b080011564e5b900b40804d2f0152a0801208090df0007bc8014622424001cbe3be4003e1b86e000040972f5b00001880ae080f76300165c800c288bc4005c081a4790005fc800c68a8a4006a080062f078b408032080006d0527ec800a08000710800851022a89003c080440b0040b0962c,
  0x8004070e101480701c9824001a083114700015880220800e6b008d24802a0803e23006b708086069b8400a60c52080038081db1f0001b8805e089fb2f000024801a02b048001677e4dc00300864dd500003c805c081801700043c803a080096b07a3a0800c080149f00118880484345f800d208009c70c0a14805407b06c00180802683009d14801e08002e3099300807e0801ecb0e99348002080014b02300080480801625000a70815a080464300d47c818c549864026601f2f80322080326f000c6c81f204ac10002c0807835005828800c08000a30800241024ec10028080191b2124f080084dd8e00028080207d000c908032083a46f0001b4804e0803e330061d0804e08000a7080015b25b71d0004080cf07002ff480240801c550170048038081a53d0020a480041800013228f3c802a268428006224a6f40034080041936180c80325b0e2800222181cc023608001df0084088426080b7470012448124084759900015c82c0,
  0x80175d134084801e0801d7b01c7f0800ca95478001e513194004c08015d706d97480a28424c0004406cc58005408001cd06ab10802a086dae1000184803c5dd2dc001e0806c7300984880280801a35002568801a08003c71502d4802a47d6b0001008024d7010290806604437c06486e59d4000e0996b8001c0801acf018f60806e08001d3080059900bdc5007c080e6c5000894804401e16c0042080002f08fb008024086378001c0805b67001f80802a042774006008bb16900003c8090d23fe4000e03bef0002e080039700e82c801a0800b47008a2081560389d401b608004d5004718800408006850055808018054bd0003e08013ed0046dc80ea28330002ca3bfce402ca0fe75800100804c15040368800c0800c5f0014a08032083234001608e5e05000030800c3f505800b408001c10608d0805088393000580800a570acec0801e12ac5c0044,
  0x9c8e001081b7fd000b89293a0000808002a12d6d1080ac08011d1008e6880660ce21402163ef100021208324b90000f4804808f2c710000148430034a4c000c3d7ba4003608019490122588020080035908702880340768c0002012e18000182c195000420597740006080020b0152c0801c080cb9f000198800208007cd17daf4800a08010bb00d6b0800e08873a900004c8022047d30004a080159b0324a4802808007c905ba348134081be8700017c817208044fb0005a0817c095d14d0000288016080c98900446480500e155c003470ebac007207a4f0004a080314b000b3c8034080026b49d6f4801a080a673000e6080727ce2a4010e08056390115a080280832f1100009083601aefb000066f5a6c0006080562f02bf9880bc0801279062300800c0802aeb000c08806ca56190002a080526d0006f481720512e8019a080cec900715c80346b37cc0008,
  0x926b80003008003a15564a08096080018d01fe3c80683165c40042080df8700136080d0080006b08b2008018080023925a1f080120800c95894b1c82660574a0044a0801aa7169b648060307cfc00480800dcd00e0ec801e01c34000040223680078192d68001808002ef4af2c8805ac68afc00060930a59000018805608000472204fc801e080017b080032b00a191003c08013c300af78800a080f3af0003848018080030100a0d4801a857f0000c608018f50015ec803c10c0c4002808001bb05c43c806007b2f4003608003e507638080029c1e04001c0b26bc016e080118d37e04880065f3cdc00960801f0d0e97f0801e0800b1b00443480360802717003648804e5d33cc00080800a13003aac800a326298001e4f680c0026080275f0167c0806608002950228bc807812abc4002a0801ecb0030108058080024194ae80800c080dfb5000918800602f57400f64e7cb000c8,
  0x8042430046348064a5753c00180324e4001a0800b2d008bf08064081395d000498815e534eec001e08162170000b0802a0840bc00540802a5500167c8072080020b0a8790802208501050000cc804208009350018a8805c09d5d000d00243f00054080a3310001c880200bd8d8001c08008690174f0801e08025cf002de4803008001d3539c4c802608147dd000368800a240f9c000c087071b0001a4805a08028490019c880260884443000074802a0983f610000288124081c0370012608080081716d0028a080661b034c00240806b41000d3c805a0800d810051c880ac08119ed0012c08018019e90007e15309c005a6a69e000de26c1fc03f0078a8c00080800377068edc8028a2b34c00862e8068006c08000e5080011903bb010018046f10009c080062f57af58801e04e6ec014e081292f0009c080c2080056500e44c80240c3bd40004080280301620c802a66efb8000c,
  0x80146f00139c8030704bf4005a63f9b80004087f2ef0000908024083064d0005e8801e03e1b4001a1828b8004c08004270916e080080b305005700c2fb0001c5ecc08000c8345a0000cd260d800240800377175c808032086e26f000034848a080a7c900052880186882a8004a08001cf07676c80100a9584002408002d723f58c802c18a63400540801877060c4c8054082494d00009480123dad100016559bcc00120802da9062340805c08000c142212880300803d19004538801e0808dad000884801604b240006602453400b40806d31000d14800846966c0034be2a2c0012080088312f69080620801c8d0011e480727068080058081174f00028881a408039fb01acd0807a01f63c04ba63997800504b15c8006439360000b402bd88000e080eaf5002584802a0808d85000e38802a10000a31ca7ac80700800be10014ac802c,
  0x81fa11000150802c0800dcd001508800a02a84c00300800101061c74806208004430063e080165c5ddc004e0803659004ba880a2080011b00d3a4801824d6d40008353b3c004e096a71300002882f806d03805041ada80019e049d34001aa5a5700060080004f03f610801c08a43e7000048807214018400080800dd30239248064080015d2ae7fc80260800503251ab08024080464301fcb88030080565d00a738802e298cd40054c6c5f4001a087db7b0000b0801e02275c0036080d489000448801e132fec0048b67a54002808005db0709bc80aa190a9803b208005bf003b4c806803e4c4006c040684001e080290501ac50802e49685400ce0801aff095db88292118914002a080008368946081a00800407113d208048080235100a010801004f5300006080075100e244804a099c937000010800a080149f373ca48068089775900002c801c02efa40014,
  0x17b8d8000c082affb00009080cc05b5480014095b61d00001080040849c6d0000a88084080348b04e9c0800608002510152ac821208570e300005080160800b4701716c80380806a7b01a59c818024dd0c000a0831ced000360802a1d56bc0032080615b000428801c0daf10002a165834005601b0d00544080321d0021a880980800097080042d01dd59001e2c04340040080007f06159c804a080002b08000fb1230c9001608017cb06d164806636ec70001e08055c9005e5c80140800b2d21af648046080014b05610080320c64cbf000004808e0801eef00e2808042307cbc000e0807fed005b6080f6140cbc00ee0800de7063168825a0820377000d0c801227fbc0002808a38a3000030802a0800209107cdc80080ec08c00ca08071e10142f88422080059910317480de08000c50cfff8800c08000b50564208042080e717005f5c806048f10400121464e8000a10f974006608003f5011ec8801208006832095d48042,
  0x8202000a201a3340032631df800720376ac03aea1fab80030080b729006488800a0801a690591e480362b816800420a6bb4002408099530027b48030094af4001240f4e8005c080092f005570801c080009d05e128801e080264b013b3c800e080e0f900074080125946f4002e74ab40000c08005a7007f08827e045944013001a3f4004e5f64f000180800407006600803c044f880012080183700a704815e10b298002e0802ba3030dd4809621ee20002a080440902a8dc800c0ceb5c00240800101a0cc2c8006080a075003ae08014082c437000058802446f910007208001c908002a501348d001c080cd3d000594806c0805347004ac48080080276d026a6480fc0624bc0372080363700a520810208c394f000014806c080013d1d3f0c803409d134001e080cbe9001860803663a314001808020b900e96480680805243015ecc8030080438d00c92c8016,
  0x19c38c013e3f105000500817eb5000110800c08023b1024608801c0801f67178f80801e033f6c001a544970001008003fd003cf08020847bd00028081984f0002a0800204c714001815ee7c0070083f7ab00003c802a092349f000018800208026ad06f28c800642bcd8000c08008dd0033b080300a9b500022080052702946c801208008e108803880504e0308000c03c59000a80800f6b01030080120dc94c001c0b9a9c01b8080062300d57c83c608011472a6d88844a7e122c000a0800db7065d0080060800125080018504df65005603510800580f97c800080800fd300165880780801231002e18801c08024fb0026a08060900c600018086deef0000308014080b2c700b2a880100400680090afeb5800060801da7000b34801e0a3740001a080630501534c805e080df67003c30804e0800313009b3481100d1d64037e08010211ce9f88048080ab0700c8c88034,
  0x8021590f86dc800c08139eb0000fc801428a54c00240800233080023b018a4d005208016d9015bb88074253ae0001008000839a7a008018063ff0004a083911300004c800606dbd00016080134f3aa0348026080025908009fd0066290100080028d07363880260826f51000d3c8052083bfb1000048810e04a58c06720817cad00073880686fdb98007e080dca900052c805e080037306ce4080500b73a00006080e17f00079c801c096f8400140810f0d0006dc802e9d540800c80802d4900c1888034080a2a9005be080261a2d6c004808039290053fc801eb2b44800ae6bc17c005a080017f00d768800608032cf007c9c805e082537b000150801201bdbc001a8bdae8005257a044003e0805f4700029880422abe84003608a4b03000038804c0800f95067530800e0d075c001208a43000a0d894b000c6a78a9402842978fc01420482280338baa618017e,
  0x8002c5005440806608029ab06994c805e080050300e2c88050082662300044881960813e970013ec83e60bb7e003f40800607031038802c08027370008e080240811a550015b88058702cd800381f11880006081792d00042480040801d35001254805a152c1000440846b79000038800a09fb96100000c805a0801d1b097da0801a02737c007008002dd00954c80260808b07001600800a080061f113754800c02f88c00080800a21010064802408011ef0040cc807c90e364015008025730208d480260801ea1002b188012062d2c002a0800b99139ea0876e08332bd00014c8088263d2400084e1fdc002e08b4287000018804a080210d00a7748088080004f10bb4c801208014d521b700801e1af4fc002408fae4011c08000a7060b54800608028db032f0880340803001004290800e040ea40036080004308001a5047a09001e16ba54006608077050035c0807c080c59b0009a8800e0801cb500234480400afb3c003c,
  0x28c494003208036bb00675880060cdbef5000004804c05232c001a080121d05c8f0801207f60400a6037ec0005641d764009a08018710025e0801a3d37a4001c08013490032ac80020800167080026b02a2b100220800443c7f80c8006080079f1031a08018442fb000087041e0001607bb94004a1c1da0003408000ad32df488066080d2b3000864815008036af00930c803225752800360802a010b67048016082438f000270852e080298300bff481380802fed00bb1483440800bb703713c80700805c7d0004ec80200812adb000b24800c1d861c00180812fc100028c80060803263000628800a0800259242f4c801408085e10093ec80603ac3ac000c080009508002a506f2bd002e080e20300400880500b4638001608000fb0131dc8026082306b00040080461f7d9c000c3b7c0c0068080103f02ab2c801e08009ad095870801ed4d694003a0801e8f010ce0807a0800469bcadc4802274b6c80014,
  0x8006f7003a2c81c808021c70282cc801408002a104a3148004080128f00321c8056081c53b0001d880249d30a000280801c4f017f70800e3f9acc000ad22ca0009241ce54001207d288002a038d4c003c0800757065c0c80520acea802ea0800c830506848016080146b00ebc880500869c29000028807008d92fd00001880b69214e400ee039a2002420b048c02be0800107015760805208006a3733704809c08063d901485c802008af95d000044800c08136850010848010030e1c004a08078850005d8800a0d06a4001a08002d702e130803a48f414003608000615413b0801e080071f04a7fc8026080010d109f28803a064a1c00b4279c240194080384b0085e4801c1d390401b808010c100292c801e0802c2f00e420804634173c005a2158e000bc192d48013808a657900002881ea081c4bf00012c825a08006a3044b9080160b361c003c087b4150000848030,
  0x80065330ea9c8362085264f0002688036080e09f00073c804e08007e10618a080040803d9d0020e8805408009710058b08018080194915ce408008082910003c08007cf0023c880b406cd90003431255800d408002bd0262c0801c080006504c69881e80815c8f0005c8817a51f80c00fa1632f000063245f400083bacc40016080017508002770217390014080e1bf0001a08022080164500339c800c08006fb005a3c801801a13c0024080040f003a5c806c39b874005072cadc00401c1fdc0200080202d00fa54803cbee2240046080c92f000c9080e4080afab0006d8817a04491c0018081f0f10005ac80a8080017b11fe748062080080f0052d0801210e9f4002a0804be500039880ae4d86fc002e892ce0004e799eb4002a080dc750004b082e8056b2000d8080085913047080bc08000d3080028d0be059002a1e8da400480408dc00300801e1700896c81c024f2f400f0,
  0x805a1700dcd4807208026d5002820818c080015d1706e8801a08015050089e4804608016332531b88048091362d0000488084940f50003c06e2c8003608039e500135c803e08001cd1968b0807608003b902d9848002c5ada00018080134318f1308004082d6f1000498801410c64000060c4124010e08019fd05628880420801e0b00080c802a08000b3080014b036441001208016070012ac832808001e700aca481c48ed4c402be1b70e8002a0801d39000f448006080010f0439188016042ad4010a089499d0000688124832b6000020221fc001008092d7002b8c800e059ea0004e3f8be4000c01cb2c001602a840007e08060d902718c803c02fc4c004e221b5000722a192c0038d8ab340034084dc27000294802c0800ad900199c80b20800067061938817c08456470000408024081b671000478801608000a30447b4803e08016f7014e90803401a2680120081313b000498801e,
  0x80827b00105080240800d0f5cd9488078080169f009c78802408002334e5070803e08000c1014da480dc080085d02550c80ba08012790c92b880740823e8b00110080540983f8001e080c0d7000a5480160809bdd000ff0814a0800d2d00189c800e080061f70ad4080281242f000560800c2f08cec48082080e46d000b4081040800b6f165008807008008dd1edc68800608054e900033c80021000025431f98806618febc00ee08006ad019aa0838419a5c801080864a1b0001c8806208011e701530480060816c450000b88042080109d0074ec801ea4672800ea080303b0045bc821c32a82400540802605000704801c0800025080012512d11d004e3740d0011a0808441001fa4800e080085f057ca0802821d29000180801ea105e9e080180801855000b1080080822c610004608036a69b64008a08006d90183208010032f4000020b95b4000402f61c00563b9bd800a008035bd000e88813a0bd05c04ae08000e50800175015079011a,
  0x8204bf00097c80a67d559000384aff60007c08111a30005e8801a29525c0058b02e5400b6080006d2ad118810c0800065652b0080c0109c800050080013955a1e080040815ae10000a8802c04148000188b2490001c0801bbf0b2db880441d3290001808240ad000fe080120803853000b2c810c08fde40066020058014c080501d0098c082d00722600232c939b4003008df41100006c8008080018d00bd74802a080037300869880340823cab00021080180d4fa0007e0bc76c003290cd0000f60800de50026d48072d85750003c0a8f499000008821c080023942448080460351840018080095900351c803e80b588001c0802a1d007950800c080b21f0093a880480e2008002605b0cc0004111dd40008081642f000164802e08007cf014388803c081c35b001ad080186ace000056080026915263c85d60b6795d00000880100802581003fa8803c,
  0x927ced00002482661a7bf00088080006d080051b03ff01001424e7c8005e100006127b4cc807832109c0282080582d031ae88036080031d004d04800e109b20000a60f3fc00024d6a8800040800a750fc4808048080020b287670803002d6f00038244220001217ea84000c0817bcf00013480d017b6ec0008cb627c005408000e907d7d4825208a9f5500009885a6452bfc00180e09cc000420fc1c00240800139264804801805cf4c006c26334c0206113fa800360811ccf000efc802e0200400018080011908001f300e85100061f0a1c000c0800f671cc3d480020802f7501ccb8800a08918b30000cc8008080040903e0bc80960427e8003c081ca690000a0803c080121f01f1a8801c08006d92c5d108036054c3c004e0800107080015b00ead9008602a40c00580812d870037bc800c08042cb00138c80e408298d500020482f0121e9401c0d8a4940128,
  0x99e1f100000c809c080118124d32c805c097775b00001480180801bbf000a84806a0809c35005dc08012080587300270c802a08001af01cea8807208c5a83000084803c080134f006e7c80140be137d00000480cc080009d222cbc807e08000530aa090806a080025900bff4802a08000c5080011505f86900ec080023b0d3d30801e960db4001e02976800240803e87003d1080540800c800be0801d7d000c3c800608006fd00f240809043afa00048080db670071708638080026b018860803cc00cc8006a0897169000024801e09b8e8b000018802408000df08006fb01485100cc1000011a16a18800608146b90037a4800808001fd009824800c6d6534000608010f149ff48800c0801529054160801608026530007ec80300593f400440800de701309c805e0208b000065ca42c00b4332c64013408008cb08cfa480ba0891ba300004081bc08007619bf7c8800a080026500a83c802c39a83400100808041002eec805a0805c2f000648805408003593466e08042,
  0x8001c9a275d8803e080107b1b5d1c8028056b14006c37b5f4023a0fce4000023673ac053e08071830002408008080064d014c508024080184d036c58801605bbe40050084b4c700017c800c08189a10001dc8064081cbcd000e64806e11e66000485d4630003c64e98800585d8868001408003a90302808048048b3000245c5828007c0abff0005a08045ef000bdc802c080067904ce1c81c613d4a800120809c7f0001a4802a339120013408039010221c8803c08042430017c0802808031610015908026080a5d30001948004613d7c008c08002950081ac8028050fc4006e2585680006081bfef001564800c08052730218a4801808008db1224dc80b40807897011914816e0800d1f21944080d208016150014b48078055514024437e114011c02ce9c00580800151080019908afe500840800095a00c1480060800337885a688062082e1ef00005c8286080bedb0005b88012,
  0x80384b07980c80b40570b400500814f45000d1c80a60800abd00bc88802412b4c000b61aea2c0172082068f000090806c080064d05a9d8803e08047e100041c803a08004550551b88072091090300002480325577a0007836d690014a081813d001304803c53d0c400640ad76c02f6066b5001d40e490800280808663000f78805a080210d006b9480082c064400463c68580006080028700a134806c0a297ad00000c800c0800a6fc85c748042085278000c0851875000030804410b5f8000a086f4c001208000e500fb70816a5befdc00f003e38c0094096543f00000c800608000ef012828802408000b50529e080020867ff900007c8052080035f0ee9c8801208044a10030e48012080094d0d791080ae08012790097d480d808004bd08007bb0039e50020922bbc005a080016f0152f08024080486d003f68802208007c9003c9c801422662400460740d0000204a7ec006a,
  0x63046801c808098c300094880500820add0000b8801ed164340034080044500675c8002d2c280006a08016ed007b9c8014080047f124f8480727c1260002a0806d93003f94802408041e70324c4807808011150e65b4818608022b700cd28803408001cf02cca08026080746b00e36c8046080045d5da9f880a411048000f60805713000604819201cf90007e2a41fc001819eb5c008403809c00400d6044000e0801f9d002720800a0800fbb03888c80120fd2780096080009d89171480360804c010307b080ea1bb2bc009008006830094a4800208038330048388276080037712b57c80cc0397dc02fa0801ca50e0ba08028080001d12d770806c08006f76f2808802a08008cb02e11c80184dc6c40036026f5800183578b800420f636c007e081f4d500010880420d1a24006608004ff17aaf880060c00b40086080202d01ea30801008009e300a650802c0abad8002e,
  0x3965c0112080824f0001c8800823d4b8002408005c909584080061a2f3c0078087ff1900001c813008d1671000024822a080b17f000e50804208005d504f5f48004081413d0024e480425cd180000e08005152d0fac8006af2ef800160809fc10001a48098088afc001202ea1800349616b0002a0804f0900075c80cc080f835004764803c03329400c07cc11c02300809a2500035c8106942a20001aa6d38c008807674c00aa08278b9000418812a63885c0264080043f018a8c802cb020dc0006082b97f000058809a0800529005724803232371000180801a2f019940806643f3fc000a080040f0223e0802c08016a9001678802408022e1019c4080fa0800c31044d0c80ea7b2c2800140c5c9000968b5f6400288476bc0038081810d00108480303b8f3c0042649d0000180a2a74d000010807606057c009627706801b0,
  0x816087000140807008003df163c2080b602f20400a00806305000e648056117128004608094130005dc804ea264e0000c080158f00c46880200800ac100225880300875ff500002880340815f290011408032063afc006409a0bc003008128bf0006cc8036080042d3961988054414720002a0817ad300012c8020080116f001d54802e08020c30a7f10803c08bcc270000a880687b7808003cae60d0014808696050001e081f80800c072376f082e213ad3c00c608007cd01e5a081ec29f4a801b008000e3080066501e649005a080062f1edac4801408266f500048480100800af129daec80260423e000240800259042b9880063a48b4003014a79c001e0808ac10041b0801808000c5050800805a080430f001024801250cc38001c08f19b7000030802cc980c8003c080988100266080ba03d01c002407a50c003a080289f001050808c0817a530001d8831c0800a6f0017a0800c098e6800e6,
  0x6c9280000c02a8c8000c08004c7019670801004e21000180800049219900801a0804e850009ac8006080b4b5000740800a080a3b70001d4808001cfdc00280658d4007e0801835016320800c076ea800c60800097099d14813a08011c300407880a265ce2401d4072214003408196f700078c80b4080096b003d14801a0886d9500002880ee2057dc005c070d1402980526a4009c0801d35001dc48008026a74003cc1be240004080574700414c801208329800482a23b8014c13028000be407cc4000e155788003c0800287950210801008004b10099f0806eb6c5dc000408002411ec56480180802911012114807e08000c113aac0806e08a6295000034800c0800fa700d3f4802206b8f800120489b400f6d9f6f8013a042484058e080006704fb888022080085114c25c803808039e5004ffc80047360ec005608320e70004008060,
  0x800bf51b1f20803008002a5031c8082e41487d80046080119b2aa254801a82a60800280801d7d00e7a880e4080e0f3000ae080bc0801b3b12ed28836408053ef004da08066082d74f0001a4801e080585b02f14880325a959c0016080112d019188801a234044002a03908000180f305000542a803800160800aed47124c81bc080a18700060c80260b80580030080010706e708801c57d02000b601f75c00e80804a45005d2480f0082b90f000054801a05d1d0002a26c2e4001c080a4690017c480380a915c013c2287ec008a080043f0840d8800e3cc964002a074498023a0800e3500ea64817808009d900ba5480145f549c000a08000e55e9458806c087c561000060800e04796c004c0882cdb000114801a10a8180154080002f21f69082d8080006b2106e0801e08075b9000254805208003d108005ab008f410018080101f11e35080960805683009a2c801e080f9310018788014,
  0x7bfe0000c093c880018064fa800600c6d18005e080163d009e4c8012100003519ff98803008000a7a183f8806c08003f50057c0802008076f100be008018080025fc899b080301bce50000c0805e750028b88024270830000a0808233006fcc803e03ff80000c08008f9001d0880e20802fb30017ac806810b69401e608012b518134880481b17d803840801ec514eb10801c0800e3500151880120385d400b604116800c018bc38010e56c7c4004603a08000061f5d44001e0800bcf00e688803e080144d0629e4800a080007f08004a3048199004e0805e8b0008dc805a225b88003c080001f29d660805a3c2484001e0812a4f0001b08006080368f00939c806c081fe7f00009c800808022bd023ec48052080af27000228801a1ef164000a6f2910001804e06000b43da0e8004808002092e153881ac080121f0f7d908006080017f0095e4800c080061f00a1548046,
  0x67c5c00260806b9f001568804808001b70847188006081564f00022c80a2080243d0205a8807046873800389cb5280070bd7f6800ea080165506fc9c80128b284004680804c6701b5d080320800d2b04c07c803608f1efd000020801e03bf44002408002390d0cdc801249cdc8001e71bb2c01140800c2f37c75c80b808003c7293c64805a4b9bd0008c080191b078328802408018ad0890f083240892180004080009d1db74080024dd95c001c0ad0f4004e2dbb0800507535c8004008001391e46f8801e08006fd11f514804e080a4d500c450804208011f5157af4806e3e6e1000f005621004c6124cec003094da9c005c080035505936c804804da04004c08496c30001d4800270a12000160808eeb00063c8006080006102ce688042080098f8dae84806c087adf7000084812c080094f70014c80302dde6c0030043104002008000df08001d3030e45008a,
  0x2d69f0006e639d7c003a0339c00078a11c90002a03be5c004809daf40012045df800480800b9b0035b8807a20aafc00ee080039700dc388062020ddc00a2080060700b9e0815a08002d70c05c48308480e5c02a4080072766bb74809608000a3089508808008024f5006f5880360245bc00641a5d34000c185d24000e080011b0f56c08082080189b005904800e909620001008008dd0a03808060080035fa4f6408078080007f063b7080424e080400c8080107309c3ec801808395b3000044805e08010fd009870801e080166915bbec8014059bcc00660803bc30125208012a971f4007c09e13c038c0802cff0126c483522cfe98002008001e701dc3880281714c8006e08482c008e08009050a1dc0808608005cb0a8b5480547a237c004e0801069000f50807608025cd015ffc8054080569b00f80480c808032290384f4808821813c0054,
  0x402d8800940800a5703b5508032267a5400400800293007d0480620838963000118802a081294700158c803a080224f0021c0803608021af0925d4808c0801af300a5ec80900801ad70055f4804c0800971002b2c800e08055f301d008805402c8c001b6083460d0003d483fc5c9a040384522a4c0058021f5400180800a6700753c800c080e903005304803c08709c00142927d40004080019908001c9008acd000c09212cd00003c800c080062f0099cc80200800d1317902480280f9bac00360800455008e388068367ee8007e08016e50210c4804008ab5a7000084802003752c001e62f140006c09ee2d3000008801608000490800065b6799d00060800029157890802c0800773345398800406bd90001a0800493073b4c80780800623003a94800a080006b08001eb0498790038035318000a0803121008afc802002087c00581deee4002a03cbd0001e080008308003cb03f115000262f810007c9865c80084,
  0x80028700b4f0805a088045500003c8102074148016acbe01c0054080029505c5c4800a5dc2b8005008165430000b88006080025f08dcd480220806dcf009468802c489b20000611ec3c00a8637bc4001c6079bc06c20800c2f103a3880180802a89032198808207734c0026143648000a09a231500000c80020803cf101fb10804c08df18003608c04c00aa080f2b10004e8801c047160001ac6fc2c005a0f19a8001e022dfc000401b9e4006e08101c9000268804208001a3030074804026eb9c0002080605f001c30820e08000072a0c248216a10b6801160848eb70002848006029230000408111670015d880380800cb300a01880060801115002294825608001df05b3e080921d7d34000a080c7d50001f8803c0800a490068d0803e0a238c013087afd400cc042ffc003c090d2c00020804e37008fc080a01051800014,
  0xc1c9b8001008002a1170058814cb490b00052082eafb00039c802a2e05a800620815e9f001244800a642ae000c80241f00006080113908a98c80ac08000c10151bc800202f9c8002406afa0007008700000dac0044c022c080ebc1002394801e0800ec300a158800808030950028b88042050824039c92c1ac000a023328004e0804087000654800e080010100fe20808208d00c003822496c00f4186c8400ba08068ff000e1080bc202eb800a2080b65900213480180ecdd40094188e14004e0800017116520801e0807ba9013d1c8030132ce4000c0806f4d0043bc805a1b262800960336e4000e0803821001a5080940803599010f3882b804f518036c080442303be80804a05715400ca1d440800140800e090076708012144a7c0016080f31900096080200800c8900d820800c031838002208012230144fc802a,
  0x1c729c00cc0f2534013008028db0077ac81860800593020be08006050cc4000208017d500401080125a059c00240d50a400401fd34c003808424030000448042505910001208023350011fc8052080020b2958d8801208052b101083c829a195cf0031e0800089080009d6830f5023a080dd35000360806608000c70800125034c450038080014b1c3004800c080042500d42c801eb68030000c0353d8004e4fd66c00240811905003e74805401ca2c008a01a888000421555000260573a400120804a0f00032080340800ce30042d880660800be102a2ac802cc80d7c0006088023f000058809a082b43b0009cc80200800a750027ec8072559310001c01ea08007a08025970347cc8012080b053008f60800c11f88800282f8728014035c8d8025c080149920a84080d8b31bd0001a08016690297348016049050009234328c00600800e4b191d2c8012,
  0x8002ab43d4708058080006d820320805406afc80026080298f00c734802a0802c69006e1880123e9b9c002abd6e20001c080013d08001fd0a2439003c081156f000390806e3467ec00300807e2900436c802a1ad8e0008e080675b0061148030039bc400241f041c003e08634850000a0801808000ad052630800a059a0c00ae08002cf01d1c0800c0800137038ce8800280f7bc004e22db4800660807e9b00032c8006aab15000066da57c003c4eab7c06120802c2f02bce8822c08063e9026b5080380800de50010408030080307d0095e0809a086e12b00008480305e590c0012080009501c6c8806008001cf06589880440800abd0974e08034080006d09ead880440801a3f002b90803008002690082f080a208043eb00097c8016021060001409e841100000880400804955000468800c080002b080028d14b8610020080467901006080b2b2749c001208014b10014588188080065b1e6838804801fa48002a,
  0x90afd700004880600804bbf00f678807e2cbe6c00141cb58400120834c45000560800c0801619046eb880060801459000f8c8046040470000808db415000020802a24f644001e08e382100005080a8080015d08003d700d4c1005a0f0e54001e67d1b0000408001eb70be28800808002090b80d880643d99b0001426aef800280800d0315691880501087b8002876d838003e034eec05100be1bb9000004826203af3800060800115015954800615fbd000780803be30079e0814401ac880126080016f080034700cdbd003c0819891000204801a080756b011ba0801808004c710b9108066ccfb14001e0bb058003402808000140801867006c58805a080023300acac800c08060230185d4807e0800805005b90802281fbf400ec080101f043184805e0803ed70089e8806c916aa00314080014b04d468801c023e80007a87986c01ba0cb65802be0801e131669148026,
  0x4f911c004e080039700b7488008080010101287880400800a3d04ad1880500800f59174ea880582243b80018080132d013e18801808013690020b880320803ae501f1d48042082657b000260807808002f5005bd0805e0cae84000e0800049275a28806a0800eb9007dac8002024f40005808008152a105081e60812c2500068482ba080028100c9b080760800b115959d48026a101e8000a0805f99006b64800c08002090bd89480320802b9909fd58803a08078bf000f0c8024080041b04a81484163af2a0006c08033c1000548804008002f52a7ab88012395274000c27b6ac00201650a40018080048101409c805228b88800a4033f1000b20259bc0020080008b08000c13a02750030083c8bf0000d4804808011fb001fdc84960801b2f001d70803810cb80002436ac1800300c4df8003442ab30003c0800053080021d02c7190036074ea40006288480005037d2a0014e080cd3f000ccc822e,
  0x802b69017868805c0a27f0002454522800be08029c30013a480b00801ead000cf48030082a0d300098c806608026cb0015a0814e0804a5700df7481b20351a0001008008f506a74080480af9b0006808326004fc0800af15106a880fe020f1400120817639001c28802872b0880008cf65480058080e879000b2880143f2db00016087400f0001a48018080572300888c80300806bef00635480480800edb000fcc800607a418000206ef54001e080143b002c688052baba240008025fb4000608035dd001b28805205786400140807ded00489480160817dc10002408048079e3001ac0859d070001e881b60800d55074e64866609c1600006d7974c001c07f3d40008082384001606ea6000240800281014148800c08065710003c08012080ca73001164800c0800059080010770f29d001408003b30f125c803a080004306415880360803091029b2c81280803775009ebc8004,
  0x80061f0058dc81028ef4080016095228b00000c8006026070005c080277f001c788016080005304203c801a1318e8008408ed19100001080280805f27000a20809c08141d9000be8801a024b5c007886920402b60364f802de5e8344005a0851e9f000098800a099a2c003e04e9e8001008a138003e0d568c001e0b14c0013809fdf000220801db704754480ba08003290092588036057984001402304400160533b8003c1cff20004a08140110009d4804e080118100491081061a6cac01a411535c001408078d9000704803a602dc0004807311000b008000432aa5d08034080e287003df880200e82280036080013905e504807001e99c03ea080da510001088026083a765000244804e2280e0003c5526380082080030539e3dc8098af21ac0004080040f02850c800e081b8170004708004080510b0030a88030,
  0x16a3780186174a1c00640802e850005dc80143851e400040a8f6c0030093b82900000c8024080628d003384804a2336c80030080099b0919d8809608016a90041b4801608001070800133016ce100c008010a30b4ae08012080082100429c800c43f49400680801c2d025b1c800608009fd306fc8803c08003e50051d0800a05f31c0042063498000e0a92bc00ee100003b10200080320804de10008a4821a080013d018ee882c438682003d44de9d8001e0ee064000a3501a8004803379800540800be915f2d0801477ded8001808022090646888010030ca800a4082637b0005b0802a0808587000fdc80360964fb7000010802808000a34b73208024180001196e9e8801e1123440050086b4d7000064801e301d80002238bd7c0072064e18000c17d540001ed7a924004412fcec009a0804b77007c68804208001cd00d014816208000ef1a8200807a,
  0x3ccc402be0804511028a00819c0801945000d0880d408001eb08003c70298a1007e08532d500006481f208000f10293c0809a023a9c0110087435d0000a4809668e9c00010080043f13416080180800463026a308012220ee40014083804000609edd3300000880105b77d800a8080a34900c5e8801a46acd400180800557087f7c80e879fecc004208006cd02e3b0803c3f8bf803322a93940462080b6b1000230810e0901d590000148076083ece10004088042080048b014de480420b7840006c2f8e7800660800cc703b7cc80440800329040a5c8006149018000608000250800115093f95002808dd11300003c8020349a2400520800823012a08808c090d54f000010802e0804ab1000924800c1000841009b34802610000354fa29080180807187003bc0800a2c376c00b010903c000428272c004208007e100564080900800035042c60c06c0802af1002f2881d40802665006ea0804406eba80480,
  0x8a132f000054808c0aa584009c0802861002a44804002820c00560f4a38024c84497000cc08025bd0754d8804c0800053080008b1181a103ba067fec003e080fabb0042d0800408000f1131b3880f6846954002408799c000e03a2b800102a35280036080b3cb0010d4800608000fb09150081101d7ee0000a08026590071648006080002b080062309a2c1001e080031d0c3fe48042080002508002d714400100380801f99028cd0801c08020a1005e9880380801421003bc88018082d60d000068800c23ea600040c385e0002c08000ad09cb1880345830e000540819cc900040880960801b31004d4c800e08004cf06dff080842bf2c8004008ecc802f4515400003608612730000cc80320a35a11000010801e138c040022088f6990000308050123f700010080cdd3008310804e065364001a0804bf7000760801805fdd000061241a4003608ebc800760801c550012fc8008,
  0x800c41012f2880ee080bcd50042fc815608001cd08001f700d8c102e208003ad02a984807407298c005e0800eef02644880260800f4f00cddc801e080095fb45230806634e0bc000a0809ef5003e70801208000351307f4804412e35c0010082d94004e1f5cd800aa08016f7001264817e2036280128087398005a0be3fc001208065210005b080d60809e3b0003cc805c080046300cb7480041605b40020a4572c005a0d45d0000c0df1080070081958300031881800404b80032081883b0000f4807e0817f35000e98804e0816d590003f48084af9964002e08018df0010688054080023908003a100999103f00c2a90002008000a75b3cf08010033f90000c0800ac16363a8806c080002b080023b06f90141ca08ca57d00007480069dc8e00004127e1801040369b000340800581080059f004129007803fd680008080a7ed005b48801008003cb0fa908804a08053f3000ff4807e1a5208000a,
  0x38393400d4113f5401ba08003473830e8826c10a690004218fd1c00dc0800ae50da3048036323328002c74e27000060802ec1001834802e0802b31011b988026abe27c002208003d7138e28802608001af03382480ca08311bf000228809806717801d4080015d0414a0802a0d0b1400047e71dc0060087e3d10000248012cbe920001e080ac610090e4809c100001794554c80061319a00290aad200021c01ac980148080078d1a725880c825a5e8002e080dc5100084c8008022a2c0010080594d00044480064e177000240651a800480ec8f8004254af14001a64ad80000a080017f1cff8c805008c361900007c801c0803e65003dec803808571c300009480101d44d4001e0800301c4cc98803608001af08001c905a72d018208018071134c880a6080046906e244800808026350e70448132b20ec800d608081bb0001d480062e4ee0008c,
  0x6fea0004a08004c10a4d1480360531e000420b4a0400040800bb94146cc803608005e701a9588008142be8005e080489700e904803c0800e710022d4801273950000200809f770004c0801c080e0f9000b58803e081f1450008b4800425e99c00360801ae3025578801e08004b1c4e6e4802a08020fb001458801a08098a700b6448012080065503cc10800a7adfe400720804db3000b2880840800ed10036908078080020b19fbc080300665a00480080033d00fc608006a7718c005c0bdf1c001c8a5fac00a809d85f500000c80326a1650001612b8bc00440801d35012a6c80be0805341000480803608003370c37ec8026080223900edf88048325c78000c080090700b560803a080008b08001670bc3350012027498005c08019cf1d6e908016080a7d1008094804a179c90001808113ab0002e080661da9740024169bbc01ec0800b2309263c8142bb7190005027955000a6,
  0xc9a3c003a13d74800c601f02c001408003b30457f4801e9ee8c8003c2138b0006c086147b0001288024081745f0000b08024250be8007c9f435001340807d53000308805818000059d4cb8806c125dc000ec080775f000218828e0823f9900061c80365b38a0042408001a30800277033649003e080412100082c806a08000130de198808c01cd900012080083f001abc80160a15e0003008004811c800080680809c2b0013f0802e0888db10000fc80066b926800440804f910160c080100223e0002a080155f09090c80143dc1ec0012080993d0059808040ad490000f8080023307139080360898ac003a022c50006642a4ac003208000610800097117d01006a080393d00830480440803a51000a94817450b3c400280803c2900e31c806e0afaf00022080038b09e04c827203edc805220423bc003a080187f013b9080420a707c00240800ac104fbcc8042,
  0x1dd6c0002080018da601f080a8080035b00faa0800c01bfc800640805f77000cc0804230f24c0048080713300a8fc8002024d7800b4080003b4790c080c021a540033c0885f0f0001288028082b1cf00046880060810181001b84807208009a3036f78802608000df60b47c8154080065b01334482d80806ca10002fc809608000c108001af040a090064080011508001391e7e310066036894005a1693b0000e1624dc0094080723b0028ec8008080536300b84c800c01eb24001c0e211c00360804c330004e080680844beb0000d0804008006fb049b9080140868e80142060eac00a838f3f4021e0800a610c4d4881a208005cf0154a480020800ffb0020508028035940002c08027770037188066092090b00001482320800b6f20c74882100800c89018d08821008009e3008508803cb00a0000500800e1d03ee60800a08004550251c48006086f40003808b10010000508030091450001608000b308002dd09ca2d002c,
  0x81466b0015a8801a55585c000c08601c300011c802a03ace80046080042501e72c802c03996402dc0800aa915f5cc866a080963d002868802685898c001609a320000608008cb25beac8024cb4534001e059e50005a134ae4000807dca400067eae400006080007f0cc44c802408032f30050b4803a0fd5d800508b1678001608000b302c2a4804a083680f00026880460823e810006e480383533ec000c046aec00580207240066081a2db000648801208009eb0c4a04805a080130d005af08018080050b1fbc00803608160c900156c80660f1608002a080047f06aa9480d2082a99b000150802a0844f29000054800e0800a57019de0804204b13c011e100001f3661e080ea0800d690024fc81400803c710003ec82e00801c2b112efc81ca303848004c080f7cf0038a08036168b9400180800493003eac80260978e1d0000288030030478001608043af001dc4803c,
  0x80085f13158c804a08a83803debc1a94013c08010210c7614825203c81002c408003f53b0fe88020390178001c080036d02f5508026080030108816c801c080122b00216c801e0818b4d00063080660ea6b400266d18b8002402fff0001840f220000c080059902078880ca0808a5b006f848062080062f0505f0804608025ab014a3c80300cc3b4003e323cc8005e080060d29c7e4801a08012fd00d22880040802a5f0017d080128b6f74005c26617c006c0836bab0002ec803a0803437005d4880320827149000d34806c15d33c025e0800175080020900f01100969fa60401361cb25802b808000e30c5e688170080013d08001c901dd990112080992900138c802a08073c9002f70801e019c74004a08020ef00a400801608006fb004bb480b408008410c024c80720801b9117c0b8800e14b8d4001e08018b301673080220dda24000608008e10df320801e0355740038080176300970c8046,
  0x8340ed000174807e080010d0235c880300800ed504d89880743fe2a001982956f000a20805d0b004e4c83280828a1100006c816467776400f4080067f199be481f208009f700eda88002292834001207fee000a208092d5000374803008158c500247c80dc03c99c00360800de50023b88036092ff8b000024802a9609d800029ebdfc0094087f60f00003c804e0800059080020907953100aa0871861000044802a0e87380016083b0d500006c805008293390001948150080004f26f1f4833408b22bb00005480c00814e4300029480e608004cd2cdd2880d60825e11000a44807459789c000a145e600020080f5630002e0805a080c99d00011c80be08000ad08000c101a85100d202237400500803d19001204811884fa140012077cb8004e09c265b00000c800c0802be702cc7c802cbdbf6c000608145cf0017c08012080153d033f5c802a08001cf00f1b88018045758006c21fdc000ac4e95880006,
  0x80016f080042701666d0114080e14f003394804603451800900821b5f0000a8802a04d9f40320055a3c001c0802e1f00c75c800c94bd4400120804973003e4080420801ae3075534817606f0d00252b913dc0066080003d367a2080044d17f8003c4f55a0006e288adc0022afc14000060807f430007a4803c080018d400f5c800c083d8fd00003c808c98263c004031485c00300ce46c00660d19a000600800ad9005be08062662774005406b62c000c0cf4840012229288015c0803af30008c0803a0801ad50996fc850408286c01aa0800dbd006210800e08215170002a4800c01eacc006c0800d3f00574c801008006c50a473c8084080016f1eed6c808608271310003108006080254b04c2ac800cb230c4002a0800481aac8d88088080001308000670cd489001e8c3bec00440801145015de4800a08016eb015cf080b008159cb000df08042080c8ef00215c8004,
  0x6f2900030084137d00017083940c19c801620801fff0014f480780800b2d02bd348002080b10500059080420813b49000f1480fc084487f0000ac805a0839d7500058081961c79dc019e0800b29263868802069f2d8002e8a9d8c0014136c94001c069174002402b17c00440815e590002248060084142b000044803c080d65d0019e4800608005150398d8803a22b7ec002003640400220800ce3043a10807404a248005a088c92100004c800608028bd008278804e081087d002eac802208015c101fed8804802dfa801da08000f1080047f0162cd00ec080120d05dfbc8306080286102656081c6080160908450480304924ec003e3eab08000604328c002e080224b0980108038080002908002510e5f6101925564440010080c8ed00081c808c081c1350000ec802e08005d5831ca8807408011a514a2808052080cb17000144800608009a306d530802a084216d00003c803c0802e030049d480aa061850008a,
  0x5df2001a269737401be080202d00c0e08024b0d3f8000a080671f00030c81580800c8925e76c806027219400160819919000e28801a045274003408006d901e3fc80181401fc0056064cd0000408005270cd278800e09e6bc003608003d1b868e08010084fdd70001808032080522700a06c80700819eeb000564802a08007bb097308807a08148ff001034802215c090003e080260502380c8124082d5a700011481a6ad0c200088cdec9000a89ec04002822d40ec011c0813b11000c7c805420346400160801345010590801408051250008488016cdbf24002a0810aff000108805608002e701d434805a08020b90b3498807801dee80046084684009e0869ccd00011080240b020ab000008803a1243a400441361a400780822a710011e4801e0974000028037d7000080804df90018a080060800a3d93e50c801cc6aeb4004e080003519b5408068,
  0x47490003e080881901141c802e0800e5900ba1883f6080001f080006d1d0bd5024208011c53d9d08812cb268100028080024b00fae0805008000c502768080346515b8006010b378008c0801091003d4080121154e4002a01d858003008cf48002a080109300c74c802a910940003a4d05440078080118100918c800809b2eff00001c800a08000e50cd6f8803c0d44c0001e08015cd013464806608005f30027d8806e0b70ac000c08100b7000724825e17c0680018080326b080a088204082bbe50000708010277cb00042080040f05321480cc0d796400b008001010f6e1480360760a800aeb9e19c02703f52ac004608002bd039600800c4b2088010267ebdc00325dd880003459344800240800097080011b11de11003601a97c004e5d8c28000c080006b0800935023fd1007e15d164004e080095f043578800c182400001815d7d00038,
  0x801db700cad080844dda48007e05e01c00042d987c0020080090700808c80b25b01a0006608295b700048c80120806809000930801205e4ac000206db38000a5401d4000c2b91f4002c08017230019ac80280465cc00b611c4e8001e080d01f0009ec818623b7c001088dfa100004c9b38800560805597005abc800604e2f0000a08001251471d480180800d2d192204808a080016100ece88056080a229006a9c802a080006b080057702b4a905bc391560002a08000c108005cf01395d002c08017b902018c8010080083f04796480482ab45401ca3898700058d7f58002a80800ce50088f0801814540000241c4908002808004c7087c48807e0800a3909f8ac80380840f99000424800c080179f0d7f0c80101875fc005478923400200f902c0022080080f32ef68800c080092b16ff80802a0abdd6700000c80aa433b28002a4fd984003a,
  0x801bd70009d4801cbfaf3c00020800f170013488004152130003c12e298000264d00c005e0801e8f000948805608020ff0cc3948012080120d0d2748801032650800121746e400661d0d48001a08f69c00acbe2624000802ec34000408016ed029094808c0d4f5c001e01a50002a4327198016208028c100669c8122619f7002f80c1a4000ce0afa140030080013d2a76c4806a06f2100044080269b00b228802408001cd00c0a080723cf5bc001c0800745041eec800e1895a8001010ccc800328da16c00220802cdb07ea20806e09d03c0022025200001808005c9177330801a5d16f4001e02b7600016100033500990c80840800935021a2c801e01d43000c60803023002bd48018085e86500006c80aa0800175024ee080880800035080068305ebf104a4053b98015808127c900044880d2022cdc0012,
  0x81e2a10000b4800208077f9005ee880880809af70007388036075b040098585184006a08007eb1d053880308eaf28009c080602f00702080560809f7d002b3480dc0800fd900369c806608000b3080023b01dc7102e40801bef00c578843e081c0d5001dbc803422b30c017003908c007e01a648001c0813561000270801a084e84004607a1f000480800223089b20801401cd6800280369480072a1cde4004a03ce30005e08023c5001b84800215a250008208001bb03e0f4801e0800fbb1b8a308032082fe2b00032c8060082fa7d0000648022b3e7e8001a080217d000e9c80520801597003090800c080069d0f2658806e0ee484018aa2fca8074608024f500305c800c033ee4006c2757f40018080fb7d0004f4801e033ac000b4085519b0000688004080ac8b007b90801a1383a40010080067f02a0e4808608005512adc1080a68080a40032089bc00036,
  0x80030100b1e480120806f6500132080200d0160001e08001b108645c8144080060d00c34c818a5bfe1802540832b930000e083ee08002bd42c804800c08006a304629c80b006436400242f56240004a47ffc001e037e00006e0a519c005e0800b65480f788006081afa700168c80320b486a30000088016479ba4001243c368004a01fa14011a37b1a000100800049041640800c0800b9911bd2880263a58a40022080078d0051a88092080d4e3000bcc801208004eb03203080040800e75006228804208031f702c85c800201c34000280800685068970803608d87c06980ed674005813fbb40096226fc8002001c76801360800cb510ad84803e883250006402a85800080811f4b004a988012041014001e0800aed01754880b40800a57013970800a09b8d400120800151080017b1cdd1900386c9568003011eb980048044c38002e,
  0x80b281000264807411acf4002e02e71000260800ceb00820c8084080442300d7ec804008002bd0147cc8018d796940074080c1330008a48220080bd3500ab2483180cd13400124612b0000208042c5009a94801c4e89c400140802f7d03e8f4800a07df58000c031c800006084250300003c806c083416f0000548014094296700002c807e0800a490021c8803c04370000d80804e5f0023f08064080052f006e28813ed2fbac013824ec94000801a1ac00240803ff1000b8c802408302c003a4129c8017608000b508000ef217b750378080018500e9d4800c0800fa30022b4807888fc9c00940800d55306dbc808c12cc1c019e0803b210022b880102a00a80036080111500d71c802c2e7ddc001896761c000a080006d080045d029701005a51702c00380787c4001e09c760008e76df7c00fe0801d410eaf08805e3c3edc002a04e228005a,
  0x8000135822b880240801795014a3080680800e9500fb80808a080d04f0026fc814a08002590482d882da08008db45d47c80900802f75000b9482040204cc01803d1334003008019990273548014021884006c7172e400ae08002390764c080240804223004088802a31c10c00060f3238004008001b1266208803808016d300455880340802593000b40801e08425e100056480da08109e7000250801808045ef046160804608006ad00de9c801e0e2ed80002a821c40082080157d0027f0821005013000e40800e6b6a43e8800876ca1800060596e40090081453900047c8028080021d4bd884809c0808c89007bb4806e080146f000b4882ee080166f0011fc824c0801733044e3c810e5991e8003a0801c4500a884808066fac4000a0858f0000619f0d400360801a21085ab88006b03dcc00260476e0002e01bcfc006e0800af30497f88340094548000801a8780022,
  0x1297b8002a0800bc301649c800a6a863000d82cc9a0000c08072cb003108807e08008e90045fc8054080136d006cb4800208002a107f6a08018019c9000480802c390a97e080040800e090034388044080055d4bb110801617469c001a080009d08000d301b8f1000a0ca134003e081244f0003e0807e0b4784006408003cbac0c8c8498d0233c04aa082874b000c48800c08000a70fa5008008080095f0080f08024084319f000218801e087a0bf000044800608003ad789e2080400801de1006f60802608994c700007c802a01b14000120f6884000605d170000ca666e800b20805243015204802a0804d950012c080300800d13847e6080b4080024106403880380831c870004a880061b5a44006420bd7c001e08000710f8a48805a0800e1d4665cc800e080079d015b18803c01bb500018bbf8800040080ede5001200805c1010480012081a0a100037c802a0801349082030800608023c900233c8016,
  0x8001fd045d80802070564000d043eea00018080003b08000c7160051002c3b29a800a0080011b271d8880840800709002850800805584000b408004b102fa9880281cd238000c0800d851509f0801e080060765717480540800aab00fa5c80360801b41015120802c205778000a0ab63c003008c7e4004e0efa18001408020c50267d080fa0801c2d00414c8138052a1c020002ecc400466224a00024080658d02239880ae080a71500036c81820ea47800e81000017c8110882d8081763b00065880886a5f78002c096a71d0000108004080429d003948803c080770300321080382c04e0000c4bf578000c33f110001208007cf197c2480220800b930a5a0880442e4980002a0800d13004c84802e4d49f00002080143b01b5b48058083dc150000b480140a24cef000014803a03fa80008c080019900f538870c08000ef0a26f081e8080016f016a808016071b5c006e,
  0x2ad9400460806b950006d880060819f1500065480080823cab00041c8022082e86d000108802608036590099ac802a0800e5900161881600325f801ac33bd4001ba08006ad077a3c83da0800d0f007d78805808000472b5738800208003d10147bc80286dbc6c011a02bfe0006208019310039bc801808008232b63348004067fa4001a380cb0001c08010f1358db8803e080a5a700345480d2082d6a70001e88058037c9800020813e97001ccc80280801bf705a7ec800e0482f800823944f400480c6084002a0a7070003208045d90011a4803c172954002e0800c610017b88032080794b0001fc81000800bfb023cac804a08016551142608018080103f27aaf0808208008054a7b64810a08001af03cf88841408062a5009a70808241f16c000203c448004609a44c00180801b23000e04800cc7680c00c8053f5c01ec032f7400120800ceb001ec8803c08001f703bbf08028,
  0x80716300c0bc805a0809883000b1880a002c718008602fe1c0010080022300ea9c801408008f90a3444803008004cd059d2c8024042f140040057eac00200801aff000adc804008006d3012eac80740e707c009412dee40254897c5c03c0c1434401a808000c717358c804a083d1290002b0801c080056534bc7880840802a8b017f10800c01c788000e020894004008cc44b000024800622377000140490b8003c08003d12482d0802e0805cf90007ec80380800aab0016948102093e6000040800223080052f010ed9001208055ed0007bc8050080c203000514804e62d4d80010080032b75976880120801319005d24804208069a3000570800c03f5e801100350d8063686dc1c0154080269f09ba8480060586080084032cd000020257cc00480803bad0016848042080062f0c32f880280800b9b16f4b88072080246b0260f48012080097749bd2080380800295064bb08006,
  0x8164e7000520808e080082900435c8054080009708000e592ce15001408002a100a21480169ff1c8011a0e7ec4013411fb0c00360869ddb000040803c0803e0900068881ea08b886100009c80da08003715122408084c8c4f8004e7a255c02e208070750176d881ce0801349003dac800a0bd9780024085946500006080180801ee30abed080300800653016350801e08006cd1eaa6481100837e13000664805203bfd000a80800623010500814a081b42b000aec80022b29b8001208668c900005c803002957c003a080a44d003030802408006b9529a288012080c7fd0030248038080b69f00014c801e07fcb800660818bdd000ba480f0080159b06b83c807c08004b102031c801a080011509178081601511400624092094f00001880060800257011db4800c080999b000174800608020630f238880600a7b680006084765900003c814ca7b774000c99dab400120801d390188d880840800c5f00f9a080183a85b0002a,
  0x9219b8009408000e308006fb013441014c1800005080003573eb0902340802467000ec080821fc86c000e080135d0221e0805e08010b104fbe4801a3459d0002a080571f008bc4807008e62bb0000248006080275f0043b080f0080009508001071c2d51000c07276800180801999001668800e022a140016080044f010680809032bce00050080083306794080a00822a890004808218759310001e08002ab02c8e4804648d668001e100002b08000613fbc0500540500040006081f53700016880262bb764004808f9440048080002f04fcdc801608000c7a09e00809e0cf2a401ea08067e5004ef083d2173f04007208002837910e8801e6d42d4000640f92000480802afb02e05080c0b7387000061275b400080b6b04001608003290081d88014bed02000a20841a6d00004c8030080013d0800377023dd5006408024cd001fa4807801f02c000e087ea5b000068807808041ef001688802e01dcf4003e,
  0x81c76300029880640802287012f30801e321b7c00120801e6d027ed0803e080f6dd0003f4801203b890006409fb88006e50d0f4002804c59c0066a305f001040601d8003a08018f5001fd480ba0800515639780806e08062dd0005e48174080151f00193c803c0861a6b00008c800a0e3c10002a081ea6f000d2c84520fc4a800cc080027706d960824091876000460a267cf00000c8036080cb3b0002b8800c08000d3014c708032149c4400106d96ec007219bd68003601ee94000c080017b09ba3c802008001c10237c4802e0df1e8000291e254008a0c72b0008411b4080016084de790001ec800612d830001408074ab018d888034135f6003aa9811ac01e40808329006c54803c078b340026081e2390001408022080015d361d64801a08002f50b4c088046080099b00765c80120fa7b8000e080640300055c806c080022d00a58c801e,
  0x81ab8b0000f880060699940010090c5bf00003c804a65d488003608012b300235480b8c7b1d400241f61c4003c0805bc001a0802a2f0759288004080131900b760801e080448f01f6d4800608003a1005fe880e60805a77000a048654641d0400ae203c6802d00802e790005488034080007108001cf133bc1001213cbcc002a08004eb0800623005989000208001bb2e2f64803c0801d230012dc800a5d8bc8006008093b3000b88800616cbfc001e08000e508001850ac3b1001e1bc6e400121a3670003c06da2801024110cc004a43a9c0002408007372faf08800a08008411d031c803073bfe40066028ed8004a080037107fa5c80f40802e0702b0a480ced866a00036080534b0037e4848c3fc5d4000a08012730425888060080010f0fd7e88048080079f0063d8800c08000c70fdaa0802408008330be4b8800c4194c0005007c420001e080004f08000ad634805003408001cd08005fb00bd850002,
  0x8008db001be0828e035024006a080b8850003f0800c10ebb80030082bc9d00013880144f9c9000820800f1707c41c80720803ebf000b8880980808d9b004168831e0b98c4002e080294702ade0802c0800eed00e368801615251400f008004bd286674802c0850a0700012480220800727001f20800208106d900089c807c0812c1d0003b4801e057258000c08004451bc8d08018082fad10007208024080018d01d5388054037dd000540803923000498803e081ae5100017c806c045c94006a3781e0004e08010c904d8ec80060800af123dd3880b0080062b0233688010080089f02a28880ea08022a305efa48060080002b091b5480440e29fc000408096e5007c4480661af6e800865003a400360a18d0046c0801c19000eb8803802f5a8016c027c3000fe200fcc01120800eb900411080420800883018dd480020c9ce800180853e31000038801e53e50400100800bfb92cd548062,
  0x83b63f0002e0803c182a880030080e76b001468801608a41a90000cc80260801999002570803a08016b501c1c4805035410c0030080107900a1b4802408043f90291ac801005c184003207a03000480801231001fc0812a08270c10000b4800e051b9000120811a79000614800608706a3000020806608324850008fc81f2081ab33001a50816c0802a73008e3880425331fc013202ebf000bc080147504ad2881a40801459011f5080120802d1d00bdc4804608001250bff40808c0807a9300b018803603fd4c039c58f69400220800de5077ac0800c129f18004e08032ad001df48078080059509d37480025493f8001208000c704bfc480160c2028006083bf08006c24a0b00006152ae4006e080040786bfd8807c072c30009202a514000607b0200046082e565000384803c0800bdd1a29bc80320803497022c18804e080499700fbb4807c08010a50056ac804e0ad1d80134,
  0x2138e8000608001eb03573c801e486fc0004a08015bb1d58748012153ec80076020a6c001415d27c002a08001150ca2a08006109f8400101fe96c00d846b7d400120801345006c60802402830800383cd688000408001af00f420801a080a7d10001f4802808019cf03c4ec809e080028300dba080b808002930800443017af10024080813b0004f88084080003b0d836080084739900004040c38000608ddcef000024800e347d20004e080025108006650078dd000a081d51b0000f08030080093523ab70801a0800e211c8e848028089bbb10000248030aee31c001a0801229002318807c080fbb7005e80802a3a2b4c036608003e5014160837e080009d10983c805a0ac1d0036caba8780068080006b08000b5038a59000c08014b1001630801808163990001c0807219d4d4000414c3040006052b78002c0831625000070800c0816b1f000ae8802224324c00020801bef06bf308018,
  0x865b0000020800233018eb480481a305c058608030910325e08092083c355000044800a0849a21000048801a08146b9000604802a080086900746080c60804061015b6c8016080031300c13880140709c0004208029d7012a94800411f3c4002a4f8ae00026080102b198a248076080005329a1f88062080783d003754803608005cf0711988070040a58000e08173a70007248052746508002a0801f3903ce3481380a32dc900000c80060800ffd10d62880140803481000aa0800a447474000c0e306400300cfbac002a02f100003808017f312e290800c08017b9001b5880280c6f4800320800283009de4805208460010004e0801e0801381000bdc805c34951c000a0800fb3004458818c080006d74e500803610aa2403800804db100076c800c4f2ed403de039c400060080eee1000100800608004251d7244804009fdec0018080099b0574d4808a1c0a7000126208bc0042,
  0x800e4b4fc7d08012080033b1395b4802693d8200070080123704f68080480c9870002404c9c8008c031010003a0b5a64001402b2d4000a080bc3b0007e0802008016cf02332080161c0a7c00446900dc000a91cd28001808004cf0899888036c20004006e080197900472080040801e0100727880c01a08680024080061134aa3080c0036b100048039780001801ca1000c208170bf0013f4819808007ed1265248082080012502686880980397e8010c0801639000c30859608047bf0074cc80120800dbd38f300801898d3d00016080025f069984801e452688005008035a1003ed8801e19c6b4000608001c1036880802809f15000305da59000200810975002990804614cbd4002a0801aad00ddd0809c0d3fc8001a05899c001c080029508006df0095f5001a58ddf800280d750800c0081d0f9000618809e12770c02e6,
  0x802923003f24803882424c028274fab80504080f01d0002508060025490001608008150022a480120804dcf002ee0803601a3040006080b4670004388008cea80800ca07ddfc0018080014b08001f70127750032023d10000a08017b9001a64806c080c6dd0014948002b9858000100801cc901b4e08054080016705e69880240800d0f23c2b080841dc4a80030080015d00c0a8800c0583b0003e634a54007226b750003408081530024188018052f68000e08001e703a61c802221e118006c567fc000da09cc7c006a14d01802d8080004f0800133037cb90006083ce4007008000b59cd9d480362e75500024080086900f708808c08002c500a0f080460800a8513106480120801f49037c20801e08003591e0a74806e05ba7800be09c7bc00960800fd10f55e080b608002a586f0248028080011978a62c80180896f61000054805a081bd5d0000c080424d0cc40036,
  0x78f18006208126d70018dc801e08026ad031c7880c408d2d000060c0dd4004405345c0024a4c63c000c0808be100080c8004081f74500024c8062079ed000303ac190000a08000e9503c648020080041b011bb480280634a400480f321c008697d4d00018235ca0008e081426100147c803c08351710002648008087165f00002c801e080276d001640806a6c261c00360804451012d8080aa08318c500025c8016080e5a3002a00802c0807895003f88802e3a76640062080058f020a38804e0c6c14001c16d634007a0332c002e803b350035805a3c0001e080bf5f0024cc8012091f20003c0800209007cf880ba0800b8d02bddc817004a8c4006005242400246e893400242ed45c0046080c56f000258800226093c01840305ac002c5690d4005e08001b7c097688006043b9c00180208d40018,
  0xfaa9800100800065080009d19c3f9000c08011ab015360803008ce80002c12bb88001c04e390006801b020001e0806dcf001b048030a1488c004208001e7013000803408000e90c96a88036080026503d0bc818c08000c501f46480f80dd4bc00e2080c3a7002520817a080008b056d3c803e0825ef50000b0801e080011b0f0b7480cc08008e901888c81620800821006578800a080c51d00063c8026080358f004a3881fc08001c90ad400819a0c542d3000004801014accc0044080006508001af0a859d003a168c30005008074b70005f0801c08003df005598802c080348b009f80801c0caff8002604b6bc00960803f5f0004f0801604b8340030080048b020f7c803c0803703010c14802a0801c550072d88122080246b0011448004080052f00e364806c0826d6700006c803e0cc278046e0efc44039a0809c5f000348800c0803cbf006870802a08002dd2d0c54809e9622a0001c0e116800120804e370003cc8006,
  0x829a29000a50804808a3fff0000c0804e0800d8102d03c804a080149f07d6f0802408005c9013498802a0800d21045a04801016448401a601f4780016da3eec007e0800821003120802408016d900748880140e6090001008001cf08004930087f1006808000fb0d6000819808021af0040f0820a080199900298c858801e58c000484d854002c1d47c40070051fcc000c0a4ea4006e080183701eaa8802e08001cf080035b03939d0038080404300886c8024080759d00053c80d60a3758000e0801181002fec801608016130c8eb080080814e43000e20800a01cdac002a04b438006608001cd08004ff01f675006c08000f12833a4800e08018eb0e4088802208402550002348096c71e08001e7000d400240800751008c0480600a503c002c0800b89403b2c809a0800e3b0029e88374080044f017990830404fff800240800013776640801e0802287042cfc805a190d70002a0814f4500084c801e08786410000c08014,
  0xba0664012c44509c004c08166af002484804a20841800b408000e308002bd02d4c10082083b43b00009c80fc085b70300003c802a9da13000320f11d40010041ebc027c08003fd11d5f480182d8c940090080988700075c859487d7640050082549900008c801e0803e11002620800a15eab4003054da7c001417269c002e2c1c18002c09415a100001080180277a0001208001cf080021d008d2d000c2b89a400100291b4008c081f2cb00007c8024080048106b794804002d2c400aa08008ad012cb080e80809da5001a4081b850e150005a0802a9700148c80300801d210268e4803408001671b68f48020080ad8100031c80300753640058d32114001808007b500a68c800608004fd930e888078cd7b680038099c6801e60e4d04046c3d2a8c001a0800511adf0b08016031ca4000e0b5df80064080016708001c100ba0100301fc4a000a8,
  0x8012790bffd0805c08007510084c881780800851013c6881d4080254f00900080f008034d3036ae0822a080a2d70022ac820808000711777ec804e0804fff0014a0800e551a1c0022080175d0da640800224d63c023e7df4c000323854ec0006080bfe3001310802803b880001e021f84004407331c0018b1b4f400241314f4000a080033d08004c10054310024080025104ab38804a080e7fb002ac4805a08082070011208024789b080010080465d000bb8808001bb38008e0800d85023d8481d408002cf02f52c8090080020b0fd3bc801208395630004b0806808006df815b6080760801b25003ce4801a080010d0168408004033528004e0823bf10004ec82c608052db020030830c07c17800341f40d0003213d4d4001c0801e131a61848008bae444001008015371fa8bc803611a4c800143b48f0002e0ab18c009e08023e3003b6880d20609ec000608046b1012de8801e,
  0xf8ec4000608002a51ef6c880a608011f5265b84807e08002ab012840821c080005902cad882160802239002de4813414317c006c53d554005e165de000380e94d0005810ee40001a08072d9000de480541cec5c005a09c5a2100001080de0fb11c002808003d73209c480080a0a54002e08006853bcda8805625f904009a080015b010cf880508af508003a08003590361ec80a80800125080037701c32d017a08000c528860080560c27c4001208000fb396130800a6a92840026080033700ff50805408053150008c880e208047ed0125ac81b2080121f14b30083000817cf3000d0080ba0802e25000d54806408001f700bc4c80141ea624001601b030000c080fb47004188811a7afd54002408005ab00a2e4804a08043690003f880640800061080059504a58100380800ce5005b90802802bd40006ed9628c003408071c300035480140801b590244fc803c01bca4002e0801db303c4808018,
  0x8212a1000314804003d56c0050080a72d003ba4804608015c5008838805c08033d300e2f0800a0808af5007914801413b55400a00801c7300d70481e8081a6bf000374802a05aa30005809dd40000c0c8568003208066cd00358c801c9dc7ac01ac0800e9b3b5c04814408091450021f4806a1fbbe8007208004c70180fc80b0129e2c01ea5094c000200806bef00788080100cd860005a2b98fc007a08005e7008ae880520803c17005de480140c085a100000480e8080123100bbd48072082a6910000a880ea08434ff00036c803203b300005a080031300c4ac809607e52000e47a96a80040080029500898880560810933000154812a0803cc7003348808603b32c045403ed3c000e01e3b800280fb328001a080010d04022c8046067548000c0800cc700e9a080382025d0002a7339e40012080080f054aa8801e3d7f740022134ad80032,
  0x8054c50007fc8054080232f03a15c800c0c7a5c00be329070018c08003cb017ef8802a0803bc3004d648014089b98900005c80160eba70001409e44d1000008803a0802da900c9fc8278193eec03242772dc00720800df31a9198803a085980100003c8020080017f01874c800a0800119080018d21d4d10060080013901053080387b98e0002203ee44005408756d300018c8032080022d04711080d8081573d001d2082ac02115800c00800241059a58809008058bd001288800aa572b4000c0bee2400120967437000018801808622db00004880120804f19013bb480020801d87008a80803a0801993002454803068b344008602a0a0002808298f30002108024081267d000978807208009a300d59c801e080ff8f003708802a08041cb0018e4804e080011b01bdf880749e4a90011e08250b100032482c6080016f00d328816e49b9d4001e080427d00f5f080049d9278000608000c56f0f5481b00221ac0164,
  0xae51cc0032080076100b8b8802e0676ec00bc3b5e8c00100807db700d4dc802c772c3c00acb1042c058e0800133c08d18814c03f0e000126817ac0016080006508000d3030991005408001c108001cf00bc29000e53243c00580803119001dc48008080727f001e948082080143b050ec8800608009490fad1c8008086f4db00016c801002d60c002a322c3800d401ed9000b4080179f000ad880340800fd3008040801a083b3150003ac8078080010d013aec803008075b90005548046a36c50000e0801367000bfc80060643d8001e080664d0019548042080033b08004430080d9023a0800823199b4c80c6080a463000f98812a29bc7402f008016450036f4803a08008ef00df20800e8091740006609d48001c09bf400038046ab0014e0b0ed400863abc0800e2053b14000e080050b0900f880100ac57800020616fc0022080031301c1a08018271b300032,
  0x80b49d002e44808c64018400280801d750029348012080074f01059080d26d124400120808bd90008588084057e40000e045c34002ed90c38002608006bb0e7bfc83ea08004eb044818805a080121f2df7e4807009d662900000c806e19b6b8004c0802753001aa080200424a00004081cded000918801e09fef7700000c805608181f100023080129b014c00ae0802b3d00487083fa09f27c003c08001c901b15c8018047a3c00ba277fe000480815355000d50805c08253790004b88060080285d0b9cf8803002aef8005e022554004219c7b8003c08001a50090c080240e70a8003c080038b0187808078080170f0191d080780800373008460817a0a4d3c003e0800ddb0675d08010276690003008011810024f08020080ce8f00041080120801c2b09d73c8006081f9b1000ac08090080037700d1e0801608046c70003fc80186e76240012087ea00030080006508002f50371410072,
  0x1dc434019808005150093a4800a72ea18002608066eb00b66c80280800a930a620c805008002ddb6a9f480cc08001a3019ea481500800f590045748052080095f01abb0800c0fad88003c074520001a080266f006a04801614e980000808001b101577080042defe80054080b6e3002c4080180802c810307b0804408008c300c4188472860a0c002419232400260818d75000bb08094072a38000208013d900106c803a08028bd004a108036355bb400180dd1b4003608006bb08164880140926d93000040802e080a1a5000204812c08004931810bc802a08004550057a880020802b8d01c834803a08007c300d5c0804e0807d0300042c802a3b76300048037ec001640800233030538816023c6e8003e2e3dd40012765fe8003c08001bb34e0e0802a02896400121d0f3800f006b378003c080033b19451080a808000a71afc0081e650eec4009a048f000072,
  0x8353bf0001e480042833d4006e9212a8006c02f3f0009a1ee5bc00143cefe4030a0812c49000ba0812e62c1c40184084f7ff00005482f04b36bc007208087dd0026f8800c0800c25262460809428d8f8000202fb34000c08003770411bc80100806c6700413480860803c0d00b4b0809c08243bb000458802e08009ad48969c80ba08671e1000078803008359890004c880200811c770025a88034240de000120801733261dbc801808004fd2acfe4806c0205a400207a1244009a0803833000600800e0cef6c00ee084a659000078813e033c240302720938002808039e5006e88809008000df0bc23883368e587c0260269ec400788302e40046080006d04d3d0803c308238001208002770b5dc4803208013d5190e108012085cda90001ac800c03514c00180800d0f01b41c804c0fa35c002c22d62400280800a810405cc80ea60f6900092,
  0x80098901cf50811a0816669001fa4809604da3005ca0800745151f14834a549938000608cc6c00162075d0001a1b3ecc0046080a1c30007b0803808095cf00d4c0801e0800455005d2c8064087a561000054800e048220000a080a94300072c801e1eb5b0000c6d9908000809fc6a5000008800c01a950005e0b157c005aae0360001808024190023708002d9e69400be116d90001e30870c00200e2d0c003c0804cf10039d4804c080006b2ea8a4801408003b3587f6c80700db114021c08003c7b26d1c80e4080dd3500437481f80800de50504fc850a01e858002a0801cb701053c8026286d48003008981a1000028803608062a50162148018097f4c000a0800a3907d9b8802421c2a0006e2eee54000a08005fb038370802c080363700e88880100379f80026bdf38c000cd240b400ba0801247075da080840800a61ca3bf88006,
  0x36c0e80030080155f0b49388066080694f00ba1c800a0270480096080c4610054e480d208009ad017358800c0803347036ea080ce0c5f6c000c08066f500717480100801b83000e7c8038080b28100038c804e12dc40003a08022ed0779ac802a40027800123e8974006c08002e70278ac805008029a10396c4801e07dba0010e02a9dc05040804613000674833004a2dc000c0a5e7400b4080045d243fec8022080ddcb000108801808002f500de18804208004b10b95bc801e08015830039188060ad383800024e09ac001e080a699000788800cd2d190001c04ff08003c080968f0053a0802a080cce9002bbc809c096e4c0012080564d003630800208011051896c4801608005930192c080080801763002990802a083ac13000134801212eeb80016080094300222c801e08001c9080056500ed9100301c20f0000e102ca4005a080406101b92080040809f89002778800205295400b2,
  0x8ac6cd000034807e08008cb066b988022098603b00000c803c72e07c00242c0d6c00300807c7300054c807a0803c5305f3208028036330009606156c000c0e085c005a0850f210001c8805c2f4e6005140805c770002888012080107900f75c802a080359b025740807404878800b24c43dc00f60801a3f008a78802c4e9af000d208001010494a4803c0df754000c080a4b9002e0480c008004e100739c8028080130d08db348032b76ce800e40800c6103bd808142080033b01182c8002081f2f50013a8801c7c08c0001a08098b1001a14802eac2b10000608000d332af3c803e080c0130003c880240800e9500a7e08070080139100618080bc0801c81000928814e0b9c0403ea08000e301954880720800449004d64801a048b800178037d7001ca076234000408047510004d4803207fcd0003c08002e70158f8808a224b9c004015e9dc007408000c7057ddc802a,
  0x80020b00812480180f0d8c001404841c01c80811213000dfc8120080d0ff00040c816e085f6d5000110800408004c105a678801808d2b93000018800c080013900b52080b408002e7062988804e08f4cc0030221ab400ae1adde0005a08021730014c4808608000fb08006490110e101c8cf21d001c80c74c0000a0802eb102b14c801808003f1025b5480da0837cab0004a880286ed43800420829f8d0000548048080099b00cc24800c0831909000054806ca5783c0002080660700899080100800d3f156f90802a08002ab22f254808a041d18001413cac000b83b4bd000380800b1b1aaa60808401bd7801ce2af34c006a10ec48004a07328c00d2080069d15e5d080ba08016cf0016348372055a78000c084c7410002c0803a304d64005a0809a61000258800e3b3af4006a03c168005a030f84000e80583800221b0da4001e0492180092,
  0x8021fb04b16480420800301006fc8852649011c0026080244d002f30804e160b940006d565a8004002689800149b5100008e0801675000b7c80a409d0dc00e2393ca800200802717000b48800c0801871003b8080100800a3d001860817c080122b0b565880301893f80022190ecc001e08137fb00031881220800cb90327f480d011fae4003e080fe2f0004b8804c08080ff001470805c44d298009a64ccd400300e0afc0024061a0400540800c73226ee4801406d4740030bd518c0046b070c0005409fca8042807bbc801ccabc4b0001408a2a80006080dcbd001cdc80240848c1d000154802842488401e208014b121982080be08033f10068dc8128030a2400600801021015e2c8022080116302fb508020080808d00c2b0801879bc20001006324000ae0800e4b04e234801404d66c005e08016db0031808066,
  0x800e71008908806608015bb0080248028080032b62af5480020803fe9000f0880640250e0014039fe6000180800713005ed0800628b1f4000a080008308004a30346b1005aa287fc008619da100042081eef900043c806c082481b000ed4800c1322a4000a0841549000498803808006830246f88084080033704d11081900800059bead3082be368d9c001e179da80014080015100bff08012080149f0022e4803a1000017080001d0b1fa9005c08000a7489dc080e80ad13001201ce8d0003202e31c002a051db8000609ad98b000014800c641f9c0042083a8730006b080240802a1d00ad7880100807ead0046c8802c08237f700043080960801b7301e194801808000df07f99c802e2954b801bc5221200066151ddc00ea08013d5000cc0807e01be04005a0800b9b58f890805c0802c77004528800a0801d23005acc80327255a0001c080085d002aa880020fac9c001e08559eb000098807e,
  0xf59300006080015d064874804c0898ec00ae8a0b70001e080d873000b34801a0b01400054038bb8000c721f000028080009708000e30c201100200802335010150808a0982c401c2053278005e0fc4ec005608028f70041f0803402e2180002080077300293c801c3793d4001401f1ec005a0f719000106d0b90003e080215f00076c81bc5d34940114059704020a0801a7d005f20801c132888000c08005990042f08026082564022808001672c94dc8078a42f34002e08000e50183d8800c080143b01a130800c0800067080024b02b339001e6b0a54000c09e9f40014089e24000416a34c00660801a1100f258802a08006b905c73c829a02e320001409e2f4d000008809608013ff01d8dc81f608008db09e160810231ebf400fc0e68d4011a08001af3e3010804808000b50800199013da1001a08003a90800565009b1500b408147e30004c4801e,
  0x84402100029481040800b57003fac80047f6bfc002c080076d002b7c803c08018d908313480340800373027f24800c09802ed00000c805c08027af07d4ac804046ba14001a08002a50079708112094286700002480aa349cd801bc0801723016240804e080073701564485b2293840001608003370374c4808c0801cb5014b7c800a0800e4b4df9b880366ca38c0012283d58001a08073c100191c80522a7380000e4dbc0400d65c086800060800e210120b4805a0801511003d98810e01e4bc0012082065d00163880aa08000a3080065b0321c500069f45c800182f4ea8001e0801fe7000d9c802e086c04700003080a41cfd48006c040970001608063ef000aec8006307e1800860e08cc012a038b08006609b04c004202878800023d4ce40040080085dc4e774844a030c30015659d4d400ea08001cd8bb450807408088ed000728800a08020ff0006e48062,
  0x801f5100136c80280800c4142d8fc800c080201d000d44803c08021c70056dc80180801b41011064803c080047f065cf4800c08079b100ecf4800c05886c00a2bb56f0005a08004e10466ec806e2e0420004208002815187f4801e08000710b4aa080160830340042080006d08001fd1e6f3100481690e0001405f4880016080ed5b0009cc80b6053da000c40b2098007811a918003e3b7b240028080899b002e74807a054a5800d008002dd0099d8809e8618fc0160080057736a1c480240817ae50000cc800e08138ef003b9880240803259002ea0806408051a3003108804a066b140030172a1400ee0800af30014b880fe080148d00640480d2081985f0000b8847e080099b08f97c8084042a7401020803b390040208038105f7000480899e00016080894500aaf4801a253480002e1a577c004a3a1890002a0801df50173cc805e08000a308006bb01bd81003c06e8680006,
  0x8008f9015fb4801e03d188004408012710019c0802e2264f4000610e0a80014080179b0c6a3080180807721000380804608024a10010148042061f50008049e650009401de9800fc080008303951080085161c0000a18818400784a4a5c004e0811fe30008a0801a0805689006ab480120814321000a4880ba67645402d00ebf0c008e080010d08001a311014902ba08003b30137bc802a08004eb9e7cd080040800e5917461880b4080775d01362080600800653a222e080140807d8f011dc8800c08103990000e08028080055d149df0812ca127880006080cff10013448020080006b080013d2383cd003c0817b990003ac800c8dd94c005807a97c006e08003fb015130800a08018850056f4800c080102100bb74800619dd48003e080136d07e5a4804608000e908000f103cc31002a080900d00914480800807e550006a480b808001fd60077480e6671e000180080b0002160800bc30024dc8372080b2c7000a108102,
  0x80becf001630803a3f7b0c0018033f0c00420bf8c8001a0802345005f248036080703901a2888016080007f46f4c48014180bb4002a0800db7012740806a0800bc3069b9480243d31c4006025b35401441b99cc01b201a408056808002ab554958809e09a0b27000014807cd961f4004e9740e800240b2d10004a64601c001c497d84001406a0540018065114001e083b41900007080040958f2700001880380804e5f0003388018082e0750004288018084e691000058820a092129b00001c800a0be530001220d63c003c080044900a73480060807d4d000d68808402940000800804bbf000d0081ec081626b002be880040800be9003360801808000e31abef0807e06908400183fd2cc000c080025f0ea4d4800e6cdfd0001ca3f7b80026a08034035e08001b7080061100975103500800a7501e1908036080159b0032d48076080047f006e58802a,
  0x80df1300707880180800427016858806a2a5604002a1a022000f0080002523c580803603b87407023b9850006608006cd00d4948072086f989000060808608003010086fc8006080c99d000358801c080cdbb0001b0803e0b887c001e0ddcf8003627350c005a08269d10001488042608644001c0a051ab00000c80300806d5d0023dc801e091aa000c8d998100094081890d000288800208002e305977c802203eca000240800841009678800810001151d8a688036087e0e30000348006879670000608010910e2184801008005d502b1c4800208010930144a0803403ff780008080085300b1b880060b992c00720463d800e40802d4d0009b0804e0800acf00ed8c8322080040f00f2d0801e50391c00a8386d5400180398f4015e0800761001fd8810eaaba84025ec0d88001500801b4101b0e0805a08000f108001d301dc9d006a080006d103218800c4d9c400008,
  0x80035507b11880525e419c002a7501b0005601cd9c006a0800f5b0229b0830c08008330079c88132d2819c005a16f080000e1025e400420800119019960801e1e044c02a60805efd0005d8805e80ba34009e08b3e310000a0803c08008210040888066080181d00dcf4803083728c00303cb354001008016c315ecc4801e1869000036080364f004b0c8006080033d0b59088072080f7bd0003b4801a4d9c90013e2ce844028c268d04006ea2a100007e03585400ac083afc10005ac82d8a0945c01624a0798002e080028d2d3624804e080079d0753c08048c8361000960802b8d0006cc80181886c4000e09d4c80028080092f5a9b88805c16783000cc080112d0074c8802e06eb2c003c080ba290094d48008097303300001c80720800985003b308070625530000e09b41c0004080365900117c801a0800e4b003e6880f0,
  0x3d69c004c041d0c00200800ed10130e4801208015110b6b4880760801f0d002bec800e081466b00170080520460ec00ba080490d003e58803e080316d00bf0c80340800c9103f66c804e02599800c008a4db3000018827602273403963c98700026080283f00b1948022080021d07b3c0800884077000c0019e70006c07df68003a08014b7008bec806e11fd28001e053bc401cc0800347077484c01e9838980008075ad80060080009508000a3950669003a08000a70a2dec80384743bc00be434d4801140800443022aa0800e08f79f300002c805e0810007000c18805caf949000d808018ad003f2080a801c01002bc0800dd500a8d882b20d6e54001a08001c100968080040802dd3000eb8801e0803be10081cc807a02bb38000c08007f735ffb080340803b45017dd8805a0804b3100093c8026aea3b800ee11f8140002081bdf7000268802a0801a870040348036,
  0x80074b3549788006058674000c176ab4000205c1d00036080241901c2c48016080099b42100880d201da9c001e1c9878004a080121f01757c80c4080049d00a08c80b429a7d400ea082607d000180833214046400461aa570000208097b7001e04802e5833b0000208082df000724802a0269c8003a08006f725dc7c801a0862300066084ae40018268da40058080a2890001bc804e02884800680803c1f049e88802e08011a501b15c823c01e86c02620800b93090480800828c6700012080074b212644802a3d0928000a099f84002010001330dc8dc801c0814a9500111c805a08000c5016d28805453e7d0004e075e1c003808001b1011f248352080062385cce0802008003350f15e0814a18f48400763dff200048080371b007530800808000e504c6008004080ec290023e88008080e70d000668800a080022302b2b4804a141640001e,
  0xdfb9c016a080230900b85880480806c8300c068803c0800ae5001cf0804c08006790234d8804e08006fd0028ec800e144a400078691b10005a0768d400dc081a69b0002348032080062f02fb0083fc35d5c80198520288003c0824dcd0000a0800a08039eb001be4801804ad240012d77a68001278927c006c1450740066d2d2f0003208097f700323c800cb82154002e10fa580048080025900b38880b6080385700073c80580800287025e5480c0080c76300036c80240a7979300000c802008009f702a364807208000b30800329031941005e082c30900009c82660807781001078801002d6d8005c6c412000120806caf008314803402027400440837b1100045482682599bc005608029c3004b50805212018c03ea0807973005088800e0800167044fe4804808519b500008c8012080159b07f708800c0800ec3032c308004081e58d0004f8804408000c106c5e080101e6b400024,
  0x8000c5080035506b5f5016c08421c00e60800b5d524bf08052b036ac0006080565d0030c0804e0800cf70218dc803208000d301c040800491ea0800421a54f4003e08001396958e8807c88944000266640dc016608000a3080036d05980900844a946000e408038ff00052880a408175130003b08010081f20500069080b408009432910a88084038d00002608d78400820802069000a50804408275ef0000f8804208094c3002e9c814a0801b05163b1080940800a6100184880020a257400dc08002e302147482f40800b3f00495c804e080025f0349c8803608000bf03e1cc8044080364d00602c80127eb69000540809da500047880ca035e8c008008011e7006b14808e203ce80290080065500c5f880340830b0500009080240800b9949c908802a08599b300003c8072080a931002af0808c699f58002e1931c400023d3e68005208020b9001b0c805069f004007c0f37bc0002080227507bdb88046,
  0x3eb840066056f480034625ef0004a080109d078d94801602c3d000660aa22c00c6c2d5580002025034000a08034450082808012081ce890000b480304ca67c006801bb6c011e590df0000601ef9c007808021b5145944803008005c901956c806208005ab549e3080700804fbb000db080d408113bd004c488168085affd00003881360802da9002f348362080d4930047188018084126f000128803a0f9fb400328a59c000422ab3d40004080060d27cd8c80320bdf5000429bcf5c00dc0ba18c01640a8b6c004c080747b000b04816895eb24000c2c6fac000801a89c0004090624100002480380805345000334806c0800a61004dd4811808001d3026a3c80ba080002b4552988032080e1b50001648036058bc80036080095f0cb914801c0fe31c00b4080d32b00012c8080368aec002e08001cd00cc3081d00804f8100c6d082ee,
  0x3a6500024086e0150000d8808605a3c4023a080069d015e3881ec08035d50042b081c2080023b29042c834e0847e7b000050800408a54130000a880560802e3f09ce3c809a0802029007278801208000b308007130255cd0032b592a0000ca04d68002e070b84001808029e90109d480b0080241704b1f480706e7c8400300801d7d105144802a08031ff03ef88800208008417911ec802e08182ed00070880440814ad90003e080046124f8004e08003f1005a3c8018082260d0001ec801808269770001448066c4db5000121ee4cc002c0807b0100160c8010612ef40158021b2c001208006df002120814a04699c02da0800035080050906f2e944d6acd4ac0018089e9ed00001c800c0804fa9003fdc80940801aad0220a4801264af28002a08051f50008f4800626cd18000c12b6a00066021b04001e0a30c80032095aee300001c8012319430001808000a30cd76080220802911018744805c,
  0x81ab8d000894800608005fb1c95a8800c22abb00012080038b0ac92c8072023bf800f0080026900e59880085c7848002a181024025209281650000208130080022d019ec0801a3b2024001608000351be220808a0804d9b02177480cc2e98cc00080204a4002a1e5ab0003c08008cb6edcf880065f777c00460800049056ac0801e080285d07cf8c8014080386f000784809c08005c9011c2c81864623080022ab0c6c000e0801367089318801c08002f9324d80800c089becd0000a880420500f402dc080395b0043448576080015d08005ad00bc4100249b956800960801709002c7c80080c1dbc009408006fd03708c8014057cc4001808114010005a480121d56d8000a029f1c0006088ae9b000138801e0800ad900f27c80141c7eb40042091157b0000108018656ea0003c08002a5434df8800a0800c0b0044f4804a07cb40007e46e41c006008008e920f23c803a,
  0x80091d005d6c800608000d3080020b0486c10050080102503ade0801c068d18003808001a500df8880400800a6389b7b8806006cf7800c602928c000c080c383000714800608019fd0171d88032d5dd74019008198170000b4808c0805b87001e8c8424043ecc00de08001750554588014081a55b0011c0801c10beb800120e77bc009204b44000040800da302146880140b05d000b81000035074fa0801a12d204014e0801843000db0802614f03c000a08000530cbbb0c00c0809f3b00631880020f53540028080280d0006e480a8080146b0265ec801e0800e27008ce8807a6f4f34024457647400f808005cf06010c81384b4abc044a024cf8000ac88fa4000608003d70342788084080023b55fe60800e08fc59f00004c804e0a2322500000880240810505002860803c0802bf90017a880341a6d000018154110009c0801edd000ac8804e080015112126c800e0800dcd053ea08016,
  0x8008e1011c848042085d0fd0001308030082d6a30000b081660801f8501ca348356daa7a8034c087f6550000c0818806d1f0000ac5d99c002a0809e0b0001988024787500002008005cf3d57c0802201b57c0036080083f2dd1d0807a0f512c00163d65f0009205a19c0046082a12b000240804a0cf3ec008408031db001c3c80a025baa400440302bc001c8b5f24003e09e321d0000088016080098901551c80120805c2f002028808c08012531d89c080120824539000cbc80160800685007050803e27ad740108080985100118c83d887f6ac02fa080025f080055d0061c10022091e0c006008b642500008480080802ea301522c803c81e5640010045e4c007a080247f007120802808001a300c9908018080051b22f3e080503bd980000a04182c0036080085f386100800e02207c00a00d1964007e03433800b643907c00b404e2b40004,
  0x8034810804f48466bd0648005c0aca80005a0842661000244805e0800ac100a17080382847e0000a021e94002606ddc0004c08016550d5348803606e3dc0002022ad8008208005b300765c80200822cfd0006dc81480801c5501460481c47e083c00e80807321000eac8014080474b000544806a0822e3b000a5080080800c25003d00802808000ad4a4bd08002080015b83219c801601db800002080070903924480103f71f40054080071f0124148038082277b000514803a081ae8d000d50803e08002ef08ff0c8022945e1003f20857b7b0000ac80b808047b1034be4812608007d300939080260808e7500682480722c8c4001180809ce300bcd081f20805cf900408c80020800b5d03524880580810181000b8880800e8508006c0802ff90008e08010662e8000600d9bc00018829230000e0804d830002ec80ca080008b08000e906306100020eec7c00460800d690010b08050312670007e,
  0x12243c00060359700050080008317695080100800a5704b21080380803b7b0175c080161cf68c0032081c37300025080160807759000324801a080065b01d8d0803a02e104002a0801159069258802a080392300087c8056740458003421ab60000e2b70240004033894000204422800040803373003b708090094a10000e02e10c00fc0802e1f023e0480ae080565f009b60803c33012800a20724340012080014b03c880820e019e840032205f000406083acab00063c817c080beb5006244801c04f794001a034db0004672f144000c2eaf7c000221b9d800101b2ec8007a08004e100afb480400a989ab00000c80180973d1d000024807a04001000360c4a240018080105104370c80820a5270001808011e7008d60809801e650011e080e6530034bc813a0800139052d808004025cc8005c0800133099ac080de,
  0x383058000c0801777005850801e08001b7174cfc80aa080029305a560802408000a7080026b024b09019e08007cd025c0c800a07e4980036080046312117c805a01b2e80014080059f0029808016bac0fc002a0802b7b007b00803008041f30005a08008352ed0001002121000a80c252000080813627001810801208003550064ac81ae6918f001280804b850012408120080a07500130080103689a0000c0800a8501e528801208007c903c3b480480801cf3008bec803cbd61a4008a080446f001758803e0801b3100814c8406080004708000a70564010032080157f0015f480b408156f5001e8c813627e4a80062080e7e900037480525f532000320802d3b00a3ac8018bb61cc00d0104c6400141b2774003a080002b61edb08018080dfb5004da0801201cfec0014a2d75c002e0760f8003c0800503005c40804a88c0b4002a080886100b0a8809408002391b273087b2079f240028,
  0x808ce300273c803c08322c002ccd976c000c08021410044d48016029d00001e080be7f0009cc801e19e4c800560801625003cf4800a081181f00022880d208002e317868c8036080172306b59880060801615000ef48002080013308003cb02096900b8ae55f8013e2d74ac02640800bb900dac48186080004f080015b3507a942d0080055700a5a881da17634c00140812b3b0006d4800c042be4005a08018d90ff320801208862c100001c800c0800335068c5480360a0798009a42812400cc01ae44001e08012730059d0800608002a10b490c80320813a81003680800c0847dfd0000c880300802b1302315880060bee3f7000004807e074e0000181a1230004e08993fd000044800c080059900847c802413ae0c001e5a8bd8009a08005d11426748044084885900007480fa385ae8007a08690fd00004c803602175800a2045e0c01fc27a56c028408001a3080040900925d025e0802f6f0015888040,
  0x80c03b0051748054080c1030006c480760801915028398800e2e2fbc0012479998000c0802fdb00bec0803a098d4e100000c803c0817aef0006b4802401f854007e03d710009c08008a500331884862ecf8c007e080009558f9b0803008003fb02e470831201ca9400ba08013ff08a94880380802975002eb8801e08001cd0216c4802208002657b87788008165dd8003a0800fb302ea7c80180800ceb1d271c801421a90c002402b69c00187fbd4c000a080018d00e580804408000612ea4e8808a080247900896c800403dd6400780802221006f9c804a08007eb017e28801804ed48006a0263c400320de2f0001e06abac001e08177c700150880040c303000380800737090400834e49298c02ac0800623005b24839c03f25400a2d05130000a0cec7c000608002a1c49050800c08002bd137808803236e17c00300e55c400360801ec115f7b8800a,
  0x8334f90005948036050688001a782b64015402b20c001a081d1fb000f2886402039880026204184000603136000360800f590026148064081a0fb000a5c80140820b4b00011c800408001372fb1dc800608012bf013cb08068080121f001a6080480808d5b008ab080180f9b200024031f48004c080010105370080022dac2400661610f000048d5e98014a080010d08001b10104350072080d04b000630802608077cf001c84803601e3f80006938fb4001608003d102b440800608121a500072c800e233798000a46a91c0014073fac001c610314010807724400ec127474059a115e08001c0801537038eb082880800b51015cc080020800a21025924802a3362780028085998007247f9ac001e080161901e3a880020d334c000403255c005a2ea358000608083330005dc80360800aa90081c08026047cbc0024,
  0x200fb8007e08004810800577006f3d00143e287c00180cfbb400700a35fe700000c81f287c51003a4080842300b198801808030df02724880180800443009a5880340486600036082179d0000cc803e7dcff8000408035a1000930801a052e040108080009701c2d480b20804609022098818608001c908002f900f95500020800f4d006d488054494570004008000ef2c42d0804408067bd0104c880de31d0540066080008b08000b333a00100220800469009c3c806e9699a000840800d1f0050c8801c0800bb902f520803e0a254e700001480661b5ee8005808029e903d15880b659bc4c00b20ec8380050080015d05ae38847e0816e2b0002948048155fac0030387ffc001e08004cd0096f0809808004fd2cd6e0806412a788001238b74c003e080a0ab007988808e08004bd071a6c801402dd54007e0f273800361ec154001c0802527002b8c81520805b19002b708030037250002e,
  0x80023b00b380801093fd200018082969b000210801a442a740006080074b1b98b080340820575000138801e080068300f36c80060806139000cc08024108078000e11020c00421d3c180036080362302b83480400801327015d5c802a08000530331c88018080268108809880de0260ac000e080138b1226b0808808007d3014a00801852569000420800b110014dc81080273b401020800ceb07bd988330080426102b668838a0c87240050036c9400180803d730254fc80b4092369100002c804611430000020801319031664804608061f100fa508012080073700fa2c804a03b1e80024173230003608004691787e48016080510b0090a880606f0f18003203a804003c1ea7e4001c09ea1f300000c802c0800eb108369c808447b844007e0802e07000668803c2ea59000180800acf01060080120805aef00028481501dd43c00100803ad500d974801e902be0006c,
  0x522840006080305502394080500751a001303b4e40001215113400a208001c90506e8805009a7c8039608006b9015a54810802de6c014408003b9040a8c8060071a7400242d34e400c60801c2b000fe0803c06422800340b83800072080006b0e7ad4810a08030e500057880ca08000a301b27c800c55eb9400420800241a7203880360801d4100156c806008366670000b4800e030d3000460800ce30087e4800608c5c8004eb4d074005a0808d71000198801e985914011038917c009608014e700122084b0081d7cb000140803a0810d21000aa4800e0bcdb0000a08036370069fc80480802f810198b4802c0c575c00280c6cfc0072081ed730001808030907fe0001e066f6c003c019a6400860804c61004160801e05bab400400fc45c002a6a8c9000de7b7194001e322218000c0800025080025950ebc100e0,
  0x2f2d40002033af000760800a392ae9348048080010d06882c802408029c30136148026080b0bf003ec0800605935400900800fb30139b4807008012b900380480bc46f31c006437fecc000c2d8b74002c0802a6b0069c4801e0805a3b000d88809408001d3021c60803202116c000a080c2bd000dc88002080872f00313c806c74e3e4002e080026b055dd08020cb84f000c008007c9009c1080dc08fcb8006e080062b13de4c80580801e7100120c8020080095500c8e48010080016f080037705358d403808042530080a4802408005db050c4480d2080064d0b1df0816c0800ffd0101e884b00757f8000630726c000208003a90d84a8800a080006505c0f4806e049358001208033a3000514800409864f7000024807496922c0022080028184b4608026080109300568c80120974f000180801091006800803c01ca38000a08023bf021ccc806e0f9bf800dc2a0ae00012080d45f000da48078,
  0x462920004c0800595053508812c08201550001b0804e08001a503bb74801a1bf160002258269c00b66985f00042080013d08001b1182aa5008208002930075a880123d5e4c00060811d4d001bd8804a0226c40022045d2000f04d34c000de01977c00ec1fe7940076081d87300084080661becac01620800359101d30812693da3400140d953400365d69b00274080003d08002a1042b5900d408cf60b00004080fc032158007c080ce4d002cd08038080bb27006a608028499110005008848c90000d0800605fc44019208018fd05e6c08010080015d0800425030ba1002a8dba6c013a08000ef0261c8801208092cb0036d480060800b574aa3b8801608016cf042cfc806c0800b8900150c80a455695400a80806d7b0195dc81ae08002ab008070800cbc50f800120802089002f948054080416b02d57c800e045c100060b7a3f000be08007450ab47485c608008bf03ad48800a,
  0x802f8100e63080821abf5c0044080019100b504813896b4c4022ecfbdb8001212173c004c0870f7900006c80720805f57001308806802cdc8004ccdd19000660828bd70000b4800e080030100b3088064cd0e000006097af40012a891b0006808032cf002f0080dc0800cf10b5cc880f2ac37b4000a0af1700080080144d188b1080300801307014b90800409c3a800180ccbb8003c080031d02d9c08018261630005a39acd4001e6605a000300800c5f0b34c080a2080052f00776483da16d4f800ac080017f38e230800208000950c224c802e08016071a8cb08024080051b186eb8800e82f90400060801ab10227208150080123700140080700b8da00020080077306d4e083f00800c41087d00802e081967500059480183850ec00300805fc500df5c801e080036dcc6ac88002269854001608008f5325ea8808c08002a5247c3081e003cd100018,
  0x587c94003039d704000e0883dd70000208094a7b278007808779ad000078803c0800b8d008d90846a0800295066364801208395a5000368801608067ab0005dc80120800e4b229c08800e1acddc002a08006bb0d9c7880c40802683000690800e3b6e64001c21cbac00024a5d48003a7ab1ac000c08034e1018f84803812a3cc0016080034780b77080240806727006c1880780476b8003e08e3b4002a080b3c50001a8807808032b70012b881380821c8300071881de18ede40312080011b01b048813208e524027208001a308008db00af01002a1470640012080021d07cf88800a080026508005ad011bd5001e08001f31b4f68802018be280052046314005008009eb3e26ac804c08004cd00b3c48068080599f0002a480120800283107798801005ee780018080179f0100988014080006d073bb0800c731668021c088debf000020803008056170008008042199cb4003411e8240002,
  0x842a55000240803008001cd0f8ca08008083150002e56e0a4004a080bf330003a0804c156168021c243c300290080b1dd0034d0807808001912ac380803a01eabc003208004cf104cc88042080130d253f1c802e26176800ae08044db02759480ec03657400dc0a556400da2b78780234556240002808003c70047708060080146f00ae90802a080094d16559480185c03ac002608b8d7500002080a608043b50266dc801407825c0004080025702003481220800c3105ce6080480800e210065308004080a91300715880c00801433009df881b8041de802ac0800665038b4080ba0800f5906edac80221897f8003008006071ee50880080800853006248815c08024cb000920834c08046e500073880060804fd9000d148014068c24002808000e9080013924bd85004a84b9900028aed560001a02e534000a080022308002a105956900320801af301de4c802e01981800428f3d9c003c,
  0x3e5cc8001e08dcb4001e08001c901b3c0800e08018f5001394803c0805c1d00c7ac80ae08018ad19d3b080ba09222e500001c80227aff2800a20800b7b006c9c80e40427a4007e08000c1574890800c0800053080038f0352c900960800139080019901494d00320800ab5051658803c314ed0008208093b50001a4806c0800df30049ec800208005e701c9d080e808aa2010000c0803008003730677a0801e078474002a08122b3000930801a08000590fc0748006324410004c1ca6880062143dbc0010080b10500095480ba0804a6b0010e0803604a61c006002621400120801073012a508048080001f30da40815e01d6b4004008002dd0e38d481260800ed10825d880242fb41000420800c0b04b3fc812e0804d2f029c508058ae92a002780801d4b0080f082f4146d9800a201aa2c00160801ff302bde88038080a4570004b88070080ae590045d8805a50b37400022c8cf0001602d8940012,
  0x9b081700000c80da080070900ea8881080b5544b000008800a08006650066fc801a0d27d0001c084542700019880180802cef0062b88024080038b247bc080420d01ac004208ae72100007880329d8604003608001610e8d48810203476c027c0809e5100543480222a8a18004201a6ac000c08005a70295a480120804b590201d88002045394008e080079d16372880240801da5001200802c9b82880138080023b1345d8804c105ea0000e5b1614002211e4400024080022d028f38805a2b716c003c08060df00e70c8324672e7c004808002bd080086900641500140800f9500436c80340802e0100770480020ba46000d255e9c4000a0809cd70001f8806e1f069c003cba1144005808008cb00372c80080bc05c0082080008908002cf025cb1006e0800a67017fd482e20ef7b00270776030001605adec002c75e62c000a08001b7534948801a0804ce10207f48046,
  0x80204d05191c800a51213000380803ae10035208016080011501e1bc806c61deec006819c31c00223869e800600803bb70165d8801e08098bf00089480184eb28c004a04a60800a612d0ec00660800943027510816a17dd1c04540ff744043a08189ef000580802e758cac000e080ba5f000188800a84cda400380581d400220809d61009fc0800c340fc80036927d8c000c173d9c000e01f0d8001266a84c000c0cde2c002e081631f001d10801e0859d9d0000b4809608002d700c198805405232000620805f4700346480420a31461000008801008000bf07ab6880569a1474009a08000ef0800265020089006208026b3072ba4805218a17000140801367005428803a1077fc002008010bb003d9c814a080289702cd4081801b23c00016088047f00012c808a080036dac128080f0db552001aa0810efb0002648092234cb80016,
  0x277440014206f8c00c608009fd0f53a88070261e28002c08007b556a8c080540e8ca800c00e4fc8001852158800360822081000694802a080006b546ef8804008062d7000eb88002080e5670038548084020df4005a507d1800a026bf0800060808eab0044c48048080007108003d702d0b5006e0801d99008a7081740805b1f002318827c02f65001d2080015d09a5cc8012049ab8001e0b8014000c0801a4d00ca2c80b028364c0070083144500008480620801115012c50802208007f7b559548026080701f002e60800a0212f4004e14415000180800029080003b082ec1006e7d8a2400780c467c0022034890001a087bd0100002c805e080016708004ff01a341005007be20006408024dd02d5b8801e08006d99e8b0c803608009a9005bb080300801d39000c30802c08008330230f880220593c400600802b6d01c3ec801e080021d006cd8804eadea64003808040b70163ac8024,
  0x819d2100064c801205d610005203144c007e08000b3014bb08002080072736eee4803a01d058006e0800595005e648052080020901d268801217c43c0038060d0c007808061930009d4806408002950f9c24801a0803df301826880122371dc009a0800761d84920802603dc0c006601ffa801cc1c63b00134080753d00b608801c08021b30563d080680800bf5006100807003cae00356052504007808031b1000cf480d608010b101fa88805c1233e00058080010d080018d049171009802ccc0006408002a182ce7880423a3be400780800ed1657444801e5b858800900800dab008f2880080ac5a7b000008801c080067f081ba0802c2cc8a800361f1734001e2a0920007e6ef2dc00b2080017b02010080a8026bb0028808005bf0055208078741c300020252650004008000f108002ef0181b1010408005d598c0f880c408046390018608176080032b01c84c8064,
  0x8001391aa28880240801e07013470800e05ffbc009a080109105a12080de08015c50b6e2c812c36110401220800aab013358817e0801f1b00597c8014085c70500004c80ca080adf3003e1081461424cc02dc055dec0168074eac00161cb9f00014080327b0068f8801c084cf57000330800c10ce48001e08009a91d2314801808010f30024b4802008111fb00026c803617c54000180800551037f90800a0801cb7003b1c80140c0e2bf00000480a6080e0530001f880f00a2108002c081925f0001f0807c080005308002ef0cb9e90074102fd0014a02180c0022080464500c3188038080481300234880340802c8105c9408012096191d00000c80426b83680018b85708009208103ed0001c480640802a8300069c81a4080090722cf7480c88a73dc041e08007e1002d48800e0802615009afc801e43a090006a081328f00015c805428ac4c007a516ce0009408019a922ffc880d89eb008004a,
  0x8001cf015548802401ac60001c08019ab08c8c880200800a9f0868b880220802e8509c2c48138088f10500003c865cb5358c0004080015b703a1c803208008bd712810801208009070059ec803a080723b008d78800e0800c95001bdc8076080008908001eb0518110008081a7850004a08018050bf00006082c9c000c057b5c003408113950000fc801e0804c61000fa8802408369df00072080063d1c64006238267000280802e0301110080020800a7504f96c804202a6e800ac0841d5f00036080320801a3f003a9480e48580f401720800223db1410835608004552f069c8418097f89700000c802a028b60004ebeae14001439d6fc001c81b0dc00028734a000300801073048080800c9cf0980012080109d55bf04801c025584001408005c947605c802414dc04001e1da0a000a61d20a4001e65f748005c08a7183000020800a44502c000c02352c001e,
  0x8639680234080014b021c808076086605b0000e480060800b510794e88084080050300e88080020800251080033b0160cd004e080c115003f2080ca08000c1017f7c800678d44000c00800e353186c080540823d370000a880180802ac5001128802429eb600006080ee670029f4803c08000bf08000fb031bb50054023754001e728b68006e0802c2f000de4821608010790012508054080033501d2a880340801df90a7a60802c0800b7b002b88801e654b8c008e0803029041af080184131c000260801e17000cf480420b7df0000a080832901508480020815fe90000c8803ac5eecc04a01cae3c02b808038d7059744801008017e100204c801ab7cbe0000a024b9400200df5dc000a0d9c68003801ed5800284a0748002a08bbdad00003c800c095835700000c802409b01bd00000c803c1b66540018080262701017c8048362f1c00b008018ad057c4c82b6101400001408011450032488018,
  0x2f9f00034080a03900016880141473a000700819a6f000300818c4e48d8002408c45f500006081620806dc10110ac80680801525041ffc8006081d843000800805408036f700051882ec080004303a980802a282ccc00029d66480022102f9c00380b420c00540916c401b00800ef90022c48004080035f00b0dc806c1c986c0020080089b006b84801208759800b404a2c001067c91ac034e080013901e528808c08001df0be000800c0e27f800280533880020080f7a5000278805408016450011b0800a080065301038c8006080019908003f5024cf100121ff17c025e0800293008c70800c3de078001208002830f9e7c807808001df00ae8480c8080483103294480de086b6290000288276545bb4001c080017f160cd48002080da0f000f5080123fa6e4001e5242d000280801843004020800207ab8400180881f3b00002c80104c584c01160864dd50001a080fc,
  0x100002f08000ad0c56650026257eb8004c181fb0003e0a120c00de0800277960058800a081ad5f0002dc80a208002831111e080f608000590b0e14804a08147b300052080ee08003a104542c801a089c30014208002572a59f482ac08021a10a227c8338080011b011d4c8004080032949080c80242ecd34004abbe0200010080015d40e00080180800e1d20421080320944a40024369d4c00100801a0300206480f608016690029b8802008005d5501268801c08003971195e0800e7a51bc003608b35210000688048034918003c080457d000b90806c0800c771a8be880420801b5900184480d608001b706c3d88164083b243000040805a080269f00ceec801c0a82d9300000c80481fcf14022e08019a3002b6881c4062c20014e307ca401760800971c8f968803a65b0bc003008005d504b354801a0800923375e3080820800fa337e1bc80b469eba400561b4748005a0800b99006c34805a08085d3000d708030,
  0x6b4640064080002b080003d058345016a089d8890000808072081bda30001dc81ec08004e108a32c80b408284db0003d484f80921f7500002c801e0887f31000070807011d390001208008513b4fb4802a08000f1016c6880060800481265fd48062083d4bf000068804c0801d89001530801e32334c000608002f508003b900ddb9001810a08800322edfa400222e4df000600b1bd0007e08000a30fd7648008082734700079c810e080d29d0020d88070080062f0ae0d8804e082be890007ec802408046a90078548068080050302c30c80660800b03041f788012374fa40022080004704c26082d208004cf034874801043cb3c0012080187704759880142f29d000100abf30001e080135701d5bc80360800cb90247c8807e080014b080028102598d0018065b2c02220801de1001ed882ea080044523e8bc801801a534002e0801079004998806e08005810eaca480a8080303b061a248070081047b000a1480800809f230007f480425e0778000a,
  0xcaca4c00122fea88002a0802e070015cc80509dc45c0054080e005001d6c801039f4a4000c08026cb0311348038080038b0396dc808208013af08a3c080b6080024106f28481b008003ad03a184816801e7040052080110b22a400808c081f4350003588022080187d005bec801808084ef00036c806e142688000a0823f6f0000e4803008002e77d1c0c80782262e40008241cb4008208004930874e080922293b401140801db3006824808a3298c0000a08006cd00732c8066080ec1b0001e0803008002950c228080200800065831440842c45dcb8014a08186d900014c8040cc2274000609baa8001e0811bc900039c803608024790086a0800608049c000c080089b36cb1c8096080046335df90800c080107b06b68880121ff284002a080075541124080fc444f18004408007bb01114080640809557003d08801408004eb002f50801c08001eb0075a8800e6a109c000a08002591b50b88026,
  0x8001c908aaf480060800125084920867c32cec8001a01f354003c05b77400220807faf00c79880480323e800145b1bc0001c080010108001cf010939009209255eb000044800406846c007e5f72a00096080064103554480061f132800500837d6300011880580801b370230b8808c080c1810034c0805208039010067d480507caf240012055ef800e80336a802241119400028237c30002a0800607003e9480480809c2300057c801e113b500014080bc1d00015880280800dff003768801a269a64000a08046b101d910800208193400f4080141b0050c480e408027b3012c0c854e0823f3f00014080760805713000c9c800c080018d080035b0149c5002c1284bc000a08007ed01ed50800608041ef01287c800287a340000c080080f0556a8804e08b868500005c800608001911abf008060082ac000460803dab043c5c81a008043a5048544801caa3c7c003c0801675008844800c,
  0x851613000104802216ed98016e08085eb001464802a0649f800786c6198008419f7400114085f9800660801a6b002574801a0801343000cb8802408001e70a31308004080351d000558802a225a7400ea0599a000a8080295d002310818e617704004e08756a900008880100817e4f0001f880060502bc00b60805fbd006e8081e0080026b005ec0803a100009525065c8116080bb97001760816e0881ed700014c80240802ae30189ac8004080092500c9b480127fb270005a03bf64000c080273500609c807e080016101e7f8804408013df01be8080460b7d14007e06aa2801f401e4900022080219700b124814c080f5c00661f84a8010c02f85000d208001af088734802608db3dd000020801002dfc0003808003df020d50800c05aae8000a01ff5c003e071cf8002404ff6000fc0800907003068813c049ad000661812e4005c,
  0x8000c509211c827496f24c000c084b69700003c800e0e80b8001c022260004e0800b03023334802a34df100012080049302529c80080800a81004a6c80600807a2700037c804e0aaa20001c080050b014d488048081248b0004c8805c2378600004080139f222be880060807dbf006ec4804a080430f004d9880841a6e9001da0806ebd014a2c82da0e66e800a8081cc310001c880ba2c5cec00500803055003524802a080067f00b450801e9589cc003a082a5bd000060800e0800a9f6391ac805208012fd014d6082400801387038d60800809cce0d00001080040808a77008298808080ef58003c080118300b3b0813e540c34002e08005650510488024080026b90f6f080480a7fa00060067860000e0801f9d01126c800c02b49c014808007bb22440c817c0230bc0006249b48028231e82c019215a8d000960806b0f0171a4801c080146b01898480120d22b8003e,
  0x22c7c005a08022db12746080040ff918000e1675840018052dec002e08005d51a5e30805a08005170072fc802408022ed003f54804208103e10011d08018080aa830023408050080060d00f52080283e0a90003c0800907141288801808000134b5fb8800e01a61400d80226540016080002b0800065400fb1007a081223900023c80e4082866700008c80700800883001b3c830e16b26800360cc8fc039408c28c0266080184d00f30880040886ca700003080240800e2102fad8801a080e02d0001e48054a8c94400160800815041dc0806e1c38ec00126081400022c984e400480800e7508b644801a0801d89007648801e080006b0283ac800408029bf003504801879332c001a086a700024056c48001c08022210007b0801808000fb4e126080e422fd5801400801bef0b38a883a204b35c0064080aa4d005e7480f20804639000328802e0816da1002b8c80660800c0b09240080e6,
  0x8011ab015b948018120984009e08008c375257080c00993a03000010802408002590275d880e4193fa0019c08031610045d8804e32cc94001e08006b90056d080480bce80004ed3158c002a0801f39005370817a0807d8d00066c812c074a3c014a0810567000390830208007373a051c8006080098f0021e08024080058100804880161849d4006e08015c1000c50808a08001852eacd480040d3584001a08005b33c1400803408017cb0011b8807a19958c000acc41d0000e543434007e2137d80114080078d8856d08004b3afa800128126040024076fbc003eac1b6000160816147000bc4804e92a8880014087e7ab000050803a05dc0c00680801c13048b148120080011b0265fc866c08007db00384482b60815b77000978801808686d5000048802a15281400600803c17001f2c8026140968003c2c37e0001085ed80001e0800a7b102d748038,
  0x808dd300e7e4802a0803f91003d6880a8673818003e04f1b4002808000c50bb224805a0800089080039701abf9000e08164f500059c80040807d1d01440c802c080499700acdc8064118efc002a25fc50006808026d5000b008028080016100b1f08072a128b40024080689f00f51c8228205c7400a2080060d0f729082187d47c000544911080034080041b0281d08038080011b2d8fc0803601af9c002ec0154800c828e0380004080013d0245a08014bc2dd8000a25431c0146082841d000488828008017950d2f78800c0800e5d15ba00802008000611b2fc0806c08005156fa55880160d980c01021214b800aa0680d403d208178ed0010408012080588d003934801804e31400069dd2a000243f3d48008808020271460b880302d8a1800f608277210001ec80320b6c78001c080001f08002e31141e1402a0cd23c007e0800517010d10805004baf0000a,
  0x800a6302d6a4803c0afeec001c080881900051c8042080393d003f9080060833e1b00030c8002080049d0c15e08078082bf1f00007080dc0800d3d6040688332080094f04c4b4800a080028700c3008012671eec01080800f293996fc80380620540004341b5c002a0f240000ea0803fd300357c816e0801337001830803808020290028a0800cd0e838015c08026690025d0806634a88400280be4ac001408004430043fc806c0803f41001234808e3e0688007a0805815002e0c80b25df180003808031d500095080180818d9d001fa0803c206798001608006a301e5c4803072ea3c0042035238004a0800233010f4c80121bce2004f80800e716816b0801e45dc3c001008001bb00c894802a080ac93004b00802c0b65b80064019fe000300800ae5028f80801e080003b0d7e2c80ba2f17b000560844bd50001fc810e237b0801bc0802c2f008f30803408a98d1000078804e,
  0x8002770cdc6c803c0260d4003a0808d5f00a1a0801828e5d0001208005fb6f26c481020a0f9800a20bf16c005a0800269079b3080260bc22400de0800449005e88800a04ea5c0068080048b003e5c805a08076f100a1f08010079d10001e1c1ed40032080150500ebf080164926b400268cca5801840756f00048080116910662081e808082310003b080040801499125238851c05c0d0003e105d5400600453c4004c0867ed1000114804a0e9fa8002808053230138d880060800053080005923ed4d00a8b6505c001209c108001801e948007e08000b3080017b02e4dd00120800469651888805a0f44c400140cf6a4006408085a300564c800e11643800280800815035e38809c0800359054a80800608302f900009c80080800463008f2c8070081e67f0000fc805649df6800940d635000920801085044e0c809c2aa3b4005e14b5d8001a,
  0x24174006e080b9ad000ef08010c37cb000180808509004e608036080623b004c74803e02d488001603b34c007a13d8a8000a0800f4f38699480140850543000094803ab041c80012080022d01755c800e1262a800b4a9f28002f808024dd008e5084280801a89003a4080820a0acfd00000c801e02c70000744722e8002e3839ac003c0800b110033cc8008080357102fbdc801608007db0679f8802c085afd100007080220805beb00b0ac8018080048b4e939c801a080b051000d58807003865800b4084ee810003c08032090e6430000148004019b3c010a0bd740016208016070a8e5480a60801f990d31d0803e168d04001608001010adbc8803008c7bc100001880240833a0001e08217030008dc800e0800aa900c7b8806c054bf000a2080cf6100031c80160800425022bc086860800b9905232480461c1b98001206c90c0014b5fa3c0094081195f0003848014,
  0x8003ad212d9080f04f99b0005c081507f00227886cc5afca0006a03e814002a08005d10753a880320800377036d24800a0807115005940803008000611ad42080120800329410a6c80320803ffd0007188034080446f007cb080260803901003a7c80165af6180002081e9c002e124368008408000ef0c23d0801e3ea60c0018902b2c001a08031db0290908066080148d008c5c801202fa80004008004c75a270080180808bdb0001b0801408148550000b8803408003fd047040804a080c22f000904810c24416401a4080205f00b9ac800809b109100001487e60827bab0005308010080204d00213080420460bc001208001df018648805c08001c907be50803655432c000c01d114001c57d854001ed5bb08000601f59c002606bae0001008000f101368080200cb5c0001801f490000a08058ff00042c8014544d6c000a981b40001a080028d859d148040,
  0x8002570800337006dc5002a0677e0001e080564b004ebc80461c474800300ca1e80066b5ff7400501cc5440010080b28100015c80d20800a3d0457c8804a0824e710002ec82eebc4658026a0800223022a9c808e08004c1056028803808002930379a88022080024b0a497c802408693b50000fc803608030b900a6808002aa7494001c8fcf4c0012080535d00e2e0804808038b70527d080240874f8000608007c902ffac804e034020006008138ef003ea08056ac0f9c022c0206ac011c08008f50035b4800a082211b0010b0802c0310b8009c08005cb27fa00803a3236ac002a080221b01f488809e0801dd7019fe4806c08001bb30d9dc801c0807d77014d5480e0454c1c016e0806d3f00f7f0800c08000f1024a188004080016f08005030219910012080009708000c101dbed000601b600007e631e6c001208018770028e0801a02e6ac00a04dc424005a0a37e8000e082ae2100070c8046,
  0x804be3006660801a0804273000d9c80100800455338cdc803c0802ecd0018cc80146c8474004e081c14b0001108028080f9310011408062080064902c9fc80360824b47000d9080580805461030d20800c1c8528006e088352b00001c802208215f30003d88020080878f005078801c0bba70001e641244003c37401c001a08001254dc278804c33e19000a4080e9ef004f7882b60d1dfc0018230f04000841f80c001c080100f0036cc802a0800f17002df08062084d7890000c48034428394001e0804e850342d8802a08005112a848480aa02d8e00028080055700837080060805c7d003984803e1c64980012080485501f03c80482d00dc00b2087b14f00003080480811b37000d208030059040003242c5e4001e08055b10002e080b408004cf00d23880340827bb30000f0802077cb70015a0301d4023007289c004804d9a4001611e5c000140801f7b0147288012,
  0x8025130008dc811608001af033dd8801e0800f5300350c80300806e400d2085363500005880280210180056022cfc001861d9fc069003994c00be01f8f0002008035330266b0809a0800ed5056afc801e11c3a00024084e491000078805c263260003a282e040012025908004208070c30002dc806001f55400140801e2b000884801c0800761031fd4803c02244c001a0964e8001e109954001c080729b00039c801e85fb1800660886a4002408001f304d36480621e3850002886e0e000c202e3640046b09df0001e080c63500060c801258a610001208102df0009b4801a02ea0800220a10d6100000c80d437706c001608005b30075c0803e2ea974000402dd14001e2af00001be0bfbc4007e08008e976013882e80800a61003c0883e4080202d023410807c0800ae51463b880265e97bc0046,
  0x2cca30000e080024b0104e480400803cbf001df48290080121d03985c80b408006fb00200c800a0280f8002401c83000060842aa5000474800e080be930013a880220d9fec00242ffbbc001208001cd080025102b6f90084088409700003080d2080023300fe1c8024080009708001af0e2b6d004a0983b0000603157400780804b31007684806c04158400464579b0000e080052709bcfc80340804a5d008e8c80c82760c4011426096c001c09300c012c08005290058a4849208002e70319e080e0080010f1999a0804e03d61c00168a45180008090e9800340800445008fa08002080016702a5848010080a17d009a7480a45709bc001c04272c0002058738013c0807cf700a8c080080471700004038148003802b52800060801c3d000d24801c080019900ccb48104080049d01198480ca1ec5b800563cd1ec000a08118510016f8800c084e0f5000180801e,
  0x6298c0022080d549000330808a031f74004e7307a0009c0841fbf000048808a073e540026237e18007c4a13300050080014b0e5a90803c0800b6f0037e8802408038ff000410800c76f5280030a7195800de03919c009608017a500169085dc080e8e5001fe880de1c3e1c003a080f59900118880060841c410000e4801808184130000fc800c06123c0036041fb8004208009051370348024080078b109104813a080521b01a1e880a60416f4000e08013f9006a00800a080006d08000ef02543500140824b9f00014c812002324c003408004454a8b9c80560800eed135790802a0800e95001c6c8016080108501f83080060800923004f74800c1cabbc002a080bee50003a880c8089b599000038801c04a670002608004a300436c8016080028d05a04880440cb7500028080001d0a9ce0802c0215a8000408000a3d2a2008078080009d08000fb033991040a0819f9d000a0481c818d874002e,
  0x8003f503d624807808027e3003a948040080089f00251482cc08178df00034c802808118b5000594800e08025e1005860807008000e5030e40800e080177b04601c801005d474004a25d15000a008005e70088b08362404f9c004626ec20006c023fb800080faf280090081d4f1000608804608246a100036c804408aa0a100002c80acc7587c0008080002b080035b18748500fc1855ac001c589464000601a820000c06e5c8000e100009704ccb4802408003b90ada5c80400887a490000248006084c597000258802c083616d0001c080d8080a7ab000370802808006830038408014c0bae8003008112a90003f88192080143b06ea14849c0801feb002b5c83f2080eec1000668801e08184f30003ac80120295a80004170130001404cb880052080184001e0801e2b008e98800608093190005dc800c7233cc002008020c50091cc80d010ee6400025800002849922c030080023300dc608006,
  0x8000a3126dc8800608003558203d4802a081a5690013988026080260b00076c80720800dc70b3a58801c080109300e94080020cda761000004805803203400aaa3745800940802b8d000e1080080801a9302e2808034063d080054080a0b700075080540804f070208f880500a195cf00000883cc080f0e3000730802808002a10263408018089ea2b000030804a947f0c00640801e0b1973ac80020801c33043f308022080051b01431c803608003a113b60080180802a55003db080140388b80138026d2801e40777f0018808006bb2c2ae080280af9b0009ed2ab4400780800b1599bcbc8036080037300b1888052080e93300060c819ad9276002b208023f9006d54803a08002f50d078880120cd35c002a080685d00027080141f99b8008ea902fc016e0845d0000c08002950b4fd8802643727c003a17f538001a031d3c000a08000b520a5108086325fcc00480ec9140030,
  0x8336310001b880580806fcb0022088002080c59f000c1c803408001b7079e0c80069665d0005a08002dd0a17e4800208003294a9e5880a008021c7050d4882d83370a800be09a08c000c04833c002c08058a301738c802218d18800c00806a750012488008080bb6100aee8802e1d306400ae080f3d10004508098119e00005e080283f03daac83f20d1ae000100807e9d0003c0801e1a9f64009e05b17800840807e47001040806448da280032084f07b00017c803c08027af0056cc801608000c502961080122d9f9c000e0a7cf000460c86c40050080025908005b3006e6d001e13416800040800281d70ac0800c0801bbf0372a88062084d7c00280801d690d3df4837202fdf0000c0800925128f2881526fcebc0084030c4c00060be7e0001e080307902a51480400746ac00920801bef0b1c8080ae080011b08002bd02262501d80808d71001d3482421d71900034,
  0x80006d08001f7162c55001e0800cfb2b8d38802c08005ad0140e080300801139002c00802a081495300010c8046080017f1340a0800803cef0004e0a68ec00523b8a700044056a6800160801a230008f4801e3ae1e000120800551758e74815e13420001fc06751800ce3a7f2400ee0372f0049202f37c000c0b094c0056bb4e7800840815a57002960804c08004e1003df8800208001fd080020b0939a50018d66e1c006c0229b4002a09fae8b0000088088053598000c080563301ff80800601d3f400c8080085d02bcfc802208025310428a0800c08095b1000be8801a08010210c667480de100005903d198807e08038e100186480d808d85c004c03dc5c003087a614001a41c8c000f008042cb0032e08006080680300100480e466fe0c0022081048d0006a88140040468020416964001e0080020b009f80804048ae0000060a9f93b00000c803e,
  0xc8368006a080045d01a16c808c05e54c000ac88908002608223190009ac80280800071080007f049a9500b6094e80001e0963340126626788020e0800abd00b004833e28172000640802abb000ca8808629b424000a0e43780032052604000608003730048588004080a939009f0080240451c800260800bcb10f094802e080007f032f10801e8642f400a8d5f504006081c06c002c08272a70000ac8024aae60c001608011f5001ab8803ed15e2c001ea95340001013f6e000504d678000e80f2a3000860ed0ac019e08004090425a881ae0801327001254800c0802867000834802c1c89d4004208573e50002f880300800cb30530a8811808002ab0151988054080031300af20806e08015430c0b14801608005811f7dd8801e0c372c0014cf60040196080009d0e49a882d201b0d400120800a49128180800a08018b3004254803c,
  0x339b4006808275f3000c6484a408314f50007c4800608007ed1409f0803c050818000a12cf8400900800329982b0c801e08cc05900001880240813fbd0008a080b00800b9b1310c080222394b400680800b7b00db64809c0800ae70039a480040801a87001ee4804e080008902c7908036047de4002c2a136400360886021000020811a02059c0010080224f00e754802a02851800420808e750026f4807808018670287c4802c22a4bc004608000df53f760805008006b900a700803c08047ed01b5c880ba036a64055608257530006788108044478001a0e155400040a57f7500000c805a080576d001a58800608027c100071480320800eb70e8a4880220801b83000e64809008035a100e78480065bab98001e528a44002c0800e170055cc800c08016550052cc804c0800095080013d03924d005c04f93c00c40814d5500101480060b2788009e62a73400120800a63023578805a3b1adc00ae,
  0x19190802020801997234cb480da2e0f4000720803f3d01eb9c80760ee1d0000c03edd800120899940030080033b711a748020ad0cfc00280815f0b00063c83d40806c670009bc8064094407f00000c800208003b30b6cf080180800097099d60800a0832a11000234800238d448000c0812a5b000fd0803a0802033154d3480c6080065b1130d0803608019ed005cc480120801a111708e0803608013072ca444805608203570015b88034080980b0003608092064c2400c00af94c0052084f427000198808407827000600202b0022a080079f0453ec80c4,
]

theorem S0 : RSFrame.seg 52065198000000 52065198997376 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004550410105551140451044414510400000450414440514510115410114104415454511115514154554114504510055551545555455555555555455554555441555555555555555555555455551555515455554555455555551555455554555555515550551515455555555551455555555555555511555555555455455555555555555515554555555555555555454555551515555511555455555554554455455455555550555555555555555455555555555555555455514555555555455555454554555555555555511555555555555555555555555555555555555555555554555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065197991808 0x0 D0 7675 = true := by decide +kernel

theorem F : RSFrame.finOK 52065198000000 52065199000000 52065198997376 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141100014455510450004550410105551140451044414510400000450414440514510115410114104415454511115514154554114504510055551545555455555555555455554555441555555555555555555555455551555515455554555455555551555455554555555515550551515455555555551455555555555555511555555555455455555555555555515554555555555555555454555551515555511555455555554554455455455555550555555555555555455555555555555555455514555555555455555454554555555555555511555555555555555555555555555555555555555555554555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065198 * 1000000 ≤ n → n < 52065199 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065198000000 52065197991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065198 <= b) (hhi : b < 52065199) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065198 52065199 RSData.cov b hb hlo hhi
