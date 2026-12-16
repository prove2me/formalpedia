-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065095
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:11.084599+00:00
-- url     : https://prove2.me/submissions/c645904d-4331-40c7-8b3f-6b00462efa37

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065095. Every even n in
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
  0x802195000dc082520800c25074ccc80300801ab1003914822206680800662f6b2400be0800c07394b30811c2fb16801120222e4000e1080c8001608023e301fe9c80080800a752617fc8028080078b015d5c800645822000066be58400420817c95001ef0801408010a30086d8809408000a708004090507c1003e08007b501cafc81602c26ec03d4080004f7b98fc801e13b2e0001c0804f6d00c0a8801e082d701000294803008005cf0035648050940aec021c095afc100001c81f0080624b000d44806808630b900007c8010080abaf0014ac80120800d4f00240080446e2558006604db54001c085907d00021c806678a6c8004e0308f4005a08065a1000438800e080122901b96480040812ca30000fc800208001d30800239093df1001808055e70010008060087672f0001408004080399b011988809c08000e508002e3018601002a0800a3d003f6c803c51593400061668d80002080072700c22480b84e1914161e,
  0x801bd101fb6c80aa0800761006a90803c080024b01e0c88040452bc800f8080045db5232880ac080545f007d10800e054acc007e0801349000e7881f8d15c7801ea01e33c001808f874003c01a40c00844c7e14008a08001f301d49080c808000b50177e0800c0239980012080060d012c5c800c048214001e337a3001a410a2a800400800115012948804808000f1040c68801e08117a9000564801e08020e302c1008044143cd8000a080296902822480c20807e47013b208208034bf0013808058d300cea0801a08007091a587480e43a51e4031603943800560b8afc002e0802203001950807808004b10111c080cc0800295068928800608001b79da184800c31d70c002604116800120816e430009448064085fadf0000848006080003d04a1c08024546ca8004a080e87500011c801e6eae180036096fd401ea0803d91012ee8807a08089d100805c805a,
  0x80251900d8908122080015b08005c900efed016004faac05c4023484000c1811f40098080a3490009148060c6c5e4001e0d0400003c061988000c09f290000a085131100003c803c0e3f940044080250100496480100814bf10007ec80380845bc0028080026b5499e4800e0800f0d033ca0801c0800139060198802a5c085c00060802cb3000bb88086084a22100040c80904e3254001608007bb00c03080861acccc0088092ade900003c808c08000e5039db4804e01b3e0003c080268f01f59880040235e0005c2dd168003a0803b1101a6f4825e08002810369d88018080015d01699882040800101012000817c0801e890a857880180f4918006c08190670014008016080079d03075c809208077e900d550813c7bff78001408169b10007908024080016f0b4cf88036080091d188b1c801e3c646000a60801f4910aacc80844f75ec013e08017e900e5b080500802b3100bdb08046,
  0x800595006d088012a09884001a08020ff0e44c0802208012310121d4802a080146f211cf8802408003a1367c208044205f7800040802c2f015ff08150080f35900051080240800191023508801203d83c0014078bfc001e01ad2000280805e57006930802a0807a570028748030110a0c0042081d279000468800203beac00180d742c001008019ab1842b48030127af4024808016e50077548186083c1ab000248802a01cc04001008005fb003ffc80c6722c58002a0800d4f039d8c807208001cf01089080060800949078a14804801da54001e67ee58001202853c00480814ed50001bc8006080019902eea8801a0bc47c003a08041330051f08084080018508001c1012dc9006e080043f00d514806c08006170057c480840800e57001a84807e0d61f0002a2bc37c000a031c08003008027c50074b8810e630b640066081494b0002a0806608002390159fc801a08018370406a08028,
  0x5f0a0009608022ed09f63c804ada3620017a0804e0b00d4b4805808005156a4d0c80200805a110004ac800cc794fc00280800eb93c4d4c805408044d7022b84802c679e3400b4078d6c003a019c08016a0843c9900016c82be0801ba719a4988262081864004208002b3013ce0806601af34003204e310000c0809007000e48800a1a577c000602005800180800a21019b7880681002c800181466d80064100001f08000c514ee01004208006cd002cf480688cc17400660388a00006081ada3000974802808091f30001a4825a080004703c130804c08011810186a8804a2e8ae4003018581c013841fd1c00602d46fc0216059bd80264158e60002808010bb0057f0800e081c217000524804c047dfc001a08142810005c880347e3480002a162504006c7d6e74002a397e0000740801edd0221c8839c413d200064,
  0x8dfae8001c080083f005850806605e65c01da080172700e190800c0264a8004a080033d0652dc801844fcbc007808006f75aaa0c80d8065d64004008251db00017480140e458c000a19f518004a07942400122722c0003c0778a80048736f5800420c3c22500000482ee91970800d208f24c0156402518001e052bac001c01a664003601a448008a080002b080041b09324d00726a08f000120800971001efc804e080018508002f90575d101c225b534014008008710076ac803a080058143cc38802c08116510035e08024043708013c0262e000c20805c5100b5b48006878fb0000a24ee8c001808134b700018c8066080d015004740805c047df8009648e314016008049e100635481fa080004f0cc9988252036f1c005e0801d35000a68806e08001af05c7bc80040a3d10700000c800c08005a700b544808a0800925764e98806c,
  0x4e74c004c08016e5000abc80989c6a9400160808d790046208294929a48009e080010d017b9c8124080899b000f548116080dcb70001188118080009d08000c104bac9001202add400a208001a508001cf0478b1013a04ba4c002208077b90019f8810a9e34bc004c080241906930c808a426438000e080dc75002e0c802e02d18000181b5790001408b6d8002ec4191c00d419b2d4018608010f3137c4880540f33d0039c35b5c800be01f32c00a40802a5500bd1c80a808016f90a3d2c801e05df980004042f600006080485b009b64803c080023901acac8002196768001c0805a130005a0800c080110b0232988042080089f002b8c8006794dd8008a69606c00780814f3b00045c8122792310028c080496d014e08808a41b5b401d41014cc0032aee7c8007614d5f40002080036d45b0c8803c08024dd07d2d0800a2149a4004a,
  0x5d4254003c080273500291c80a8080195b002634800e82b758001808002cf01e74880100814c5f0001388038998068001e0fbd4c005a08004930076e880b808010730033d88014082ed530005c08022080d48d0033b4800c10674c00200800bb70758ec8034080476f035cc48026087590002a08007550461bc80060804859000370801c345d08001e0807aa10012b4800c0e298c006e967be8003006c418020a04eb9c05d40b79b4000605c100000c08024d90030488018080191b006af88012082656d0001748032218650004c0cf858000c276780008692fe7c003009047c000a08004fda0bc008008080135d00113080f422fb48001e019dc400268571800240020b00006a08010851043f4802408003f5018b648020048524004621d818002a082f32f00066c800e089a2f1000058800604db6c0022080a0010005b880c2,
  0x80169f006720811a054624000608ab02b0000608060081284d001620801e081784b000684806c03a9740056080029508003e5020aa100de08000c1080035501d16500220b38e0000e047c6c000c08066c5005d34800c0d25d4003c0ccc837000004812a0838765000078800e080dfb5000afc811208000951f2f7880fc08002597398308216096767500002480f6080205f041028832c080139d02a460805a06727c00d89a3a2400b80800347014bbc80060c348000140818ba70013b8802405adf0002408117d100011880c045009800a80836a800128f204c00040836fc7000324802608000b3748d808084083166700005880660e2dcc001275e9f8000a11c3dc0002080016f080025106b77100600a0ff000220a3234900000c8012081e33b000468804415e3c0001c0807d63001128811a08002d76957e4802619e0080016081e86500038480120800047094c38801e0aa619d00000c8542080306700f9e88346,
  0x803e1104ff4c804e7514d8003401d100003c0800679003408800e0805e690161cc80723a02e8010001b978003c0807d75004c50803274c024003c029d1c003a080020b8c2d408042080050b011b8c803c08476b30003cc80063fcee800085651480030080118101196881b60800af10073fc82b80800c9d0125248022080074f002598807e080134904121480560804a57006b80800a1d45ac000c080065b00d44c802a0807393009300801208001370bdc6c80960785700048080031d0073e0800808033a1004b70802e180000793e64c802a08000e3021a2080720800977006e4c802408004cf007b848138082fbb70000fc803e2554a8003601d48c001608112910000f0810408005bf004ad88432080170f290354809a0802c39002310800e08a664007806e44400f0080134301cabc8076049ae8002601ecf400340d53cc001e0c1bd800080c71d8005e204d2c004e,
  0xd5978050c08012af008690803605e57c002802c7fc000608001d300c67880300b5488002a0a33a5500000c809c08001af00a6a48098d8eaa4006a0800b57001548800c08004a93f7aa0801808aec67000030805630208c000a90d350003c08000e5080018d07ce49003c0c60c0005008002394e26e0803c02f78800c0080016108003cb00cba9003c0756b0001e0b357c017a080003b064000c01608015970531e4802003b41400424141f0005a080262703e774807c09ad7c030c08406c900005480e4d232f400d80800c614a77a48002080161b000d70805a0808c270089e480a80410bc0106080006708001a307e541020a12248402060325a00016080220f0019d4801a0889b9f000040800a08014330012e4801408006d901ff6c804608002c5008d48800e080cd6300078480120802e19013948801c160e00003808e881d000010804608005db01be6480fe02b55801501588d80132,
  0x68236c001e08000e30800175020cf9003c019d8000ee1ebbec001208007f7010680800208094a50003bc802a080238f009238803a0803b5900474c809608128800020802c59000ee4802408009ef006d248018038ef4002808050b703b634802c083ac9d00019c807e080060d021b6880e408014751b4d2081f2082d9f50000648166b136f0045812aac0000a15aaf4001e08002c5023190800c12dff8000c1b924000080822283000110805a13aee40058080ac45004d9480360316200030164e80004208001c908006f700d56d0024da1924001e88e3d80056461be4002808e57c500003c803c035b74001e148278005408072cb00402080240403f8000e22e77c00062edc900078ae6dc00082080144d030d2c80266a28f0001e1471b40042022850006c08001c935d1d880de1b18c4003a04a298010a0806f9b00146c81c6,
  0x8001bb01b20480dec76cf80030081d1bb001788807a08051df000b2c800a026ca0003208017e1000c4480be08000d30800125013b01021e080156b02656c81fc03ea6c00727cf0c800440801e07089360801e0214f4007e603dd802340524c0000603e504000c0801df9000b54801814d5cc01aa080042700bab880706d7e080032021364000a0570c0003c6eb3f8002011daa8003a081f65b00183c80141069e4000a0800199053cb8810e08007733ac554800c0800665057b1c804ed64988003c080016700b3d0800608054e900ce3480240804969000444802c4f68a400fa0800049080041b0d55d10002080643900067c80b87b4efc00f822905400dc08003a901d1cc817a08004c70661208278080065b002d7082b00806a9300069080a4102058006c09a630006c2ed2180016082fdd300072c80062605e000180800b4723bc50802a080b91d0001d48014,
  0x81040b00307c831c080002f08000b5051775000605c358001808c568000cc743400050080085301252080580802e2d0507f0800608057e5000e7c8042080035b0058208008080526d0051d080180804643002f608042081b487000cd48004095d74100000c821e08051a10027c880c40801c2716a0d081e809638000280801ec500bc10803208003e5059d7c80840677b4001208014e303de2080400800f53015d208006b65284003e0869209000028800c080092f001e808088020af002de0800329075c4481ec069284001c1800007389e5c803c0802cb3000b3480060800cb90d82a08002273f44000c0e818c00460800397005a1880240801c45002bb080989d7b00016008001df01b540827808097eb009310807eb6b3cc00040800095080009d045a8d00a808068d1000c3c810208126ad000528800808020691679688006080486b0149e480880802fdd0048e48014416edc001c04449c001405b4cc002a978dd00076,
  0x8043cf027294804e080569b0268808012080057792fbbc805408003fdbe452c802c02f704003626c750003c080040700a088801c01e3c0001e08000df1f557c80c25bc88000a013a64000cc8f2368003e082ed7500017c80041cead400f801affc0184080034700ab5480a20800329116dd8801207b0fc002c55088c007c041a0c023008002ab1125a4833a080b1e5001320801808009c70057f0802c08a67f3000088804e046924001e0809631003ac08004081315d0000d880180800167080024b019339001e08000e9014db4807a08018b9010f18804e67daec0006080158f00493080301fd8f001140810f61000fe8804006676800600813f6100013880020809cbf00026c8078152584007c064df40078080bae30007a4803c20fdcc0056080078d2df84880780800c7302fb488046080766300030c803e08020e7009ef081000812487003210807a0800a9f00583481ea08005f3092568812e,
  0x11e80c003c08001010800151043a650030083a95b00048c80c80bf80e3000004806a08458e30000a8821601a75400240800133080023901c7f500a208000c108002830c0b710008022ea0000c0801511002be8806408017b900654080787a20b0003005991000020800ab5001784803a08d96c3000018801a393cdc000608024fb002918800a081b347001b6c80265489c8001608018c102358c81c45ee2ec0454080011b01c584802a0800fbb0023e88008080021d008d6880160fbd0c001a124f78005408005ad033c508016019ca400063aae080012137304000e16295800a80216880036080011502af34813e08018130012a080d861e9d000463fa4c40060531aa4001404c92402100819f6d0000bc80be02df6000bc08005510060b881a82223a800302cabb800300800dd30106f88050080023308002a1007509027402d150006e30a34c00400800281013194800c,
  0xbff28017c0820ad3000070801e080081532324c8064080040901d88c80300801871003444803209c608000a08000a30800139031525008a080a061000300802a08004ff00bd9c80481eb6dc000c080050901374c800e01c258004017d9d801a4081a97500012082000819621000b608030157dc0000c01f6d8002808038d506568880aa08dc7c0006080b40b0086d8800a9330b40030035ba40276080006508003d104fc9900f0bba4d802fa0801675003c3c806208002b3044e0080360acaa4001e09b5e80006081059d0002ec801e08001b108001bb079ed10036080082700e21c8006151898009a0801b65005d9c802a05d330003208007450c275c804c115b0c021223d25000480806253026d20800c1fcc18001c08009890517b0802a0809ea10001d4808030c394022e0800bb798ba2082880800cf12cf5f0801608001fd026dcc80120c360000b40282d800a2bd036c0018,
  0x80cde700039c8042080090700cd38803c080011968dc9080061c33440092039d0001de10833c018808000ad41fc6c803033871c004208029bf0013d080600552d0008244e6d40002042d1800a2080061f8af53c805a0803fdd000670804c7c3878004e08000df080013d246dd500182b800c001a0801843002c68804c080003b080055d0458a100bc0804f7500b8a881c81e75b800de088f76500010481720418980030157f68000e081e1070000ec802807644c001e080006d385a7080500586d0004e16b584001608000ad099708807a0acfc4012a080303b002a00802a0834d5100044480fe0a28a93000010809a0800167011ed480240801aff18c444804208036f700df5080140801795010dc8803a080b08700039c80601e0b1c0002080002508000532eeb91004829bdc0004e19783c00e408020a10009bc81e60802db300565080100802735024270802c080201d00623881020826a8500095c8316,
  0x8015bb0242b4803c0c8227900000480300bed0c001c088f0a1000024806608004bd026f7080ea08001cd10baa4804e0fdb00005c0b6638003a01b56400502c1f2c00240369f40022081d6801040800869019ba080061d396c001e0800b23004798809c02cae0002e089095900003c8044080b5990018a480180b7c4c00124f8f08001e02a10c00b80800f4300438c808a080024b08e158822ea75fbc020a08085a900190882b21353b4014a1344c0004208340b500059480f2082d7730005c8803608f02400124c7998001c092e5000da081d43d000bec80482eba940040080f97700069c800616f440002c08019fd065b78800a08000970fb67c80064204c8000e080044508004690034c50012a8c8a80012080ed65000dac802209456000060820699000a14803e172478009608147d100036480840800aab02ba14820e080002509ba7881ce,
  0x81cc5b0016bc80122b6590000e07badc002e1e4518003e635dbc0028080083300909c80180802fcf003d1480420800823020aa8823016adc803f46c71700026081104d000f648058aeb19c007e0804d27000a38810a106274004e0817c63001618804608e3045000054808c7332ac019c081d185000294800e080051b048bb0800a17b11c002c08024b50ab424802808001af00fb64802a0592e0004408286f1000ab8800403da7000026033c400580825105000324802a30fca8006c08000171fafd0c0500a5c700058033720006801f49000d008e886d000030807403062800a633e5ec02b208006bb0099a8808c20d880050816ce30007408058c7000c6880240812dcd0001c080124a17c400960803413001d50800a080e903000684801e08000f1080016701f6e100080800b4700ccb080523e5e2400382bb85c00160812779000ff08002,
  0x806f8500084c80ba080022301180881280803ffd01716880100923880012080632f002dcc8002025850005e080041b009924823005aefc004606c70800425040240068080ba550001fc81c00809397000d2c826008007d30a706c8016041d780080b4a898000a08192e5000924802080b3dc0042080416500061080100802881001470802408009891c58b8800e08025f904824480100800bb7305a848258080009d050eec803e5cfd8000ca0800805144da4801e019dd0000835a860006c17eaf800409cb178011402bf200156080002b36b19c806e080563f000a58801c080041901da60800e0825ce1000e0c80d808277c10001cc80ac083a0fd00072c8110080011b0abcf4818604adb0011408003fd07aeb8815c080013d01bbb0801e0804b85000464805a260ec000040447a800660801ad51e78e480c209c84801321e24d40060121f2400042dca8c0024,
  0x1b0000164a00c5804f6080016f217c4480260800557037d00804008002e301f3808030080011b08002950504610086082acbb00025c809408001af01a58c81d41dff4c00483b7a44002608003e500b1f8800c74519000420c008c001008006230034a4802c0800a810ca874802a0801693294a0080a808001f7014dd0805e1fbdbc00080845b1d000104803a09f750005437fff8000801fec800a008034d301b738803e02dd3c0010080006b080011b0341c5001a083f1550000f880220802a2f003c84821e0a7d280352080006508001b7112bb500540800c950154a4804a0801f0f0801088042069a9401d2080020b08c46081ec08d4443000018803808044ad003c68800a0987d57000024805a7e9bd0001405dde8004008a558005c0800685007ab080720801ad70dae4c804272840800469047ac003808075d900049c8030080303b0005a4806a157b18003c128760002601a4f400dc,
  0x8013df054d14811408010fd4f944c801e348cd800440800761043de08060065f200048023f50005e0800e5900726c81140662c4005008c112300001480160801ec10452a080a208015172832e481d6082987500053080c608003770133ac813e08004cfa17bd883963a8c2c011408007b5007e1c803a0804963000c60801211637c000c0801f1b004a04802408178af000bdc803c080540d01a1cc801e095508009638000039fc7bcc0421afd4800420800425006d74803608000a308000df01e22900bc0a6c900012084c8d90002bc802208689800127cc53c0006080004926f058800208000b3021a0c802808063f500c60c800c08001072d5cac80380800c5b0dfd0c803612b7b0000c04b2680064080010f06c9f0807e08008f90245048030082147f00060c800c08005b37b7cbc8036080326b00261080c8080035521d2a0804276da7c000a0800b23001518801e09d7c400980923b4003c08007c9006adc8052,
  0x472d0004817b9a0003a0757440044a391d40154080044f02a51c80e001d0fc002e0800df30010e082100fb100018208001330159bc81d412cee400ca08005cf00264080300800ae501bd20802a0819f75000dec801ac0a7d8006c08008f50ea500809003f760004208043eb00079c800cab95b4002a08327eb000590802e083e58100063c802a02c4c0006c19d988005a095452b000024802a0800097080012511ce2100440764d8018a08284b70004a480320716200058080023b71895083cc06c888023a025014004e080124700331880140814323000320801e16768c002217f3a0004a080094301b67c8006080169f008e40802209bcf400020700a800c00592a8003c0801ec506d280810c080e40b000258815823c018002408003d1535ed0809408001a504e978812c1cecf000420800d79007fa480440b3a8c004808063e9007a9c8004,
  0xe64d8028a08001df080033b046c1d005eda6c280012082a0fb00018c8008080755f0003d4808a01988000169f8e2c0026282b08005e43383c001e080008b03c7508074082411b000998800c2c6ff000360801cb5001084802e08019310214f8802c081c703000130801808b506100004080040801039261c48803e080236b00083c801e080006b08001a3026f01003a022a1c009608000b3017820805a095e7400da2ae3d801540e7f90002a080065b00abfc80f208030fd011128802286580c003608133bd000198803c043830000c08000bf0800199020bc90012080131900692480b608000f10236d88280080006b080032b037099035c0800a610a21d0800a08002b300ec94801208004cf00616880083532e8001e0e51b4004822ad5c004e02c420001608046390366e4801e169ae80006d8a7c4001e0521d0002c01c568002e0806191005034801408050d501ed1c801008002390546e48062,
  0x9406840054102404002a03a07802e05cef6800f25a3e5402dc095929500001c80ba04da0800c608007370cb84c802229c7a80030c36a68000c080352d0140d0800c080031316c188803c1576e0006008001a3009420802a08092e70011048074bd715c0016080001d08003ad0e29c9002608bfdd700002c8016080079d1a1a80802c148bb8000a081c4bf0019bc811408002dd479d0c8144080327508ffc480440801d41000c7c80ba08089c3008b2880961a9e3c014258e64800980800c07578278804808a338009406627002364e168400ba1702900274080109d1f4ec8802008ca84f000068804608013f3004ddc802c079b2c00240511f4002844c994000e2559b00006026224001008002a53c7bfc801248bd6000320800a670022648022497ad80074785e7000f4510c18006c0800bc302c790804a91a22403b2,
  0xb4602c000c01b59c001208007bb01ab30800a080d6870001a4800c0a3a040062080006d08ec60803cc488a801e40802afb043560817c08001e70162e880b83f9b88003e0801f49035da48054021b5c006a053ac00020080427d00308080c4089efa100001880d40800869060c7080ca3c4e2400de080088300630080aa080078d07f2a4804e08012c1002a50803c0808f45000aa8802e022d7c01080a61c4026c0318ec00120800be10019f080120f5ef4008e2742f0001e080457f003cb480183313440006080092300bdd8811624c604018a080e09f002bc8806e198ac4000648c2b00040063d50004403db08010c0800269016e30825a0814801001acc802808d82e100003c800208ed569000038803a080005903e5bc801e177528001e024fcc00189871bc0032080d84d008018804608001e71647b4800e0800409003d00801014cca0000e,
  0x80021d009664801c08005cf01322480200805bf300a30c8036358150004e19b13c001e0801d3900180880122fbebc004802760400480809ac7000b24804040a304001408862690000bc8046080631d000720800612156c0092080605f00ff50804808030d1003460804c080c707002688802c0a601000d20802ce3018c44803a358c9800c008002d705b128834a0802b9908a1b480220800dc90129c08150080042717a8a0807e080224f003ad4806c093cfc300000c800e09ff70002a2765a400180800a8bb272ac803c2d17e4003408016af00945c82be080015b02c8b080a8080003d2d1e008002080008908001e706e7a5003a0a75f800326f061c00780808a5b008d2c8012123730009608008c301dce480420800d2d1ace6080121126c4002a08006f700479880460801073018b7c81320af0c802be08020e7001c2c8032080065b8c8928800605158c001608001010196e080a409c03670000088006,
  0xb55afc003c54037c00a60801a4d00574880c2080336b000f74809c080055100851c80ba0802065008408815609b0ec015687b8a0001c08002e303f6a8801208002abbc6a24801203b52000060801e3d1a420480b408016e5022e2482480805d5b00046c80660800083045dd081ec0c3568000a080074f1ba344801206e640004408003df05d808802808004c100bcb8803c019cb0000c0209b800540801b050331b0801e080428300b90480420800053080006b07bed100a808006cd084060805c0801cf3000de88186080031333fb6c803608005fb0d57108028184fe000360929e3300000c800c080da5d00021c80180803d210026c480684656c400b8030d44008a08000f114ef38802c08020691333c080220800cb90053dc80c202e3e80006080217d0007b480224d0dd8010e0871df700009c81f20cba48008abd04bc0048044304028a0518b001cc04aad800ea1f3cbc0038,
  0x80080f013740809808011fb03c4d080dcb26f98026c080121f001100803a08001c92be8dc800e081c91f0000d0802208007c301e5c4803e020b7001e40813fcd00136884c8602628006008000d30113b8801a0819d17001784801e080033d017f48808e0370d4001a080118d007d988024137d5000186059e000221cbad4001243573800207a6ed800300815ac300075880649b451000022f1f6402aa080098f002208803608013870d4d84802c080043f0918048060055264005a08004d50052008018080433700a5b08010080207710c7d0801a1adacc00580804903028584806208008c3105a18803408daa9100006083c6080c853000a5c803e090de5d00002880ca080177b017b8c805c080138103c664803608d9bef000020800a0806673001cec800211f96800640474000054059508002c08012b3000d0080460362dc0018630dd400740216a4001e081b529001d20805a,
  0x8008ef005254806008005ab012b9c80c6080fdb7000170805a084f823000074825c29343c0222080d1ff0002a0800c0808c5d0048a880440317c00024c25b680136176a540006080002b2e9c80801e080004710f37480020344c00070c5f2e0006008001c138c160806203989c004872572c002a9847d800d0080059922e6d8806691d2bc02d22ac4d8004e08017410030f480341d58fc001a080001708000b5abd8d10054023498002e080b6db00092482247410dc036a183bd00074029a28001e019804000c0802d49000eec80540fbfd4000a0800277563568808a9da55c00200800e17009eec8088086910700021c800e0800377047b78804c25008000080884b0000a100001f428ae4801a065a28006a0d51ec0002080ca75000310804c467358000c0801297042360805408004b159bf98800608001b108001fd03a4950078080024b2158a4801e,
  0x806e7700ed0c801a33d2e8002e0803991002904805036b8ac005a719fa8001608169d3001584801e080120d0015c0807401f35800106055f800060283d4005a080422f0404e8805408011e7002250801840a0a0000610b0fc001a03f0200058080122b02b59080920cd0f4d0000048054650ccc003c0cc47c005e0800823015f3081460800713065174813808051a70259f48234083d4450002cc812c08030a3032774800a93cde000060813ab70039e48026128648001e08018c10033c480400e8ac4001207096800807639e8001e046204001e0facf00016080050b029bbc802a0803a150003f0808a0600cc004401f60400229156f0002a08020fb00147c80c6322c500152251f8400040800b1b003b94800e08009f540b8f8800408101330002a08006080079d101e1480060800653005e68804a0b1a4c00280807b9b010c148164,
  0x23def001c80804faf0028608010080001f236b808048873e700006080017b0809dc80784c91dc004a570be000cad6e8ac00f80d0a2c000c0801c4b00593c80a808020a10022cc803a01e0000054081215700028880120800eb9005484805a84f180000808003372224f0800a0800067047694806e13fd80003a080434f01f614803c080049d4d5eb480560aabd49000008809452e0c0049408007e10020d88216aa005c0028d1556c0032027fc80034051450000e22eba4005808504d900006c8012aa92e0007228af4c003808000e5036e8480668cedc000244a6738002808009a9151db8811008000b50800295079a190084024080009c08019ed005f0880223af9740084b25324006c08001251d463c8006080139f00be68800eaaf57c0058080074f0121ec8018080153702cacc867a0445b8011a040c9400b2021f300042,
  0x8025070023c0805e059a6c001a0800269080032b0073d1002a08001f300993480180817fdd0007fc808a3ee6b8001e08928b100001c801e080019908b540800a080011903ad348002080013308001d30bc709001224982c00300800d130094ac80f00a805c02ca03a1300252050d7400c0485b3400c6c6ec00004008000c50472808024080089b15cbb8800e30307400789fd2640010080847700a3148006021600000e080089f03a27c807c08000f1028f5c8030023d0c005a077718008608012470011848382b0770800740800133043720800a080165509722480b60326e0001c08d7d8f0000488090910e48003c984990000c080371b01efd8802413dfd0007807bfc0004419a3080024d2bd50002e0800f17026a0c8054083897700008480a401c93c005208001f3334c80814c2aa6b80228145c18000608003ad00bfcc805a0898a7300002881d4,
  0x19025c03e4082229100035c846e080118100cf50817a0686bc006409ebd4002422fadc00200800ce502ce34800c2790c4001608893800120803d75002cf4803823db840028966b34000c0214bc0020099cfff00001c801c08009a900675c803c08000c108000fb03d2850048159e64006c0feb14008ad98420000608021d70013bc8012196350002614cc24001208403cf0001008088637d70005408006790022f8805010eb38000c08002ef013010801c080004f077e388090be5c48015c0803091034f80819e04710c03e40802cdb00524480b46f9ce4003208013df0172f0803a2bee340018a03734000209c32af000008808a11a5fc004608003fb40ce1880200aad61b000008802e08011270019148012080e7890013088068046468001608095f900039c80e4080365301c65c80080560a4000c083c8e900004c805a03a6580024,
  0x8a5fef000024801e040578005a080947b00048c806e0800f253f5038808808c05800b4080025700b8e080aa60d24400720811fdd0002d880100818bd500109880121266cc00140802a650211fc8030093d78f0000148214376f8c016e16b34800540376b0000608002cf017d24802002419400181b1f7c00d8080011b026ad480343a589401ca08002c55604c882322758ec00f008031f700a1c4808c8f89f40060080122301823c8028097b08500002480d8080064907e33c805014f15c004e8d15100154088a8800ce02cb2400520800907008c28800c052f500062b14694009a0e0e680074088130001c1b3d680084080013d01e2d0800e019ebc0012080030100c230800a06cf9c00120800a9f0063d880120cc5ac000c0800c9100549c80ae080094d008d00802615c3bc0016081dabb000b2880922403740018,
  0x2f8ec00f004d8d4000cb0528400206857d400060801c3d0045e8802e08007d30093fc801a050258002808000a715c5e8801408002bd013060801e654e2400964a0df8000402dc90034408022e501cc78806469db6000d4b22e48019c44f1c00050056420008208028bd00069c803808018a702402c80162b6980000808e3f0001c29b4e800480723a8023414f7c000500800eed0023e080300802fdb0005c0806a08009770029ac8036d1ca000060080f0a30002408056b476c40024069334003408496250003e4804eb07a9800b6080336700a21480420800a5703957880361ea96c00760800053d8cc00805c08006a1004e08826a2659e4023e616038001a08006d90413d48016024a3800200801faf00ba0880cc8a364002ee080108500179c801608045bb004998802a080c02900723c80240800d7906378c803c,
  0x808353005e50800e0820843000844801e6b91c800044c2f90006c08044bd0044e8802c0800083072080803a08004b10106a480928e922800c40388200284092ff801a447003003b806d920001421ee18005e2c3cf4006208142370003f8805a05074c0076080006d054a38802a031884005a08a1e09000030803c080031311aca880320816b950004b480700e41bc0014b3343400180328b4004608016e100e610800c080008b08001a306169900a4081a3bd0008908022080f63500027c807a08005c9009308803a081b4d3000a2c800c2f55e4005c08004490e0144802e080005362db28886007dc1800241471f000060b7cd51000004802802fc64001418b58400be08055850003908012080041900843c801208012df000bb8801e080007108000b508262d002602c1e0000c080ada1002cd8800423478000080347f000a6557cac002046d4bc001c,
  0x745ec00485b3704007a0800517007ac081fe080120d00189484020800f070011c0800a04e48c000c05328c005a0804cf3023be0800c5d9228000206833c003c081ef13000cec80580800053080015b10b66d0006080062b0c84908018561060000c1d8608008a0a7c9dd00000c803e0b3ace50000088072cd4734027c08053ff02de5c80a8080675b00175480063a46800022135c3c0030080064703521480480e7a740042046ab8002a08000f1039864803608105a10003a88062145b1c028228c0c0006403cd08001a45c7840046080024b08003d100c919001805374800300801b6b0b3748843a08023a701c42c804e1cdb8800120a576c000408000ef24bd84800e0f9e9000166263940030080444b0015e48060080f96d0001748056080eac70003e88030080164f0a0b8880960802d1f0227748028089cee70000e480420255d8005a080157d2d5d6c805a,
  0x8000a30345fc804a080083f009220803c0a4195b000008804224134c001008009f5004434804e080013908002e3020e090054bc1180003e080044f00fc6480100815ce500030c800208007091b8fe080840810dd10001d88030067df8004808137c5000218800608004d501480c8070777ce400785a4b54010a0cb3d800de052a6c0198070d44038e0800907007d70802002bf7000fc080130724125880240249b0006a06e214020c0804fff01a8cc800a0801591001e30801a05ee8c003c1acdbc000404d91c002435bbfc003c1b3954004e08008416d78e0804808001395bee70809c02bea8002a08012fd024d1480c691228800328c1f04006605ba3800b41f79e002280806593001a5080240af348000a0801ef701ae14802a0233a0004e49571400363d639800120dd49c0024080028304c83c8050d4183c0064,
  0x8006ad3f04f88086cac24c004e08039410016f080120caae4001208084e30104f8805a08000d316e1ac80280803e2f002064804208006b907b360801a0800943bf85ec805408032a7052a84800608061c7002dc8806c3bbe2001242cb578002c0804de100524080ae081e6610000ec8522080204d0f206083540c7328000a082d68900069c8014502ccc000608026dd00343080340415980044084eabd000140808a08003b301da8c80160800013080004f0b9a0100120800065080009d291ded001408023e308bebc803496e394002a08018fd0eb728803c08002232a2e8080080817185000230806449d4780048026e380006080803f0028ec803e08004930063b08016090474009c50b14c00b4080426104385480aa05f170011e01a54401c808004b10133448002080015d0795a0865e911b74006c08009c700f21c8044080139f00b7dc8034363bac00122f5ed8002c08d5865000020800c080076d2f33f8800a,
  0x242c800a2080013900d44480160801c2d03802880660884c400f80831fa300096480280803e770007a4800807239400283e98ec003c1401cc010804989c00aa0805d4f0002b080180801c1300100080a20800e0904b0dc844e0a4520005c0917deb0000388022080efc50016ec803601e138007e01d5d4000c10be04010e0800ac12ea56880860804f91001b048046080164f0e49f0802c08f5a8003408001390800359011491002a08046430066fc803008574bb00003c800203b1f800060c01e85000004804c52ff2c007208008ad002430805a937b84000e08bde000a20fcc2c00be14eda0011c08001cf1956e8804608001330365f4807a08009ad0214a8801808459670001488064081b4150014d08312080228508fdcc8480080e39f000bc480240800281010b84c00c01e564005c6cefa4000608073e501c748804013f7e8006008d7f7100001880360810e40012,
  0x80019950903480320800821274c60800411554800481e63a80338082ca73000b48804008005170f02e8802458a310000c080004708000bf077cb9009e199f1c004c0878cfb00006c80bc02af8c02f408c28b500002c825808037a3002b4c800402967c002a0a35d8006e1c1a04002806a704005408004eb080052900aaad002a08000e91452308014629c380018080015b00b48880220800a9f1bbf1c802c080dabd00022480be080002b08001b107f7a1000208010210c5ad48004380e7400a202cb5000bc81a688002408001c90300b080609e467000040800ec300b358801208001bb08003e50104ad00500809eb300061c8010d49f3400fe08507ef000158860408000fb08008cb011fa1010402cf78000a080153700179480320283a0001c84d57800b40800fd114e7408048080013d0a26f08024029988000608099290087fc8050080035533cba4801e065a80003a0801b3b0456248002288fc80090,
  0x10388000a008bec0029c08b52800be08015110751bc8054080377500a20c81322950800452193a140018080098f00cdf4807c30a2cc001e0970f80044207dd00012076cf4000a0803b03005268807208000615b62fc801ad5236000702268c00020067280000c9236f8001c0891300060062a300006080c0190070d4804e08009a3137268801e080001308000970e1cfd00e608008e10046c0802a08022210ace14804e06ccd00028080005308000c104a58100660fbe74013215eaf001a6080888500352c800c46935400540836f8900028480420b204005e2080ec4d00017c810223e8380004080bf4d00015080ba0804e8b00467480029dc678001854b1880096475f6400100ec25c001201ec1800360802bbd007c8c8012070e180066333c9c004e08000e3015ae08008781430002e0b15340018,
  0x2dc08001608ddcab00006c802a031fc800327ada04001e580c48001209a1bc000c01c6dc006c12dc94002a0805eaf000a1083f00803cb50027d0800c86e4c80006080166f008f5c800c08041110009d4801c082f1730000b480260810d23004c3080045a64380044080017b00af008028375e1000540815e99000b8880240800cf100d5c080200801357007480809608037df00901c843e08016f90411e8800a080501d0018e4801e0803cbf0005b8800c27939000181f0bc000303c6120001208002bd00c51c80084388ec008e0474f0002a0801591003594812cbedf4c005010001018664ac802a0802065001570803a08071f50008c48008080030100607c8064085d9a100012c802a153a5000120836f8500021c801808017271e543c804e2816a000240824adf000b288014242cb000880803095080a608026246a0c002eb2d508002a0800f251c90bc8032,
  0x8005fb55a2bc802c02390c0082328650000828c5a0006608111fb00055c800a01fbc0003008000430517e0803808001c93cca708048483320001837f27000b408005ab00bed880be080063db9eee485d004b2dc000631b4e000a4087f2370000b8801e088a51700001c805807c7040050081c8c50010f480fa08006c500a488801408000f1016c10801e08080cb00233c80b43a2244002a080037108e838806c08013370452e0801e08016af1eaa148052d4d48000140262d8002ad0e3ec00041dc5bc003c0803085000a2c805408033350372fc808a0800065027c18806808069650034d880220368340090080006b0a271483080800b1b003364803c07797400422e1d98009a081b33100069c813858b9fc0120083e48300008482e8080462500c75c8030080a59d004074807208000c7080025111b17100260802e370072dc80160840b2f0003a88038116638005e087d291000054801a,
  0x86fd8b0000bc8010080006503855c801e14dee80024080032b0afec0802c7b3e0800240a1f20005429f12800402e7fb8007408003f501fdf0805208001c9055e24800228bbd80010033ac8001a01aa14001847e00c002e0800f6b11a49881b8075d580130080008301f008813808f958003c359a3001700801835007a908160080006d1a22f0829c0829dd100068880421b865c007c034d34001e0802f290008408006078cb4001a08013872a7100801c186f18007408123d9000160805804cf50002608000d3011684808402072c00061c799000341cda18000e21eaf4004208107470012e8801205248c008248432001fa9ddc84010003611400f80800ab50367b480d608de70005608005bf0fc7e480d6080142f07b8e88132080025901e35480de080028d013a88808008001d31be3c8809c03ece0006a,
  0xad5234003c037ef4003a10888800620800419026d7c805a1bba20035208000e50800191195565001ecf5d00000e01eb84004e3d6dd80034080025f12ca2080320e1a9402d00823a470000ec8046080036d359b50804e02490c002a0764a000544e42a80006351da4001a08ec8800342ace1000b6080503500a96c80182c93d400480801127001b44805a08004a9008890801e04c3c4005408661d300004c805a0800d210024c8804003f2e800364708bc00f02bc0440044096a9b1000014803a51c030002a1a186400180800373013e2480ba0804ac5001e78808c08012730026c0801622ccec01280800515080085300383d010608070270075a8820c03c3e0030c07f8b800100800db7003c78800e0240ac00040843cc70004a480421ef84000240800581018fd880482e6ed800620803e33008ad4812a6c51f00176,
  0x118fa800063807040004030fe4003e0800373012ff8804c080108705b95080442b06e803b8080008903595880143a1c9004780520200068080c0f1001b1080060803b03005d64801008000a708001d317201500684ae93c006c0310fc0046084afb90003f080022240e400c408000e3074acc8012083313d00024080386326b000120800977138ed480346c5a2400620800683157900801608001852d6d148012b7519000240800d2b002e088020080005908005fb03c989005808007ed006fd8804a61750c002e08001a3023508802008001990c22b880fa080067900666c800c22bb34000208159110000e8802408007cf0045b08018d0ea400004177858000208000c10425a480cc08014e3008b64800a0800191010ed880560808bdb012764802a08011d1001b38800c09acf00024080017b080027703e9190040096f73f00001880fe5d27dc00de08000fb080028704187100a2110ac400d205088800a2,
  0x54258008c080247f0152f080163cb88c0030080f26900066c80062e24c800660800c5b4ee5bc80680877dd70000348006046ff0004e161e7c0016080003b080013d0886090062080091d064d2c809a073950003c12e3b8029a115adc016e080586f0005e8806e034924012a0200e8001a3f91940052080047f157980802a08013670f7f7480300b27dc000209cfbad000008800c0803335001910800641e7cc004e0801ec70998d8800a7f1bd400b612a4080138080a7150014a88124152af0004201d22c01b208254e900009880d00801acf0010f8808008001750183588022038514029c2d514c011408002930115c4804c1e3b64003802b2dc007823a80c002208180af0023b88012690fcc001208000291d3ee080c60800a39048ccc80541218fc00560824ae70001c0804664737c003e6db1b80184080120d077bb0802c,
  0x3932c00121b425000580800bf502ec2082de057034019e3a8b380010139578008015f508000a08151c30005948044080002b40789c801601cc800042cc461400022cd1480022080110b25767c809c0b7e1c003e082457b000d008016080032b0359c48014afbdcc004208100ab000118801c70e3f001f808024f703c60081c4080042d015c2881b4080020b1bd410828a085660f0002e4801c0800f4d001f748020080795700035c800a0827c050002d08090164070006c3f90d8008408037010120308062021fc4004c08003595597c48024080041b20e2cc805611a62000280800301007e90805c0ff14800060803dcf04b43c8006035f0000060387d4002808085a900fe4c81a60265b800de0802ac50009148678080615b00044c803408002f94efa14802a0805387001110805608008cb03302c804608029210decd8800808016190048c88022085ce570000cc801e,
  0x800269008f04800e03af10000a3feb2c00120f1338007a080246b06df548034080179f01cd1c825416ced401d4081e6fd00023c8144ca139c023a0830fa1000770809c080eabb000c8880600801127002798808208001010130bc8006082ed8001404d080000a0c1674005446185c00740814e0d000424808e0800e9b0d08c0805a082602900072c80300815079000fb480121e6468005408004190232e0804208004bd2d246c80320802b3d02d6f880100800829001f088140c41278016c02118003441690480018081b9c50000b8800414a240002a080017f036c8480380800ad901e0dc806c08003d110bca4809608017e900b0a8803608043330006d4801c080014b029cac804e080015108001b7013d29005a08001070f24fc8066c087a8007a08064c10002d482760800f952aeaf8803a08003550287948008080a85f000164804008769c002a080006d080009506cf010006080022308003a1013ac5005a08001f724e6408086,
  0x40cb5400ea05b66800500803b4500938880660809fc700d354842605ca40000a08000c702ab1c803008003c7020364801e08000610800455029e51001808006d900f42080560800209080040f012f5d001201fcf000a603ea84009c080031302234483b616c4200028080276b06c390800c08003cb10b8b88042080004712411c800e08096a70002c8801c080092506f360804e13a79c00506ffc2c00060800115080023300e699007c080078b0523e0800e17f47c0030022aec00b25019c0003808017e10068f081d20ac134004808fc1c0002d6b5f8005808045610013988024080020b080024b034b6100866f3464008a08000df0f4100810c08023630013c88050082575d000158801e080e053000ed4808e0808fab00c990806202e09400fa08000b308002cf082ba902722fb6e4004c08003a90a817481400a04673000014800c03f33400460274c800500810ed90001288064080007f080038b096091002a080136d028bfc8018,
  0x87a5c7000194800408079c9000444802017b24c005a081ab4b000a188006a53a84001208002d702dce880240800133082d008054082556b0006c880f4080026900b37080c819a260004204510c00a2080ba41008228808453d250007e080a33100064c802e0800e95003b28802616659400060652a0000c091389900002880660891a5900001c80340801885136a94800604ff3800020801d87044e7c801c08885a100003c8080087772f0000f4801608002cf2752e0802c0800751017eb8800a0802b3301cca4810a08000c5080017f02c7e1032403c96800d20ecb3c023a1dbe400076080006b03c8c480200806fbb0003748006080348b030688809a1815e4001214fa9000060848e1100018c8014bc4de4010608000710220b080a808003f50046e0800c0800029080003509ee09000e08440a10000ec80b81deeb400420b0cb800129a047c001a08005ad007a60801e088185f00001c801008001af037704803c,
  0x7a60e4007208005030054e0803c08004091481488264080006708000b304f0610022080092511ceec800e08009f5018e8080703d80600044064a0800880801c3d0022c881146b6520006c03baa801e008012b5002da880320601c40036034168003c0800b15001a00802e0823a9d0005c480a255686001b0080017f02c70080da0802cb700c814808208007cf02d528802c08118c7003f508082082e44d00018c8018026b8c003c08f8ec01380800cf712852c802c08000ef08001b70aa465008a0801cf90060c880120807d3300931c804808016ed218d34808a0805a1f005320805408000950800295046509000609a779f000014804e08015650a337080820800f7f001d9480020883a8500002885c20a104c00900c7f8c004a08002e300fdd0801608048010024848074080434f0171c480d2ac9108000a08021e504f59c801e08000d3902838803e0822c5500011c808801ade40048080283d004b3c802a9818e800260826ab900008c806c,
  0x8008217d99d080064a3afc017c27d5d4005e08020ff09dbf0801e083061d000084807822b57c00246280ec00060801a6b00c5d0806608106d9005304800608016a903640885064eaec40018082277b0000c48022021d08002652a0bc00be023550000209bdc4001c033c0c004432c0d400540b1c04005a0a9370002802c760001208003d73c837c800ccbce4400960800b930083888084643ad0005608087b300044c80e4595d5c029a9279880196080002b0800043292aad01d0080739300d38480580800409006f0c805601a7e0004008049e5000420800601ec9c000e080a5e9003538804c08009a9005b20805417c1a8004e08a08400f0080028d031bb4817c28292c0052783f60001a23a3dc00f0932a8c00424d3cc800042f4a80001e15b1e4007a080078b014ff080e808008e9142980803e,
  0x80366d07b1c48018080189d00334c8064080011908003b300e58d0042080094f09ea48805408da8b50000608008081975f000b3080304b46f000120348f4010001c104005a0f3ca80132080079f04c6bc8168088a04000c01ebac0032462448005a08fa7c003a08011ab0133808012080170f05e91480546be4f400aa0802a5500cfa08006080af9f000374801808a11bb00001c8066082afaf00005880180803f37008ed8801e080465d000f74800c2f1d54006637ff18004e080153d30686c80400801709022dc4860808472e700007c80ba080317f0006c8803053172800286a3fc800240806fe90005d0802c024ed8005a080565f00dd84800a043a70003c1a0898002408201fd000150801e05990400c24165d000c06230f0003008003fb016270813e0801613021e6c805a13f4c000183524f0001002ba70003c08012530245b8804e049c440096,
  0x80188f00253480a8054c2c003403b49c00aa04e8c000280800259011f7080060803067001cec803e08001616de368803c0801e6d1852908016aff77c00665b2798007e080002525029c804808230650001d4809c08001f3007944807a0c2240013e0c04c210000048324483d6400de080417b014740801c08027af017568801a0804cfd0003bc80043aeec4004e0f00f0013e915894004213a8b0001219935c003012a3a40036080438d028d40801e1bf8f4002c067144001e08974a70000d0802e01bda4004237d430030c0800269080026b009c19002c076ba0001011f580005008002f90083e080ae01a53c00a608002e74598b88020080263f005d0880160800683008d6c805a080134f00df38803c0800bdd0042608326080152535573c81cc0800101083a54800808025ab02644c80220808eb10015d88062020774009604cdd8003a0c558c0020,
  0x80c7bd00261c801ad61c30000a080486b022efc801405e8bc005232ab70006208002ef080065b00b1bd005836f2dc007a99dd38003c01d0b0002808030d10047408062080229d000b9c80480801af3005dd48052031368000c08098c30003f0803808002a10e1dc0807c080050900c1c8815c080006103117080f0156c9002f4139ab802ac0800611157d70807a08003cb4681548006317590008208022bd00173480080a7a5c001006b004000e080002b157b2080103e62800038080170900785080d60838f2300006c800e1a4448000a0800371061cd4800208033ad0005508018080051758dc0080a008770170000c080b407ace8001a78ef24003008004eb04129c8028095eb37000024805a080007f080035504824100ce106e8c02d004c8d40024080b17f000154807c3cf57c00560219f80004084450011c08288af000b9881ae1aa624008c0353fc00cc,
  0x80001f080004f7583a100140800c072ce8988022080c3830075fc801408846c003c36c4e40082080031d007dd0801e080521f0049a4800c080055d0f14dc800c02594400480800c2f00168c805a2453a00062080016f0a5ddc80ac0800bb717ea7c816e1a650801da2aaa4c00540243cc006e2b3f70002a08000590800373036165001e0800cf71f4aa0800c0def88004c08002650d93b0811008002e708003d1005f51005e130f5c004a14810000180ebdf00016080ff0d0000fc802c0945f40126034a00001e080b1b3006c9480280801ca5033c9c80120803dc9000ff0800808002a500e54080223d0a6400c808021e500943c84fc1b30cc002a01b8a000209384e000de08003fd1c9afc832a08120770003b080540800ab527f8388022080a4ad00084c802a08a56610000308008082b6b1000080801008004250dd520807e01ce5400140803e57009464802e080cce50001e08096080006b08000e9027ccd0018,
  0x8001fd08006470117d9000e050aec005a833d88004608002d787858c802c2fd8240036cfdc880006281d6400160801e4d06d650801e11943c000c08029bf001d1c80661b6510008c0800407089668803c080016708001bb017e4100240800af30039f88030134d9800ca0723e400f2085646d000160801c096ac80140846cc8000a0800ceb03a6748054080011b080019900cf9d007e3c5cd0012c01dda800360800df3007674806e2768b00196080044901cdf4823c0986240232080096b5aefe880080801475006ff880841be41000244a85580070080f877003ac880060a0980d00000c801a04d9a8002208073ab00750c805008038ff000ac4807210000672761c080c60806d25001d74804804f16c016e0801a6b0008688066080274d0012d480400800ec3003edc80300803ff100573c80780f30e4006c08001071f2da4819a0d97600064080044f07a23883980802359026d688004,
  0x10000470baea0806e08029230a3c3c804022a07c00c6944a180186d48eb4011001c06c00a01f9b24001808000e90188dc807a0810643000758804e080303700c784803c080ef9f002a8c800c0801163037dd4807c055cd400bab4159002ca0800a57caff74813444a484001e0801cc9023c98801c0800b155182e0804e08006ad26580c8032027020002a080019901618480a0080602f00864c81ec01dd84001a0ad600026e199efc00c802fbac002a0800e21007840800c0805d65016628814a036314002803c24c00327acea000060b5d9c001611e6c80026054524001c0800ffb04a81480e001a1ec000ab22b70003008001cd05ea10808a4e89340020080ff49003e6c8052080236b009348813808016930013f88314080032b019420802e08008cb0027b48054039474006208000a30167d88076241974036c080788b000d748006,
  0x675440126080139f003848804008001f708006df00a4b900500855e07000068808406f6e0009c080011b0133a880940ad1c002b20805b87005e8c801a080ea11001a0880360a0624009008000df01501480b20812b800362f427c003008009350f557480481adb7c006230902800b208001990101948276d82a48019a3e121400180801fe700349c8012020d4000eeb74ddc000208004070323e08016b129c4002c284bf4007ec82be0007201fd2c00f40198540002066d3001c6080f763003fb480d810e3cc004208000bf128a9081e8420100007205f164002e0819d170000c0807a080fa6d005d5c800a080008302b5488054080795d0021f0805008012c100907080ba4ef5d40306080894d004db080d808008db0051408064080005903a728803c7e9f0000027b50e4000a0800a210035b8803c08000e5066db080261b1bec0082,
  0x8009ad035840824408001b70081d8806836fc88004008b65930000488050081abcd002018836c081300f00077081080255e0002a080010f01183c80484b81bc001c08016cf0043448068c350fc001c04b78c0006080a67300033080067868340056c352a8001608015cd03c84c803e8f6d10007c080e61d000288801e085614009608010f102379081c4086b3ef000028808a08022bd002c4480100800a7f0535bc808c0235c4005802d5ac002a080042d600f78803c1484a000b408000650800097262d29016408013d90fd39080e80876729000060802408001e70800347012d0902a0080871f000ca881102c5a180012080146f110404804e08303c10000688046086d53100015c826408025310afadc800c91fc1401e23daa58001809f32800361e59b400161394400032064d6c0054080e3d1002e24804c0801b5502afcc800e080026508005650088010004080ba29000318808a080179f0ffd5c8068,
  0x828111000bb8801e080238f006dec80143821ec000c46efd400460800599003e70803e0e8174002e08e1e800b608000c7028f0c80280816c3900009c801e08018b9003f00801a46f7a4040c9c0a5c00e409a299f00000c800808002a51058ec8090081b515000134801008017d505579480360800071677790811408008f50135d880022b41c4003008001eb01f504801c080159104401c81c80f168c0134080049d008b648012080299b02d730800a84fe7c00140802e19029e3c805a022a60001e08023f901aaa4801209410000241836380010228dc8001e08001cf0104dc826a08c5f802b8a29ee800140809f77001b70801808030ef00d040800c304a08003c08009f70491b0803c08b1cfd00002880540db4f0004e4fa3d40034a81bcc00080809c7f005aec80b296d908003e0801a4d000a0480a0066ad40078080a723000b1c80120802d4d04a1788104,
  0x8017b9008fdc80140338540028080025f08002a1046f5d002a0803f6700078080a4080756b000d2880f608024050e7284803c0800ffb01acd4819208001ebb5f97082fe09ad6b300000c801408e3a0500002c8028292dac000e08000ad080036d0881e1000a049e0c003e0bc8d0001008834b50000f0802604cfe4002208e626300006083860cd3bdf000004804e08233230000988052116fc4029a080025f007260801e980bd4007219e3c0000e0f8b940034b6cd6c000869c20c000c01d9d400a00801499004fec803e038bb8000a0a2311500000c8062080151118a600801c35908800607c9a28006263967c0058080040f0184d4806208035ef01d110809c200ee80028ae08280308080828100962881b60813a5900046c80640ae06c00eccce20c016c0815fa300015c8006080027743be28801e080014b02121c805608018d7001ae081f8b0429000460800223014fc48006,
  0x800773003d6880780803d19011d78803c08002f50773d0803008007ed007c508096080006d034a04804214d5a000240800dfd14bc98805a08005d50120fc8018080d9910032f480240842df900012c803e0f0f1000282753a000068ec7dc003c0582cc003e080033b0078a080580826f650001b0805c080873500197880180855d3f000158804c1765b00116080a943001ad4802408008a501c84c80c608004bd003c70822e0ea7cc03ba08208b7000260813e276004006a819c90000608007f703f33c806c073c74002a8c36b80068072688005e08005cf00dc2c80442aff1c0022100006587534080180aa610009020d03000300808bbb0002d0804a080055d01e584802203cc48000620942400300801ec70c41c48030080169313914c802004dc5c007608010a304e0c0804e080d495001fd480420806011005d60804a0f12dc000408206270001bc802a0800d870149d08072,
  0x5053a000043235f8001e0828775000a5c8036264db00012083e4dd00003c801e206f70003e080ac9d0004dc801601bd38004e5aafd400060800313007a4080240805cdd004e18803608081df00390c820409c93b100000c8042284100000ec15734000a08211e10009f0802c34f70800245c6ad0007c080017f019f9880a405e450001c08001d308005a700ac0900ae0800167716afc841aaf1aa8014086c7f80012082fc930001dc803ac4581000d40802519000e188076085f14700003c800e11afe000940800cb90cc01880480803229000b58800e08002230c81ac8006081c4bd00008080060802b6f01a0a480a803bfb4002a08001619f1cd080400698d00012032f4c000c080038f4cf05c803cad937c0042442cf80050080009502d11880a8080041b080066500866901620923da500001c81a408032e900091484b65b1750003c0f1af80046082674002a,
  0x77d0780006081551b0009b48054390b94002412b3ac001a077858007208b08f900001c80a60800bcf5cb72880661f176c003803790400480800b7b00328c8028080061f00fec48002153d1802801ea2d80098410828003c7ab81001325d8144001c3283140014081e25700079c8016080003b0c4e00808cc0299802800801c2d01141881a4080175d002ee0800e08014a1005a9480305bd32400240801f910bf3b48084057c74003a080204707ede0803e08016e500f67c80400754740006080003d080004327eb390048080074500301880027eead400040802b3d0112d48018080039700bd548098635b9c020402b264001c6fd46400180800af1022cec810ab8a978018c03334000c62e3a2c026a080bbed0030208180625220011e084b9e90000b4802008036ad031124801208027370058c0801805855000120801247002c5c8066,
  0x1e549c01920800fa10e508087764cccf4000a7daa80002608e42c0016080346300172880266cd43c001e08000651b6e808040029d00000ed26c14002e0cd428006008c11800fe06349c00580da904001a2aa8980016a09434003e964ac0007809773000241acee80090041fd800160808cad00d29c801e0abd8000060800305121ca4808608d2f800247e5860002a0800b4701def4813e0800e950cc9708156081f4cb0003ec80b40f268c04b02757c4004c08123d90007d4800c2a08dc000e08009e3003950801008000bf2816d0806608002874c305c8026090a5f30000288004080364f000510801808003970062a080566d71ec007603d728002a08067cd00072c80300394ec000c080085d005844804a390928003413ca4000260daa4404c87b75a4006a08002c5014a90803c,
  0x46ee400ec769b7c016c4bb6040042080276b039a98803e1cfe1c004e08001c96f03408024a690a804de0802a1d0017ac805c082355b000bd4801208021e90236e0801c08003ad01c1b88018080947b0001c8800805f34800ea630ee40010082dccd000294808608005fb0143c8804608081bb0018e4809c08017410411cc80ae080110b0015788030080453104c8488038066a18002e08035d500947480267a00900070089189700009083da08098c3000cbc83e80800137010fa4803208016ed0349b880d2d5320c006c1c303c005a08072f50088788042042f4c00400801b9d02dc3c801836a04400660803a2b0070c880a40815ef90001108024174fb8000414bec0002a0802225001a7c801e0805ced0004b08036080546d005d2480081bf1f4001c08013f938b7c48054080122b03de24800803559c0012036e200064d75c08001208015c1003e4c801a03bf00002e,
  0xc74540034041e8c01260802b990880f880680801813007528807e0da8c400c40e02ec000e0800e3b003128822008007c31deab883e6080c665000a6480220801ebb000fa8801210032c002a3d4e2000260802ed30200cc802a08004096b63c0806c08043eb0008a88166071dcc0012081b1790015a8801a066c64002808000e508001610570b5000608000a3030408802c030a1000307a6c3000ca080d0a30013a4807219a238005601ce7c001c0800af306d26c803208022a30147b0817ed4e3a4008c0800ad900653c81120800223034548830e03b90c0112080bbcf0001c88026080018d0800223014645002a08058d3008068805808008dd00862880145600800010080010f00d6e080380800be10040d0801e01a22400100803e77011094802002dfac02140c29dc0054080075120262c8086dc196800342170b00054080100f0474a8801e080024b080073700c69d002a8cec680066,
  0x91d2a7000030803e2834ec001208000c70f07f08060081be150012d0800c0ef1c800ac0801ca300552080320800823003e0c802408005bf0062ec801e033ed80084552530001c08000fb080016f0785b9002c0800f4d07f4208046054c24001e37e91802ae080031d13153480520800d0108a0488002084d7f700004c80420801c2d02cbd082f8080244d000660809812e8f000520802777007824800605ec8000420a7b14004a0859e800180604a8003a15d70400c0200a840002cd9ac0003c12740801500c73a800ea08031990015c4802808002cf0cfbc4806892c60c050e08000bf080048b0295c900120801eef017afc8036080035b072fa8801a03a5ac0016080010d0979f88006080102b01005c8056080015133e6f080c40d9f0801382051880044025990009a141e94001408019b5001a9c804e08004cd0324c8803008005cf07a698801c080226300b2e0804a,
  0x8000c5bc7a0c806008343d90000dc80c002d544001c08175f300120c8002052520003404afb800120e4a7400442cb47400180cce823000004804e603d4000240800d03087008801e080002f1aba2c8018080269b000614805803186c000e0801b550016c0800604987c0084080b3ed00b294801218fc68005e0800869002574800893f8ec008208006fb17c4a880020802f6f0010dc801e0310a800ba08005170055b4806c08055d90006ac805e1facd0007e08006a358404c82221da8100074d295d8000c096dc29000010802405c9a8004608003010d70ac803855d144002408007b57b019c801e019988006c01e130002408b3b80006080038f008f848012080095f0066e8805e0807655000b4c801a01df080022080287508778c808a167b50042e8d3a24005894e18c005a08000f1aac310801803e5e0003e03e0d4003a,
  0x801c4b0e0088805a0809a1b00021c802a0b1900007a2dc674007e1d2310020a08c274d000034803a66bc2800020800a7527dbdc800c0e49a4000a03bd7800180818365000948807e3e8e3c0026756e2000460804c8d0078cc801a080394d00f1a080283221100020081e61f0005f080dc08000e902e9c880f8c4e298001e08010b108674c807203df4804ae080035566491480c008077f90002c480300298ec000806107c00d208008db05b05880044d583000020ced04001c0809881003cfc8030080008906c26480480229ec009e08003b30059d8801208093a70007fc802a0801d9f09bb9081fe02173c0004a39d340050972fdc00400389f400202276440016268e600012080007f422304800e179b6000d27ebb0400460d4f10011408001df09d5a883a208015cd00729c81860852b3b00007881b00820761001458803e,
  0x8000f108000fb010af5000e08001c903a4f0805807656000663b76b4035608020b1007a48800685a06c00040803029011dfc802a0800071376a4080080e0e10007208025130fb584806c0800b5700637480b8021f3c002c080246703b2248034be592400020838a4700074080104ff6e0004a8393cc009c0e7a8400fa082bf1500012080a201f6bc010408003f5b6f594835e080022369e8988042080001f25152c8036080dcc70001f880c6080d50d00021c805c22567c019208001b13f470080cc078458000408006233eb6e0800654ef7c00241c3bcc00e60802e19092240801c080085300d7888006081b18100185480660bfe50003c8a9918003c0da340006215cca4002a08018770bc318803408004c7087240805008008ef00f6a0804e0800d21053a34801208001fd1d0de0843008000d3285000811a05bdac005a9b79a80084ca7910011c08006550187a880e8,
  0x801115049aa080061facc4001a04dba0004e1a9dec001e0eee38004608002dd0143dc803c0804f19003d44800c5ddefc000e0801d7b0030b0801e08021d7001d8480460975ded00001880d40810b7d0006e080840800bb70b87c881740800abd937c10804008001e723ef50800602d72c00d80801a1100adac859639b548015c0838f330004708022412b3c0014082021b0004cc80062f0cf8000a725634001e082238b0000a880847b78c0003c080001f08002512bced90012a67e7400180801d7d0401c480140802eb10090d4801605e32000cc080006b080033d0dbf49003e08013570179bc8018dacd8c003c081f9ed00007c80722e5f80006a4c14e4000808001bb00c02c802808025f70009fc802a0801bbf11ecf8805a0315b40060080178d03096c80e003e5240046841ed800540870a9b0000308362479494009a080019101cff880fc0803929000d208014186c580046,
  0x80138b002028801408062ff016e8080161277f400aa18e80000360b2e0400960a02e5300000880240a53e0006a3445a4002a236e98005a080085926a99c801409114a500004c804608004fd012990802a043df400187e44f4000c08001010800283048e05011a080201b00264084ac08009ad15b1f881ea403f74016a0472c0003aa0cd04003e08006ad00497080b2b5e09c003e7d8390007c0805cd1000408803008014b10068b880125b476c000c080059f5577fc801e0808e91002220807a08006fb003524803c0813d2f00182c801801e2cc002ea6c5a8001408006bb4df2008046080efb300090c8026101818001218246401c6120678000e08016af1d033c82a408454c048601bd6800566c2a5c01060801537298a10807a1ce4e4000a2b7ec800240826d530003008002119e3c001c080010100f7ec8038080048b08005b3003cbd003a,
  0x803dcf0058c4803401b6240074bbb764011812d4dc00483274ec00025db9600022521664004a0878b0500005881480233e801e8080010102f9788208111528003803a838005408003550e1e0080720d1f540046226710004e03d11c00200800337013c848024083541300013c81a865978400fc0801445008e1480c630313800500964e8007809f2c80012051784002a1e3c10002e021d14004a84fc20009c04f4780004080a17d003d2080120805e7500f7bc806c0830811000204811c080204d003fc480dc08009eb0b280c80020804193000710800608135d70027c480761b02b801bc08461bf00030080443c8d6806422b45b4006c080033b00bfcc80220800dcd0291d8807e08000890955ec800e996bc0002e6e832c001e08000c501f338803208382810001f48040080900d00243c803c0803ee100372c8012,
  0x8145f9002e60801c0800dd30016f8805a72e82c00e00971d4003c4b3a1c002e0800151bdf420800c0817fa500010886c85d4348005208007edc3a08c802601b898001601dd6c0050042fa40004154b240014a73d4c0060080015b080023300a7bd001608513eb000060800c0800a3d0053888054088da000840808d0d0036d88050539198004808005815e7008800a159f6c002008007d300907c800a077dc00006080009503519c80540800cb332e7c480729a72380038080085141411880b808546850000d8810408004190f4040805a254b540114068854026806b2ec0296082feb7000148812408006fd01062081a0080008322c720803a0802e3300267c80380806fcd00a7cc806c03e0a4001c620304001e5a00f0003008002810f03f08018080c7fd00042080b40e9d48004408001a52a1ed080640801ead180858804809b058001a080010f0aed0c8018,
  0x15c3480024080108504dfa0807e080097107c6d48024080362302754c8044080068500384480a00bde9404ce080b46b0001f8800c08082b1003660800c0467280008021d18000c117b600088080003b08000970e52f1006eaabd2c006a0854805000360800608016af0075e480661d5ea8003e083726100073c80a8080222509b5f480d808068bd0004ac802e50ac90001a08a8dfd00008c808a0802bbd0081c880843beca0005e08739610000fc8018080020914e4948002080037700e510803a029db400b608000ef0d70f080700800a7b2ecdd0801e023e5c02ea080d12d00076082200802f0b003360802a079d9400088a257c003a0bfbf8017c080043f017cf081f204fb04002e024ff0002608c8e4004617d04800021ba444002e340a58000c0800515029580802002b0400028080163910c470809c100004f44dd3880860807a65002944809c0806817007c24802a,
  0x8011fb007b84804a02eb88007c08008ad02d8a080022fecfc00d208012233a7cf880d025a628034e44dbc4000e080010d0f89e08072138d4c0010ad9d840014d4d04c000c0803d3f021674807608000f108001df16fa710078034e00002a2198dc0086080098f010160802208174890000e4801808000c706cd5c800c0960e3500000c820c082249b0003ec800609491000948c33e801a602decc006a080002b4fea9880d42b4f000028080061f92f97080023c197c00402cf004003e080431f0028f0832e108744001a08004c1010d60801208045af03002c800402d71400e4377ae4002604ffa000a004a820003206e36c001e13370000e2080f1150005948062084a7c500003880b2080194904662c801409c76b7000014828e0823dfd0002b080640800e7d1a0988817c07f310006008055e702855080126d460c0016039300000c,
  0x80099b557590806608017d50034e48084d3f60c001c080050900567c800e080161b017578806a1d0b1400c808008e101fcac82a00f908c000a0219f0004e115c7400d408042f100121480100802f05032214806079620c000808043e100494c80480800ce5062dd480400d7b140014078efc0010080af57001c8c80066ca458005408000ef04b9f0823603b2cc036408000ef031f4480029446980012db5ecc0072080774b0008f080060d063c004c773a0c003024a8fc002a08004a30054788014080269b001b50802e08023a7078f3c83b4080008908003470986dd00c008000df01584c800857e81c002e080008b0558608014855608006a080156500ffb4800213a8a0003003c6400064080a301003c78800808023e30a2458800a0803d0d001c4480503943e401c8088f1c001e02982800a808001bb080038b0097590028080033b86d6188050080031d1f988883be,
  0x80bdbb000390800e11fb3c0088080969d00447c82c0080902300273481d225fb60015e080002f0648ec801c2af0cc000c19c6a4004e840bb8001e139614003808db74009c5729bc003608001a351d118805e081c83d00015c8006080353303dce0820406c3d8018cab7d40006e08020e7000cbc80120803aeb00094080160806e15003ffc803e0813bbf001ad8800a080881f008ba4800208007db2e9400803a0c1e3c0008080576d002a1c80460805453013470800e080263f01157c81fc08012fd003bdc81a0080e46d00683c809a083272f0000a8801408004690061c08006080024b08003f101b885000406f54c0032213358004c080010d08001610161d1028e0800065080010111096500d411059c029208000a7080013902ac79002a1fed4400260801e0700198880760802ea50016bc8026aad29000160813c93002544801406881c002808000c72bbc54807a0800fd94312e88096080546d0004fc803a08005990761888044,
  0x80006508000a314feb100800800859047c908016080015b1bac7480260d4a280018086764900005880120801b31001694801c080780700723c803e1658f0004e080157d037c0c800a08002cf007e6080200800ae7009560803615b54c00240800cc7001874804809ab69100001c803c023314000c0805ffb02656c801c01fe0c000808005d500526c803c080016f159cbc802808006f17d09c480440800fb30038b4801848707c02280800dc902707c81c01fc26c0164021344001808042d30011d4801c0691a4008c06908c001c0803d7300a9a482300797ec00a04ed23c009208102290052f0801e08312710005cc801c080b01b00207c804802fb74006e035210004ccb7528002608004cd0164bc806a0806e8100acc881ac95d68000b408016e51e5218801c080016f0212a0802a08019cf0240b480c85bd5f40066080029508004bd00ee11000a0800bb9349fec80147ed76c003c238bd40046,
  0x803ffd000d74800c08145210000b4818803cc5c003c08003351db9348204080153d01310c8018080058101d3fc802e08016af1e67c880ea0816849000174803e23dec800046b7db0003c247fc800240c67b00030b13ed0009e080010f015c5c80fa080597500f1e080c203cc4c006a0828ae30000788486025f5c001a11e1680046080050b0220d480549f46a401fa08016c30033a0800605431c0096080042d4d7b78801808003ad03683880240800593002f308012cbda840082080b629000b288018080013d07dc2880a20800833518b74803808bd85f000014802a081be17001930808805b380000e59a4f4001c0800089158d6c80960800017080006b2bd40100260bb424000608025bd0e870880126e82a400160e923800ea089b7590000248420752ab401d408004e1017e2c83cc080003d04569c8026790a08002408743cf000070804203f1fc00122bee98001c,
  0x4e9c10001627765c030e45b7b80274082bb1d00030080380816f1f0000d0801e0802a8900173c806a0801a03135a80802c41621800720800d55034f7c805201a6a0004402486800e43fd31000580820795000de080060802d49000c84801208003730077d080ce08cbfc0004080eb39000174808c05de74000a29e0200024cc95880014080179f030470802e080044f40488c80603828cc00261089f8002408605fb00008080600dcdc0009a0800bb7005b4480c8248d740018331f84008e039f300126af0c74013225080001c4568918000a08001670307bc8188084e3c00a608093b500ef888440080457f0019d880106eb728002c0834eb50000708052159d5c00681707bc001008026f5001284803e08005d539a9008028080384101533080081dc360001e0802f7501fd9c8028043224004e035538001e,
  0x8009a9216e30805a0800eb1003a7c8024085079b000064806c0862ba300002c800a080242904c9088066076f5c003008fab4002408018430096cc801407b7fc0004731d84004808007db1dd06c8030175c2c00680801faf0073e48064047064007a02342801de031464016a08154d9000968803a3adcc4004e0800419008598800e0802dd304e0ec8004191cf4007a23087000b208055e70008f480320848d9f00003880340800d3d1b40e0804a082c48b000214828608001f7080025f008e81015808179bf0000d0806a0805beb0029f4804408060f5026eb480b80800b3f005ebc80320804eb30085a080060697dc000a883680001408019790235b8803c085f4df000160808415a018006c080012502fc0080281359f0011408d8a51000018804a60cd2400a208019db011d50805e01b56402ba06f08000460802db509e52c8024760e0c001804557c0002184cd80024,
  0xe917c001c8d0f840020023ffc00545d5b9400900810fa3000434800608002e70083c0808209879fd000024816e0800043080005907aca1045008013bb01434080cc08000950e0748805c5c7430003608001f700f7c48034080035b12a2b480140800b93006b448034080080f1a9ae4803e080040737a4708054084a21b000238814208058ab02781c800c0cae3c00420801607007188800e4ead14000605db2000a235701400184bb53c002e080020b338010803e080033b00b5dc80b425d14402800804e850123b481cabaa978008e01d1fc005a028008000208019cf005d8c80967013d800100801e4f0055c8800e0549dc005e0817200066080079d0dc1048032044b1002500819b670008d0801e01eaa400060800a1f336ee880d41d1820001e081c6c700166c8018080065500caf48040080551b01347c80360802fe7025038801a0800977376d5480060801ab908b058803c,
  0x530e44009013517400180800dd301d0dc801a08170e7001fa08004080010109bd188050087fec10000688004121a70001e0800bb913a3ac8066080006d170dd88042049f5c0192591c000080080163d03f700812408090410004f8803c0edcc0042c09f0d800080696c8001e088c1bb0000d4806608002ef019ff08096080014b01b65c8036080172700a7c88030020428004c08011690066c0805c083b42b0000c8800c09a3bc9000010804e5109140004732c840032080135d004b5880040310e0000602589c00748d5554004e080e29d000130807004b69000140800b8d3daba880840964c000342b042800140803ebf0016f080420801aff1a9b54803c9c9244005e080346d07a988803608011f5007d1c801e0805381000e7081e6082a7ff00009c801408b9dc008a577b680066bf57cc001e0715400018af41b0000a081d2fd00036c8038,
  0x800821654dcc80060800e5d00da8080220800851024e94800201cc7800660800d790261dc800a9460680056b279a40004140a0c00066ddb080002080e171000fdc8022080f599003210806210c094024c080042d4a81d4817415df3c001c0804879006aa48012069d50003e08003d1c85ba48022080032978def0804e020e5c007e08d931f0000488020961ce80058a7f7a8004208006d3a10f3480420800b2903ab60800208011c52d1f1c80100a3d6400140bbfdc000a04e90000ba0801675027b7c80420808b0d0007f8806c08e6059000030800e0c2cb40046a0dbf800060c16140024080028133f3b4808cb73634016c7ae7c40002ad87c0022e0886d4f00004c81da59e9f0021c195718021a080006d1aa504800e0adac93000008803c08005e702695080180803dab0004008010080181d00ab6080609a84e0001808001f31daed08006,
  0x1784000064080004f080023b03220900180802d1d02eb1880121c4d84000c08f1fc009e08071db00053080280723c0001a08005cb0061ac801808338f3000094803408006a1009da4800e03633800280889f41000048807e0835ae900018c801a7c206800360813f5500274480d206f8c8018608002d70141648358081bc55000834808a080033b028e78802a31dc4c00026039e000e4080015102b40882ca056534016c0311ac001e080102b0014708020080975b00ccb080340804a57002778801208052b100030c805001e71c00040800565008d9c802608005cf00f830801c083575900007880260cf874009608018fd24934080ac08034970270d880c61c23b4000e37c3c000100800a6f646f2080780800fb31e97b082900d663000240803d7902361880120b5b8c003408191cb000dd48012080046304390880068bb804001a08023030bab0880820806439000a148002076b7005e2,
  0x1f30800020294ac0009a0803e1d051294802a0befc80008080aba7003b1880c0847a38000c059a5000781c0d60002e09001db000024802a08019c7032550800e080227f010aec835a08000650800581037c610016080038b0bb764806c0813373000da480120800283077f88802c0800b9b1f14a0807208084950013ac80963a3150016e01b3ac0012081434b003af0806a08109e700039c818c08047fb00561c81dc08000c10210ac8028166a3400321d639800b808002e700d3c88024040b00004e080052f3fec94800c03bcf4002c08012310069c480182c047c000a080b393000570800c080cd5b000438801e14aa8c0030096299100000c8444080230b002544800e08016d30031e881440800061080016f05f21100842be7d80028050a780044941a70003601c2f4004c08021f5144b04800e0800d034cf93080340893ec50000d8801a11955400c626e6b802dc08005d500aaf08078,
  0x801a890b4db0800608077a7000b9480ba0800509006a50803008045c701b930802a085fa25000264801a0801d990008988030033268000a080dbad0002dc800c080042d4a3d3c804e087f697000060802cb9f188010e080acf700065c82c415cd54050e089507100010880360272ac001a080248500d85880540802b6901c00080c4080bf33001ae880060806ee900936c80201964cc0024126f5c000608279d1000cb8800408010394352708054082227d000738801e2e599c0026268720004602583c002a080142f28c7408014466088001c18b460007a1c907c0028080017b080025904cd0501400bf34400120808c53006a1880340803191002d9080380801f1b01cf6080840801bd701e2f884261ab604037c77a87c0030100bfc0012080111502a210805a080017502dfb4803c0800bf502cc7c800c082dd3f00005480421027f800020247ac004e08005ad0244e880de082920f0001048016,
  0x44bf4001e0801d3f0181c08084d37e18002e5b179c006208027b9042c58807001b9180044080050b2ab590867e38b724001e12b308003a08001fd06294c800e080075101f528804c0805b3d005b50800e08009f70016fc801c08008c30326f480de08007cf0060c08014080d56500047880064d681c00040800ac103eed4803c02a75c004e08004d5011fd0800c080f445000288809c049da0003615909c00da080004f04010080160b2efc0098080017f00e174801208002e3005480802a08020ed0044a480c4096ec4004e0806ae700217880d4c44e600034080035b01ca88802a080ef9500072c8006091578004422aa50003408003055a7788805c01be5004120800071075da481b20804a0f008428809c0369b001b611d9bc001c094b9c0014865f9c00220cdb60001a028924001201dd9800ea08006d9005fec8028dc1994005a,
  0x8002ab17775080920a1b40b00001482aa430de8038c0803e7702e360800a080129703d464803e729170001ed321e400640851cc700014480b45a957c001a080146b0418d08034080010f080033706b6e9003c0e0b5000540576d80054080109d21108080481ea41000d402058800b4025960004208c2bf900001c805a1179280028065418001e08005a709edb480141301ec000c08045f700c274800a08005172ee7088008033db8002e21b4cc002c0801a7b0040fc8022080807700f9c0804e90b334051208182cf000200802445509800ee0800dd504ad9c803008004b108a714806c1da594001e0835c1d0005e8809c0decf0001a08000bf08000f10a74f5008e080010f08001a50154e100c689079c001426f9e40118080ae490044ac803c0800043080058f05184d00a80804d0f000c24807a08000ad024f40802a080014b0130e4800a08000a303358880142ca610005245abfc0008,
  0x805efd00ffa0811208003a110461c80a83294540344019874000a08089cf001cb080c2081c4bf000674801208030d10382e8805203e58c0020278d4c006c0814f5d002474802e44c3100038080015b0801e0800a080043f04f11c80240e8cec00020800293b73a0080460b4b34013285aaf0019208005271cb6b480960800bcf0021c0801803b7f000680800f7f0d7fc080061146a4001c0800d2d00230480c00b3634009208002ef005618818a0800e5d0023c4800e2ddc88003c08006bbc89a5080060803ffd0098a480580800a4906c7748056080151f001178802406b780005a04286c035a0335380024081170003408002c5019758800e4bfe44005804bdbc00022cb5b8033c0800c41014720804801bd10001c0802135003588807ea5795c00060801edd14e1708006123e6400140813919000104802a08000a30f5128806a861d8c0042,
  0x802b970041d880c406f660047a32fab4000e08011fb086530807808071150005e080820a3f9b300000c801803fd1400200274ac005a08053ff0003e88028567a98005a0800a750fcfe480a20820e2b000bd080060800cb3009e9480147f42dc00240800c2f0019048022087c6b7000030800e28f454008a08086b7000280802a080328d00049480c07ed0f4000a080badd0057d8804e0802185044de4803c088fe9f0000fc809e08001df029018819208002ab87631480de0802c9303c818807c08005ad003630811410000532ab83881261a2a1c01a008007e1053b0481c2cc82a80024080018d080030100aa5100f084ba7000520962103000024804e08000e520d4b0808c08006110b7c28804e32a37400040a4aeef00000c802a080267b08fdc080083084700048080016100d82080d008003cb003a80800c080375d000918800651bc4c009058e57c000e081afa5000a6080042e660800121103dc00aa,
  0x82b0db0000dc80721332a0003a52527c006c080432702eb6c8078a772f4002a0801421010470800808002a502d1408078080007f080009d05285100a008014e317f070805c1dc91801840801c190357f081b2a9615c002e3e7c90000807c780004620c3340036c55458011a0503f4000608028df027df8800c08010bb008190801408003b90a9b88804e19927c0054080148d0048ac80d2a5bd2004f208044ab01041480182275b4004c08030550142bc802a1535a0005655118c002e086929f000138800805ea78005203ba0c00740801ebb00e1dc8192080005908000fb0482690114166df000220573cc00240801bef084a5c80380af69c0004c65bd4015003099c00120800de7002bf88026086524003a3a28880036080521f0058bc800294d968001008005f300e2688012080024b16517481b80835b4b000094809ada13900074,
  0x446c401380801d7100e8ec805613e5b0001008008cb00dad080140716c8006a080b9ef003d2c800c08021c1002de4817c08251810002a480ca026eb002e411c8180004103b60002a041514002c08013bb0af5a4803a080116f00504080da035cb400361ed0a000ae0b98b400700802db301bc24800201d660000a08009ad7bdbb480746848d401500805f9901c12c81123a72e00006283eb4002433df7400440b38cc013c341eec00cc27fce40014080bb0900656c802a0804ecd0391e8800a0802a55002f94808408052bb024ffc80241de4dc002c08004fd010154859808045ad01251c8006080460100654080480800a131a97f0800c08049e7028428801a0800043063bb48072bba000002ed86684001e531d08004431fde003ae05c9a4005a08002952cab5080d608002cf09fe048018275ebc00380550c40060,
  0x800b23036240802a084aa5f00005480020802add0307d8800a080033700a9bc80c60800eb1162408800c08000a75fb890800e0801fff09a67c80248a40040004080468d00a91480746f454c003a0e5e180012088758f00003c803654bfb80018059208009229563c016806210400d0080fa210054fc802a080700f009840806e08c074007687d668027c0800e7113f680807e096b34000e2a4148003410ef00003008001bb0fb3a0803c01b22801a0036578002801e4c800080801e2b017b588070047328034408001f308003b30317e100120800137013bbc8010080017f0320ac80622bea28004e08000df5af334808e0800f0b05a060808a08000250866dc808a0801a2f00319880680a716eb000008808408033470528e0805e080021d6142a4801a0820897000130805a08a2ddf00002c801002fb5c002005ec3c00162525d000560511e400f015744401cc,
  0x800bcb06460c804c08029030201fc80e601dfd800d608057a100c29480920804e2b003818821c0801085003020808e306ffc000c03fd74001e082fe150005108026032504001c0c8ba4003c4cc3a4001e0805e2b00025880a4080004308000c50ff2514108080017528d960848a080360701728c80320825d810001b880de2fd1dc001e08023ad0127d0806c05b74800180806403012968803608136b100046c80dc081a35700108c809608010513484c8803808002e701a63880900a208a1000008804608002f92440bc8066080f4090011d0801208653d7000054802a080017b080017f047929001808001cf08003fb0087490054081bc9b000ae080d20800de70d4964805c2335fc00b219b4e0006608046e502be6c8048062b5c00320805b2b000620800a810b1c0008080016100c81480700340a400320806c29014908810ed0a89c03961647700288080085f13efe0801e0849987000374800a500a30001a080f763004e94802e,
  0x800493104ba480a2081e2c900024080fc3a33c802c003f96800182b9858005801ef78008c1d1410005e87cf0c006202d2f0001e080d5970007f4801201a950001e22a07401cc08046f9003f0c809e239b60005208009a90693fc814c123b24017e08225fd00022880540801d21000c0080142f4718000408004e1012210805acc846c004e2a738000660805e0d00066c80244bf62400020ca8c8006678f7fc00f08e684400e40811c170001f4802a080067910fa6082d0080008906610082460812c010002d480221b333000200816c43000410807808004d51a6300801e66adb40028080a8c1000834800c080279b01bec48006080023914abd0800208003ad08004e1009ed50016080077901f560801e08534950000cc801e08002f908006cd0079c9000c022ef0002408002770124f8807209a41c000e08001e700b258804c08a9acb00009080300802aeb03ce708002,
  0x373e000680834e9b000170800408041770009a880120804bdd01b9cc804e080011b014cb88014055e2000280803761003a50805c085d05b000028803c081d3db00122080400800083080009707a0a1001408056f3002458801225f8bc002ec798a8002a0801915210ad4802a0800101016c50800604e954002a084807f0000f0803225c6dc009a08016c300664880328089ac003608000b308003cb01ce9901da0826c7b00016c81e608000c708002f501b3b9005aaec29c001608003470336a880120ecae4007a0801ad70090b0801608007573ec82c802a2e26f002520805b7901725c836808d20c001c097d1c001e0868e3f0000d8800e080a24300023c80341010ac003c514c140008080074f010384804e0805b25000dc0801e080cd3f0042a48018438bb400780800cc700205c801008028d90014dc800c0f6f2400fc06ce7c0072023a90000c026ef8000808009ef004028801008166db000a988042,
  0x5ff1cc035c024f7c00660800511003c408048a2dc1000402fead00014080289705bd0880c43df800004e080085325df94806601afe8003246e8cc009a080007f05c70080020800dbd0036ec800c03419c0028080092b2cdc54809c08001eb08005bf00fe7d0014023f0c03723a4f3001ce08026dd03a0948102080c119000cd0801e03415c003a0800b93004e00806005bbc00036080074f004f8c805c7ce4940246031730004808022a3002900800a08041930007a48018055704002408506d700006c806e0bba48004002deb800140a3f30000629839c002208009eb0ba66080561b1e2c00222c75d000540c7578007e10000e5017c04805a0808911000768800c08038c5022740803c0604c8001808049df015dc880121380fc00f604b0d8001e08046d30047dc81c4080780700035c8280032f6402300bbe2c0022,
  0x80cd09006a1880540803f670348e0809008018eb0122c0808e08004c1188bd4801808000c10166ec815e0807fcf01145880881dcdd80008080801d0007b880e8081b4f10003488170080631d001dc880182d000800460801b730064bc800201adf800780800ac174328880060810ae90006a4803c0819229001d2481a8aa40cc006208001a5080028d01fca10010080ffc7000600805412544800e60803a5b007e4c8046080554f001b0080d274d0840168bdcd1400e40305ac0044786d1c00de08018c7007a808058c336f000d4042fb8003c0806a070022108018072280003c06cc08001e0801e01042884811e2ca6f00032080183b001e6480b4080933b008e1c8064085ae930000b480480278f4012208017f300261881b42c87400006019d7c001408156d700059c8088080e3830005648014080011908001b70ad9e5002203c090017a080298300ce1c80020ea51800540807a1b0008f08016,
  0x1a928001404add0000c08069010002388010080058f557a188032080202d05767c80c409c02d900000c80301203fc017c0bca74015a081474f0004e0802a08088d300021c805408037d5008d3c80500808fe100028c808ac87a900030080c0b30061d0803648c62c001202a7c00010593160000e0800d1f10f42c8066080e789000368810c080038f110ca0824e01a2cc00a60800fa70026288222090bb71000024800e08109030021f880a629c2740018a0bda4006e08005ad004480802a080018d08005cf01174d0096080014b4d3f00808a0b347400480800779017584802a08000bf24596880347b0d200042080015d0d578c806847d44c004e0a97500190052ef0009e04faec00ca085bc000249b3fb8000c15ebe00002020d440034082ddaf000054818c085485900003c830e0800709002cc080e808005cf0ca2f080180803f3702f040805008062db0002e0800c,
  0x628d28001202270400320801127000f50809a019e6c00d808005d535613c80da080401b02ce28800c080005904196080e40800dbd003da880880332b8002427498000840b22d800ba061b3c00ea081db25000210805aa22b4400382c63b4001062e23c0050a566f4003c0794e4007e08001d37b7e3882d058658801ce08010394a55348124ab885c003868700400dca55f6400200802501007b04801608004b100fcc08024232a58002c08000970fb9e0809008006a302410080240751b8003c080020b08003b300c8c10004080cb590001c880b403213001d6a6b394007e05ffa800ae080067f029e0c805e0820ed3000150800c0ad62800122b4424000822f5740058080010d0f5f34807e047d1800aa03818c007c080ca7f005b8c8006080028d1f0140804e0802af1025c14840401c69c0142080065b1617d88030,
  0x805a770006b4805607f6a80004080041b053a008042080163d000e04801e08006170b4240800e0800eb104d78c81502c7e6c0114080092300314c8004da2494000605e3f8008408260ef0000c081b808004a90b6c5082aa08001c10af86c8026080611300373080160d9a34003808024d900521c800a0802335009d80809001ce60004206cffc0012067b7800540364b0001403c4b8015a0801ad5004224818c0800107080033704ac350056080356f046190801636e4240038374554002e026e98008c080cc1d006e208076080007f080020b023ea500120819ba3000a508084080706300031880740803455006560802a1e4eac005e1d39d0010408009430514b88078080655f01e8088310197d18002c080136d03c8e0801c0808105001e7880027d999c001608001a3024828803808003f501592881ec112c70037608092210001bc80140800e8f00ac54800a0804fa502d19880140817317001ee08004,
  0xa15f000b4365648016c31fd1001640805e0d001f2881260801f4001003f51c002a080549d0017e8800208efac700001c801c080198121e88c801402f15c00940800827005f7c8020b3967400400537fc00b00851c290000dc804008014d50015fc80542d672c00841c2564008c59c144005408003df4f1a4484a408d53cd00003480100821e7500006c800c0800c1116bda4806e488c3000040833c710000488008080115f0108088084035f9003600800f07002050806008015c11247f080820806929007af480541cc92c007a0819507002530805808129610000c08036b7caec00a8023e74002a11abd000127a934c0032080062b633a5880040800cb9005ca0804e081e46100009c80b40802287001434812808001a300e8cc80160803ebf004ce0803209419c002a0533f8002a02c2e4002e48fbe800083ba968008e39fabc006c,
  0x19509400428ee9080042228544006608000d30176c8801607b7bc0006c3a14000020400cc00120fe1c8002801e258000c0daa90000608002e700624c808c080d1b100563c802803f72c001868f61c008a0225d8003c41028000a44e84f801e4080052f006e7080d8080394d0009c081a0080004904b28080b2037b9c008c0a5bfc0250080236304644c831817c274001a49f90000040373380002080d3c90002fc809604dc080006083914001808cf26900004c802e0801091001b30802608007c901bee48018080014b080052f022cdd0010080093519d0c48020052f1c0076080d65d0049f880484e3a6800080800829001d48804c08011470d76d08068139360000c080139d0058e88070101d4800d408012b50046c0801c0805bfd000378800208025f9000f1c80905aea94010e1b98f800de26906c004e,
  0x11f4d40144080a3fd00a39c80de0800aa929d2e080041b61c8001a08043070007e4800c08076c30031f480780869949000044802e04c740006e085a55300005c80041127dc001e08022ed015a20802a086ccc100006c80960837fa30002a080725be9e4000e08008db0140e080ac08008e1004de8801408031d50930a080600b0ae00022080df010001748056080138b00451081740804f670018e880a001f638036c08001b71a7c90832c0803acd00048880f47fb990001a15109400122e44f800240a5ad00004080134f046008801e081b817001b548066063d80016808000bf01d010801408053ab00a20880280825807000078800e0c69d27000004801008017cb009ccc800808009890735f480040ac11c000809b62c00f008001370ed79c801279753000040b4d68001e23e62c009808a6f5100001c812a06f04802e408002e708004cf007ac1044808053ff0006f0800e06ad5c0024,
  0x80a229002a34804608000d30135f080560804d4100f01480840801471019d2480300801edd001054802a08041ab012a58823263e07c0050080018d0169e484e6080006702c1f880220631ec0020753c640018095b940016039cd8002a080100f06798c80300803feb001dc4801208004bd058c2080540806ff1000c78800c080024b14f9a0804e081fc6300008482ea080003d08003cb0ee51100a2169e640018ca6574002e08000530f90608072a5834c00180822ce700075c80020875e2d000028801e080363b01f75c80280800167040efc80620803a510006f880400b9e08002a0800c4100348c8038028b040022a109d00026025dd40034080f2bd0001148054080120d0018fc808c7449040064087182b0000cc811a08000df080011505a3c1003005b9e00020038360000408020e7085038809209d684002208000b308006c501c3b1001e0806d31001b3c8314081f3fd00007482c20802c4102f2c8805c080025900aaf08036,
  0x4c11c001206da70003e55d78c001208006f10d13f08022022e9c00d20802cb705d5b881ac113b900036029e6c003a0800463003d5080260811b6f000ab4801c0801d9f01bbdc801808002e3006abc80d404e58c004c58904400b40825e010000b48116093d8800043ef220003245d964000c081b2d500025c801e299ea8001e080075101caa4801e0825a65000790804207bb24007cb310fc0036a1f9580056086d6cf00002c813c68e3a400262fb2e80024082695f00013080be7ebe5c0194065efc04d83ab8ac0018127d64004e0812f91000690800c080006753ea88800201b44c00060803571000938801c07bd500036080024b09b724800218d4200042080139100d714800a08002950aaa78808c01d0b00030080ce210002508016080032b687edc80140802a8301b8b481a22c4f78005009090c1000058807e,
  0x8004bd00b0e88024b229300056adc7f4006c191bac000aa273680060496008000c0800e1d007260805008000472bca00802808001d3cd8b1080660217d4003e08264800182f5e2800642a0db000240801025011868807e0231cc0002711368012a478f740246080357b000af881ec2c8c50027608497150000548018025374002a08005c9010e0080201e8cc0001c080045d8d21d88002080433900436480480802a2f0523948022080595d000db08020081977700023080124a60a400245c53340030200b6c0024d2a574005203d608002006807801a208004fd00e22c800808020b11655548006080e23d0004a8801cb9e860007e0808e690008f481dc080317f0022b481b6072a4000120800a9f3b900c802a080164506d6d8808208129e300045c806208002bd0098808058ca01d0025a6b4be401ae0806b270029408096,
  0x64c674006898390c000a8e2e40001a1597cc00640d239c006e08009f77503088016c2379c00c208900a9000058806a08023bf046cbc80440b9d7bd000004805455f2d4003408046010013bc808608006df06e240804c0800251017b6880a40264a0014a080016112b9a48336082f1b50000a0819c080092b22c5d880120800dbd63f90c802a1139d00096080008308aa8c800c080096b3bc3ac814a082150f0001c880a40e63500004043f98001409e96000780802113037b70807e08060230017e4800a0800083088aa080c0080038b4f57e08002c5f63c0012096c08004629a84c000c081c50b00024c809e0800065093b4881b0080152900206882e247b684000440d31c001e0203100018798cc0001e0b370c00500802903001e5c800405ce8c002449937400ba0b1060003845c9500030037b5000220801223004674805a,
  0x81f675001014801e0b602800020802ff9039134803a08005cf014850801a0801727000f4c80b4081c34300019c807e08005f3168848801c08002510dac40802a0c6da40044271124002808003550571bc802a08003b90765c0806e5a4c7c01922c98c005d008002d70092e08012023d04008808007090030cc801e080553d0009f080061bb19c003e0801b7301241881fe08006071eec2480100802fb3004b0c800c08005b313464c800e56c3780064080061f00bdf0806c124e480044081000f004b50800403e8980054080077901a58080364ac28c000c74517c005434419c0006080002b080011b06c799000608006df77b08c80141094240096ca0dc800ca08005d500bd6c8134080032909624480ea38d388025c08008e10025e0802008239110000a08076080049366a55480d4656224000a080881f0021488054502bf0008c0800c31018398814a2ca11c00180568940028,
  0x231c80010080028d94f9f8804808fb9800d4211b80001e081036d0037c481f008024d7000b0481c2080029302346081b80863ef900005080760a5486100000c824008052c900270c803808005654dabd48072025c90004608021e50241148012080358f0006008044080222b0023c88022130f1400ae08001a3076518801a08051250025f4800a08003ad0071108086d4edbc00420802029000e0080181d22b0002a0803e4100062c803c51357401180802d4d00954c803e0926c800063590d4020a0800e35002a5882c40802c9f0008b080420f836c00d6080122b0019808006080074b00f0fc80240801f7b13158c803c08013f90053ac800c0806b93012f6c804e080003d080006bc5c10100140800943003958807c64d2e0006c0834c2b00004881169e5a84012608004eb04b970810208003b300745c80a00800133080f6480b40860b470000fc803008100c1001a7c800c08062ff0125f48024080a0b500042c809224ac00005e,
  0x821eb9000780810e5f3c640090100009507a1e4806202e78000129291a4005a3e48d8003c081c9d90014f0805e1a265c00120804dfb000570800214f3e400106c779400362f31c0004409a0e8001c0800515164400801e082090b00030c80140801d21003a34804609957000e008006fb01ee9082080801529001140804e7275e400380801f5102cb6c84fc08003fd1be1fc80a408d3ac004070d4e40020081ebf500010c801c01fc14003223b178009417d9f000e6781edc00c0080cfd1001084802a725a700004b5b678001a06a664002e0802fc300070880300f2b68001e080003d080007f1b2b45001a039518014a023b6c0004202374001e234270003680313c0026092c1d9000028800a08001f30c6cb4800208060650011c0804c08034ff018468802c080da290001708076080a7b9002ae4806c2f44ec001a,
  0x80184d1cf61480385668e400880806713010f5c801e08412af000090801e0826e3d00009c80060805d65006108804a0235cc001014b20c007276a6d0003608016330388d4800c080091d18a0ec80020f7358006a04629c007e08020510013f8810e08012fd000ccc811c080121f09e5f480f6026338003a02412c05b2080594b0003c08018082183f000090809e1ac8b4001e024508000c08000c7b2e400803c10001eb02060880a00229f8001e08013f303e91c80060800869001e00800c4de72800621968ec004608001d34fa9e8802c2a0a40001803ac700004302dd8008c0804613002d708024080014b0393e8800a1a6424002a0808ab3006540807a36e89402a60800067080044905500100827773240020087ab4500014c800a54b538001a0b288c00340800455004614802a08025930010f88024080005908b1708014201968047819ae68006c,
  0xceeddc001a080074502e2b8802e080467f00528c80d80800cb5001a04805a08022630560b880f2080748d00945483fa04e66000780800ce5014cd080c808005cb9ccca0801c026ec80014080016106358080280554700200080043f087d708108080091d1020e0800608094630008d480280800dcd0f42548018030e7c003c04b1ec006008002872707a4803e0803a8703e32080a0145da00056789b44009c09b66c001c080103900453c8066082a4d30001c880240801105032eb0802a02fa840014059774001608009ad3e04d8801a080098f0067fc805e100bd8003c156a2000cc0f1128026608000a708000df0758e505529c44f800220802a83009384802c34886c00120801a4d0011a8802208001f3041f7c800e50ba080024080004708000f132b6f10040080009701a850801408012df0038f88028659ec8012e418034004e08000a317590080400804297006a80803808009eb0026308022,
  0x80026b15a14081b80800829004fd080cc13b09800060802fa500390480220800ad90943c880a4080028708002e301ade102b008000d3064140824806d0d00006080051700634c8016080856d0011e8805a5c25cc000833584c000a0800d3f0036608050062480017e080403f028e0c81040805f35011d9480100800d2d5e3b54800c0d3554008a08019a913c350801e0c2cdc000208004a32c9390801e0802c35044e6c800c08045c70056ec80a6080886100999080480801d23000b4081162664c401787e6d7404ac982c7c001e0802d430007308028080031d024cc0805c07fa4800060c3a84000a1593a8003808041b7044668802e01ec6c00d4080489700c07c8076123a68015e5b886c004805662c0010524544004a08490ab00027880160816997000594801889d20400140825921000224807e08394850005d880280619380014630250000a110e7400a8,
  0x1a9be801ea080084100b01c80181054a4006c0805c7d004434802008001df00a42c800c0861ddb0000d4801c267234002a18cfa8002408004cd02229080a4080909b004aa880b4080017b15b98080220800d210080c481bc08cf7c00a2145f8000061b61ec00200800b0302287c801208016190d5e308004080003b080022d118ff90038080178d000c08801c47b4a0002a0e112c00b42320bc0032157840001808000ad1b9410807e0b37f404c209356670000108072080e1430001e4801c08011453e83d480261075580036d8bbe400120800b1587a43880400809cf1004158805a080298f00333c8146080010d030fe882dc080374f000520801019fe0000380800aa90031d0801001aa90003c09760800c602154c0054080d195000504804e0807381000348813a0802e570b126c801c080a47500183c80245566a40002080025100b3b0801e0353cc005208085d30119d08048,
  0x84cec00ae080121f2599e880360800463005bc4800450acb4007a417050001c0738a8000c08018070020408152083b40100047c80b26b28a8000838dec801a4080013308001f701a6e1000608e979700002c80060228f800340800dcd02e3e08006127c2c007208006d900837080a2b5ef0c0096080010102280080ae31263c00ea83691000f2021e5c009005de14023e3b80b0015c0233e8004e080380b0032ac80323b9108000601be840024080020b07f3dc800a082c3e30008708020021310003c0729b8003a2f286c001e01cea8009667c17c004e0800a3150b20080d495c7e800362befc4005e02ead0005460aa880014080003b085be080d802bd3000ca08007090be17c8002061bc8016604d01c00b6039ce000524e047400380800bdd43f4548030080f0350000f4841a,
  0x8019cf00537480fa080061f12baa8806608007c300503480740800527075634803013a3fc00f408197b100057c816a0802db3024c8880dc08002dd00edc0808c08010f1000db8831c080084100d11080c808000610800107033221002a0934b9d00001c8084081c1ad000194805e0801cc9075bb88024019f80005a099571b00000c80442131ac003008000b309257c8046043878000c080041b10b24080800800191080063d00ab410016030dec0006080007f080012503e749009203118400060453580192094f48900001c811e08021b313582882300801c45001648802467a51002b80810999000fa0821008023dd0205c08022024c9c000c77c28c00141a3da400780628c400101cb9fc005a080045501f8d8802a16437c004421d004001c0808ad7001cbc8036080024146ef18806c02e860001817715000141df548002e08164390029f480120806113000e28806608216f700030c821e08001fd284b4081b6,
  0x20ca400601190a402dc0800e9b0a320484b60800751473bc0803c07f26800f61417240006080059506ae50803408026690031f8800c080005349ef9080ae0da2a4002a08001750178e0802a0807b7700167480069ee8c00020034a800016080193100c20480080612ec00460800a9330856880020800cb306ffd480164506d800306a5438001208020ff04b7448054080e1b5004f448162080229f04c3f8801a08003e5499d5480060802a65004bc8801c01afa00002047af4004e08003971ee98080dc042dc8002a08009a9005b2c84da0800d8b00c54082880841c750000f0800208073c900073c801608018771a9880800808d490003008001672ff3f0809a0807e910018cc801a080059300eee8801e12acdc0094080006b0df2548014143cd4005402fd94002408019490043b4808208122e7002298802c08000b50213d080780800095a0bca080340801d7d003a38806c045d200032,
  0x802ed308fd088106080327b01f0d4819a086a08009a01fb9c002a08088ed001a40800280480c002e01c92000143246f8004008001a300e2f8806e0d616c000c02d43400101cb81c00320f53c000be51a5cc00200bb56f700000480c67150e800d0555eb8003c080011508001191d8aa10014080f8050000e881da789bd400100a296c005409b79a500000c806603ecd0000e08008ad00686c80e808000d3040074800e08013570015c880400802d1f01063885c0028438006c08ddba5000010802208006cd5d0594803208010a3004bb8801c02805000d4c40e68006608000e911917480043dcf8c00662f6868001e0821e8900030c803608001b75048408078080183b001cb08044038258002a08bc8400040801fff02eb54806e8a9fb0004608004cd023afc80061afcb8000608004a900837c806c08003a100663c801e08008e9013278801a,
  0x1f09d00004c98b0800660801c7307905c8182b44c18026212adf4000c08060df001aac80f6080024b011130802c10ce28007603404400ae28341000720800241028224801e08001b7310710820428f248006e086844700004480d2080fc79001318800608001a508002ef013115003601abf0001e08056ff0192ec80d00e832c002a4be220001208004a303af1480308f316c00680803d97006164800608069e30005008048965fb000640713e8025a0803ee102665c8118083572b000054800e6dc4d80004248520006e5c0b4c0042083f84b000040800409eaa800609b72580156080024b04fc2c802696e98000180800a93001bb0804808000c50182c082085c23b00074080052903ac288034130e600026289e5c00be0800a570043f8819201f8cc026a1cfb6000329cbb340066277af0004202165c0072,
  0x801591004f1c808a460690005a58a6740012050b58002eb875740056089aa7d000050801208027af007e748052080012504b07880080800833001be8801e75c43c0204080010702a0d4806a080a00d005460803c038ec80078070698000c08008bd0feee083e40800355388f9881da5c6a6c000803f82c005a08019fd0253a0801e080285105ca1c80960801c9900b8d8803c08001df019000802805feb0008639e8ac001208000b5115280802817c7f0005c1c64a800180800935069db8802a06322c01620800d1f002ef080d0021c900008031d80005a08001195b18b4805e13b930000e080187100e0fc80480d53a4000c088049b00001c804c0540e400240c539400067337a0000e16874c012601c85801da07a3a40046080033b187c3880ce72a364000c959cb4004006141c001a8d35b00030,
  0x97300f00001480a209cb90000a0801693001794804eb2278000263c93d4007e12cc98007e0800abd07e3c4838e08000590800151027f6101b60891189000024838a08100970006608014080045d45e3d880122624b400600803a2b00047c80040f249c00600800419046b24800204eb380028080128f013308801e08005995883248080088d6cd00005c8028080069db0c70c8072030be8001a080012508001670291c500180fff1c003408057a900087c802604ac5000303883300048080017f0bf300800617989c0090077bac02aa08024bb02778081f272ba240002080510b001fe880240800071021070802208001cd0259d483f215ae98021a049d340008080044f029734803a080062fbfe1708050da063000160fe574002c0808c1700c28480100800025080088307c95d0018213ef400127033680056031abc0016080055d37f5008014202088001e0802bcd0053fc800c,
  0x81bd45000be0800a087df2f00012c804e1adff000e677f97406600c1994003038975c001008056b10002ac8018080282100414c80020299500028080210d0a19a080300801e49000e40804a0233e400a008018c70b091c80120a1bf80014082664b0000a08052616a040042080116924f828800c08004bd1afd60804801e270009808842c50000208028080078b0050708012080548f00431480060802285002820800c0804a8100778880322ef9640028085093500021c80863b4ab8001c0842c410001b0802a08001b10ee2fc8050080048b008fb4805401fda400e8080062f4648bc84c80800427096c848032080094318d390817a08088f3010d2c8274032ab4000c08129e5000204802a0800c83046e48802c080e0710033108028085ffc50000c0800608012d100933c801201c3b0003c08035710183788032180000b4d831c80ca0850f1b00006080240801fe10524b88014640e10000a0800e2700c5948014,
  0x800cb5002f38805421eae000e8c659d0002a01ffbc00c8c313e4000a08003d1031488801a0800c9100356c801e35ce280034986340000808001f314abb0807208060d900052c802412af6c00049fe1cc003035eb84002608061790003b081a808000e3162a8080740800bf52f75f880c00800c731c608880180805e2b028df88030032f980010020ec8006808040a3019108812a080007f08003fd04365d02f001a88402c8052884001808040b10005348066080009502cad8801408000a3036290800c08009ef190378801cba43200036082e39900069c8006080009d5afca8806c0825fe5000150800e08307df00032c803a0800101043f8080261d445400821332f0002008000e9080044300f231014a01ba6c000a031998004808030df007a8880060a778400380c61e4007e4649c0001e41b8740066645e68003001d038001c478da00020,
  0x5a8980028080e681003e5880de08128dd0020c480021aead8001c04dd90047c0221c800280815dbd000bb8800e0cc60400460832621000180803208017f501c514809a0d3ea80024431220003608cebc002c080061701f4d48048080a5610016ac802801bb4c02483eee1c016ea5a5100012080139301c1fc824008000c10cc0a4800622a9e0000a09273c001a139598002808005ad0029b8800e2fa4fc0024081012d00139c801c0802a6b0005348024080009708001334f866d0056029608003408001cd08001eb02a2d10012022fec003c2dce04005a8fca00003647a1ec0060080903100495c80b4045894002a01d0b800b008e8b6700006881ba08043f903f69c835a04b1b00258068d60000e085bf1b0000c480125504600022092feb900000c804e6b604000260800fd300b0a4801e080afcf0004888004da2e900014,
  0x7407f00050080001f0a7cf0806401fb18001e384324000e0800fa125e790807e0e864c01da08009855bb6a083e40800c6d2be188806c212b000012080878f0003ac818002961401020325b8025e0c3c283000004802e08040db009fc080300df6e0001e03c7d40008080139d00751c80520800e2700123080120d1484001e08015bb156990800e78a31c004609ce69100001880080800dd50016d8803a0806811022e84801e080111501baf880120800139080019906357d000c0800f470010a4801245fe88007e080015d00c4448078080102b02bf2c807402632c02c8029e44000c9ebdf4001e0a1cd00036080082312a29c80600800a9300ca5c80740801f390f1b4480fa08001cd189f48802c08039250006b0802808001011efa208072dac19c032008b8f8100005c807239f1b800160803dc1019344806208012bf001688802e08021af0011f480320801ff3008fc8800408003cb5638208134,
  0x82113700029480440800e7d01d15c80040801e0b0b62148066143a0000308612a00026080696b000adc817e8af348005608bf7c014a080037703d6e88042080112d185f2c804e08009430030f8801608044d70200c4801801a84400c044e83c0012083d59b0000a8804a080673700061480f67802d8004c0f56a00042700b0c00c813112c000a08018fd001d888018b041080006722a540012072eb800320851c2b00036482f402e114050e38d390003c09dbd800180800151193c08800cb8d370009602cba400c2089017900008080480800da30a4bf0801e5196f4001608017bf001e4880501532d8003423aa800060080047f01f2c080aa0806c2b0180c480120800397046bf88024080048100b600805e024a8c01441a79fc007e08001cd9a14c0801e08009fd00b4cc802a0800119019d70803c0800607cd7f58801e0806f9b00a80c8036,
  0x1c5f4000a061ba80038080949f003358802873f818002c0800283031a3080b208413bf0000b4803208001f76e87c8801601a64c008a0804e3d002d788030081b4ff0003d880500ac868000c04cbd0003a08000ef0b559c80360800233036ff080780b04c00300080181d015cc0801408000490635d881f80800ad9002a8880125e702400d208003550fa4e081020810661000b2c80340801ddb0055ec8002081624f000670800a080913d00078c806803711400700805ebb0042548030080824f00144c8084080098f00533480368282b8001843fe4800680e4f080070080009d2d00d880260859f400a80808d0d0002bc816c092c64010e08980800aa08143210007ac802208004bd004770802c08354050006c8800604756c00161e744000020800a638ce654843e080033d08003fd01c94101120800449186264800c02a21c00c208002bd09bc008018022750002a7e6b9c0010,
  0x9b25980070068ce800360f261c000e08ccb00070378510003602370c002a03ae3002762352e400020807e61002d8080460b882400440800de57905f48094080162501a9f4801a549c70007c08056710010388060080351707597883d80800bcb036e288002087765d00006480a201f3a000580800d55003cf080020848da90003ec8030081bc9b001edc809a080b4130001c880e04823d800ba1c2b0c0060518894002205d420020c03566800040806f8f000240806001ce00000604e7d4002408004bd0177b4801458797400542269e4005a084319b0000e880040254a0001e82c7ac0024080040f09b5ec8008080109d02384c81849d533c024e0801e25001e28809a05e44c00680a8cec018a080028112f2d082180800ed500ade08024081458d0038488024b474900040087b1f700003080c80a24000012,
  0x802351000d0c8058080138b002d6c806e0800b1500f880801e260114000c2be04400662e98a000100803161001d408074080aefd002e7887c0080183b00e4d8804a02197400060801241041d28800a02e52400fc08012fd012714800221de98001208045110017fc802a0803e65012c7080284d35e000480d36b00132080010d00f4ec802a0800db707c638801a38728400180800f1731b7ac800608000b501a5a88004bb43a001020800d7905283c801208090c5001b1880244af2b0001e61c644000e088a899000068807c080019100b8e080a80815797000e10809e081c441000524803c08012bf09d784823e02e560001eb81f340188080fa5b00052c8574081f8a300065480080990dc0072081c38002e08098830017dc809886aed40004080292100e79c800e266558000c9148d0001e080026500d7b48018080017f02dfc4800608006f1125098800a080067f50f67c80b6,
  0x8103e1001de8805c06e7e000c42b3248000208001330de3ac80660808eaf000bf88018082bb590001888036080358f00056c801c08779ad0000b4805a0800c9166e04080020e822c002a087698004613af6400600820b69000c6c807208005296290e8802619f1b400d20800347008e488370080056500757885a008000590800337067d290012080cc8b002bd480441e29fc002235abb8000c664ce000540800d212e9248800e0489140010081b67700093c800e08040f900e86080060802a5f00325480464277b800140800101a6eb20800a0800a991a073c80180821e9300009c801e08001b105eda08038d823b0007208009c700254c802e08014a1002250801e028a4c000c08000e3097f2c80020243f8000608004b100d01c80660800053080068502af81003c08002ef6409d8802a0800905013e74800c2a971c0096080139d1ea93080108016f000f20803a79003344800c01f04c0022081a5610005108002,
  0x91d80001e0527e40090370184002405a68c0006068ab000664daa9c0094081937900120c813e08cb5a500006082d208017d50073b483b40b2fc4000a0803b81008640802c081021300041880a60e92d400fe070e20007e08043ed00121c801e43cc480034080006708ca00803e080033500a6c4801208006a18a1e20804008019cf0046e080122438f400260800449109eb08028042ea0006e08000bf08001250aaf8d0012161aa000048950c8000c08453950003008024080085f003d688066056904006e0c84d001660806ff100102c822e080091d00a63885c40800aa900d6e0801402f7980060086ff85000118804808171410001e880120c808c007c0804b770226a480081dab9c0006030df0005e08000ef0b675480420806dc3000ab0802a08d0ea100003c800e0827f7100020080180800871006a30800c080035925b4a8803602f35c002464a17c0016,
  0x1d64c001870a37c003602b8000024040428001e01debc00660800089034350812e07e22402320800067062310808c08006530056d88004080ba53002eb080140a1181d00000880701fbaf800143093a0007808001f707a8f080ea0801bc500316480540c36dc00520800035080017f09afb1008605ff240378bc2084001667ee280038080bb4b0003e8804e064f9c000a0802875005328806008002ab014388805a5141340012080fda9000ed08042080085d0144e4802044dff40094080274d01afc4806e08004251eb218801601ce6c0062082956100015882323d95b40108081548b0003cc803008002a508005bf0090e500120564000030080245f007fe0801e043dc40048080018500ee5c804e5f48b80002060eb4003007d56c004008001a5080034700bf95004e080003504990880140776f0003640d9fc000a0218700008080027700700080c0,
  0x649a3401d4086870b0000b480180825e11000204809e08040610004e880660b1e6c000a31eac80024026f70002a15636c0012421b4800d41ee950000c0fadf8001e08088190002248028795d8c0026080007102ac40803010946000280800c7332055080321c18e4004e5a2e3001080800af1062b0081ae08111df00135c801e1c94580044553160005a09a805500001482581335bc0516082924b0002b0800c044c9800040802c17018e108006085f0b7000144804a3e329000167f49dc00180c8c7c0006080005337c5a8803c08004930abf9080780800095080010704b3c1001208000f108001eb02aa2d003e0f1360002a087d59700005c800a25fc680020866198000a34bd74001a08082f9000230803a083ecd70001ec805c4883fc026e03c5880152103574000a0811b13000690802c08018e5011908808208067ab00153c803c,
  0x802aeb00c3608422d64f6c00d212ace8001c080003b08000710a4c41003e08099af000a7c804615a0080020081c09f00162880420801ad500a3fc8058080010f080023301905d0018080480b00264c803803ddfc002a0800d3f26917080224cc89c006c0802ec100a314800608022a300d3c880320682fc007e01a6d8006408031ff07d880804e08006cd0071f4804887306c00082d93d4024c5bee9c017e080f7bb0005108020887b300036bec66c0022a98540001a03d54c0082056c28001a1ba03401a20800071080060d04d611037a1c6b94009601e95000820803b110013d48020080020914dab4805e0322b0000608000e3080017504c615003229f0800006080051109059c8028056d9c0002080b5bb0021e0801c08000893facc880f0160698002a08053630033e4803e08010a501815880100a93f8004a5f904400720548e000e808073ab00cf308462,
  0x8001014fb944805a0801e6d0061408060080b9cb005680801008010850575a08078080007f080035b049951001e1010c4001e08009a3005e9880081cbea8003a080009d08001c904e715000e0cd2c80088080004707ca88807a05660c0066082411f0009088058330fd80012378da4007801eb04000c080123702151c80420800647077bf8805008010bb03c338807c60baf000920801d3f05eaa480781ddd6c01781792d40152085381f00003880ba080843b013fac83600802b3d07f4e480300514dc001c07c4dc006e107740000a024ef40014080051500e53c80e8100003508000a30c597d00c808000e90c89ec8016924a68006249e13400900802069000c4c806a782940001804d1f0008a4e482400420817dfd002958803e08016a902f83c80760810409005bb0800c080d06900025881887117e800060871c9900007c80cca0fda400483a1464010c0800241ab744c80de,
  0x2015001bcafa5a800062713b4005e0800ef907fb90800e080180701c98480600804e5f03e3d480280801093000ffc8032081843f001d0080360801b55006b8c80160c87d800180805c7d0015488032081f5e3000214802e029da80030080bd0d000978800639b3ac00c008070a500182480020800e27006238800a0800a6714e0a480c6088c719000078802c02a070004c3ca0c801040800d0109713080dc0800653b41ba8828407327000e408001b70535b8847a99b60c0028080072748de0c8002080028d32b9a08022080217d0060e4802401a964004ab64800000aaa756400081cc3cc002e07518000240800527065088808c274d600010080074f256200801408000e30656a8808e08004c10076748048080642b004ecc801e0d9b9000c6081565b0004a48044080ae9d00256c80520c5dd8000823f0c805d035030800460800407112fd482640889cc300003c8020,
  0x98338000b80801849000f30804a03469c01e048a3f4056e08019a9001e6080300804fa500528080540800a93a06a58801ebbaeec006801dfbc0004080235903a824803008025930205bc801208000ef80b14080022e6b5c003a0800269489ee8801a5232d4009c0801a3f039404808208002d7171a3880a808007550d9398801a082830f0006bc800a01fbc0002c0d37d8007208044d70133b481c801ba0400ba117580024008014cb08a700832e080b9630018848042029d60001e080384b00ca4480320801529002080802a05e744003c0917d4009c01cc4c000403db9c002008022a3009f1c800406e4fc001a0800e95006a28803ad3a06400bc080baa30011bc80be08036230048308014b478c800360805341029c4480283e8fec003c0801b310049148036625f08002408000e3080011b17448100540e935800cc0803be30117c080260800fa10078648612,
  0x803f5f0387908098080110500410080dc546d9804fe080dd89003b04801463e95c001003360c011c79d84c0064492d8c00ec03ba1c004e080a88f000650800a813b7c003e08008710119008006080a1ad0001f4813692a2e800269227a4006a033168005620f4f4007c08046df006f0c80080922cdb000044804608003df222f788030080098fa5afc880f8082678001608002235819ac800e08007ed0487d0805e08022e10201cc8038081fed10000bc80ea2ae29006540babc80010119ad8005408004a3018660805c076d68001c091e6ab000030803823c8c0001008022b70ff1e08048080022d00993080d408003d7005138800a05d15c00060800ab540acb8803e07bcc4007605172000320697e40072068d98007608021d701ed7480c808001d3008b7c807e080422f000a60802e0ec3ac003671c238001e086bcb300005480ce,
  0x82815700006c804208038b70016f8802c08039290233e0801c09b2f9500001880500a352bf000008800603650c002a08031ed00165880460800dbd0021fc800c08002a108002e301d28d007e08006ad007638815e0817a370010b4803c0be52c004608000ef080030102a859000c0800e9b0112b0804808019930845a0806e512dac0028025e3c003c01a364004e49c6e0000e65df7c006408ad38f0000248012080085105bb48862c080010d14060080060a5cc40010080949f00018c8030080143b004014805c324a0c0028021fcc00144728ec00460b6cb800ea08023d500359480f61785a80122080388f037694802e080037302d258803202734400645ec02c00500802f45006a04802a1fdfa8009c1bf2000006470ec4003c02e36c0172448c6800122137ec00ba080030501a10080324f5d24002a052be80040081714f0001088012193d3400ba,
  0x1a2cec00140af4cc001e02b3d8000c07faf0004e080142f002984812408020e3080dfc8024040bb400365074c80044080016f01d57080d056a810079201c4ac00324b84280004080040f04824081501a20e000729723b400440800115bc1664800a0800fb50439e0800e080128f00160c80240800139bf264c803660deb000543ec7f8000c0fc490002808032cf029040803c08010930117d8804e14fcc400a23a58b800140801a1101f0408016080245f00395480127ca5b0001e04ca7c0020633fdc00e408007ed25795c80180826fb90001fc80586a76f4001402ad24026a0801b2301531084f00803fcd059730801a0800a31037c1c80825e3008003e03b3d400ee0556e000902e584000740273f8001c080252700a0e0802a080090501a70c804a078508006c03fb200028087390002a,
  0x81036300446c80b20802fb306cc78808a08053f3000864805c606cec000470e65400c2b925e00028069210007e01abd400b018ac0400902e58fc000a0802a8306a0808044080dd6f007718803408007e103bf7080f85043e0048a10b63c0102080f0a3005b98811416c3200002080114700143c80540e189c001e08044c9004348803c080103900130080180836dab0006b08016081ac29000654801208001bb00dc80804a0800b3f00e21c80300804549003764801e035ed0000404a148006e08053990005cc80d60894c000360800607002694806208017f5027d3081c002ba10021e0b129c019002682c027e297128007c0405c0004e081643f000d5c804e1ab81800d20800a1313e81c800c07c07400864a0e40003608081310002b480e854d29c00800802ea3001da4802a410d7000300802ed3003eb08006039584001c,
  0x800419004e28800a08008f501bc6c80301800005bfe62c800e08001b10a4338802411c920005a0b363c000c082bb4d00013c80340b432400360800cfb007c80801aad9eac002808000b30a82f4806011565c019808c861b00005482a00691a401bc0d3fec00320811129003df0807c08000f1080023b02f17901a00a4dc5700000881b607415c000c06a714000a08d57a9000060803008019330087c0802608026810047548046080011537e948803ebaf68c00300402040078080bdb3000f8c80b2080010d080060d00d69900660800d2b6734dc806208001372ddf78800c080a1ab0009b080160f4b6c002608a36800301f43f8003c08000c5640ac0818a08004d508c3f481e60800011647fa0816a080184d007c4c80280801a89030e1c804a084fccf0003b8805897bfd8013408000e301171080e82ae340000c9736f8007401e14000de080608500532c803a0800577019d70802c08052c9023a98804e,
  0x7a4fc00185641ec013e1eb8b00018080027700f300800e0800c890030ec801e0801c8d000ab88054029200001e0801efd032594801608006170be128829c0287e00100080106900b160831a08003b303928481b00c0c1c0010250e540012080543700b538801e080042700af5c8038080ca09000fac801c0828b2500023480560800f0d032458801e01da1401322c4ed800c6034cfc00120693e8001c114ab00014ca0f48000404e9c000560801163017fa4804c08001eb13875c8024a0602c000c081c8fd0000e4801208001b100fac8805a082cc0b000744805409d499b00000c80240de60c0186080093506826882de49333c0394d753d4002c63139c0022414b88002c08000c108002a501a4110024080099b02f018802808053b9005298816809cb88015e08001d32214f48036079460000cdaeac800640804dd700eb808038aec1d0000c,
  0x810fa30044b0805a82260405c8080028127c204800e100002f1ebd708052080004926baf48056087611b000140801c080063d2bae68807a0804b43018ac4807c103d64000862b16c002a0805e8b001858800608000f103785c8058089b1b5000054805a12ba48025a12e0e4006642da480012080ff8500350c801c08004b100a65c80185d7d4c0026028c3000160800ae7007c5c800665a468005adb87cc001a080163d007f10800a08267e3000414804a0807c8b0005f880704a3c8800f0080c7cf00160880140bc840002a084158d0000d48034080219707200c80f0a952dc00c608048ef01e2b88134041a5000e817c16000440805c2f0020a881300800ad91a527882d647a054015c080ec2900023480020800089023a508048301a8000520822d1b0001148014081f42100007c8022088a14f000030800e3544ac00240805d13003e84801e08014b120be5080480800805076ac080b2,
  0x84965700013885de08003d12397f4801cbedeec00020869c00012025dfc000c4432fc00700beb3c001a1d98f0002e0f1f740060080006526a00c81f4081620700085c801208007730c878880040800815016140801a043e44000c08aac0900008c802a94022000120802cad008854802808abcb900003c801e080060d69fa50801808002950231c0808a56ffdc001a08003f1045b3880160803b81002ae4804410397c0054b8bd3c005814616c009009a992d00000c816eaf69500080,
]

theorem S0 : RSFrame.seg 52065095000000 52065095998816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104104514014554544155515045554145555155155554555555505145555045555515545545555555555555555555555555555554545555555145555555555555555554555555515454554545555555555555545155155555554555555515551555555154555555555555555514554555545555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065094991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52065095000000 52065096000000 52065095998816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104104514014554544155515045554145555155155554555555505145555045555515545545555555555555555555555555555554545555555145555555555555555554555555515454554545555555555555545155155555554555555515551555555154555555555555555514554555545555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065095 * 1000000 ≤ n → n < 52065096 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065095000000 52065094991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065095 <= b) (hhi : b < 52065096) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065095 52065096 RSData.cov b hb hlo hhi
