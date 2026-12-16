-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999610
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:19.7314+00:00
-- url     : https://prove2.me/submissions/f0831bac-8ea7-4b60-a96a-86653944d8dc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999610. Every even n in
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
  0x80451300b0648062087a3ef0000b8804e08022730556cc803c086c5650001cc802808009851841c4802ad0b0000012342a7400080800bf55cfa74801e9afc70002208018f501d85c80060801021012e40803208013ff005ac4800c08007790d021480460b8e48001408a023700005080180801a690293e080040ce0280002080470503c3d4800408002a1119454804e08895c90000908050080214106e6f0806c084b1c30002f8803c5b87400004d9f2a800084665c804fc08004bd0aeed082e405c3a800de0800f170017d4806409fe34004e099e733000018807212a73400a80db204000c313dc400020804db30020988018080b5800c0256a48006630085c00060830bd50000b08004080669b0007688020a01128000a08003350094bc8042035d900002456b4400160295200036081561f0001bc802c4672fc000c083a14d0000ec8022143f401624,
  0x804339000788801214aa6400400981e4009c072024007a4170e8002a0814ef700019480240802eb1002d8c80301129cc007c2063640402138f60004215b22c005608bb145000050801c05e188003248c61c001808027350175248030080a175002954803c0803469009fc4800c0801253004184805208047c300141081500310b0037e081023700309c800e09ca369000008800a080030101e81c80d2030d20000608003a109bc0480089efb04002408004eb01e4dc80c0080050315593c802a7ed6580006081b2ed0006c4806402604c000e083e18001006d5a8003e75187c001608006d90083d080329e123c0048025e4c001208072b3002578805208011590043a480500805b87010894807e9fd418004624309c037e7083f0062c086259f00015880060d65c40034872c940032080032908bbe0800608002dd038d1c804c,
  0x3a389c001808000c501ccd4802408000c76914dc819a080071f1f3cb881f20bbb6af00000480420805deb000d9080640803c0d04d358801255f044002a03b2b00006142d640002080061f0cb7e0801c080050b6f7908808a080024b938364801a031ea00010080008325710080fc5a850801aa02499c03f848f8d4000408092b900f6fc801a0803611052f2880060584e4000cab3b8400066852580016081d1c500030c801e0800209080035503b3d1001802f04000420818f9d000654801e080006d2f9400805a080463900666c80260804bf100130080400800fb553c88080c8084d01100007081ce0257b400900bc6f5b00000481240801271004254804e334470001808001eb0cdf20804e0800c9d0025bc80148832a401a808000dfc1688482c608001b7025b80801c08004190086b880120852ed700021c803c08002830acfbc80180800b573bd69c8068c196f40052080010108003d102311900fe0804bad00dcf48012,
  0x84ab330001c8809c080700f0002d0801408730d50000c880120303dc000c08c4c4001c18ecac001a0806ddb0009e0805e9740f4033608005f3c523f8815c080008908000f104dc41000c08001910219a8801e02e3ec001208096650011e88024102f00000e0fea04002a1298f00052080a63d008c7c80140810a7b000fec8048302b1c00548f775400841e6dc4012c52024c02880822e19000164800445786c0104084378700004480060801d7b00100080188e7bd0001c08009a34a170880260d0f04000c08008330f413c804608122270003488080049258041408002096f1b80800a0800c0b01392c804e08001b106bdf080120576e4005401d10c00960800aed020478801a081833d00217c80160806917001ab8807808029a102e8d8802607130c00249931dc0046080013d5100a880300803d79005bc8803c01f170003008022a30a4d308018080006508000d3060f01007e,
  0x804609017eb8801c0304b000440800c5b006158805e8f079c0006080015b250bc0800e01efd4005e177198001a08031910004e4806408028d9008964808c17ea9c004c080097703429c80c2702de801360800833ba9f84806c1dbc2c0074be47d4012c20b7cc015616adc804924b2e7c00ee5452f8002a0801fbb00e844805a080092b01fe00802c06fda8001c3c7dd00026080015b0185ec8022080191b0098a0801208018fd0032f48002082406500006880040d875000540800167103b4880085adb8800184a1ef8002409c68000822100fc0018080006108002771ed5b5001269b358000803f2780004080259d000db08080082f3710000d080780db8e0003a08015c512bb8c81760806f9b01d3c080d620c09403bc0306f4001002286c00140830dc300062c8030a2b0b4000a0725a0005a0382ec0042,
  0x3fb9e800cc01f08000140490b8001e8c0464000619ebf0004602475c00a408cec4700001c82220fd8b80048192ce80052080fb7d000984809c0801867058764800e0802f450011508004b44c38001804a6b8000c0afb60000608015830a943480ea0802b270c3fc0803802c83003ae30ff7c00ba2cf300007e080015d080017502558d01c208019510017808010080002b08002a549fb610048081f49f00009080380b92a001da16cc94000c5f8c0c00040803a2b0003e4802a080074f58ac28800c14d8a00066081391900060c80b4081cfb5000144803608001cf20da8080540802159096e58800c0eb740001ec8cb14006008005cf0326f480cc080099b003684804a0224080004826230026c080007f03db98808e080094f004ecc81c8080020902952c81222335e800a20807e610018dc803a080019905e0b0802619f1e400423ed2c0003c,
  0x80dfb70009b4800608008ad26275880ea0e862c00320805a4d0132b0800408018f507f9c8846a4808bc0004080010138379c80501e371c0046080060d05ed40802a080a0d9005b8c807e1774b000260bd55ab000004805e08033cb0006d88012a2669c001e1305d80008084edb70000588028080b50d000fd8800c08023dd028d70800e067c24003a08019a30db900808c0bfd5800480aa5a80088085db35000078804808002a100ea788006080018501403480b6080908b00154082c4419cc80016080f2b300012c803e243530000a40ee7c0060080102553ecd48014080030105f82480060acce07000008805a0807be900313c80100800815001d4c8048080115f0a5f0c80a8128f7c011008006a10317e480824ff17001320800025080008310646503d4080003b289f7c80226e8aa0000c052d88003208120f5001b7c80469e40d8001a0ecb94000a08001b70800241015811001808001250623a08024,
  0x64a4c002a04b03000060801bd105ed1c807a1093d000480bce4000420819f4f0000dc8040042174007e080017502ea4080320800a7535bd448030047074002a699da8002808062210027d8800c080701f00e1c080020825add0002fc800a137d18003802ec4800d00938091000018805c08836f50000a081ce0bd0fcd00000480a801d54c017408006d303158c8376cb5ce0002a0801a110015cc806608005bf425e80802a514314000e0801369026f9080880807183002700801a080003d15a234803c080327500c0bc805e08464030000a880060802fcf00ca4480f247aa7800ee070404002a0518580002080016103b51c801008003d7032f64806609a5480048048b28002408001150fa9b080260813091003bbc8022057ea0006e9988e40030cbeef400900857a130002cc8114080043f00e68c810204cb8801cc0800595017d0080f20645140004,
  0x80319f0659a0804408010f13e0ac8800c08004ff002f80803c080005308001a508eb9900124c739c000a2695b0002c080041b02b88880880800445021ac8803c0801549005c708014081156f000e4882766da53401f808000a3b926c480fc08f8c5700003480040800a39001a94801a0ae818009408065b900081080500800e750066b0801c080048b004f38807a0800a3100236c801e080580f0056d880fa08082df0048b4804865f6ac005a09fa50001205ebcc00300811be10008ac8054831e64003204bd400078080c5fb00403080f0031c30002e05fc94001832a774001208018070045c0801e080205f007f2c803c08005d10040d480380490f400340238d400da04c0000016228fe40030081121300060c80fc0b2d04006e0819c5b0000a080dc047298024c0800119080041902c0d101be19ab3402f20fde9000b0096286300001080068f4274005a01f2700016,
  0x80264b0049dc8022080006708001850592c9001a0a12c4005e0800a7f00d5d8801e08293d100039c806c0800305006b1c801201c620008418e598013ea3428c005607fd90024a080d687000b04813408023c9011d04813208003970a6e10802808000531c8e40803c082ab8000e0816fc9000b3c809a026a180012744a8c0018026bbc001a037190000a08171f50000b4804844f70c007407a9740016643db8001e1a93340044080413f002ee4800615f9380072057adc006a0801763000ed080060802333006a2c80020800c8300e02080840805e750005d880240800557012a70800403aa280024570a80006c080303b00145881ce080007108000b30328d50462084159f000198809c01fdd00024507a98001208233ff0001ec800217852000780803dc90047f080600802d49059650805408244b7000068813c080003d460d7081e80800bc3007a0080401ffc800030,
  0x855d4b00011080400427b00024080268f0a4b088038025558003408017ff0052b080420800a970df74c802401b0840018080007102fed480de08001f708003a90159790008084610b0002988016a067340018080c6b30043748024081aa910003fc806c49c0a4001e080366b009750807a080353b00454c81cc080116f00b5a4818e13d04801600801cb5112a88800c1863f0001213fa4c00120800683261ac880380a93480078081ed970005f880ea080e9a10032a482320642300036080074500231c801e23e5a8000e06e42c007c08072ef003c0c819a080025714db2081d4091fb5d000028803c08038e1006040803c0803feb045268805e0800287080040900858d00180800161019644801408257230001e4806008000355148448022083db41000330812608029bf005a84803008037f102bdf4801e08062530009d8800c08000c71ad0f08024794e08001a0800da300803c8010c0ae54003208006f1016490810e518f7402c4,
  0x30a3c00cc081f5fd0004e48286561fd800ae032dcc008a08000c508001d30bc689002c25bc80001e04f07c001e29a50800640327c0003608007db13407c809808079ff003dcc8052bb2c000044190f28002208078bf00432c803c080112d000f54800802e4240042722908001e03a1e400280800e21018c6c8122aaba48015a04260c0044096ee9500001c817e08019cf03f1e0809208013bb006284837c080144d0551ac80120800059ac3e608002064edc001c080008908003130358a500021ec220000c080011b080025701d049012620c884008e08005270041a0800c35f928008c95c69000520aacf1d00000c8032080002f1d1f9880240802735001360803c54c3880052aedb2400f00dab8c002a080010704e6f080f808059e3000fe0821cc7ffa8000c53e690006474b848003203a27400ea080292100a310814421729802dc,
  0x8000dfc5347c817808031910031bc800e242ce000700808ddf000cc08030080188f001b6080120800f9518d8b481700459bc0010187f44009613a9d0000808250eb000200801e06de6400f00802dc503327480820801e890011a0801a080100f0368cc86fa0800455d0db68803c0803fd30063c080060805aef0003848030080022d0985d480320a2aef9000010801601e0b4000e092046300003880060800241895cc480dc0802c5709e1248044941854004220eaa80076911a3c003208a3a1d0000e8809c08ef149000010801e0801b4f00763c800608010bb0053688028080016f21f3d8800808001c9007cb880240800373020fe08036259154008a08003b9080043f014321001e01a504000c080385f002944804e080048b007210819008009494a10f080e02717b0009cbbc498000c0800b5d1fc9c0806a025e2400020800bb706f158800cb1d570004e2c6a8c0030088304004608004bd0062b8806e,
  0x80006b08000ad0390a900440c763001e092681001620a192c02769ce080002e204684002a080336b0013b08096080281f000dd4805002830c01d409f3ec014408015d70093c48034c56004005608007bb0d9940807c054a0800781eded80026593104001008045050011dc802022c43c007c33a1040018026b2c007a0801df9001db08034080018d0b10d8806c08013df26acf080180803d0300d26080c808096e5005b10820803210000362fd96c00021d73b0008e0e0454002408051970002f480e60a2d600340080cbb9001c2080cc0211c8004a08500bd00005c800408009ef08e62c805023e384002e0800dbd005010805408019ed003288823c08009f5006670805808018d90a01a08042bbef6c0020084411100051480160801d3f04cd708038031280002411fcf8000a080086900cc6c8018285114005a0800bcf18d140804a,
  0x8021d7002a58806408007c300cc60813a03b0fc00b8080a7ab001d048182085217d000058807c638340001a42e1ec007208d0fb5000058804c0f45900008172d800006034f9c00480582140012080c989000bc08010080469d0004e080180cea3000142cbee8002254051c0020029a64000a736830003c081098b001f9880b408005d5058ad0804a01c6dc03a2050ae801a4040690002e0848d2b0002f4807eae265800a8080246b06fee8800c04f47000120802ee701a13c801a0800301043868803c0800035080017510c6a1011e081538f0014dc80b6080a5a9000688806c025c60002a03ee0c0046042840002a59af0c006c0e391c006010650c00180802141044ab4802a0805e0d000390805a0807895006bac80420800017080051725d209006801b6f8005e0803c4300579c808c127394012c08049df00775c80420d44380010,
  0x50ab0015402c418000208107d10001f4800a03a890001e08172d50001a4805a1827c00134038c38000c080154135c8c0809a9f4d640128084c7e90000648058085365d0001ec812e08000b3494d50807c77b27800120800d1304ac9480500800a4904016c802a06ad2000180903f2700001080220801051017a2480bc080086900358483a69506e8003069e0e8001e089a68b000054800204a8880018587f98013208008f503d754819e080051bb1c6e8806a08243050001d480081d23f4004608005db0716b88012080ab4d000564802026bcb4008a08009433edaf08058bd0660005408f25790000188008080099b009ad8809a02ff04001808006470192cc8096020898004a7276dc008a02d3700016020d84003208001f3017ce08028080010101893080627e4e74004015d2e40104080184d007eac815a080050b4dd4b0820adc4f6401ca,
  0x8000c7384168805a01ff2c000c355fa4037208f718001e080dea700035480089f868c003008001c908003370191a5000c58bfac00064072d8005e0805e75009b7c801408abbe7000034817e080002b0800089282259001e0806bdb000f8482a88615e4010c028fec003e1ec4d8003c0800bcf5ea590801ccfed48008c08008ad34eda0800603b044002801c1dc026c03709c001e081c90100049080fc3275080076080044300de84805a17887800de08003d723a30c80a2080009508001af05fec9003c08000f108002d70310e100205d062000420800fb504838c800408255ef0004a4802408006070805d48008080025701bf6482b2080e04500254880ea41150c00124d94a0000449ae9800a85f20c800300872afd000168803e08021970038848066080277700422080580800083900cf0803c080327700ac3880300800e87059628806c268c80008c0800c730315c882f80801c130365588104,
  0x9cb31c000e0819e67000128803a08000f10484a4800e50d668003001fc7800060804fcf00fafc804861a0bc000417643c006c0caf74011408020ed0223d480ba1363e0001a08081530006f48022080753d0002888056080121d23a014801608002930ee770803808025f9026c60805a080060d0060c4805407959400fa093e1003264647bc002e08004ff00aab880080801951004978802a9dd044027c99e47c015c06c15400821cecf0009c080013700dd88803c4420200012294c84003812a4cc002890165c000208039010200f8807028a23800260a828c0082068628000c08003d70800959004711006e4dee4c00c408010f301367480680800223006b9c801601e27000c8072bc0005a080059504709c80306f65b4002402be64006028801401b40fe6dc001205cce8006602081400d2,
  0xd48710000e0cff140022084be23000030801a0804db300163c80360659b0001208002f9caab3480043e841c00144e86740024083eb4009002f4c4068e0800ceb007e78801a023e64000a0ddd30005408001e702c1a8806208001a500add480121195c0003c0800cb301df488046152c4c003cdda534006815d9e400101821fc000208009ef542450800a4a6a3c000e08027c106a520804c0803983000d98815e0802cb7007e7c80be08006410044708020080521b00475080760801e4d04b654802a0800067072db08296080de77000a348042080049d006220803059854000520800a39009d4480a20573a8000801e9880022080011908108480187807ec00020800233997910802a03f7ac012a08de20900007883501a0138003606e7dc006a0800d5501264881c8080017b3d7d78810808001af08001eb02dfd90036080564d002e5c8008080ae9b00017c8094,
  0x80fe4d0021d48052afa760000808007f70027b080d008042830269108036080062b37aacc80620801a231a1d0080220863e4100011480060800083026070800e159704003a080863f002ca080607201e00054080667d0002b8825e0811fed00162c831a08001f3080048100c8f900100801ac90075788020afff2800960e53e4005e080010f08006df015481027e082a20900034c80a80e0074008a3b6c20005208000950277a4802a08069c500f228803ea8eb4c00880800d0102781c80182dd92c0014080846100ece48036080122b0025e8800a03e604007402174c00042198ac00180800089026a9c800c06be440062082478000a080fda900216c801412c5fc003c03328c01d201bab000c008011f500591080780800b2350640083d405886800820800251028794801808001c10ee134804407b524003001ce94006434335c00842a9ccc0174081572d0000cc814a,
  0x8001850c17c4804a1d56d8000a08a8239000024801a080042500d7b0800a5ed70c004808316c0032044318001c080131900a470800c080092500340880500803c5b0007a881680508480174059f80007008aa0b7000060800e0802753004eec802a080260f002f30800c0800b1511949880be2b6c74009c0801a3f095a0c805a446d90000c05d9a803c20f3364001e0847d2500018880a641282400540806731005c6480020800125011aa0800408006bb0065588060745e18000e0802da900bee480700819e8b001374800874761c000401ad84000613e078005c39a940001e08004e194dd4c803408000e908001f7010a4d0048a8de24000e0528d0052e0804fbb003814801e021c6800044c9b30000205b414004634e540003e080092500598c80be08128110006d88236080033d0800647006315010e0311c0001008002093b8860800e025e8c00c0,
  0x80d873000f5880487be84800301f824800302a1868001e041974002808006bb00486c81400294dc028e0800b93001f0081d4080031d02a0b880de5fc464002208001f7026268802408010fd003ab0802608093a700a3cc803008045c703f64c814208090070020a081ac0806d61001dd881740815db70000e0807e08d009900001c80040a49ac700000c800608003552709f0802a01b864001e0800655021c00804805b4d000064854fc002a082b9450000f08054080392501522881764f3dd4003cc68254031c0805d670104ac802c6fe644000a0800f590e022080980ea79000480804ab101c5a082463353bc012a5c19c00012080535d00092480ae6b424000120b52540002080cff1000568803a0b036400024ea5a0001c093d26100001880420800851450bac802408001bb0091748072080156b0411a880686d9ee803520801ad5028df48056084dfd10000f88046,
  0x801e95015f6080080304d00018080501d000a6080240583b800409eef98000e06468400060f29b00058080003b08001f7048d8100449613d8001c080094d044640802c080003d08001150d8a8900100803029062148800e085e80500002c802e080025704a6d0803e314f0c004812e9b4009c07aa7c000a0801369019e7880383186b800101bc67800140800199129940804e0803e41017e7c82200806efb00129c8786081b419000fd8810e098034000208002870eed18800c08000f10cdb20805a0c4544000c080077901cc248018080adf90003bc8016080b657008778805a0d1fc4002a080008b0581d0800224c7940006455920001c0803bff000b58800e14a70400300801ab100bcd480300800a8134fb2c8004245e5c00120801525003de080140800acf001798800c087e70d0000e0800a0816b3b00105c8020376ce400060808f4b0002808018080875b00b7b0801c080016100c7088050,
  0x80046902fff8805808002cf206058802408006a3007e608072081427f0005ac8234080016112768c800238891000b8080052f02b260800e2058ac003c082a18b00011c8042057218002a089e36f00008c802208001c9055b30800808005930f9fa082d016370003640801d35007788800808004fd00f5a88004080037703d9e080800802dc503bce080042059f80086080630d0005ec804208004c100fd188004083b94100018080840804339000ac8801e1caf34000c08047050183fc80260801999000938800a086ff4700003c800808000e574878c808408030c700eb648064d5762c000cc10f8c00740ab3d4006a03d470006224031c008208cd11500001880fc0801bc50fe310806208019ed0048d4804206ff58004c08001bb01f650831e04715400380845d790000448006080a3d5005db88036b964bc004c08006a13214ec802c080207d0d5bfc80962e78f0025c080758b016ea882f408004d519fad08018,
  0x35491800080aac57d0000088022098131f00000c8026783fe8004681a52400bc3211b4007c08001250374ac80620cc3f800b808096a700076881865f615400143c1034004e75ea9800a208001c100de14800a0b01f0001811ef80005c0802fb30033b8801608005cf01f59c856016a1f4004608027a7008850801e08042230005c480a21158f00020080050914633080282000007c560408042cd05cc000e080770501b86080240bb0e8002a8d5fcc000a0800095018330802008039b3001f30809c01a4f8001608027ef008ebc81b20802ce3002db8801008096ef000438800208082cf0156d480769c42a801ca080005308007db04a6ed02020801ddb1587c08008080b40d0057d080304c66d0001820cd200076080010701c764800c0745d4004208001e708001f3081b59003e08018b3002774813e11a3e0000608d38a700007480280801c2d009aa480420d05c00014,
  0x908c800b408006fd1377b081f2080079d092284806408016ed001be482e2a11000026c7d23b8000c09b870001608078790049ec8006080c9e3002718800c0800be10fec40803c080001708002f5578e390072085b6c0018769074001a224b00001c08005950f25688048080002b2855e8805a08005ad02eb84800e0817c5d0000b880b8038778003808002ef0a1d6880ac080443b00285080620801279004274800426eadc001298f940009608024d7000b7c819a322c60002208074a700ab2480140c26cc00124c175000300800989006d10803a080d53700303c801a26c318021c01a290051408041bd02d0a8802c0804735000610804c081cc9d0015d880440a404df00001080c657fcc400220805f4701b5a080180800c410f6030802c617b880016080059902e2248054080010f05109c804a080078b005390803472cfa8004222ef84008a082d0e90001b08078080686b000cc0800c,
  0x275cf400441e70dc00427b4e7000dc08008ef0042d8818e1a006c000c0886f1b00004c8004080035905199c800e08008bf1b9700802e0805d0b01c98c80480811539003714801808cc40100002480081cb89c003a0806faf00b5e0800c08041590003788002080123704d654809a08005c9017850803e0bf0540036080118308981880ba0806db100afb481a420eb1c0036080ed65005e00809a080493d000bc4804811c934004a04fd68000a0804e8b0034ec80180800c9d00645c8060089191b0000fc80c8080060d8e1554817a08003b9016a60827cb6a2c8012c080e8eb0008f080242bece80024080013903c8c0800a08543290001a4807a08e7f8001e026194002e08e101d000060801810b9300012dcc1ac003c989b44002a08047b100768080243be7e80018080089f00a3f880025907940082413a0000c66c0474004222587000742641d80198,
  0xf8260001c0804cf1014a78804e02b734004a0b6be490000088048080472300efc880280800fb300f79880180800751004b18800c676650005c0880ad100005880100800fa32139a8801a184c4c00220802f4b0082808038080b66f000fd0801008110bd0002d0803208003c703f8a48084b245cc002409a6e400de08005270903808148023490005c08b8080048080d6310032188274d11b4001800809ce300da4082e2039a5c00c63c591000260801bd902ecc4801e1f34f80006084748f000344802407f2ec0096090b39d000028800a038d24000c14b50c000808008cb76e74c804008002ef215cf4801a08009f500b158800c05ab60006699c55c0004023d6c00200800377080038f016bad016c080079d051114811c0800dab0afb94802205f628004e08000250ecd9c80080801087100354800608002a1032fc0806c0800d1f481828810c08012790101d082a8080db730028008172,
  0x8005d500416c802a04c798006408011a104506080aa096ca7100001480220807c690118f880140800371004760803a08000bf11667c80120c6f48001e3e1bc4002c235b8c038a0802b69034760850808d7c15000030801e57333c007e08000ef106638800eb518f400ac08214ff000f3c80206a2db400d20340c0000c080c8ed000cb880dc0807f87009ed080060808bdb00021c802a080040903963080140802f4500056880643d8de0003c0847aa7000138804408003e58b74a0803a08058a300051c8018080085902e5e48098083bc8d00004c804008009a9b41fd4805015f4fc00165cee0000b6080007f02d4f4802a0808c81001c4080124eadbc00660683b000109592500020080694f006050803433fc780006080089f001a7c80ae08003138ea6a080ae08008e11152b482280409d4045e080045d19efb88142080040f00434480500597f400b208000c7020790803e083be5b0000dc802a,
  0x80594b00049880c606db9c006e144610019c0f78180006139d7c0086d8274000ae0806df70013848270039d240028080006d080014b04395d005a080077300b580803c080735b00af38802a0f203400380801fff073e748018542d5c007e92b7d8000408007cf058d7080300ba51002720256e400fa08000e56ab9a8800c08000fb080025701e3c1005c089ec590000e880528bea140092080e48f00014081380800be1002a70810c0801e490090d88078052698000e0b01ac00420807e290003988058601818000208018071fb7248012914990002e0807211000a74803c1cf08c00ea080bcb7000c18827c08003b300c810822a8e9b7c00a60801993039150803607017c000e080065302f8a8800c08038990017308022746664011005259400840865b400a839a6fc009a0827d97000d8080385bf4f0002808001c902b5c0800c08038050070388056,
  0x80076d054b10801a07db4c002e0806b11001c20800c04e9d800080804b49000758812c08019b500e920800c04c0e8001c080033708ff7080180adee000e4080299b01294883a243c29c003808b19cb00007c807e0814e430012c880ba080cee700779c80a0040a4c01880808c0b0001fc8052277500001409ea3800ba130a9c005401a3a40040080410b008694803e0804639001040800a080082100594c806808aaafd00002c8010a76034006208003cb0f702880227942d4005005238400ba0ee960000c022088003a0802d890006b480680807969001624802e080179f24e0b880b408002a1015a80800246a99c00ee33f12001f409c8c801000813e6d0025c880800800a75002df880306213f800ae08002a1080038b00abdd003a0d83a8001aaaefe400fc0aa80c01da08002411721c8802e0808e25011db48030236a840018080a3c70021b480a2,
  0x82913d000bd0809e208334000a21a20000020d2ed4001c080244d0b5194806c0b8c5c0060080277700fb1c8006d8dce00008081d34b001870804208254cf00014c80d208000df06f8a8867802343801ce3cb86c00ac0804dcf000f6c80147c3cfc0028032904003616cda0001e08002ef044664801a080285d0007908040085105f00003080425e538400360345c0000c0800f955ad9f8800c0803c89001e30800608000bf2bc29c80381edaec00581c361400500c7bec001601c9680018080005308001f7030eb9001408010b104c940803608007d3001cc4807005295c0006048fa8000c08cf905000030804292b4dc00980800b1100152c8048259e94000c082c99f0003f480b808850c01b2080093500fb20824a0800a75af2dbc8006080015d074880801a0cf0bc002808000e50b3574801e08008ef59e5c0803c08069e3000438803e080045d0109fc802e,
  0x80753b0003748016dbf5700026080028d066e84809408000531b62dc804e08019b1013800802c080bae300017881f278c9f401420800b1b015fc0807abbb2ec00060402400004081548d00022880120800ae701f7f4818c080002b0800049ad8c7501643001e400ea080703301346081c82c1df0021602db0c0016080085d1b4c98803208008f55c8e7480220869a57000030801208009e3008514802a04a7780030080077903a1588042080069d005364800208012534104b0803408046df0008288024056c4000020803f3d000974805a080075100ea88802abb4ddc002a0800151080031d00f22100ba080c0650004c480280802263000b7c80a80800be906b07c81be080da7b000e50804007ce90003c0800b89007848807810ba9803743f2900024c3185f8001608036610006e4804808009770dd5ec8042079d880044091ee000160800c1101557c805cb1b83c00160800b2d01d91080620cc690700000480be,
  0xf635000540801ab9001b88804008021351638188032080022d01ca2c80c049301c006a0805bd5022fb0804804c260006208239d7000c44804608035bf028b908062080356f00d01c80a64026c000ce2b8464000c080195b0017b4801e91f750000a0800a990e897481dc04a32c0042080c367001780854a09668f100000c807208003472c3028800c0804aef0133508018100002f052d40800e0843421000124801c08004d587576c8110783884007843c2ec000c0802ac5000d24800a1888b000069dabd4002a08000a708001194dcd910008085cc3b000140802a105ddc000a083d5610004688044080003d241a308018c1a8600012082492b0000c4803a0836359000258803c08154f10002d0802a6e336400440806ca9000dfc8034080d099004dc480b6080017f00d2e081aa1422ec00a0080050b01e294806e0801d99060950802201f38c00420800061080015d04e139002c0801fa505cff080460803eff04ba748044,
  0x8030790006a4801e0800679016850803a080007f0d15d4803c3a31c40050080a17d00311c800c0725ec000c3e89dc00160805d65001d28800e043e1c000a080ab7300049880f00800577007308823c080c85300460083482d96500018095440001e0800c9d00a5f4801c0b1b4c0092080e621000788808e3558cc00e408008210616a481220800623010480805e44586c001a143ff0007008002f9a64af08036835bfc001e0805b6700c978801e08f6d550000248026080040701ad80805a083dc15000274807e03f5900006313bdc000a03b070003c3b5d2800c608009050019a4804408352e500049c80f4081bd2b0001ec807246bcd8002a08010030044ac801803801c005439e274005490b8ec003801cc9401960801b7f000f1881fa08193310001cc82f2080cd3d000150801e72a1f400604552a4000e0dc288008808001cf3d2228802c,
  0x47f540058080028d478f5c80320874da30000688004080020b9621f080300dc2300008c78c40009a0fa8b400420b6d180066080025160750c80120800e71001c6880500827b7b000428801e0bed440082080cde7000cd8803802a9c800ba08012af00472c812a080014b028b00812808009f7005510819e01e37c03584c1844004a0983349000010806655d6ec000c080033b2f6bac80283fc15c00420806d7f020e0880363be95c0006080002b06300080181a69100030801c9000c01a56500014d96ca8000c080059f009730802408006d90ce8d880547ef1c0002802a63001a0265250010e080574700076c805a0951a000cc080454900c038806c61a4b00192080254f02bb1c8058030864000ca395840006080014b08001e70cfaf900200881451000038808801de38007e0aba5c031e08a3a0f000030805a025ee40008,
  0x58f16c001e08051b9000478801003bad8002ca42e10002408157b70000c8805a0800f531599c4801608002810058f880480800a8501daa88036ae0dd4002018b8fc001e3989b000042979480006080047f07c164800e0801f9d0021e0802209767400c0080004908000c7119785008408000951a6dcc81507435a400a2080001f08000530e61910360080ede50017108030080bfa10008d0804e0215ac00d408005270134748012080004708000a7844f19001c080708d012810801a08000c1035884801c08005db0417b4809808182390022548006037ac8001e8e2394003c0356ec003c080303b06f874800c0805d5b00c9dc80100802c81021684800e08014a128e838801208002830091b480f40802e9d0154d4841a1104a8001808002594391b8801a0800b7b144674805a080024b0ade9080403c3510000e0bd2a670000048096092a88001e08a1ac006a0817c6300019880b60800aab0020bc80cc28c7cc0024,
  0x800a490afdc080b4080366d027178807208006fd005314800a38b6e000600673e0004e1c23cc0032cf5f20001e04fe8c001e08003c715e588800a080015b032d6c8056080625f014e58801246eb74003c6ec9bc0006445f40009034b820032208008ef0c40bc80120800c771760588030040b78004403d570000a16491c00d43873f4011a0800f4f0ed560819806941002265652fc00a84ef8dc001e06e778007408002d7180710801202bdbc000a29e038000214dd6c004e0d08f8002a35a88c00220800139019e008048083cbd50002d08008080cd1f0009a080820a7e44000c0e79b4017065941c0096080006508006b9033b6900520801849001be4801805d5dc005408063f50025ec80020845025000208808e02784c003c0517bc0032084038700004083009766c002a60800c5f45148c81c8,
  0x80377f0012948088080868700174c800e0801a6906fe08818c080003d0800151197891000a080010f00fbac80440801b3700142c8010100001f3989dc8054080274d019494801e08038c5018cf080f808001af02224080fa08a96c01561d6ca00038965890002e04e05400501aeccc001c080050986637c821208007cf4457d8802e08003d700435c809608360d7000150805a0800101622b0c80e00beb8c01900243cc007e0800557002f4081080806a7b0012f080080855f7b0000a0800c01d488002a08193f100103c800a0805b0f0002a080e60800b8d01876c80f408015970847148200060194001214b7080016080079d018f9c80540803d1904b3cc800834e6c400300809883001d748096080e329000118803a02388c003204f180005a080310900f9ac800a0805551016758802407ac70000e686cd4003c08003b903394c808406375401f60ecb3801fe080ae8b0001d4800808004190283ac810e,
  0x8003557fefe0800a178734000e091dbad00001080a6082c41d0001a4802a080103f50bbf080060805fa1002004800e17a4880046618c5400300806dc300f03c801e0803e11056f40802c083f6230000f88058a33d2800b60802a8b0baca4805a0805219000b388190080004f080016f037e1901329d7de4008a3cba00024608011c528431c807a2eeb80001225588c008408039dd03d384808204f170002a8b9dc402c4036d1400aa0800d3f2da160801608001d302c34c80060333d800080800737aec1788006080085f001d14803a0d64280026080003d08001eb0f4025001858a62c00060800bcf1e66d080580332a0000e0800b470025fc817e300df800a4080010d014ec080a0cd7b80005601e27401360933367000018804401a4e002ec0802bfd01b8288104080000b3d40008124ce27880020177908000a2808e400360841d5f000048800e081638b001c7c8024,
  0x80011513ec78804a0801979005084800a0f7500000e043744004645079801ee2581dc004c08535c700033c80060800647102798802429c070002a0801655002b14800604a490011401a9e8000e02925400a006012c016208066c5018af881b80801d09049a08821408007f70062d081320800a57001be48014080060734077480e414de9c0034acfddc0008295e04001e0549c8000a01d10c002a08005d1331260801e045d44002c0d9894000408004ff0038dc804a0afd30002a105a9400240803a510006f4801e0802f110580e880040813987000f30800e06373c0064020844005c1c6cf402f2080322900ec7080920802f4d0010cc825008000f102f99480e4080060d2b8aa4800804ebbc0024081257d002fa4806a03adb80020b01718001c083a2e30001e0802a01d61c02c60800359011d40802a5755ac0006,
  0x4135f8001208007db0022d480064e3b88001e08000c7074814808c080062300d724808810560c0128080062b0125848234108ea4021608000e90800257026bc1009608003d700c5a4800601d1680030081b22d0000e88064696120004808010790146708060046f50002a0805dfd008cc48014080666100050c80a280e13000b208049d30151148024131cc4001e08002bd04ca5880063053340060080a83700029480180800cf70059f4801208020e70067f8800608017951a0a0c801a0801cb7085508805e080370100054c80200800d2b055c1c812a08001b10b25d8802c080428300076082d0081c289001b4085d0080010714f960800a08008e112e88c80ae081406f0008d080181bc480004226f0dc000e0bea60004208aa4a70000a4801c08016d304f7dc80060800095267b2880063463440006080a543003c00802611525c004253eb100010080009d0359d080080800be105f900801008000c508000df17dc61009c,
  0x145f8c00360d617000aacd006c007c080fe1d0031bc8002080045da369c080282a3e1000aa08016bd29faa4803431c6d4005006a624001208057c50004108004080010108002e708c269001a60fe14001273d8f00052100000d080006ba3848d00364ebb80002408021b3002058805a08001a3c52e0c80080800655014ccc804c08713f50000e48036289e3000420801d410d734c80600832297000294801eabdfb000b60c6f0d300000480a8019fb40004047f4c002408007f7527754806c08000a308000df03167500c80af114000c08ba2bd000014865412140c0054a68c4c01260651e800220bc2bc0060080055d01c2fc801e4c6128001a2f54b40064133014002401a9dc000e0973e8001c080310901b750802a1b4254004408427ff00023c81b6080251900f3e8801808236570009f8801808019510071688046087b84700002480203eec840022,
  0xa0be98000c08066950120e08132081fb7f00017c8562020b3803360800347010af4805a0807159007f08807208027ef0e4a74803c0863de700006c8006080041b029310802c1c76d800060576ac0084185144000c0802965000efc8060512da4004e76bd9000220274a4001431ca5c000a08022e5001e30807a0805ed90026cc803a894a98017c068a50007056f55003489ced0000e0084fea90001c08072080bb1f00697c800c3b744c033ac47070000c08029a1012f1880381a5cd800280301f80048080ac570007f8802a17f244003020fdb400500808fad00094c8018059ecc0030022fb4001e080037701b20880480802467001c5880066190040052670c3800840801885044a0080c80831a570000d082a60800a75077aac82f80803e41000d1480a8087acdb00003c80200806c83015dfc801602cfe80038081201d000e388046,
  0x8006490168fc8068037afc00840802f090414ac805e08001bb2322c082fc3b6998011e08996af00009c809c0e835c001808005579aaf7c8042080008b01a0a0801208009070473ac80960e2470003e0916fc00280817153000174808c08005650047e48114848c4401ced5e6c800460e2b24005a8b8678000c080118110d0708080026630001290400c001e06757000348066e80012080154902801480ae08000535e2fd8800606039c001e0802e790102c0800806391002d60bf5b403a208001190d43c0811408000b308005cb0160a9002a132f5c002e0801da70a4bf8801e08002a50490a4803611c940001e1e1e0c00080800fb3009c2c80044d7f54002408086a700279c8012080010f080013d201301007a381a1c004874bebc002e080001d0800175084421002408002bd0dd268801e47df0c0032b6b9e8002e080079f0e9bec803c08025e100434480b6,
  0x817d4700051480160800805006840803c08004b10f16688026080281f00d00c80d208000a7080015102979900d27d215c000c90045400120800515030778801e08000fb70fa44801e08013910a70808048080007108003f1030cd1018ca70a8800541c06d0005808007ed644880808090ed80029402a27802400801a2d08cc1880c40800ad906f63080207698d0000a10e8dc0012251598003008005d501b7f88002080730300e36c81240800617005874806208c76b5000028807008ef5a9000018803c0800ef92b4f7080120832d4f00021c804e54a8f0003e08015f7001c34801c08051070024e4803e0800761136be0814a0805363002404802208000fb226b4880421df5740032080021d0082a080340f67380024080028100e91080680800059aba2a0801c29cb3800480baa38002608023ad008a5c8028080013308001b70b000500140b566c008e1cbe58006c08000c7031920800808050b7021fb080ac0802c230031388012,
  0x2d384001203e280001e5e88f400b0080508300036480120805db90203c0800c04cef8002e0206ac000c0800455023b74800c0800233017c1c80500742dc001e0801ec10f04c0801208005c905306c801e01a96000520800ceb58e8c4801e080228500360080ec16f19802f2080395b00060c81fa106b70004ebe8c0400100800fd9004a7c803008001d30113c4801408004e10cbef48006c8ab0000060bcaf09000004809c08059f300916480221afa4801d602a3f400c48bccd401162d8068003c0aed60003408016551c18f8800806932800401db428001208008e90068c4800c20c91c00440b0c5c0072080422f000700801c3fb86800300800b2321d7e8817457678003a808087dd0003908072080009710e06c806c08009fd005244803e1309a80070398da80008089548300006880160826f4b000dbc80360300900002,
  0x1351e8001251a58c0012083ef0003606ced40040080003508003d70fe99500140800ab504f8ec8052080013708002d7052e19004a080062b03101c801002376c00da02fb3000060801d7d02baa480d604732801223401440070694efc03c8085c5f100019c813c0802a010268ec8030080484702373c80080800e1d3e600c801606df50003c0814a4f000648828807d4d800ea0800cf100329480ce07848800185950b80010080015b08f688806e4e0d540012080028d102e48800a04ed44001a122480001c080205f0221588042d925dc0056021f88000608005ab017ffc801810000298a069480580802203002ff480140800b9300c0c48226b986c80290054568004c100001f64890080ae080071f04ef3c803c3510b400e0080d04f00509c80c409da4c01a4080af1300771c801a08168d90020c8804008010910a0c988024411f6000629aa65c001c,
  0x806f9b00123c800608001e708002b3033db1004801d640002a02757c006c820efc004418617c0046080001f9b0a0080300d1220006008000ef1b7aa0805451ce88000c08002f9006720805008000bf184e80801c07480800aa05c9440298cc2eec00080427ac005e0801319006be8801e0800b6f001f14803008008f90159fc82300804681000b2482a0c4d51c0010080172724462c802a50671800087b7618000405abd00024083aae10004388032084ab070001cc802a0ec5f00058080194500f78080140fe498003408004a90aa790803e0805705033154802208125db0003308074082c77300050880120c2b01d00000480c4238254017c27db9402c808044830093e4824cda23bc014a08011ef003ee880482214d8001e08004e1023d0c802008007cf0cf7648070198984013ebba28000aa7bf61c00160800ed513b600803c03109800c8,
  0x80009d0a4f34801a08001154e04788082080444500044480380800133080015b02bebd00222a65d0001a080056500562c8028080146f002db480960802135015ae08002082e8950000c4804c04fa64016a0807d630005f0804e0803ffd0010c4802a187400001208001190795ac80040800167648bac80420811b00104084e61d000058827c034f10032e762bc4014c01b724001c3b48c4001e0800d0f06a7888020080031301e4d8800c0804bbb0018d0802808000970ae6c0803236070c0034a38354006008003b9007ecc80a808001750170dc8042080015108001f700cf6100560232e400040801ee306b19c80ba02b27800480d6278000c080167500699080120800f0b011934805a0800de700427880380afcb79000008800a080955f00672c805408002a50800851006e1d00c801f21c003c117bcc05580800ed50046dc81da0801da702f42081bc9f4888001e19662400040806191009aa48038080279500695c804c,
  0x1d6ef40096080050901355880780454b801d4a0d24001ded9a364002a08f5cbf000030804846746000560809de700080c801608004690032b8800808000b302172880160796ec0006da41800036080f8b30018b4802a080038f05364081141c144800660385d4001a264c98004c0801369039000805008009a98e75a0801835d2f00156080136700100483b4bddaa4030c128f9c001e08b5051000098816249c1ec000a08be153000030800808007c900f32080760b0a9c00020cc650003a080991700777c8066184e3000543b6418002408000b30e7540802a080a05700dadc80140800ae714a01c80ca095e15b00003080120fb04c00241273440006080194900835880240801b410c8eb0802c0d938800f6080059f0105a480821a2ae801d00800fd100e0688108031058000408011a729f970819a08154b7000f448292080071303f9a8804e,
  0x1ba9c401360896d5b000048804e1aaa2c01f20801ca3012d388114080238f001fb080540d681800023b9cb4000c52559c00660801c33001dc0800608043a500035c8022080c119000390803808001e7118f0080302c7460002413ae28003c088f8c1000020801e08008e90071bc803a0805d47000570821e080089f00f764808a1a692000ba9b00bc02e8080068321c5d4802a083634700059880280807fc3000768801803bec8005008005170045b880220d3f44001208000e5013ec08030080acaf002520800e0831b790001c4801008025bd008e14800c01bb340032265598012009e4e800520239c40104080204d05ec54815c97a78c0246080006d25ec988028080004f08001b70588194002080094f0d9ab4802e08009eb724e788090080086977d588800651b85c000206b87800b8034518006c0f0d50004e08001c1031d1c804e080062b4fb228804a08848c900004c80c0,
  0x21b2c800504825b8001e0c25b4019608b3e0004808003730e03d080a204d6dc001e17b8f00084082c96f0002b8801a9e104c004e0eef280052081511300065480aa351380001e080a0c90019b480120804f6d009b6080a208001af0af21c8070113ff4001208f958001208008f90268bc80240c1a7c00e008c6e4003c09854c01ba08002390de6c083ce037bdc02523c3880002808031390014d0810a08238eb0003c480221b75a8002064e30800040c291000380dd8600004080007f080009d14bdb90062025354005247f430003c08018df001d28800808016a90027b88024083b08f0001a080108bb0c0000664071c003c6374640066230130002408011c534eaf8808c0819bb900077080700800af1c27db083720d19c4006686bf8000d260197400547580ac0014080358d00944c8054,
  0x5d9f400b208002f50c59b88078080011b0bf388800c0800c2501f6e0801e08012b503f1bc803c080889100045c801e08b9e3f000030801a166bdc004c0812211000dbc808c08031db00e744801203a76800467318bc005a0801db300dde880080c97e80094124c5001387e14400026080043fb483448022081880b000510834ebb167c043ec9f8e8006e221c0c006008023d50a42f4801e0800e9500d0c0801e6b72cc0004080909d001f74803c0814c9b0015fc80180a85f40092080062f049210803a5a00cc003821f0bc0022098570d00001880140cb860000c0806421000b98803008029650065d88012080018d738df480720800d030f5560804e9b707400060272d800b80425280002080244303e4ac806c8d293c003c080532300a15c80a60800ffb208f08814001cc580022080279d000aec807a04eb9004f20800c25014a14801608013430364e0803c,
  0x826ac70000e4801e0800fe90094b0803059ca90005016d2d0007c08027350681a8800808637cf000068803c0804dc9005ed080484155e000043fddb8002c129f40008e0801835004f8c811cb35b7c019208005a76b924881560800ceb0127cc8226080026b0181b0804408014bd00129883c4d51440000808045af0037d080280f1e60001e2d1584001208e08000120a23cc002a0e85a800720808a4100036c801208066b50021008008080556701bc10806611e0dc00280404f4001a0c24e000062e4e34000aac8480000e572314005208001cd08002d70083410096080110b2f100c8026335ca8023e081761d0002ac806239fe680280080023b014a78809608b3bc0008083f493000094800c08019991462fc802855797c009e037478003c08003df08004c7009191005e080ea7100330c806e0800dd3019ee880b29c0edc009e08004a3029c688036,
  0x8062e9005d40801c1ac9e8002008004d516e2f881d4091d3ad00002082a00801bbf085760808808009eb0b80b080662d3d14004208000fb014e80805a0ecb14002c62a78401860808eff000308801c9c1ad000540b9dd80044049600024008003a1080085900478100a0087d8370000c080540d2be8003c08005b30138608084366318003208095b70009bc8072203bd000b80815cb900012080aa0b906c00d009f90c0048080201b00cedc8042080dd57000138801a08002830e174c82d6070238001e06ff04001e0801d7510f900800a080136900abcc8036586c80002c08c7acb0000988016080033d015aa48018869fdc001a08001eb007508800c01c780001605745c006c080204701431c810e01ec6000600800059062a6084380854bb7000090802408000650800083060199001a0846cc30001548040055aac0030414abc00380800f95016d54804608031730193388036,
  0x800133ba2f48800408019db001650805001d170001e63dfc40058080827b00108c800201f8800054080090702c1888010080010108001e70547f90008080079d005828801243042c001c0800dd508ebe480c0080075731f4ac80200fc53c0064337164003e08000df070d0880040824b9b0000c0806e0b9774002a080004f02dcd081061da15c024e08005e763ad4885b0139f3800140800097080019905a22100060802dc50065bc803c08066890002848004080c5c3000aa4805604bd1800280801e2f008bf8808c086c75d000040800a068f04003c3e68d400420800065060630800c85bca8000c135f00003815bd500058025e60001a0d792c0012066128002a080649300371c80905b70a40034081355900012c81760f11c000fa0801c090046d4805a08007e17a5ed8808c0265000004080025f080031301120900142f3d50007808097f700326080d8082146f000fd08078,
  0x213628008808141830000d8817408199550003c0800801cdb00138073dc00028080d591000690800c0800565566a788002081641100028480420800347025030801225706c005408000650800095560ce50010080023b00758480027f95e0002214a6e403480805f9900b2ec81524f7588005802bdb8003c08009fd026340825a080be5b00ab4c802a1019a8002456617000705d9cf0003008019b11f3650800c59347800ce08002b300ead4809a08919070000a8803e0825e110010ac8006080253d0b6e408052080119b106adc80f20800edb001a7880180800269080035900e829000408001eb01b900802008009ad00a1c0800604f394001e0f6ab8003a08001cd03ae0c806001de2c002c082bcb7000bb480d80a7dc401a2dc54f8003e0205dc01fc080d96d00024c80de080063d004968800e0b5264004608006830190208174054ee803720f347400500802e37001624804e,
  0x80044f13fcf0800c22c0b800040800529038af0800602f544006e0813613000c58812401d22000b408003290588d8826008000f101c6d8800c272d20004210a2f40042080eabb00060881c60800f07001314825404819c00180801127003c9480424122d0001c10cd28005c0806ee90041c0800a7b2f340008088776100001c800a080db31000198807e08001c1376584802c084915d00004480160827adb000408817093e438003a985c74012c083aad50003fc8002244fa8002e2241fc00060804bd90008d080240805c390129a88048080110b001398800808004a375fc388094311b2000745298b8006008001253074d880dc0806b5900078083a4061568006c08007f7ad1560819001af40003008052b1011160800e081e34f00034480120800a67003ca080040c75a8000e0800bf50598f4801e3017c0004c0803f0b0296b880925d8cd4004008113dd000bdc8026,
  0x800fd10066a8827ece1dac025e080046953e4308028077ca00008a39e70000a08603e300009c800c08000490394bc80a820301c0050065384006002269400220801b6b0041d0800693d92c012e2e0018008e08009f506d02c81b6080035f00a5008012679374003e08002390209e08096104924004e38ae08002a080550d00beb480dc01c14c00300801ad5000fcc800208000830246f8808e0273fc001a08001390132e8801e5f9fbc000401f1ac007e08001f70e758880060821d510000cc80800800301035a7c802841bd7c00780801e95000d44814a23455801100804f1900d5c8828808000710788788034081b1b70004e0830c0809f910062b88018480978002c113680000c0854b3b00021880641bb76002400a37a00048081a35700009080026d40240042083178f000488801208008bd01ed6c80160800dbd067f9880200f96080024,
  0x286d0c00820803161013908802a0800a9359237480980956ab100002c80d8036adc035208008050095a081c205e08c011c080ae13001c9c8120080064117776c8046085ea8003e082d3eb000074808208015910796c880201ba768000a083b33b000174803cddcbbc0072074418005c08046d500235080220800f29006e348026415660001e08001d305cfd480420802c930041e0804016bd200026a4e91c01180806e81000ec4860e035098018004c86800460801aab006ad4809c080008b086de48014d7869c000408002bd08003590075cd001e6d64e8000e099184006aada91800320ef444001c0808021000e7c8056088778b000020803c08000e308006ad01973900900800241080049d00cf990010081f98b0008b88096080028d080040901d0ad002412d404003008009f7025074800808006110483648066caa038015408003cb2a5010801201d4fc002608047e10009a0802a0259040172,
  0x800b2300144080440899a8000a0839949000324800c43cf2c00420800047033d38803c01f1d0004ea823f4001a0af940001e08006ad0a00c4804c08059bd015e64803e2d07f0003a243bdc003e080e327000680800603038c001602c2680066080526d000ccc803c5cfa3c005053932c001c4faa9c00660eaa2001d4080037700778885de080010d0120dc801c08000a3058e6c80202d17ec00e80dfca4006209d0971000010805208068c50002dc80300b705400320b1b78002418000117ef64080464f4454000208001511c3bd0805a026b4c003a080999100328880180802fdd018828801e080006d0a5684804e0430800026c6d4a4004820119c001e080436900552880121d4a54000408027e304353c801408038c5004954801606a308000e0800e8f0022ac802a080015d069c088070081fa47000c78801e032fc400b0,
  0x364b4c0012115da800287f3788003e08004eb0aee0c80b808031430291b4800891eee4000a0802363003b58801e021384001a6909f800f40800a5700312080264277b40016972c48004e08000c7255e7c800c08001df1f1ed4803001ae140062b0359000e86fb580004a08108cd0007dc80ba4461280210d8fc28000408003fb01047080c80800c070fa6c080be082b0c7000aa4801a0803b5900ad3084264f7504001c46f74c000c0800f6b01962c80545742b4006008421f100003c8012bd7ea8001808001cd0eb728805a080024b50547c8012024720002a080049d055e54801a045f980046080c3130002348006089340003c19e4c8000621c83400a202d7c8003808006cd003de8802e0801655018fcc803608001a5008940807abda36c017a08011050230f880100803d79044358801e053ab40008048cdc0016,
  0x6e82f00020174230017444d78801c20812ef5001ebc80a0275dcc011418432c017a049428014486904001f4094298007e0801c3d0051448066038590003086c2f0001608227650000b4802608612cd0001888028080014b03df388002132c34000a08004930ca530805a08001af0565a4801802c424003608003292ade00800e08031b109b41c800603fb78008e0802029056ff48048086dd9f00008480747b8d14008e6d2e2800b6088a2db00002c801c0820cd1000e4c80da0804e2b00ccd0804c08001f7007d888032024fac00b403991c0186131a2001da0801915020114815a0809b1d000a38800803dbe8000a08011a51d2344801e29ac780078080245f0b002880320800a13a52b7c8052031e60000e03e02c00160d1538001208002a500843c820c0c4ea401d40801645002e048136cb0a48027608012df0e739c8050,
  0x1251b800a60801b59000b1c802c05dbcc00cc086ae9500004c806c08010510181dc8118080099b01fa048050080121f01fc84834004d2d400502c1aac0064080175d0510fc8002110588020408000df016a80833428d868002a14ed34001e17ed88002a02c9940006080004708003df03748900180801d7b003fa8800608002f507524c800e0963b0003608059ff0010dc8022080060d2827e0808c0574a8001ec8ca7400c608002a58c71c080340b19d8003808054b3008d2882ca08a1e401de020418008c021700034208004a9013d5480cc0804d05003fc4809a0a5210001408032e9002e788096044dec004804e9f4003a06f8b8000c08015d7011c408032103ffc0054032074004008b14c00ba07b6c0005452c968001408038dd006010800a0801087005cac801e05bb60001208030b9004ac48036031d700060,
  0xc1d5ac000a080009708000a36a2961013808010a301a79081b802efc0018408000a708000ef0162a903628382bc005a18f9400060080015d84fc808072080b7d3009db480a202145800ea020d2c000a01b81000800cd9f000102fa2d0000c040c680014049ed0005e08018a70bc3648092acdd70006618983c00460854b8005c0802db500056080400281a00018100000d2b63b080380380000034dc77d8009e080085905571480dc08056710163ec80c008002a53307d483a2363c6003487b7f50004e080469d00fd74800e2967c8003c080159b12c860804c080286100eaa8801a0419e4001209dc33f0000108048082635f001060804676dcdc008a07bf0000f8080003d080006510c1b100127816fc001e4a70b00004ae5388004208066c50044c4801a569c90003a0815ea70004bc803e193f000004080c9050069188050,
  0x1aaa0001601ea440024d93e24001e08000a7080010139b6110032080227f05279c800403db9c00060809509000bb88018080015d08002dd0838c9001276ab44002a0631b00014080015b8c4c8880461c358400ce08007d3002440813608092c30001a480020801f9d0028308010756630005c08003fd0150b8806408002e314e470802a0800251017f9480e6080118102be10812a08000bf027984801e080071310d880802c088029d000038807c080037700d9b0826608c956b00005c80b20800047080006106ae01002a08052810020048024042d5c001a01d4b0002808001c905f6a0800e08022ed0176fc8084080f0ad0001f4825808097b10002bc82bc1d417400021e0df0002e0801945004d34800e11df8800d010c188001e195d5c0012080470f0027a8800603936c00080442ac002a082b6f3000058805e01cb5400381459f4005402e5bc0034308d24005407bec40008,
  0x35ebc002a026118004212d08c0036309258000273c03400300f362c002408003df00461c8010080040901b54c803208037f10038488030141d780034376f50003008001f308003b900ff91002608006a30b68dc81020800e2f40d480869a0b4414009c080c7fd008b44806c1811dc00120804f490045d8800808025d90025b88070055c0800da086a05500016480041d616c00241bec4c0006082809d000558809008348170001f8800608210c700054c80081d881c001201e5c8002a080c27b003874801c0801c99029d24809608000351275008054080060d325428802662927c00300d339c001e080003d2cc8108084085bed300005883c60d5cc40004080003b046c5c853c08008230084dc804c0377c4001a20eff00010080032b0167108002080366b0054d480240524b400660802665000d4880a29ea98c00340801b7f004cec8024080145900189c8002,
  0x1eaba00010080046310dac0805408442930000488014048bb0004c080220f0125b8802c02438000a00213c003980804be30114708094080010f216a3880847ffce00006044c04003e0801cb700d048802a080061f0393ec800609eb779000008804c08185d10022e080f6080373f03b40c8144053004003021beec0048ad4cb4025804df64004e1214d000020800737ac7be480120800b8d0244e8800cdac5700024080044908004ff00b1090030036418000c0802c090a3610801e250bac003c080374f0092cc802a360d480088bae568001e0813f2500015c80ea080420503b058828a030ae4001208003c700d930850816f5c000740c1558003a087797700002480480800b890193bc801a023320001665df3c006c37e90c003e040ca0002a080577700d99c80a60b4f000012080b9390029ac80020800af30111e880dc0800d0f30ab60805a,
  0x81aad3001140801a2beadc002418ce3c001c0800bc31f93ec801e0814a1d0001508002080102b3d9b7c801801ff2400060d43f0006c08142b1000968800c07d32000a008004696d48e080bc0801115033ed880c008016bd001888803c080041b0c4c70801c0800a394b085880320b5f64001808723c0030149074052208000ef08002f901c88101bc07fb58007c089bd5f000090804808000250ab480807203149400860800a630b7530802e23a8c4000e326458001c08027c1012de0800c01aad8001210dd6c0018c4161c00366ecbf8001403cf2000b40800be113ef388022086f23300009c800615a0f800480800599c7738880c0080715101aa78800608008db02f5d4802c0faaa4008a08001a301e6e0805808004d50baed0800608004a301455c807802843400420803c5b007710800e081281500083c801c080261505817c801e082e8fd000060813e19c1ac0002,
  0x6101e4001c08dcb7100003c800c04cb3c00420804d270021f081620800175009a2c80120802d65003318801808001c900b148802c080317f02b54080401047c00066bc7e0400260800f6b0056388070c3bad8001208507400a22e8ea0004e08002ef07d01c8062080158f020080805203e574009e11f8a0000a08006df00558c802c080041b00511c8088c2130c04946bbe7c004c1b6024001808014b7004a1c8140080031d0228a4804208072fd006290800a0801d4102befc80204b6ff400b4080006508000c50500b5005e262ae80114085dc8f0000f08014080007108000d3026b8900040800ce3147d20801207992c00020801c3d007988804657be14000608006c513aa60801808006b92acb7081da4eab3c00320bdc9800600800a85172d788028053178011c83d6d0025003bb50028e080589701c38c81e602d438000e02d574003a0802221001878809c,
  0xfbe740020beae94005a08001b7044c3880462d27e4002c0855a400722b580000ee01df4c020a08074dd000390805008007c312aab0825e0c33a6b000004801690067800b62decb400420801aa7050d0880520841b7f00003c80140da05c000a08013450109c8803e30c89c00160804c01024ff080440b2a89b0000088012267e9c00b2080089f02f7008072080f1af004f14804853e434001a080006d080db880b80800bdd04fba8806e0800eef001bac802803cb34009201bff8011a08b4a6f0000bc806a1a6370001a0ddb7c00220801ee3006498800c08008bf050a00801e08017a500335480860cc638004608319f100008480320ee8c803849472c003f00662e000c608001f7370ce4808208009591de110801e0802897000654800e0223b8004c08000d30259e0803e528ca4000a1bbeb0006e08077b901acb4800aaa27a0006e,
  0x8321550000ac802e96d638008c080043f0ffaf080460802e9700099c801808075eb001104804a08f5d3100004080068b335400dc804f8400fe0807aed000380852808071cb0015b082aa080003b072204800c080025701148480a8023ba4000c0abb2e100000c803c0802c3504c1ac80260800e7113a4e88022072a2c00120800bc32707b0800801a86000b4080975b00f028801608001bb011784806e06c55000940800805044a48802c0809a8b0004d08004095e680036087df6f00009c80205b00b4005408024d700329c805208000c5045ab080960a8e1c0020089c0b50000ac8030164b6c001e3df83804560802e33005a8c8118080052f24956480b40800047660ef4818008119ed0001ec81022ed760001a02d7dc01540777fc0126080102512cee88014080067900d150808472557800540b8960000c082a2ad0000c880300a6a11b000008801627e12400a40811c03000cd4801c,
  0x157d10000c08043f90075a8800802e8b80070080016708001c100d72900cc12aa10009224eb040310080004f080041b0db08500320bcb78004c5f86b000440e9ee800040803bcb063ea080380800869d44650801e29ef6c00461c26d800ea04aebc010a1072c00064080166d106368800c090f6001d60806b110020e48028080e8190050dc801edb571800500909980036099f63f00001c801803c304001808000b3061ccc803c04ab4c00e2669000000c065a18012e08000e502b8ec8328080015100c9cc8044084666900012480280801e4f01623c812c08456b500015c811a0812b80188c612c800102919d8003c08011fb00543081284354600012080109d00ffec8028073d94006e0933c750000108046052464005c086bdef00005c803c080eac70047b4803004e7c400280801b4f01838480060472f800d208050fb00cd448038,
  0x21a14013497332401ae0d0e78000c0800d13001980801e080b2ff00057c80140cefec007808005e700529c80540802267004b34803c1897cc008204edf800485c122800080882b800700c28f800506f88a800c008001a5330aa880660800443039c4480900bdcf2b00000480100368c400300800b03019644800808008bf2951bc80583427d400240ab5ac013e122e6800a808000e9080028702758901b80b30d80198080030108005d100ce4901a408003d124ebc080960800ae51f351c80a2561df00016322c2c00c6080027740e4f88020080281f051c2881a2080075705d8048008080015b080033d01b40d007029e08c000219dba0005208000fb080028103bba50006080096b001950808a07b45c0006081c73300009080780809d550002a080140801337000bc88030080378d03bab8821c08006550030e080dc08ef18f00001881520800269005d5c800a836df0000c7c1b380024,
  0x800773010e788032080349708596c80d0154ee4009601b5e8003c03d800003c080011501d92880180801cf300469880c052a17800bc08005db7205e0818c083095500068880280847d610000a881080c40c800062b905c00069ff1b0009c08221b7000078803205b5a4000c08789c70000a480b224ed48004869b44800445e6be0005892673001dc081ed8d0008a8804e0541fc023213ab68000e080033b04409c802e025ec0001404a8e800068e07240064134a84007808032ad06381c801408018ad00b89c801e08001c1080044f021431000a0874f3500003c801208d918002a10e21c00320800755007a8080640818643000d988062080089b008b7c80160800cf700151881380803f79001ed8807e53825400b608043eb049f7080c001fed003a22af23c00280807dfb0002f480300aab2c0020132b2400100ef07c0060,
  0x9ce09c000a18e8f8005a2945ac001a08053f30015808022080223100d6a4802a0809fa3000168804a110f2c000a08000430444c08072090234300002480420800713011c2884c4080144501643080400563d001fe080058f005a54800c048e7c00360800257012090802c0800815009f0880820800f5965783480607c5bf4001a080c56b004600807c01c3c8000e0874eb10001c48054080c8ed000f1c802e0815ccd0002e8800e97814c000a01c338003c080018d08001a30690c100ba080411101677c801a158c4800be07ed4400080fdfe4003c08018c102e28c803a08005cb52eea0808019b16000d28e2bbc00600b054c009008017b3000b74808883aec401be080069d05a55080a01de2f000080817e45001e40801e083f90b0000748052080003d08000c57b246100082cb7b0002a18644c00760804d51000c90800e1cd69c00700806e7b00c564806c08035b7014e2c808a,
  0x801655001560803c543768005c60bd5000727aad84039608006d9d2fd60801608001c1080042d02577d00ceae9b3800a80a49e0900000880d60358bc0006080008308000e903801100240bb6680036081abcf000264800c0805a170006cc80c608010c90482b88216053f0401be165dd00004166578002a08044bf003e64800e080a2310004b880160800065189ad4804a080044f0045c880040805aef001dd08038040fa00042080063d03a9e4801c05a75c0002080134300b72080461b402c00ea04df40027e024b540370080116f00759c8026080065527ada8803a038c4c000c063c54002c08030bf072f2c80900800581006cf4816839f52c0064033a5c00600800167080025f027ffd00080800101080011b01481d004c08a67cb00009c80a40800df30026ec80607263ec01360524a0000608589970000e480d8355f5c008c080263b0065cc802203d99800780809851001758800e,
  0x582bcc012c0800d8d096334813608000ef203280811c06e45800f40800067086220817c06ff280064080025701b66080d45aa70800124ef07c002e0804625000648805a4d34e4000e0800107080024b037739003c080112d009a3080340800a49040b7880120814b790005f4801a20b7b0005425bce800520800b9b01845c80e00fac6400a802d784001c08039bb0046148120099d57b00000c800e7caa80001c0a0ed8002001c8f800b408021f50017e083fc0603280042080bfcf006d048070080065b2687ac808a9d4190002c0800d801e60472cc002e0806a07004890801208002574da26480660800a6f12edc0800604be4c00540801d4b004b54805a12d00800380979f29000028803a080455500c1ec800c0803865000474805a0803d3f024888806c084b44300015080ec0bf6680010080029304fc68801403a390005a08038e100364c8094080013d0f465c805a,
  0x80463d0029e880482d1ab8002c6acc300010023eb0003226875c0016084a20004e080183b001f2c8012035220000613c58400540801e0100c654805a0800e7d007de88024080348b006690801808003d7059b808054080753b0028f880de08029d702b6448030056de40080080071f0028b4805a080032b0087c8801c0800757007890801a0c3510f0000048004024654000e01e448004e1bed4c010812e434004c0a09ec037403ec5402f21941180014080b61b004340804808024430014f080580800047231f008038080156b1669108040032010002008100ab0002308004069a3800564fc9b4001c086574100006c8018046ca40026a6001800780803fad0004d880ac26efe000d408004d50c4b3880a653f21400d201abf8000808011ab006088801608041150023dc802009c72400420b1538002a0800cc7009d6c8078,
  0x80008903a6bc8002080fe4d000b208028080019108001b102b1d100560941727000014810e080015d04b2a8810c08000671e141080ae02c1e400141a07a4006c08000a308000fb407dc5003425251c000c085721d000054813a08046f9000f208016293d6c001e080227f01b738804e080107b4d16e4806808011ef0cec9c801c08059f500e664803205749000541f485802ca081b3a10020a4836613aae800100a5a98000608001c103d64480440ac7b4002808005951ac0dc80180ca07401500422c4000c0823add000474802a99b8c8006c0800709216e70814c0200d8001602d35400080800f43001dcc802a075ab800540803afd000940801808002bd04ceb08046080f77300492c8026d25bb8004008043a9026568806e04edb4004651c690009008001672ad3b080fc08001b13de70880e00800b3f003f8885040800dcd00cf508010ad1f90009690b304001a0800ad9013c90801c,
  0x24b1b000123a1524004e0805d190131908040080059f01011080f0316dd0005627452c000c1dab8c006c3677bc008408021af01d59c80480803209009f44815c0801a8712fdcc8504024b5c003a08020ff005c88803c0888b4300003080060804fcf0004bc800208047cb00064081b608e75a500004c802a081342d002a80801c0800f434afb988020080eacb000208804e080268f004b5c80846019f4004608021f10007f880a20802f0503840c8038119e8400acbab18400300238bc00ae080024b00bc10801a0812ea700047c8052570288001e0800097080016105049d00442cc4c4006a080161912d1a08012051ffc0020251224002e080040f0e9160802a0b8f8c008c0800e173a787c80e208000d302541085c40804be30039788044325420001008033cb03c180801408023dd058978800a080ac7f0008dc80140529fc002408003df25fc348006080166d0abba8801202999c0040,
  0x4d6d18011c080252700c3d080180800fef05770082945fe4c800480800bcb2943e8806c08134b7000fd0801e2bfb2c0060a5bd2c00103eea04003c080045d1375a4800c95bcec003805d0c4002e08119ad00193880140800713196eb0824a080444500a104817c0467bc000c236b54000a08006230ca9988066080474d0009b480560f78a00016095d840084bddeb4002408004eb0aa244802004d41c0076459b880044081270d000310802219f3bc013808024430a6e6c848e0800773003020801e0800c25021f3480160304c8004e01b6fc002c0807589003044801821034400040804417000e04800c08001af014184802c10f5440004081b025001ecc800891d534000c18965c000a0801855003f188020080b3030030f88010080006108000b36cb269000c080011b080013304faa1002002ac20001c080373f0235388030086e10d0001688012080002952e4bc804a,
  0x10b4840024082197d0000f48006080151f003d588004037200002a23445c003c04356c001408016b5008e1c800a08000e3080010103cca900140800d8504beb081a408024c5000a7881120839551000774808c9582dc000a0809cd7000588807e06552c005008006072eb5e480120800b99a0a6c880520801253019f14804a8e2dc0005e08006f1019fbc800c0800ceb041fdc817c08004253e8d0c821408000c7080013d039085011a05d828002c08002d71357c0805e08000c506a4ac80620800b9b1214c0807005e0200012080787900aadc8098213ebc00246c2b94010e059cf8018c08009550e30b080463f471c00f8080296f003c7c80dc08164050027fc80480b9cc4001e080003b080009d074671001468b9b8005a0801b9100f64c80580800e5d009c3c805c13d68c00ae088f3002f208005d5169bcc81984b369c002a82cea801500801bd9002ad880020800a754efd54802208a5239000060809c,
  0x82071800d2080bc5d007cdc806a08010e7014970800e080493d0005cc8052080c181002490806e080001f08001370860ed02b006d8b4012c0813a8f00180c804208000c70159d88074080013d383fb080781151c0007c0801c55002598804e1dbd04000808056f300044c801692b4100050076910000a02c3ac0002080658f00d388806412b430000808e7ca1000020807608001c104338c846a081053d002da0802208009ad00d47c800e08001910212c0807c02f478006e08036e900269c810260056800180c01d8004608509230000cc800e0825753000830804602232c002c01d75c0006080411503892080b808002d7006ed0801e1dee0c020a1fb7e000a41a3af800463068f400140626cc0022a0de20007808078d3014df0802419a71800f0080007f036f48800267bf74003403450c00620857587000118803c080044300dca0821a0812faf000a748428,
  0x8d379c0048080015d00eaec80284ce92400300a380c0096055fb000780800c5b022620801408034450214d8802808c039d0000a880a408000d3881320801c08049e702bdb8803c1c1f10003601da840038084f4e7000064807002253c0014622e04002413070c001635d1080012026a540006082123300037880aa08003d73d72ac805e0800313014cb881be08080e700050c801012cbf400362582100074080268300084881260808bd500a84c8088046e2402e802fc34013e10aa00002611092c002808c76c002a853dd0009208060e900ab5c804208003f1006ae8802e0800f471695cc8026053a400024179d9800280879a8001408013af00da00803616dd94000c088aa3f00008c80048e9c8c004223c2b0003e88fb4c011456a41c01061a70c0017008a8ab7000020802e08001cd02ae94800e,
  0x23376c009c0803c530048b480ea0dd1d8001e08af1e90000848008a41d0c00be080043f08a93080480b1ea0007868e470001e170c34001208003770051908014081495d0033b880160800fd1013a64800c2e12a40018082e6b1000054801e081131d000a68805008006df0023188028080d6ed0005b8802c08010030028108100080044f812f70801a300ae40076023bb00008076ac0008208107f900119480ae08014e300fde08146080033bb69824812a219480012e08019ab0010cc8070080060d0de2f48008080634f00f6f48012080b8850076f08066080a43b0003d4819c0800af1002e14802a507a3800180574f8001e03ed24000208708fb0000c8800c080abb9000fb08010080222100a35080a208020470e1b04801e080229102eef0800c21a7e80066080358d04659c80240802c0900f384808a57da70002c089d5800d2d48814002a8f810001b604d35c054c,
  0x243268008470f970005a081f18d00007c804e1271e0004608002f9021ffc801809102c003808003cb283174804669b478008a0801bd1184b84808408001af04f68c81160765e0039c0583a800b23d49c4001208017e90019208002262a14004014c1e4008a08003cb020268800208000b31a8174805a080144d0557f0803a08140dd0001bc80de01ae2000b0080028d078a00802804eb1000320803f650008848034054054007e0d903801be08d10b10000748012027058001602fdcc00420800dc90090d880123cfaa40084080072706c5ac803c02702400ea08003d7011220806c08040eb004ff8805608000ad13f06c8006080013d2f345081d408075fb016d388030080116f0cbb8884860802ab90018d480480252ec0018080e0950019ac80e4d0b5fc000a49faa000300800c316a9c808050065fe00022029cc4000610c8900066,
  0x801a4d0009c080060801f9108c9948006080e683006e588054170b8000f02f7ea0028210babc01f808006ad50c2448056080002b080012526a201008409f5a8700000880340925b00008079d80000c080082309e88880780806ff7000388804c521ca000080801231006730800a0805957026c9480e0082097b000bfc801e08000a70dc7c08030082feb500082080a80806ccb01b25080c03132b00076080baa30014c4802c1810c40012034f580016080080f04e05480060800683009f9080241184b8015c0804e85027ff08002080c15b00029c851c081e87d0002a48010256fec0252080022308003d10079b100ba0803055004a04802a0800175032e38809608008a5005e7480122477e80048082e115000078800802e1c800a00443e8007e0cc264004202fc8800500816c4300110880301238a80028070038001a20aefc00103c288c001408002410230148034080031300504c8026,
  0x8150c1002554802e08304090001f88084080022d080036d00726102300251c0046c08000df08001fd1b3ee900a20808551000d8c80543c34140006080051700531080860803659007e748006021028001e080e17100010c807e0deb2000300800acfcd9b408084080178d00534880c00808335000428801008019fd0156788048182bf8002a08f4fc00064172e80054080033742d8008050080013900d220800c0381b801907e0e58001a083b4010001548112b65650017c0a7e49d00000882020d58dc00aa0812bd5001a8080f6230c540136091f9800620802cad043574800a0808f830008d08026080015d4db8a4800c080010f01982c8088080004f03243c803e08023c5009ce08016262f2c00ba08001151db2c0800c3f7a28000c080dc85001650800682670400860800ffb000ff8800614d6a400661b986000220800b15011bec839822efbc00407ab254000e89bdf00028,
  0x90b37401422582400090029be0000208011a70073b4804e0c5c000042084dffb0000d48004080028d01149c803c0819b350002c4800208006d30024b8802a0c8a2c01ea08262c1000090802009833002560780cc002602735800fa0800bf54c0a0480fe0b3ace7000008801e086f54001008004ff91ac94807837f44c003c0803c6b014514803208025f901568080fc1217a8005a9a2f44013210ab10016c080ce470002e8801a08009a31b259480a049c0740006080007f08000ad2a48a9000ec31184000408006fb11a87c80120800859c75510804e15362401ee085a1800ca085008f000084801801a36400b42cda8c005a02887800189a25e80026080049d0129448192137f48000c0800f0d00a7c0802e0800373080048b0056f5006e71d158008202441400480801a21003d7480ce08da73b00003880a09fcd98003e080bb090001f4800c,
  0x39e7880030622118001c3e7900001e0801b9100159c802c081045d000d64806a208db80038040f48003009f3c9100000880604193d8001e0800ceb04ddd4819c1efa1400f20904d000ac080028706afc88134037db000c007b1700100082c509000a5081ac073ec8002a06b15c001c26e44c00200622b4001c03543c007e08050c9006be88014080c4870097f0801c08ef380120c3421800e608002bd006eb480b216efa80032026c0c00220800a3d0094e0807e0803a6d00348c800608002b3066768809e0800949001d54800c0800b93008be4804608027ef06a998820410000a30a401080c8085efeb0000a081ae080406701be7c81ac080099b00dbac80e808002e3c3308480305a465c0020080044f0a3a0c802208001cf009048801a100009d0a5424805e01ac28001408f4081000020800a0804f19000e04802c080016f02179c804c08002dd02e7c481ac,
  0x80b98d007f5c802c08a90400060802aeb0d4fc0810c24cc1800380800a67006098811808021b50037f882a02ddea80168080157d01cdb881080de588018c08019971482f080020803a67050cfc80c08eb364007208090430001a880067fdf84008208001c100b088805a07b41400440a405c0030098ef4000a0801a2f008778804e046d04002009a48400780b1b5c00483908cc006c0800e7d0b359c80ca03762000206216200018114290002408019ab0046588012338b1c004863be84012008019b1005d04807808055fd0143748172080024b0613e08278374b10002408018eb01646880300803a4b010c28807008007370147a88072041afc00ce080d8670072388040080127d0060d8804e0802519002004800608003f176a040801e080070940bc2480500821bb3000764813c080a3fd00071482b808001e700d5fc80ae08000bf0211e080320800293080038f01966d0012,
  0x80222b01805480ec49c4fc01f208147050001608016080019101c224801e0e2a58004e080015d08003ad021c6d000c1c691401b8166b6401720754b000540803be30037388068923888012408000d322827081aa080268f000a8c80f2d795a8002408020890f5ad080101bc4b000420800cb507236c80500800751040dbc801201ac08000c28c0300028083c5db0001e0800808153e30013f0802403c78800d60ab5c8500000c80e6093bbbf000010800403c0180138080215f0032e8804e42c8ac00da080094903a1388046091557d00003c8030771444021621e79002780800301370840808a02ff0c02763e36c0001e08003b901495c8034080812f002b2c80320807075010e58802e0800fd3077b8c801e0813b2b0005a0808a26bdf4000201e5780066083648d0003a4801608c58010000308086b6fa2c00be08002e301f03880de080534b00210c802608092cb003380802e,
  0x803b450018b883ca0800d1f2b1ab482b40810f0d000cd4803a0f13c8003805b64800060657440010080164f0052448014080080501f70c808440438c004e077f6000220800d3d0013a480060267f000c6031ee4001a0c8bd00024032d980046080684b010cd4802a08001610568f88044080062f003520805e6fed24007408e42b3000014801c08011fb005214804a080058f006e3080840805d4f000338802e49ccbc0008023b3400467c01d0004a08032b706454c802e1aa780003e0901dc04067b202800a24257e4054808020690007848018781c64006a08017cb111ea080320db79400181ef79c00421dad28001c080051b454710804e05175c0018ceadd4000609dc38003eb2ced400100830d3f0000548002307028001e1cbf74000a08000b50172c880c80921799000028808a044a8c0064,
  0x1c800003c253968003c747bd0006048cab000180800f2500552080cc0851e9f0000d8806006c078004e05022c001e984e70002608000a35a4c0480a0080817f00ca44800c112f2c00020816813001bb880120828c130000bc805808477350000b48008089d29100009480b808000671a7504819a4ca440006c0800b47002a5880ac08288c10001b081e60800557248d9c82900801499045f2c815a01aa9000a80801a9319512080902fc2800032080004308000f105131d004608027370070b08020219910001e13f66c0060080bc3b0044fc801c02c454002a11b908000c08009f501b5108020550cf000d808003fd0193c0801c08f23b3000018807aa25a4400a20800905018950808e081684d00014480260802327000cb8801e0824a3d0004b4800c0803979004e2c801e08539410001888004478c500104378758004608026c30011f48024093129700000c808c080617900064481f2,
  0x808a350003f0804a3611ec008e05d2a000500800e8706d1008016803afc012015bcc4005c0ece6c006a34441800f20844aa100026c8252082f07d000080803c0a550803960800377004814815acce1a80014080005307e800807c0800cb560013880380800061025e988022031974003c08000bf03549c802005f4940004081b425000e7c8018080005908001b10bb6bd0012080010f6c1ec080680803995000c10802e1a241c008c0866ef500008c801c08034e100636c800608000fb080040700e959007e04275c00660801645000ab08048080038b38cee0818e02827c00f602c978000408007c3060ed0804e080a9fd00666c803e7ed7f8002e080090705acfc803c0784d40002701b6006de080136d01d24c804008004b10f9f84800615eef8003c08c8c6f0000608018683250002408001cf070d5880420ac76400680800e8f01825c802a35db80000c9109180034,
  0x8a191400ce13c450008a032c74001007cc8c0078afd76c0006080025f056b80800808003050d4110804c6f301803bc5a92e002dc080038f02c3c8807009a900b00001880300d0b48009230accc00521000029900f60801e080b9ef003b4c80d40803bcb00073c800c0800b1507a54c822c0fa4c4000c0800eef05697c8012081b7130004b0800840df00001003cba00072080061750e83c8050227444000408153d1000984800608016150019088038220408003608005e7029a8c802263541800081a1c88003008009f729aa8880be02964c008c08008ad006a8483e80fbebc014a12ef40005008123230000e0805a1d5994002a0802d61007468801c0805675000de0801a94034c001808199cf000214803402dfb4000e1506280010b547a8007208004190befd480140800e210ec5b4804244c078000c08018670061908070,
  0x8188750001088006080075700336c802607e6a000160800655003f6c808a3206a00098066c700024095551500002880040800067037f208012126354004808012230e7264801a1b4b0800a83a23080028080032b023178802a08008db00495c801e08000c7013038806e02984c001c20cb7400aa122360003408000a301a0b8804408001fd0800397007a5100160809c490024cc806c08036d1023db4821e0802add020030808a192fdc001e1a25e000843decf80028798498001e08001a5008d5480840813cc9001044817c0270bc02d6043d60007e230a4c00e2c6af200014071f98005e0842233000054801820172c00240809b2701056c80600221dc00440c08fc007e080fe63000e0080b41000025670808801008003cb01a748800c01caa0001208409f900003c800c08168d100039c8062083d88500046080460800b7b00a8fc808a0801c55072cc080ba,
  0x800dab0075c0800829eaf0001c0800ce51436e88068082b8ad0005a880600800dfd76c4188004080004908000977121a10006707064002a080266f09ba0080360822009000a5c8008080871f0001e480a80f65cc008e080003d08000e967bc7904084149780012032784005a5288d0000808000ef2522e08054558de8004610df1c004a02f108004c09a5c0001e2f0e44024c098f959000024826a0800a6701add88044080501d02815080900b1790006001caf0000c02b9a8004805783800100878ee9000048800c0800e3b141f90800c0804db3007f3880200658b8001801ed280024178a00003c0800c5b005798803008003cb08009e300404900a2081190b000f7c808208008cb3905a0801a10a7d401d40800eb103d3cc8046775bd80006080003b098ab4800e205130013005349000240800265007428824808000c1022b38812008272f30000c8846210510c002e,
  0x8021b5146a84800608025190ae7688078131028001411602000300818067000200800a49b69c0048112b3c00540c0d5c003c08163f70001d48032036398004e081fa8700172c830c2e51fc008a47879000365bb55c0040080487900bde4800c0800bb709f9fc80300801e130008048006080bcff00ab60803c0602880060d820e800cc080ac1500b430803262c0ec004203a1d80004080139d3b93a0803677100c001e1cdad800661065e400080b4544002808028bd081084800c080299b000b7c80440800ae501576c800c08013430288d4800a0800101012840803c08159cb0012488026080b9e700072486a808015290aa9cc800c09d23fd00001c800a080021d00a20080420868b0100012c802608002dd005ed0802808001672540a0804a11c144003a08046df004038809608008590574a4817a6a9ae800cc09d4a000b07d63c0000602b1cc003a,
  0x87255f00005880dcbeb78003b6030644008e08092c300ca38808c080e507001760829a08021fb000a3c80d61000017080008b112501001e546cfc00080800455005fe480be4e28c8000c0800409027960801a08009ef0033f48096dd75c0004e0805c33000cc48088081a64d001014803047b01400080800bc300dc64803a08004a901785080905e2b1000240800397197688804a085f563000034803ac41940006c08c2261000018805c08005270048d08198082dafd00080082340360c801ba08000e30169d480081f315400480800a5700325c80280484bc004e08002870082388006096c01300000c800c054f2400ea0937200006084481f00003c802a08003f502acc0803008002831e9420804e2541fc0002081d75f000140801228cccc0004208eb4008c0800e1d1605f480b2080022302c7188096080160927c324802608047ed007660803619e9440378080275f00b41481e0080403f000d848040,
  0x8009350d0278801803f9780062080068500b83c82265851c800123b50ec0036080121d002388805008003710e90f8805a082b7f90001b4809c0801feb003d04805e5ae0700050066eb001da0c6ed33000004807e0418a000460b255401020837e5f00009081e80800097080035f021e810028080004313af10801204959c00180800bdd3399cc802a080001f118e18800608004d5029ff480140885f8d00015480be0808bd900070880f01d9b38018e07e79c016e0811221003800805e158e8c00660f0f78001408002a5b8df30801216dc84006a01e97800080296c8000c080493d0010f0803c080999b0008188054080b839000310818c0804831005af880283fb0e8006008002570800347027949012c0801d75000870800c0801733022ab8811408484010003f0802008011c30389f0801c82b16800aa08be33d000074803c080154100140c800a3dd4d800360800709cbb08c8024a9f56c0086,
  0x8005e716d2bc802c01a01400220804f25000558822a1274a400587b825c0234080189d00d59c80380833755000604802a01d61800120800829087d84800a0813589003b10801408c7f8002a7df33c00341c4b8c004230c8e8013a0800c2f0031e4801808086410001dc800c080008908001f7104f8d0046020940026c2c3a580004081293b0001208008080112704bc50806698c65c007606a128002016c1f8014417d490005ed8306c01a402ebfc01ac79e7e4000a08000650800067b07a210048080122b01f830804405e358004805730800160805123000aa480aa0c5768005e1713cc00fe08004493da98080246444b80036086aaf30000ac8006159440003c08078d3012b7880540816a770000e080ca159444004a3ab81801c608000e901289481fab8acc8014408036d1009e5080580800035080033b052441001e0801f0f00792c801e,
  0x1d7d20000c087696100007880620804a1d0017ec800608002bd080076100698900100c6e58002c08002d7023540802282bbf4000c0800971036b648002080a3fd0001a08034142e480012c7f3ec002608e99ed000028811208004c103cad4801808006490fd9a480de082235b0001688026080028d03c8bc80280802ae300669c813808004cd21a14c81580828ed10001948100080021d574464811602e3f0009c078d8805a4779c1000240802eb7001d288014519860003c16e2a80028273078001e53207400240b949c0002080065500e390801208006790033a4800a0d0728005c097660000a080e339000a44801a0800e5911883880641c9b30003208017ff002584801e08005bf1038b0807801a8c000060802d71000764834608006bb0a5be8809cdb25b000de080004308001372a64bd00360a4958005a0802e03000f0c80bc080010f01c024800608022db028cf08036b730d40058,
  0x80020b0073508212a880cc000a3755280014080002f08000f1091ff100160800527603aa480b40a69b4500000c80ba861b28001a08009430fa25c801c0822c55000444802008af140024080c6f100148c808408001f308009ad007cad0070080229d02388c806808212ab000784805a026198005401a200003c080068301d468804e08027170031c4810c080061f33d194800e04748804fe068ac40040080769f010a1c801428d4ec005e080d2b3000408802408000e9519570806c080085300a1588084c766500056089664300008c801e49bbc8000c48713000060ee744003c32517400a20800049053ae8803602b7e4002409f574001e080364d002be880900882819000058802e0801b83001fa480440800529025064804c08004cf005a6c801e0b0160007e08223ed00012c81266efb980030037728003e5f40ac017ad5d53804da1643cc00220298500078,
  0x293a0800300800cfb195568801c08003b909f0608014c30fc8001e081d98d00008c803a08037010158b88020080099b35ed78805a0874e670001cc801e08001b10418e8803c0443e0000a080017542912c80d4644adc00120ba400002808043e700d6b08008080202915c2208048634cf0036a1ec84c01020804eb5029d18842c08002dd544b6080500229c000121a81a4000c4ce4c4002203c8400074080141b0a07f880180cc788000a08001a3246edc8024080028d0800455008e45000ea9f43000122395f4002a9fd8e8001208006ad0080ec801e0801993000ef8804e08011d70485bc801808035bf0051ac8046080774b000900801208038c50045e4800c0800fbb003a44806e53cdc8001e9ea724009c593fe400480801cc902a2e480c4050bec000e0859b6100004080bacd51ac0034080191b23c09483501b47bc02020800269006b4080788370900030,
  0x800049082bcc826a08002b30087c081d008015670011e0804c0809343000378808471e0800008080374500c11080182c9b4000340800577013f08809c2a35a0008009e4e0000cc07358005a080226701ec44801208008ad0527f0805e080046300690c80305df174001e05809800aa83d9d4039a0b3f70001a0815623000cac8016116bb0002a3de3cc0014080025900a6dc8012089db73000050804008011fb253a1080ce0803dc104388c810276c3f0011432f55800580805a11003438804e6adc7c00081ee93c004823611c00220801d39006048c006dd1c24003e0800ac10020b0822608599dd00005480f008001e7080048b009415032a080065b1cee7080ba046d7c001402708c004c08027d10107dc801e02e620001a02cefc0054da43ac008a0800edb008ff080520813163002fc4804408008cb36098c804278a4c0000c2995280018,
  0x80145900a054804608003d7004e008008079a90001209448b900003480600800f29001394836407d7cc004466137c001c6dfbcc002a0800f6701d3d0800e07800400460801af31538e8800e02e82c008244b1b800500801349087c9880480800d8108f13880340800199b4e130803c080bdcd002e98804405cf3000e8080010f96e70080da08017c90148ac803a08023b104f008811a08091c9001eb4811003769403b408115a90001f480c001f114006c08010c10192bc801c080055706d284801e17cb50000c2f26c8002a0804b5903d2e4801e1f387800300894871000078803e0808c27008c24800c081a91b00025c80120a639000488e3c00008a0808d23001b74808e0323d0001a08a7beb00008c800c6b94a401ce5d7a48007c08071fb0002108308080154301dc2080100806ac100ce40802a0803be3000f54801e0800a6f00f8d08020080035b080040900b711001c08019c70009488012,
  0x802597000ed08038080017b08db6080b81efcf0050c0802f57012bf880f0337f2800781000017080007f58d649000a0a023b100000c801202ee900006080025f144e04800e080634f013fa8803c7e3530016e0802b7b00945480ca080002f080011920c1010002478eec0070080016f00ce3480120800c11002ec88044036d30000a0800a63111d2c815252a2e80016a57d64000e06c8f0000a08222550005f4803c02265c006e0b52880018966668005a0802cef026c54808808068b10028d4801808152f30002ac8036080121f003e28800604a94c009c01a0ac0072081193f00123080980276a0049e38a124003a142710001208007c3971acc800e0801279037d90803c2a4c28002808f3d9d00004880501052c8015a1bd2540368080263f000dac806408021d7000f3c803c48795c00440801d7b000814801e06664001069c5c34000c042d5c00c8,
  0x80077901dcb88338080169f0e588880229047f4001408134ff00046c8072080e401000e68804c08003f107d6108002080788b0006f480520801b9d0646388012080009708001df09180d003e080253d0f941880469bdfb400840802185024624808c0800c110028c480640801867015f6c80420804973016cb08008091063f00002080280802fc3065550806031a4f000140801d691c30488042080119b0b500480180816a150002cc8036081dad7000088804c0801459006ed0802608002e300f764801008050c9003c0c8048081bdf10015cc8264bf54f4025e080359b005b50838a08002772e8b04800e028e40003c0807d1d00ecd8801e0918a7700004c801e36c0d0002408047510006c880360802cad07e63480060805dc7002150801808027d104b86080180800d4f001c9080780804601025c40806c0813fb700011880045669a000180806703004050801a17eba400046071940018080fb2f0011f4800206d0c0000408001677e190880020804c2100049c8052,
  0x4b61e402760852dbd0000a0803a36e0040014039644002e080787900409880c8080025f1cdd98808201e2c4002c297cc4000a01e4080074080292300080081965c4f54000e080832d000638800a0807d330001ec802c058d5c004035339400120561a80062083befd000074800c080095912e8648028092bda100003c802a15c0780080080179b0019288118b3ddc80192088fa9100002480320682d002e60812a0f00423c806c08001d36fad3483840ebbb400de9414a8003608000350503f4801e210f60001a09f6bc001836f9f4001013b1bc0086080052724b950802a78044c006c0815b890000bc80160efcb80008082eb8000c4e52f0004604b7bc00b608039a10093b8800c0800ce31f0e4080721bd3dc00d6176eb0000c0336d800380800209878f488054446c80026a0808e690006ec8292,
  0xb122e00026a6a90c00160503e800300848b8000208133c30009ec803a080003506b8b080480800c91097e008020080332b0020c08066082793d00045480d608000b502d918802c0c7130013e52943c002a03806000ac13e3a800ec0800287123e5080f408001752598a8800808037a30096b8806408004cd004890801ea8e3c4003012c0b4000e0804e9b0122a882ce08013d530702c806c0800d01212604819a5a8cf0018a0800d2b003654810808002390e8f2c803e08009050055f08012d6c86400480802c6901c0ac806609e63000601253500004084437d0004c880b40a5a800074b25a88000408043a90371d0801212456c00720d156801c808001b105b06882960806a8d000284800c5b1204007279ebb000040802d1f0080288006081a9450007a4801804a8a40012524b08002c081c9750000d08006080d56700067c816c08011d700158480b0,
  0x80095928a40880422441b4003c080386505926480180808a4f0001ac806002dcec02080643ec003c068cc400c20802a2f003b0080760558fc002c851fe4008a0801549036c288082094ddc009e042b08002808000e9028c08800222f8a4003a72dda000140800527002e18801603ff54004e0801a4d00a410800c01f45800120f747c006c0800d1f003dbc803608004550080d08014047858001c0bdc900066080374901d124806c0841af100012c80440b40d40156080027702fdc880a808a32800160800907176c7c802a08000673384a8803e7edc24004c08d3b1300003c81fe080091d08392880e04ae1f80064080b07d0001b08024111c7800e00801aab040d18807608de17300006c851e3d86e0000c056ae800220578f40098082e68d00076c805809ed6c003e929d98002a0810c8d0002b480100801d5308214c802a,
  0x8714650000d4802a0979d0003a1ac04c00f202a2f80006cd61e4003a05c958001408245c50000d0800c9af17800482588c800240801613009c80804608227d500062480c25ab8d000a24eb42c004e080161b0012b0804c144e5800b40800199633e708002087036700006480a869dd14001608015430a5a50801228c1940050080009768c7448006080023908002b30084410030095452b0000208076080040700bf7c8044080016f080018d011a4d012419ae7404b2442f40011e0803aa500042c809c0801a93032ea4804e022a7000f008004270038708080b7abb0003608006f10035ec80c408000e3022f7481263fb13000120640bc00320289a8000c0722b0000a33477c0068080015d08003c70274dd00240bcbe57000004801250a1a000120808c8900071c80120803463004aa880a608003d103495c80b401a64c0018c049bc04ac0df8940012,
  0x8000b507f8008020080f8e70001c080881d2170022808023ad004560837208029e300ba848204156414001ab356c0001e050ee400105c2d9400180800fd3033ad4801a0800de501a180803c0815da9000c088028511788005a08001af05085c80140235dc006608023f3018cd0801208000a3080013d23b1450018081c27700016c801e080a321001d80805e08068e10013148002bf2ac0001e08000df0a7a44800a3bc8b000028a391c00420808dd3003128806abcfa24038a090600002608028d901f30480420801c810dd330802404c5b800640800053154aa080980801b23006c108012080f9e9000154808a02831800a23450bc002a080092b016d20806a4438bc01921bac3802e8040ab80032264b8c001c0556d4007ecb07c0000e056c3c0010a9182c00688d1d2c001e080083331bc88804c0800a7f00a860800247de84000c,
  0x24dcd8004c05cee0000c080080f00f10880aa08001994dbbf481862e964801de08002650c18cc8288024f3c000c04b294004a0b6bf0000a0801e4f08f2a4801407e944000601f5b8007808a363f0000c880160802443000f6c805a27f528006c9c414000500806e33016760805a080877100184c80b8080161b0070a4808a08020510622f882d06b85d800326a7b0400423f64a0001008015cd2cf040802608412570000ac8030080038b12dbbc805401cf4c0474080227f02d0a480a80c54937000004804e08019810015b8804008004eb1c1478804e08009a3a3dd548038080281b005a7c8040ad40fc00620576e800040af2c00054029a78000c03c7800086056864004208080e700965080460800283023d0c801417686c0046080076d037b9080140800b1505ae3880340805d950007e080304932c0001208012d1000fcc8056080b14d004c308178,
  0xd2b1000a2080060d00fcfc80121a08c8010a175d44000602bad8012c2c05d000f6137eb4010e0b4cf800660800d8d00253c804c07110c002a082a68b0000f08012080065b0123b480483e92d4003c08017b30951b4801408006f100b054802a26b1f804ce108db400d216c04800640338a0003c093438001e0802b990660cc808a08013d5008a48802a080058120e9d4801a080011b00f49080221aa294006c0f0fb40020ad896c005a3f9040002e0803b81014b5c80180818a4300077480248fbb84006601a220000808001f70c3a308096558f8c00040800c2f72e7e4807e0ab2a000360539f4002a080008303ada0801e080aa3b00015c80540803d2d0074c480560807e2b00a9f08054080085101ad58802e036d74007e154410000808028d5001700823a0837dfb00055c816002798400320801fb50009388018,
  0x599e800121cf4f4005a08000710a54808020080001f8fb9c080a8080032908003b3016c71000a08403870001bc801e08027c50058e08090020e800008086a0d50000508016080c5fb0039fc800605f38800060aa239500000c8036230c40004803ea30004ea68abc002030113c002a0a5d00003c3c47f8005a08011c5001124801e0a885ef00000880a0080075127c558804e1af25c00bc3fef740072080001d0d0ea0c3480800a7f01fd90811e3a608c0068059ad400707a2d4c00142cf96c002e0801bef0875a08018080016f04b09080120800c0b01601481b80f90bc002e1f8cc000323c28e40022102bb802102f1b8800200803805000e08800a0804e0b0007d4802408619c0056064c700010b34cf0000803d000008e080e0270001a4802cb79254007205dbc801aa01df1400820800241a8abf08030,
  0x18c8740096080022354de40803c08010e7047018801e080493d0087dc805e0802ba50008d0808c08000a31e8b4880b413cf10002e0801b730070448036028b48000e13b05c006008003fb050b9c800a0803fad0081788062067f4c000a080940000c081262b0011288024080063d5ec4a0807208000e9014a6c806c0a022cb00000c802aca83300030028e90004e08001bb022a4c802608051a10321e8809a09bc45100000c813e081ea57000438806e2355dc0052080817d001d2882be6888e40108080016f1dbcec80f002deac007e086e281000150817a08000fb00e9f4800c09da4db00000c807e08000bf061b488068204a780006497f8c002a804f38002a0800d850912148058080046901949480020a47500090021f100024080afcf0045c880b4080358101c360802408061c90010b8800408006a3007dd080ae0800b290058748018080265901035c80aa0801021027e50816e759c94053e,
  0x8001fd06877c807208002c50d57d0811e27d6d4004e080af7f000198802408004090072f0800e0802f27015e748082080013d019290813208cded100005480140805345000b3c80600801df9000adc80640800aab2472b4803c17099400b60800283014998800a7eae9c000c065e44001e06849000a40a6be95000008803608915a300001c80a6c678f005c008003470073f0812c08010c9065f188154080c28f005eb080d4080247f002588800c0938b45000010808808000e91557c0800e1bd54c004608016bd000c1880300801afb018258801a080011500e62480180d46cc00060955a8001608000b503d20c8012080015d257bf8809008000610763f880a808001cf7ea6088014d0dc200040bed0a0000e0827031000bb4801e02dbc8000a080034702bc2c80386d7674002808002a1016a7c806c0353ac008a01f33800de0801d210007a480200833c9b000224864809ecbc00340800f0d12abcc8074,
  0x8007370fb438801615b33400060800883004920801408009d90076e8801808065b9004ce8803663465400b4083700900025c800abec7a000200800083065860803408a43f5000018800c0803d910026a080180899191000030800e080cabb000124806c08018eb0100cc8232080c6f1000138821e083291700013482b8080080f0ee71480e40800e1700147481c20812a730005608028042870002a1937dc002a03de48000c080314300567080240d26180014b16ca0003a080064dbf9e5c80480804c7f00a3d480183b95440032080524300ae0880061103b40004055d6400120803b2101e510800cdc4568006208120e900013c801e4180d802c408001f300ee7082520ecabc000430d71c00a45dba1c000a084cdb70001c880421a406c000c0806629008a84802a34e22800d80802e93001818800ed5652c00940802753002bd4802a04e630006c07c4e80122,
  0x303f50000408001010800445019789009c0800035080058f043ef100741d4248005408004d50616a0802a0801763070184800a0801ef70515b880120804c150067748018080384b00f8c48032080421f0433c080340803991013458815c08001df0b4ea080020800a7b001dcc80400800e351ea13480ea0803d37000a388026080ad05001c84871208001a300f9d880e40842ccd0003f0801e42c4a40050176044000608043cf000bf8801e0800e75001eec804626f2e00044c21998000a0bfba4000229b3400036080165501e3c4802a08003c701180080300800d850eed6080280808e6900057080020206840040031b0c007408030a3000c1c802808a470d0000b4805c080031d07fb4c80120800047129b48800a01f5cc000e0800593172f18805466146000044d9178009608184c300042c84582d37cc006408001a3637b5483ba1407c000ce0832e870003c4801e01aed8002808004c1010fc8806e080028d012c748012,
  0x6c435c0032080035b00e6c08040717fc0002402200800440903a0300001080100d6d70001808005150052e0807a08003a900536c81860800da31b5ae08094080014b0b3508804408001eb02df50806c1db37804020851bb90000f482162100380004080e1ad000de0806008060e9006660811c0801e2f0025e8808a7ebf44002808042e3001be4803609c58ed0000188030c91ae8006c080007f08001392cdc6100664ab83c00ce080093520045880180b45a800161384d4001e02d4200054088159b000108800608016c005402e9a4000c0801e6d006a2c8032030278000ac3684c00020802f090032b080485475a000060800d2d419fec809a080157d0b2260809c5399b80012080075747e7f4803652966800202fc0f8012008010250027b8857a6d2abc004a11f290019c0800641002c88805a0e1a140050080fd9f005c4480720805d0b0029208018,
  0x804b0d00fd3c80280c629400720800059080010f114c01001808004cf63f090805611046400de080003d0800089063999402a0800b2300b1f48088af3644002a082ed390000f08012087e3df000054800c78396c0002219ef0000a08000b308003f506603d00480807c310001d480360316e000020800449630a2480a80d4da4007c080254b002d0c803c04782c0006021030002008001910cfdf0803408002b3126318804e08001eb22518c800228a5d8006408000ad080017502e3810038084c6cd0003b0813c0800337021d3880f6042edc004a7e392804ba08001b74b800480621e0b20000a080328d0024e480245688fc00241421dc005608008ad0b01d080ee4c3fa4004a0800e4b0552a080063a72fc001e08005170414f880c0080ba0d0004d8802a02575c005801d6dc00266703780160151698004820179800a8718608000c08005110135f0810408022210015c88052,
  0x8000d3021fc08032080758b00de4480940804c010028448038093e440006080121d003d1880360800a5702167c8046080064d185f40805608000c101363c800a0801025006900800c113ec800200801d350e17e88010080317f0045d8802a08000df03866480963b6b3800e65871ec027408007e104ad6c8120080049308a59480021adb50000c10f4d8004e08015830011bc808272c2e8050c6c4640001e0800e3b3dc684800c0800d7905c9b4800a08175810000d8802408026690753f081040800409006298803a08003e50ba1148018080159b00222c800243b820003611ce54002e657c480012db1ddc00380800b4706e9b48054080721900c50c8006080824301079080780796a0001e29cb1c002e5874180068080b1e50012b8810602dec40020b3c95c006c0984aef000014807608030df009468808408005e7004ce0814c247c48022208037f30083e4839ca3aedc000c,
  0x801b250cc4b8801e0800aa9002204809a083eddd000498803c9583b000061f3fbc00c60800b290269e8807e08010c100b7cc806608229510000f081ac01be4800160809bf9000c6c81200800e2715e28c81e00dab140050031534001097e27c0072041f88000208005ad003e4480840803463022dcc80240800c95004a548018127bac002a08357fd000310801202246c03660857caf000040807e432814000a0254d0006005e9500062080177b0480ec804608001cd10e8a08044080026b3c264880725f480c01322b6d30003a082c5bd0000fc804a0804f85001198804256fc6c00d60807b8b015ee880080f05780046080008b08003d7089f1d001e08001df2af6c080b40800923001e78802a01f674005c01b40c029208028030023e8812e0b2154007e27ac90010236c8fc008208000710c5ce883ae08000430abc0c8002573c2800640ae9600030,
  0x38d60006e080183700f154803a28f7700002085ceeb00008c802a26e4d80052080976f0009cc80742b055c00160807b77006a8081040806a870158a880d802d0b800887cb288004e08af56b000054807a70acf800640854c67000120804e5ab8bc00300d463400321f9a00007606455401fa03da2000a6115d64004e626b38001a0804c2d006c4480d8080109300508c80a86bbeec04f208e680f00002080180268f00064080036d0787688018062b680006083e9b90001ec8054144ef4002608038b7000a78801ca92e400006080075513170c806e080a30100d948806a02e64400143bf45c00120800fa301442880160800071080016104950d01100d89ac002e080166d0c027080480bce80001e825564000c0800b650059f4804e1da6f0001408004eb0106588172060504000208301db00058080580fc030002c,
  0x83794f00004c83300801f4902a16c80540d733c00100806e7b0007ec8018081013300437480480420e4005a08020c5006ca880c20839d4000a129870004808020ff017e808036080ee630000fc80060825a45000258801408008f5ddbee0802a08136490002548030080215b00961480b205ec98000610bbc400429bc8c8000c0800509025e60802a03374401641d6bf4003403ff9c0026080010f016670805a0fca94000a080005313d41880842a85800092b82ee4001008000970402b4809c087cd1d00003c80262547c801240800a750b487080200b287000b40395d80016080914500057c80cc08004430038c4848e0275780024080033701c1608082080c6550003fc808cac3a3c0174584c540034080028108002e303b72500260800515234c288034080cc4300018080120806fd3000d4480420803f3d0029288098082515d0000c880180811e6f0002488036941eb40016,
  0x2c609c000c5b0dbc006a080348b0021c080081b1a9000340800359181fc8801e832c8c004e026190005c05bbf8000c080668901472080420800bfb038e1c80280803e09001224802a081748900061880480801bf704267880120248c40366083364300007886f60805e2d0020f480660802345014040800e8a90d4005aaa2c70000c70b728005208262d3000e04800808005f300bf54801808056890022cc800a08001f301dd6080120801e130031d480144458ec001208003ad014ff0804608004e12c9f34802a0f71d00002b8bc340018084d3b70001dc800408fc0400420801aff03789080200800049080029304961100300f57b0001807838000240800409015ea8800641d7f40012080b1f5002518800674f9bc006620783000782cf240005a6c23d402800806e17002364808c19e95c003c08019b107860480522a1cf800ec12c980019e,
  0x267f8002408000ef0b63f0801c0816bb90001f880380801993000ab8803c08002cf013a508028086ab77000060803608001e700c87c80e604055800409fcca8040408051e3029ea081ea080807700029480541796dc001a05a730007c08009c700be988018080da5f0028688038024cc8005a081068b0020fc804c10a43c009e083fa730004d080182ce12000f00800463009f8080120800d1f00d994807c06a35c001402cd74001c080ce65000144800c0a4d5a300000c805a0374b8005421e550004a0f3b8c000609fcdb1000010800416804800020d8ae400360804b1f0083f8804c122220009c195168006c36cd50027c766c9805b408029ab01e1708090083d541000070807e0800a9f06d9648028080010108001a3069bad00145f0e6c001c08003fd0055bc805608004250630c880a208000ad080013305e4d5001c081196f00039c801ab246d8003608001af00be7c8018,
  0x3347e4001c0804a4500fcb480368c5da001380800ce3567bd0801a08000139c0374826a0401080040080446502edb8801207487400660edb2800300801e0b152d18800803aee8005401c2e0000c0800065080015b1c7859003a08004a9025fec80a81a14a4004a080014b849d7080100804e190325508090080356f05e5f080a80271e00080187220041401d1980040080165506d068802a08175490021848054071064005a2d79f8000608000ef018c548026080033701ea70802a35ae6c00540800c5f001b74800a08d7e2b0000608012080121f01f9a48056080d15d0002f08034108d0803421f928401641735f4000c08001df814f3c801e08002692c5e58804802cf08007e081656b0002bc801c081a1400480f1eb400260d0f78000408071c3003120804204494c000208012c10033688046298c2c001201b3a800de3664ec004a,
  0x802363000e0c8312249580005e0815c0d0000fc80aa080298f000a9080a20c9a4c01540830413000054807e9d5be800de08044c9008bbc80b0093973f00002c802e0800a4911bf508038168fa000580679b000025055dc001604cbc00020031a80004c01f7e8003e0363a40028091a29500002480120816fc7001d88801849708801022afbdc01d6080296f0134c883962df5b4014a0cc6c80136080d01300434480260803d75000920801608000e90ae09c8014080a60300cc74803001eee4008e200fd0014c08001eb0ddbe8800c7568200036020e4c000a20cbe000060804e3d00f8dc80360800757009d9880ba03b1540018080b15b003ce480562bd1e8003a080033503cb94801e0ce028003c08000c1041010810a372154025eb191a0010c133db8003808009592b4ea8802805ad0801b242883c0030,
  0x8002ab005a54827e08086b300789883d208016eb013aec812032d704000408044d7001404801a0800a630022a8800c8639e000169a353c00380805135003f74804c2e010400068f62e00066089fc4002a0806db7000840800e0800281019274805e43e6d8002608018490093bc8036277790001c2b83480008080224f0016a8801c36f450003e240d24004e080b989000b7882aa44ecec02d83184e4009a080a74d0007e080120800cbb069b04801e4d3a00000e0346f400dc18b304006c0800f7f0015e480b404bbdc015e084a6530004308010080399500b37080b008000b308001194cbeb1004208314db0000dc8004420cb4005008038d7004db4804e0c8f48000a1513a4004408009fd002134800a0800eb104c158813e024ccc00320805b1900a19880060801655000ddc802402a97c00301a23fc002e06337800ec0800e9b13ce508066,
  0xb5afb8007271c724002c080014b00b974808e0821b7b0012c081220800cfb002c9c811a0a800fd00000880945425e0006608067030096fc80240999b6500000c801e97bff00014531b48004619344c001812831c0002080c0d700a32880280804d81028a5880308b6518005c08001fd2be680803c0821c95000cb883ac1b345000060808cb10002948008080011b1eb524804081132c001404f8f400a63e9a6000360674dc00420800067261f308048080058120a8a0808c08001a538948880e408117d10004c0807008003c708976082de1da7c400dc0926ac0026087ee001a20af71c000c021dd400083abb8c00780571fc00520803b230006608006369384002c0830fbf000304802e08058a3010ce0809008003a1014ac0801e0822df50000e4805005a74c0084941e5401840826f21000ad4806608009ef3923e8800e0df4ec004c,
  0x801ca30015dc808288ddf001f2080003d03cf0c813e08000f10e3a30809e287bcc011e0c9678003215853400109600b40032945d90001c06f858003649cb8400444194d4001c080006b10bb4c809216317800360801d890025f48006080864100b350800608d815b0000648030080947b00100c807c080016f04ca9483f808002235cb7fc83de0abda0000a044d0c000c11664c0050a31f240004080048b55766480060802333078f00804e59b9140042711360004208296bd00012c80e608003df052c1080b408021f10007588004075f60006e1814e400305ef1740094080006d080012503cbf5000202dc280046080037701c914800209be48003c474ef0007c084d15f000048801e084071500042c809008040bd010a64802008000610283e480644fdd54014601e7a800fc4e86f002c44a0df801021c067c0016,
  0x293d8400c8080025700be1c800a0537a8001a08002bd02586480040828cc900063c8068c9c56c00242344cc002e08000a708003b301d44900140442f0005a0800b1100358480361645f0002808009a300ffc0804a0801c2b006dfc802e3800003732db080960808af5004644805408004cd0046bc807a080094d010b58803a0801237001c8c800c036114003008080a5014ea4828208905801ee05a88c000603d270000408080e7000288800e01b04c000c0800755002b34815401c0d40350080009505adcc806a0800e210547988012c9cd1400388f3d7c0040080836f00a0bc8038080b82d00b03c80164e4788001408003f5088900802202c9dc00a42674540024159904002208000f1080023900f6790092080844f0004ac8022080e90f00018081ce0803a8700a53c82fc91b8bc00221e2958007a4f7edc0096065d88001c080c0f1000510801408006fd2b035880ba,
  0x1ee240002a08003df00568c800627de2000460800f5b0012e4803811d83c005408195130004f48036080018d00d970802808008bf77d180800608001c107eda4805a747b4000661002273005a3c817c080089f069e9c8034080426100291c801a2020a000160800dcd02bd7c80140800bf503adcc8084ad461400b20800a6f0bd060802008007b50090a08178080004f93c63081fa14a52c01c8080015d22ad1c809a08115b10002b881520b5dcc00100800a3d200acc805a089f40001408005ab00479881384a3ff8017e73f11c00a203b5980018048ca80038080332b007028807236168400044bfd2c00120656580044080017f08aeb080340800335095e98802a17e14c000c6317f4008a080028703d1e8805c0800337011b90806008006bb012f7080a8080560b02a98083ea060c5c00a2080181304b388804c08005cb149c1080180a236002f008072f50041c0800a,
  0x8000fb9dc1d0802a080ecb9000174801208a5bfb000018809c2698e0000c0807907000e888090200928010a080006d08006fb024785040e0803821005f1880f608029e9000a1c801e0211f00024080a5c5003a48801608754c000608000476ed3f0808604e9ec004c080afb7000cb4804207a3b800240800f59009420805a07676400320801025009d58800a080202d0014dc80540815cb90002dc803c0878c4003008ebcc002a51ab6000380d90300016080045d1425fc80060ecda800240800b2d6583b0807e15372c00e4034b9c005a0800aab1758d880d80802b3d0088f880680810b5500063880160800259010a7c802a0804c61024d08800802082800762665140074080275f001ffc80fa084043b0002a0835c08003290057c881aa0800dd5036a248048dc5e6c00300e284c00760814c2300010880200800815137518812691771c00462823600044080f7510053c8806c,
  0x777e4c021c06d6a40222125868017c179440001839c89000040800e350fb868806e042dfc0028080074f2b1d0c800c08013eb002274800e06c4b80042080e2d9003aac802a12815000460800bcb00363c8006080205f03f55880020a04ec00340811081001a948002075218007808012b305df88801208002930ba49480060f7c4800220804f7500eeec8044050b5401f2080952700047880067b5a4c0046041ee000080809c01000590801e08002cf00f3648088086bbaf00015c802c08018370027bc827c08077410178ac849808000d3042a34800607b36800283a19e80020079d980034080001f080006d0777010074047e280016137cc4004e0ac350002a08267d100014480203f784c001c08016190031d480420800e71002400803e499c4c001608000ad08004190358c9008a0800c41032fdc80a80801b230253bc801a08115d90002c080400dfec00018,
  0x80015b2db99480180800a7b7804148104dc810c01f00809ca300779481220800f17011348816e08168bb0013cc805e0a7a60007e080412103edcc809c5672dc000c080023b08003a901e0fd0048080004f080024b38e5e540081fe5bc000a08024cb01d3a080200d9420004208afb2b000064801808027c500061c821c0bfe9d700000480b2033f3000600800407004590805a6ba0b4000c080a2b30002948062adbe4000c0080804b00a64080040801a230010f8806c048ae0006c090df800544445a002f619b724018608277c10005a880b283fb44000e09f60800f6086980900008c81300fea6c001808626bd000084805408007eb01329c8044085534001e02e400003613ff34001c0865db3000084805a64bcd80038080224b12be88802205f3c4000c08001fd0374f4806e025f000058b4ea90005002773000700800fb3308730804a0423dc0484,
  0x8000d30262bc8062080050909c0b880de155a74022608003ad0082208254d0358802761fb8bc00720802a6b0045588138092758006008003d121eaf8800a08012311c0e6c801208002a517cd00804a07cb4c005804806c0018312534004e080092f0018f0808008116bf00127080160825a8300006c8056031868007008001af010f68801208003f50059dc802c7027fc0088026154002a35d888012603a2e4028a080da1d000f3881e6030f3404140802f1100087480880a4844003008007551614fc800202a85000300803df3000a308034121218001e164d240014a3d84c001c0800edb347ff4801417fe7c007808009433c4f64803c4a0e4c0022081efdf00094880120241440012798e1000720806e750139148038080b32700655c800a08000670351a88098080201d032488800a08004c100e1b4800e0c20780028c90be80072,
  0x80021d2743148032167ea800180801147082e588070029ec8008c1e9100005404f6880036081a7970010848010080018501374c802c080020b04aaac800a080eb5b0002a0800e080014b37a5c4801e23d338003a083ae6d0000b4805c302b4c000c03053c0094085077d00006c8084081247900036c801805fd24005c670cb4002812b7cc009e080de5b000ce0800a0a2564004801c6740026080a99300c05087186e7c0001aa08001cd0215ac801e0800eb90b6850801208001a500a434803608111290004e080740728c800540c3bf0002a0831315000194801808000bf041a74801e0800b1b0031d080060cbcd7900000480580800125019dc480140803139002b4c800a0800b47001cf88062080674500a30c80180c97f4001e0452380012111614000c6e719c00420800a130050c880480800a31041e2880b212654c004e080046301db988018080286101a9e8801e,
  0x48e224002e080026903f7c88002b27344006c53c5b4001e080006b08004450534810012080768500b87c807808008150022ac8052080079f007c38803e06df94004801d6d400221cdef80048080013902bae8809e0ae02c01cc09b90bf00000c81c20800e27006c3084522a7864007e08011e71308d0804e0801f39003e84802a08000ad81dd00801e0807c0700143c8030691444000a0801a6b000f90801e158c4c007808151cd00375c8002080157f0e70e0801224878c001065334c006c0ab20400782deb2c007a0801b7f02bd6080466a11b4000e0800da3014be8800c03bba0001e08053b902fef4801208076c300890080103b5da0000802e1900046cf41c40026080236b0051b880a8163e28000a5c42dc002a08003cb00744080360801d9f00144c8074080daf5000dac80fa1ac778075c09abc0001a0801ff30012d4801e1204300022,
  0x8004c7003b64801a0804b25003ca0801c08002650afc68805c0802b8d0a1db080180809025000580801e081a3c012659f618002a2231fc00d240150000400a698002520800511003bdc808413d2ec000e08030e50019e880180800fd315dfb88004080049d12c180803c08002a101cff8800208075d100022c804608029230a0f08802408002bd947730805c0806d7b0024388006085ecb50000d480060801e07006560803c126de800420c5f6c003c03f4940012cd2de8003c080908b0005b0802a080152b0027ec8036093c7000f008005d500c1d08060082a9790003708040080076d0409b0804a01a69c0064080078d00c0cc80921a77d000781a8f00002218b75400320800b3f0057888040042c7800d20801d1b0e0f6485820802419000750806608006f70e8ee4804a0800125073d3080100800d4f0b4db080720802d6107cb548020414c2c008a080b8af00041880360831b8900040c800c,
  0x8004811c6308805c035ad00034d7a828002422f920001408038e10030e88048020f180060080071f00db0880a208ed9710000648166080723b00805882fc080222b05e5a08012080078bc97e44805a08109db0009388048437048000608095cf00295c8006087936d000020801008000670279c0801e08001510abedc8054032d3c003001a12400de0800551002ac08056080010101061c80b4080187708848c807002975402d20c6ce8004203ae44001c08a29400060977a000120805e13007d3480742e10b400fa706aa0002a0852a95000294800e03451000d6080552b000b6481b008000351634c480c6538b18000208026d508d16c803036a1cc00840800d4f005e4c80368ae48000360806673002944800602dd8800107e89e8000c080230b0027f0807a0800c0b001864800a3339a8007206dc14055208004cd008ac080121f72d40024,
  0x47898c004a080006d0f3080801c080dfb50016f8801e08015bb0099fc801803afec00060809743000a50803008078dd0008108002080035f229174801605fac0006e191614000a0804eb30018f0802a100884006846ce94000608000532ef8a081720802b3f026b148056100000d96bbd08052048cb4003202b0a800160d7b44002408031210156e4801229e2900006081c675001614803211048000b208003550150fc80e60800e750016f080e80800e350a9f80807e08000a310f374820c09478b100002c823e080477d000390821e633314000c08003fbcb0d74802a20e538001208018850084dc8010080305900bfdc80320f26e0007cb88ee8005c0802a6d016c3081f008014e3000ff0804408007db0e0e28801608003a9031d1c80b610001670f4930809c0def88002801e5e800180800f593380b8805a08a54c00420818a3100030080a40e47b801f008008e90050888048,
  0x80094d126c7c800a02a300002a08026ef09471c801208003d10de0a880120804465000a2c803801b3340058a8bc9400ce080009701cf1880a00917880024080e34d002ca08080080e995002ea08046083dac90001748032080062f069d10808810000295adda0805c6c95a8001e0804dd7008bc480e4c41234008891b65400c8080247d0009a4815c08257bd00031c85100afc6400100cc3cc001a31b7a80028080050b06010880840804a570054c0800208092d50048a48028080d95100081c80a8080094f009534806602bdd00018080031d0277208036082705f0002f48026562a48005401d0c0001c0802627001e48803804b54800d22ad5ac000a08000df049ce0803e01c2dc0028080a8400508f274400a0aead1c01880800f07032b1c86d8c2c71400280cce1c0030090abc004202cf40000e263cbc001208006530122008076,
  0x80040f03e328802c0814bb70002c081540a0c98003808000d308002770363f90454080a5dd000c00816202d8f400aa082a5ab000178801c08002ab0195f0801e5a5c1c003e0a49473000008800c1d69e0000608011390015f4801608006d9017d788012073c44001410d2f401028d6718002808006cd008b98803c080009d0a4cd0804a08080e1000304824602b150001e080005908000bf202d5d002203e130001808006fb004140804250b56c000c026afc004e1bd1e8006e080066500969483d81451e40132ac3388005a081033900455c808208e92000060324cc001401b7e4006408001510237548030042bf400202ab404002e5cc268006c08009e3290250803208151e500019c80468fcca001100811327000a008022080c29f006c54804408000df08000ef01015d01540800fa700cc0c806c0249b4002007a1440016080aa8d000828801225a7b40008,
  0x83322100075480340801a6b0902f4802001f2dc000c080011b054ecc803028d6a40046080207d018a5080060804ecd007b6c80d408175d5000c1c801c2490e4002c080580d0323cc800a080ca010033a880500529580148079ab800fc080028d008910812c080089f00a9988098081292f0043d8806008020c5002878800408587990002408240080048b4ad6c080cc025b18015e0801c811267c48012b10db8001c080013308002e30476d1000201a3b4000c06995c003608080c9001348800c0801c4b170750804608002cf00b96480a40801549018cc482b00b301c008a055488008409156000da05783c00700813ba30000e480260800a99863e40803408000d304ddd880020805e270051148132080388f000410809417140801460800bb7380b7c802e0385e0000c239ef8006603033c0024130704002c922b34007e1b1160000a0800ae50576fc80020260c80058,
  0x8002cf019be88096080034711983c803c07613c0022080464304dfa080200814b85001ae08058062850000c08005cf24c7c88020032678003a08126ef001284801e0c7128002a08024c50e3c1c802608658800641bbac00188080013d08003b90141d1014809c72000300f234000600802185001f8080a808138230035d0868c078f9800540800377008f30800a080156702f7fc805c080b2bd00016c800408afacf00006c801e0807e790076e080680c8110001229f02c000a062598003c0517200020258a6000160258240006080b62f004f388014080038f009ec080701af3a000140823461000d78806c080092b018e2081b011810000640803a87023f8880620831f870002bc8048080147507ed6c800a08001c1043b3080a8690780001ed5dd4c019a080009d056810800a080370700189c80ae080042708baa0848e16f9cc007008004550154a4803e08002e30602f88036,
  0x80148d110a00801269675c001808001190bcba480900804c790002f4823058cdb4036008016e101d24c802e080135d054bd080d47864280078026db800547077d000060836f3700006480520800071080017b4baf2100262f015c001e256318002208181670011f48054700fec002a021e5800186fc678002c9e95f0006a326cf4002408011c3025bfc8078086efe300003c805408729b50000e4800e02e000002a0801e17148a0c80161a0e80000c14209800a8035a78006c08011a53951c0805a08002f9010fa4807a7c7ac80052082ac9d0000fc817608028bb0007888516092090b000014820a080094f01a668801016a178002a080036d02c0c480180858fb700009c8044080dd230004cc804e0801f390028008064080549100052880182d7cc800500202a8000408048a100d62080480800841004dd0802c080281f000ad88046080026b06ea84800608000a7328f20802c,
  0x8000b5080010102ffd100a4046778001e8764fc00f013e9dc01a202aee800f608003553315fc81947d8b2c00fa0800115a89ba0842c08000ad018a38802608003130d5c7480360800233257ad0800c080b6ef000d18802e61d0640072179f880086080a805000ca4800c3e77cc00ac0800277015f6c801411ebdc002a08adb55000080802ec00f6c008c080ea11005b7c80120cf39800840800bdd04aba0809608011c5001fcc803a080079d2ad2c080cc356e08001208003d11715c48026080328d00378885465d1a2c04622d88b800120808e510094cc8022080026904c980805008ca3f7000020802e0806a750017648002080062b4ebd808028080009d06b2b08018080003d05340080443273b800461c4c34005a08ae1e70000188024080229100fcf0802c080011508002bd016139002e080363700b91c80ce08057050027a080402ff6a0002008004ff0078a08048080064d033430801e08002e3057694800a,
  0x80b7f50022fc825e08002c503ff5881500827b210000c881b6080a29100019c804c7a7a8c00185808fc001e22d1d8000c035ac0003008013f3008ee08006080051b023544802408097150003fc801808001c91bf414800608001af251430801818e460001223ac3c003214aae800f0092c38001c0800c4105e380802608025f902dfa480160342d8003e038314002e09eb50007a080025106fa54801c34d43c000c08000df08001330717b500ae3f8d300036080028780967c8084b0f52c00540818809001d1c80320441d000120820d5900011c804639fba0049a08798a70000648156b1de80028c552a6801085cddc80072080014b02a57c801a3421c0000a1fd10c00660826a8f0005a08030396f00002a0219e4003e0256d00012080008b021a34803608007c302762080180801645010370802a78376400121ee8880034,
  0xd0984002435028400280800e9b007a7c80ba0a4a000158080060d01f79080700805b97010d10808a08034c90011ac810442e20400660806b87005a28804817859800a2047f8c001202011000120800d2d00977c80280819117000e4c801408010b100436c80340801c2b048dd48146080134903e50080280800d3d07725080d4080263f01218881680800b5709c9c8800408000e5080011b014c710036080011507376480240e98d401200810bd70004a481040ce06c03d608008e91b6e8880ec08b8dbd00005080280a8de0002a16cb6c0014178bac006405a39c003e0802485072c20802e8fc76c000e481eb800060d613c004e0800067080011baf0a81005a0800e9570a0848112920898003e080485b00ec84801c0395040014081cabd00037c80160800043124ce0801808003cb40575080ba0858e9700006c804208008bd0304f880a40802359048f50816e0800cf1044df4803c28db24015c,
  0x8085a30014e885de51a6040030376474002e0e5d7001109816b0003c0826fb7000d48805e0803091000534817cac4614001210430000063c60440006082d5e9000058800a1a1da40012dd30700012348294000851226c00460801ad521b850803c74da08003207084400520801c3d000c30825208042e30181ec801e01be1000064dff94003208003cba22560803646a09c00b42ef1240448080078d16cb3c829408043f901dc7c804e0cfd38003e342e5c001c080a41d00555c80060801bd7017cb8800841b828005208005cb00633c800801e524001239a670001808000670c7a2080040bd5b8003608001bb080024b00b76d0006080082918c4e0804a,
]

theorem S0 : RSFrame.seg 52999610000000 52999610999032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104104514000054544155004045550445115155555114145555505104555455014411145505145505151015555105504515544545105155554145555545055154115155555555555554145505555544145555555554555545545515155555551555545145115554545155545554544555555515545545555555555555555155555555544555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555545555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999609991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52999610000000 52999611000000 52999610999032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104104514000054544155004045550445115155555114145555505104555455014411145505145505151015555105504515544545105155554145555545055154115155555555555554145505555544145555555554555545545515155555551555545145115554545155545554544555555515545545555555555555555155555555544555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555545555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999610 * 1000000 ≤ n → n < 52999611 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999610000000 52999609991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999610 <= b) (hhi : b < 52999611) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999610 52999611 RSData.cov b hb hlo hhi
