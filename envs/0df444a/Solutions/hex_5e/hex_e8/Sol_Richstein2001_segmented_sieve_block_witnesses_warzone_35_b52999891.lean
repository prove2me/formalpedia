-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999891
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:33.110111+00:00
-- url     : https://prove2.me/submissions/2eaef0c4-5089-44ba-9887-dbc04a0651c8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999891. Every even n in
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
  0x2e65c0008615c64002802667c0032080026508002e303efc1000a080046900e16c8210080410901b15c802608005a7007dc08084080529d0003e88066055ed40012080138700d1d880660800301a4df8c800608006a306afd0804801bee0000a080062f0084e4802c02d3740064080ecf300239480086d9454001c1a54dc000849aa4c00280e71ec001440795c004616173001a6080292100797c872409bf51d00000c80b408001e70300e4808408001fd01020c80204266bc001c08003290691a4800e080a5f70002d880363f8cec007808067e50077bc8022080c7190084d880120811ddd003b4c8020080032b0b1b2c800608000670a9bb88046080280d00ca2c800208007cf38295880300ae26d70000088024080011956ebb0800608014b7099d04801603f1f80038697a48000601f7a40004080183500c1bc8054080115f0032948020080044f007c94802e5d2af0007a080098f0940f49602,
  0x800a7b00762c806ec4af9800e205928c00320804bb5015ac08018080069d02a1108042080803f000e448016025620001837c230004208000611597bc80c80801727000b548046100001f778710800808122d5000100800608006bb00903480100838da700038480180802543000c24800608000b303ee6880180800359004f98813451700005e20cb4cd500000480483033ec010e085126900005080cc080148d000fe8805403f8b0005a8fc24c0010092cdab00000c8006099750008408004e1639b28801202ddd4006802ac1400a60e5b7800120830dff000054800c0cf77400080805dc10006c480460800a81a6c230800609ecb7d00000c80300800943003b1c805008003b91b136c800a081f8670014708020080102103ac3080100806c970002d0804eac4c7c004a2038a0002a2cdc4400360872a39000020801008227b1000540840e2b137c031217c880002c0800b570025788052,
  0x8011a50122f4801a08009ef965398808e0800e1d0821c4804e082ea930001e08062080610f001484808208032cb000888826c0814a1d00200080f020fde0000a080115900903c80900800dab00204c8006082969b000360800208004a399be0c80660800af14d3ad0803408013af039df8801808001e701cb48801e075084007e08012fd0948c080d231c4f40054245cf4000601bc780044ba3d600120080071f00956080fc08035ef072fb8804807220800220802c59000b64801e6ff138000c2ce200004e0800b0304c524802a080012502de10800c2137f8001e080026900d374804802210400aa5cd8d800780834ac9000098801c2dacb0004e080008908000b50ecb4500020805ed9000df08052024924039e08098fb0023f081260802c410861c48040276e1c000c080c0b300021c803058d5ec0036534180006228c9f4000a080021d009df8822a08008f9001ce480460cee380102,
  0x80849500068c8012080004908001bb636ed900646cc690003203aa5c00340803bb7028e6c802a89dab0004208145d900201c800c08005ab0040a480120800017349b30804803ee80002a08075fb000b4c808aa54458002a08015d70010ec802608001c900dc48800606cc2c0016164040000c973db8003e080a4d5001e7c8010083f62f00012c8066080326b01d1c0801e0302040012080dcd500672080360800595006bf4801a10000531ef640806408043ed002aa880440819b0b00097080a208134c3000244807008896170000cc806008016e5011c3480480800edb56403c8084080ce8f0037a481aa08001f30139e0831a42808c00340800a57019b0c8452080016700f6e080460803661074a54801e080007f3aea08804a080c1db00457c801e08006cd017e4880361ccde40010080392f0061ec806810828c00b8081e2d1000084805c0c931c002e0ccee800300801279001878802006254800282501e80036,
  0x8073f300027080fc080c3a7005238800608232c9000474800c0da94c0030080713300021c80328f48f00004080022d69a4b880180804327000f48800e0800623276e0c8030064334003c0800167018524800409475e700000c808c0912dc00761988280080171718000a08272750001a4818808100f10004b480e2080453100801080c8080052700fe0080ac080527300214885c0081f7870004788030267e380016080033700984c807825ac64000c080f47f0009e480240800dfd0017ac800e08002390a16b08022080035900b4fc801e0ae810006e08299e900025c80240876e3b00002c80f0baea5c011e08003290800469006db1001408004bd04a768802801a658008001a0980024080b6470020b080300839467000350814808006550128408030080069d0e8aa0800601f97400180805fb3008bd4801e080006b02c028800223017c00480800e3b00730c80840800dcd02e754806c0828219000614852e141da8019e,
  0xe043000721554fc000608d13b1000060801233227400063537300002080220f091dfc807c089feff000024839208573e50000d080f422a598000c0802d0700561080500801093075af08058285fc0002a08057890035c480120800329004a288002081c6db0012c4804e08014e7000ba8803c080264b0e6b30805a0797cc00be08008690d4a008122775d74006a5fb488002a544ee4008c07600c000a2d1428005002f2d8005805488803da03e05400180809fc70002ec801e0838f0f000098805e080472f0014ac8096086953f000030804e4adb34001e0802a730a1bf88014080269b0a97908054a1712802ec6d2c30012e0c1c94000404971c000208001850e7b088040080033d00a1e880123c4eb40008612d1c00164cad48002608008275f7a948028637dc40044081e5890002fc84f2080009508000a70264410012080d82500038c8046,
  0x800f0d002c9080066c9bec001008001190a010480180224c4013a0a44a0005e080223100c3cc80120a23000044b744d8003c0801cc9001a008088080016108002590822f1002c24f54800fc0800779030ca08052086a7b70000fc816a0326a801da0427540040080f6370003cc800cbf4f24003c08011d7000e3480e00800a610a05f4827a0802c39084e10804246656c019206ee3800aa0316b4004608016d32e3c68803e08164ad0000ec8006080058100326080ba0398cc00760c444000aa0800b4700200c801e0a1bf000648ff8c8016808001e71744c883020801ae300112c800c0817591001e2c80120852a8d0001d880160fa49400088324b4000a0c7b48000c0810c1f0006f0801e080597b00621c801a08001c902cb0080ae0800115080063d0248a5006a082cab90000f0811650977402ee0a1ac8001608414350003fc800c080008b08bf5c804218c00000d8,
  0x80032b021228800208016090376b48060166a74004026e77c00c0080f607005934804a0802831018610802868b7a002660801433010384815c03cdfc04600542f4013408018d70e9a8c8004080166900960c8008080089b0037b4800c057334000a08021a102a9f08012081adf500012c80020800de50013188010080e567000738800e080016104da2c80306f1ea400180d4cd4006a080a55b000618800208001fd1334fc802e02a8e80018080024b05776880240800ef90071d0804a081ad8900023c8066080ac570041308042080e189006a54805e0819b79000990801a121f4c00cc08081b30086bc870e051388014e1c14240072088023f000048802c0800f07269ab0804c0801b4f000c4880243555f00054080356f060c1880366f8b5c0012081952b0019c8803c9cc2a000f2067114001cae036c000e022a08001e03d06c008a0808a5f00b468806608011e70051ec80ae,
  0x8005fb00eab08058080af4300174080b60977bed00001480d20801da7050690807009610e100003081c40830e9f0004a880b4042520001c0800cb3014dd88008433988003002c84800a6080595700309c816e080038b0595b082480808425004d00801c11d048000c0801c2b001c508036080251900a4dc800253f840002a39133c008e881070005601f84c007c032ebc0038080079da3753c804688c2f00002086c43d00007480241fb764007e08038d50253488006051f7c00940eb4ac02d208005bf029ef080220800d8128b1ec804e25257000c60800a9303e5448338b70554030c1b6f4c000425ff14006e04200800040b1c90002408020ed0205c8802006aa68002a3d14bc000c1a10c4005e2b5d80000c080007108003f50589f9001e2932a4000208185950024f880580584580026080042d06a2ec801009b4b6100000c8042,
  0xed39c0024082069b0000b48008788f74000c9698bc00480cc284002a3a86e80040174888002004a8a800700805323000af8806c0800e951820408044562bb8043808103c300030880a00813e1f0003d8805608051f5016ebc8028b3229c005613e8e000549cea98005408000ad08000b50920b10022080a53500438c805c1313440058080161301760480320468800012813f1c00940805dc7003204801e01fff8000208009490b7c8c800a0800107011ee0805a08018c7255f6c802a080fc010003d8805c087aa43000020805e080167500159c81804744d4009e03752802800291a800d4036e80001c1350d8005a01f4dc0068080838f005f2480e40805efd00073481ba080094f004fc88030407a78005057da08000c0e40d000460a1916300000c80300803071000dec8098254714002e080004f0522d880a40800d8d0014908060,
  0x807991003d20805c08003b92f51088054081345d00040080340806e8901f608800e0598b4000a080f38f000be880241121a000080841af100011080520800e3500111c805016e52c00540806bbf002ffc804208a04db0000a080dc080276b099228802086bb58009c080118d002510801008034d300c6f0858208039bb05172c804e3d30500002109d14003c0447bc003a08f94000620806983007454800a0800517ae9c788050080026902e7488232081193f0020ac803202d980006034fdc000420794a4005806bbbc002a080049301e0d8802c087c0a9000020803608154b5000dcc800a080025718e82080420801c4500995480140807a1500218c8066080010f080015103b2b9001c0801253006990800e2092c4002e4b3588001e3309cc005c08002f965d34480c0cf794c04f608007cf010ff8819a08439c10002ec80d008004ff00cd14811601d8180082080013908001df06b695001e0b89380006,
  0x8014bd003934802a100008b0bb4e08048836ab000241e96880156080011b01776480b4080016100ad5c8348d6c0cc01683158e400707a30c40192047eb00036080179b21d9a48014080146f0a16a48010080023b00d884800eaa510000520860e9300003c80543bb9d4002c08002d700a844803c13ae1c0114084aac003a461bc80290040be8001603d89c00841ff26c0044d672ac00042a246c002618b94800420800cfb002d1c8156083257b00084881121303a401409b9404009c0800aa90259548052080189d000c488026049a84003609b71ef00001080c408009f567aa48808a0ae9b4005c096c4bf00001480960801613043670800a0801a9300d8548032080183b0010188028062ef80012030bdc004a080056500521082080801feb00d1a0819a08032630097ac808e0855ca5000090812008391c3000630820a081e44b000264804e,
  0x803ee10005908046050394001e080156b0010c8803c08368bf0005d0800e0209e4001e0824791000cc880244504900054082c153000098806ac2c64c000608016b500c138800e08003b300d61c80360ade0001382bbeb000dc1038d80080ba1ac8001c0baae0000c08000a701f0388008082c3c90001b8801c102b40001403afd800640800e1d001410802c364dc800100805e07000378802c01f78000c0080243d0395008004080628d000678801e1562dc023c085724100017c801e084968002203606c007e080016108001c1029bf900360806f53004af4801808020e30bbdac80a2080035f02e8d8817a95cafc028a022760003401de98002c50d6200010080002f0c3000802a081ae8d00018c8122088fe800461a259c020402837400de08010a50e062880c216b2840010083447d000744803639eef8003c0803413000bd0800e,
  0x6049c001e080009d0edd58800613a32c0048040cf400663df510002e085a085000084829a0802bbd018720800e0800649ac838c85c4061a2c000a08003c70416e8801a0800761501e8c80120a1a70004292fb4c00100800fd3001af4802a4c2e2800126ca854002a505920003e080074b01039480305fe64c006c08003b900ab2c80700803b39011fc480300807ba10088a4809813d5340028089e4400020b04e80006081fe53000104805e033de000240800dd538d1c880180803a87020e38801e08000970712a4800e0803821000650802e48f90c001a0e86c0000c080dc0d0037488010080002b08000b530a849003c8ab430003e080337f05bd24802a08021d705b64080b2081b7db000d5c80b6081181f00029084ae0800b9b011f1c83a2031470000e081604b0008bc804c0810d93003444801241dc4800429a58f4004a080263501846080246b3ba80054,
  0x39d6a400a407f1b4001c08003ad020fc4800208001eb08002e70074c9009a0219fc0068083b2330002d4802a080c8e30004c0807c089896f00001880488bcd8800680800c2f00f4e880100800493038bf880b411a1200008abfad00028458a00001a494f8c001e02eeb0004e01e704002e0802b7b0040f8806e0501ac01080465f4007008003f5003edc812c0800b652fd44482e4a07ca404ba08077ef01a08880320803cf10006ac802208052c700411080065d41c4002c46993c001e0592100004395bf800140394c000061ae10c007208117d1000110803c080e1590002c880420cbb695000004804003f63c006e0a169800280964f8001e08018072829fc800608004430071a0802c1194e80088080038f178b78803c09e400003807505000300802b55000950804e0802353000794805803addc001e08000fb080028d039d09004a,
  0x801aa7009300801a0b28d4000c03aa0c006c82fedc00041a664c0014176d7c00460247e000020c60b65000004809a01a8c8005043a4080006080050b0266d48004082b54f0002c480020aebf000120841c7700045480100d44fc000628e4200066080dbeb004b24804401b7c4002a58772800a80854f610000c8801e0803e09000a648004082303b000dec802409153c00c24ea53806a808b2a4700009880cc083d24100007081980436c0009042352000280814741000b10802c06395800040805aa3000330801e0802eb109ecf480062962c8001408003d774cd80800a0821e29000a44801a2eb268000a0803d7300752480060800b7b0243d8801809140f1000018801a27d01c002208003012ce2308024457ba8004a0803b45000c34808a0898cf5000080802808001d300a95080806b5b70008e9605ac03020231d003fa,
  0x80119b028eb8800601d02c002a08008f9002828800a257de4004805a864002a0814b390017d0801e0800dd500224480e00ef7d400048ac48c005a0ad7a8001e080033b06f654801e0352e0018805c89005a6639a8400840808b0d00ad6c8034081159d004e3c80080817dc10000ac8052080019100cea0800608015430c312c80bc1d687c0126d921700058751f2000084ea2b000180800071080008b075b61002e0c4d04001808003a900b6dc80080809041000d34800a0800209557df0805a85cbcc0030080006b08000715bafdd003e080b4c1000fa08030b4c200002224a26c005c0800d0100ff5c802208000a7080020b1152c100200800269038180801214dcc4006408093c7002f34801e01b318000c0684c0003c060108046211b884000653f898051008002ab0da62880247a89b00012080026508002cf00fc9d002a0800065033c48800842b3180004,
  0x1ff9dc000a08058d3024810806c1e3f78002008012410035988066040c24004c19e0fc000e024e3800b20816e430006cc80180800065080018504be0500800800f431cbf2c80be080c0910006d884221dbe4c0018081b4d9000f948064080892d00195c819e08038d50008d080562e655c002e080040f0462a88014025ee0006608009d90086a48088080474d0005c48048080481d00a104810e08002c5083658819e0803437085374800808002ab044f1480240801c7304939480540800c070013e48006080023306a3f0802a0777040034c2e9a4000208000f108004a900f8b100360942cdb00001c8052080003505e740804e080443f000a5c80fc080abb9003444818e0492d002e8080002b0f74c0807008000973a6fe0801470b7d800963abfbc0018080009501cdec8132085ca19000088805e05958c003e080310300334080160834840078080612d0023c480122dc30000020832d970008748076030ed000d4,
  0x39a49c002a08072d70085a0805e080055700a34480740c9c74006008010a500134c832808006fd868ee48036025740001a08019cf01a4d4801e2123f000040897a80078125fb80020080ecad0032f880100800bf5003a9880260652f4001008004d57fa6f4801a03d108005208010f3102e04813e4983d804260207e4001a2b6118005408010c1014bf0802e897a2c001808003590add6c8002080049d00f200802804a9d0005003d4900022080b647003a448108020a54016a0875a750000388010039558005001d58800480806c83000428803c080f48b003260804c080080500a188805a08022db00d34480960800cf1090d98818263f16c000a0809deb00e8b0801aacddac005a0ca558013817e2e8010c08002e703a7a080e60808d9b008d2c80e817724c01160800ce34c001880489820a8002e08011470014f480a20802fe7057a088032,
  0x80010108002b30178210072080801501662c803e080329f03fa4080106e2da00050080015b00d480802a0804f8500145c801e080c91f004930806408009710036788012bdaf74002a0800a130c2310803203b944000c08000e9023ffc8018084ae5d0000ec8018080cf65005284803c90b47c00420abdae900000880dc081afbf00012080d80873bf50000908026082fb6300040c87a80800c7305202c8056080ca75000158800408030d7048ea0801408972fd000068801614ebe4001a0800137ca875880b409dd5000a201a23c001620afc000360804799000f0c80020aa5f0001808abe000300376c0009408004b107c128801e04dea400780800d4f013b3c801e08003df032370805c0808f690082d88042081263b0001b480483b0a4c0030acb974000608001cf05e34880100802dc502df7881580800c6d001d98834c080107b0895b080a20802627001a0481220807e41000208800a0cdadc000e9d66780012,
  0x168c20008a08013f90060f4802a2455d8001203032c00220b80500006d2e9ac008a0800ae5094050801808085e100804080247ff7b800200800ceb05a4888210cf5798024ab9f25c00c2236080013608021c7081f8480841000047241a94801208001b7186eb882fa080c109001284803c99843c005c080625f0038448048080103906c1b480240800fad0182a4805a1297d8001c0801ec504cb00805c0802a8300057880b8488ec800183bc5f8001e0803c8500063c806808004ff006a848042594448000a3bea040014080191b0095fc804827fa4c0078080152505e9348090b01afc034602fb5001ce25908c001e076de800320818c7f0004e48006032cf800340801df501650080260801f0d00cc4c80220800ce30014108038033400008208017d5260d5480bc024d6400ac1c80cc007a612f980010080d489003fa8803c,
  0xd05f58004c080005309333080aa888a84009c0806d3f010b9480b4361ba400dc075684002c0803b8900095c802e0800833654c3080120a4f7c0006c29f400078080637f00a1108018080006503396080ea01a8a4003c0803e87004824806651c1080072080025f5bc77c804a0801d9500107080580270600012092905b000024803c080026509156c80fe0834f1b000178801611742c008c0814f4700025c804c0eccac027e080179f067f90807e1580a400882180f400980804a2301402c802a426ca0013e28081c00960806e1700143883ca0467c4003c08511e7000354800808001a500add48012030a58000a02c2d4000e06f2f8001c0804bdd000870801202697c0036080585d001f80808001c480014e08004cdd055c4806005c10c00ae042cd8006e045f34001802a784005a26d9f8000c08003b345f0108048,
  0xcd4970001208033f104f89c802008005cb003214806623150000de080694f00785c805a8dfa10000a080022d3fa3148006080113924f270804e08000ad27f3fc80140800853001de481e00751f4000608030fb000b2080126211540034034bcc000808046b1001a3c801c07731c00026cd868002a0c42640064080144d03021c8006080aa59001860804e080006d10589480c27f93c000240800233056ac88004d74a50004e08003e5539c4c8018386d0c00307688f403a808029f307485c80f00412a402ea0800b1b6e0540801e080f5630049b480a80800e21001534801e082f0e70008f8800c08006df08ef6080900805083000ac0800408007c31ad9188008081f38008e080422303444c80480805d6d0136ec805a0800779027258803c241bf00012cbf10c0026080173304cd6080b80d58d000360800dab00c48c80206e84bc004e080032b00e0f8858e08011ab00328c8012,
  0x8003dfc5484c805030d964003a0801951008460808c080146b01c558800a080baa1000e0480060213d80036634d34001e080131938e980802ad73afc019e14f010004a17176c0052080005908d4c8803e082fc0900004c800a0801a1106c078805c08053f5000c70801808caa9f0000408172081a73700051c82cc8da06400ae30d4a802e0081918001408182e10005808042080e66f001fcc801608009eb0acdd080500690d000301822700054149008005808009ad00286880740803095000d30800cdc859800480870ef1000178801c08007e10584d08012767b14001808003a1061aac803c3b844c0008081b163000e9c80520c0c3000b4808f98006c08000e31b0990800208026d50016f4800c0800ad900e97480100800455010fa4803208000bf11071080780801a2309b96080047c8ee8001a18c52c019008b8dbd0000b481740801ab9004ecc84b208010a50c324880c4,
  0x8e6298003c082640b00083080d208ba21500002c80420800cb3019e38827a07c974008c28a0bc02520808bff0042f880f0058af801da082ebb500020c800a08031b1036270802a164d84001a02a418012a08000ef1aff4c80c008030a9003174801208002a109e13080200800b65002170801e03832400220e2830003607395c0014080cbd700023c80480910fab000014800a3df8d8000c1b0600003c1ec5b8008a08004c100d6ec800227b95000ac0800251006bb880240e88f000481d1e400008080004708000b508e49100340806fe3000408806608077e101581c81700807735000914802e080004708000a339d2c100aa0800137013e7c800a1804f800665fce2c006c08920ad000084816208de1001a008127850046d0802e6b721c045e135158001e08011e700298c8058083214d0005648002080080f02f7f8801e57aa5400060800b890027e0815a4bd374009c,
  0x365ac0042088afb50000c0801a3941e4005e08520e700009080060800d1300198c8096080079f1d62f8804408012b30bc9f08100080049d049e9082880800241008a00806c08002f90065b8800e08021f50734d4803c058c2400280815b2300060c8050058cc4002e08197b1000f7880c2ce787400461000043036978809e0416fc00100e8cd40032684c680046081ee1b0002f4805608a2c002c408008f90e9348816679791c000208044f90011188012412ea400189a625c002e01cbd8004a132e2c005a157fd00060089b6c5000050803404b588008a056f7c000e94cfa8000608001396a9334809622c720003a0801a23002f4c800e06ab50031c032e6801146adaf0006c08004c708e158800c1f1e8000360803e0500a23c802a08002b33ad7c0800c01b5b800600cff78000208005d5003a848066081bda9000d188048,
  0x80069d1b5330801e5af9ac021c23f524008208000979c7e18806c08018ad00360080240802e03000ee88002082561300026c802208004e101f2f080d208011a10a5f9c800808003290088b4818608000e5080014b014ab1020408018a700288883a608084110016d480740dcf24000416bb7c0008080112708299c801c080018500cdbc8020cc90ac00160800a750f7ba8800c0831aa500042080240800ffd00dae8800e04b4840040097ef310000248072080044f04363880e40807663001950800c089ca9100001880de080644900285c804a5990080006080005908004d5080615400a08044d70007988068d1c948009c11de800046080025904d0c4817008011fb00120482ee080038b0099f882040806c5b01a93080186a160002220800af104a0848004080067f0069e48024080e9a1002d6c803e08091c10016d0803c080b5ff009c68801c66c3c0001e08000ad029d8480480488dc003605cef800320818bcb0016f4804c08491d50000b480e4,
  0x52330007208003fb5c5fdc806602d500002238a27c000e0801b9d00aea080101c7e80003c2d3a6800f808017bf001f5881363ad49c015c10dd6c02f60800da303fb98800c08000a3080012536e39100e40802fdb0021588054080a993001e808016080f3d100045c804208001390485d08030051570001a0cfd84005408bc05100002c8054042664002a02e53800d2082e3a30003dc8094080007f08004250532d500a2043f380086b94a34012608026cb0c529080a8080019912bce0805e08017270064ec80780804ab100267c805495a144003c02dffc02ca08001df350880811408001f702491881a698bffc00461d3580005a020544005c069bfc00a008081890060b48026080f35b000118801e06c46c00c0145d8c000c08001991282c4802e0800089080013736274900a8049c9800425b134c009c08000bf0376a480e60a3e80000c1f9828000c,
  0x80931900f15c8012089a180084029d0001da03491400ae0c9f300024a091580006080121f387b348008080999b000e44810004e7bc018601d58001580f0950006008000df02da70802a080040f3c6cac802208028d5018cd8801415cf10001c08084cd001ff88042bf42340110084d51b0001cc82bc1552d4002a0801e4d010ea8803202002c00240806b050003f480240862fef00016c805a0804bcb000400802e85b4d40002080067f005de08012080263b002fbc80520c56880134080007f3b6e1080fa02628c004a0800859012f2880640730e0003208022bd00070c80a0a535f401da24faf8023c08611b700023080280800049037500802008004cd006c40806a36516c0020181834000c021f04001608001df342eb8800805dc680042084673b00034c808408019150053d4803a080021d080059f00e1a901ec08082bd00078080660f06fc0002,
  0x8ba7c8007c08000d31155c0800208004ff181474801608415000480800551005e808006080040935f994804e01a20800384b34d80030834638000c0f77f000ae080624b006e6c8064684954000608080410075c0803804c810002a02ccd4011810623c03186f585c003043beac0044150af4004e08001f3049b28800a0800167017bd4805408085a300066c801208008c33d885880320807cf700797c80721fee5000363e2dfc0064039ec400c263d9e8021c080010d1f730080acad26c8023047d4d800240800335cf7100802225e174000e1911e0009c08033eb000aa8801c0478500002080170f00bf8c809408000c506201c803e039598001808051f5000478802403e7d00022080383504b4148066080003507f80080620c699b70000048022080040f004c08800608001c901422c805a83e968000208096cb0009ec8004,
  0x8025270023f4809c0800f53001554803e080033b5039508024187ee8001e080059500e1d48028080028300ad9480600800fd102391c802c0813c7b0009bc8042080016139146080c60a23bc0148062e44017a0809ca300f330810a0800853022784804008111bf000c0c8092080062f19c018801e081437d000fbc80940806073000e1c80c6080044f006d38806c0803275002f7083a4080f80b001ce88036039b9c00540800bb701dc5c80064a7098005a097573b00002c802e168708000e08b7e40024088f79d00008c801c080240b004c74800e0c42a0000c081d6b70000f88072080108712314c8034080149f001fa48032080de41000a288018031508000a0840cf300051c80143eabb40010080142f00182481560340e00020082619d0000e08004080063d002a48802c0fd000010e0b90691000004810c0843b4014a1d0bc8000e082580b000544859208029e302b368807a08016d3024f64802a02e910003c,
  0x801e0101b3c4814e4c33b0008c080153d0052e8802208005d1008064803008020e7149b148054032b140006081fdf90001e080b404b708000809e067100000880040800871001ce0803c0aa688018602f0ac02b2080332f006ac88032081403500047c800608062ad002e7880d808006fd0211a880040d52700042085c44005601ee6000f008021af07828080160810c330001d480260c05f800a204d2f4002865eaac0066082d5800b418abc000380800943075fd08030197c5002980800b5d01cbc080603c5880000e62e3c4002e0802231012be8805a075354000e7be218003408004630044108050101bd0012c037f88001008035d506d3f88044282110001e052da4004002ef1401400805567007bf481ea27dce000480801f7b0432f080383412a000b81a0970008001db30000c7440f8000a,
  0x805a0d00cea08032102f64001e088afa300004082a002fe000270080085300e0e08034d4e51800d4041b10001602973c001201efc0004202fc64002aa5769800860b7244002232bc68004208479e7000114804e08004250064f88020080e1830030c8801228bb2c001008000e901f1dc802a5902e000080268700004080044533f708804227e43c004a237bf000427732dc00040aafa9100000c821e08091f30002d8800a096766f000024803c74fafc001e0c1920004a080ab5b0003ec81cc023934009c0800c9d00ca2c83b608005dbb24270807209746c000436e85c003008010a50ef8448012080014b012960800c627168002a0800c7700444c801a080359b006b0080040a2b8800149b64d0001c046de8006e0800a9f1be5cc80c00801fff0185a4806a0800373080051b004249009205a40c002408000b50d7c6c82e8,
  0xa36b803360805bfd018284802208004d51ea9f8802a080012503663c803c085dfcd0002948026389cc0000ade0ccc0072080022d00e118801e0261cc00568076a000480800101093df0800a0801279033f548090272604006c08061930002c4810e080010d080028d066619013420bfc0002208003f5a8ba54805a0ca098000811e8e800104b6b880054080d74d0057f0800205aa24002e01cc50007a08004fd010f4c80340807c3100033c800e081393f0027f8803c04a3e00046084c6c002408008270b5f5c804208005e7109cf8803e225ab40052080393d00cee880fe08029a102257c813c08003d7229fec83c0080fa25002eec803608029d50114d880560983e400060800c77001f90801226053c002a0809a130027388364080a85f000c9080740801997024c38805a08000d301415c807c0c7e9c002c059fbc000a08210a10009f0801e2a0114001a77abe00040,
  0x89320300010c818c089e640082080222b03c55881504e6768003608005e706414c81d610d4b000ae7aa164029802ce8c006034043400660804193010d888008029078004808088fd000c5880182207a8006a03fbc4003613f1580018761388003e081cf2b0006a480040801085202cbc80242b17cc0018081298300078c802608002b30093b0808808001df167640801422a4b800720801e4f03083c820ab0f3e000d2810b6c043813d7bc016846d26c00120a817800340800f7f034b908042082f3710007bc8048085eab30000fc805a5df1f8008a095f4c0030084ed4b00027c81041072540018099564d00001c804248bff80004081ddd30003f08030449850000c0800db7001f088006dc4dfc00d223b368002a033edc003e045988002e080006110586480420d48f800080809caf004ce881e0,
  0x845563000198806608000b38a4134802608000610295a0801857dbd0001c082ea1500070883560852f3100011c8300416564004e08000b308001cf14195100940801a35105ac8800c08000a70600908018080002f08000831317c1002608069b5000afc801ebb29c8003011d1b800180f9ef8001c06039000260225c40066080344503f7a8806c0800049089800804808017cb0022f080160859d0700006c81bc08119e70001ec800c2cc3c4001215147000722e8144004450747c00160d5768001e082cbf3000054808a0800c9502a198851c2af510019e883314000626e638001408026c900d3008054084a7250000588030154f28000401dbb0001403f2a8001e0800dff01586c804221f4a8005a0800a1300922c80400800fb3000e6480264f71e80042080084100c3d480340800139177384806808030df008a14801c035754007a16b4a0003696f3940078,
  0x801c09001204834e080850d0020f080180de5c000de0e0ce400780827b290003dc8094080071314e41c801e080dea100033081820801ba711736482be06de70001e032b04001e08000530800329033ab94004944d90006208bfd35000074802e2945d000240800f31016a288078080448f03d638807208016f9290ae48006080040908005fb0064f900140496c000580800fa3004d10801a08031f70071a48034662664001e190b1801200800c1100eec8818c082f59f000120836c5cb638000806eb28002e060d2c00623b8628004815c6e800180800c31019868815408005e700c87081f4a8210800106ce808002c080743f0077f08006066b1400061122b800cc44e7e0000a08560e10001448006072240006e17f6ec00160807243000588800232fc8c00d24e88f0000a02195400a40c25be5000004805202751000840801a7d00220881c8,
  0x8231bf00006c801a080028d009560800c8d40e80096080022d0116148058080094f00a5b4805001dc2c00e8080157d00129c814c08054550038fc81440800d550034ac821c080040700d5a4805a08006ad00775080242b5248000408048070229e080360ceafc00a8080dcb50002948002080c18d000b60801c08003131db2a8800e08849bb00013481de08005bf04ca108024080033b5300888296080b8bd0002bc80221251180050022ca800101800d8006e0800c112a2eac800a0721c800300800551032da8800e155624004c08003e501c104811c0802185019cac804c0800a31020754828415022c0076080021d0082508216080092f3fdf74800e0ec90800040800959008b808062082e74b0002e4801c080085d0022bc806e040868000c08010930043d0808202aabc002a08f8225000018807808a498001408060ad001160800c026af80018084a9590000b8807c080364f01746080420319ec0068,
  0x80095508569080066bcf84000603045800460808245001cd4801e0802e85000690800e08003fd00df3c803c08281890002cc801c06a314008404d66400620b5e21d000008800608017330023a48042084fa6b000068800608010af002e04802a0804df9009c58801625eb7c0038080063d007bd4801e080012505e3308018080f265001820811808004450047108006080128f00ea2480120807225000240805c080050b55a438801e0800853024c5c801e08006bb2cbcd08094b84d48004a08015b501c79c81b0c7aa1c01a277aff0015c0800c41005d48847c08001f7b7568080060337c4009608005ad0102b8806a02907c00320809f370018108004080300d0073388042080563f019bcc801808019b505727c80a40800925002bf480225c2cf8003002d7f8006c0314d0006008544b70000308032024f140042080003d064708800a08002f50aa0dc8048282f0c00600803ee10024b480c8031a840010,
  0x8009eb0694bc8006d6c8600008d11f70007e180734000664f078022001a358007e0801e3d06abe48020080a5f70002548016080e3770029a08006080025999ef1c8008080060d00280c80360812be90008a880300fedf8003608093c70017bc80124d0c98007608627a900021c80200813d150005cc82e66fae3000120801b050009fc8008108c7c0052a4e128005a0822f0300072c801e5e5528079408448610002c0801e5d69a4001c0260ac002608003554085008006080430f000c648004061b2400180a3f74000235fe880010060b5800322097ac00120524b0003608001cd2c05f4802a088de75000130802810000075df9008006a0b234000e03bf18002252f4c40024036c840096067560008a080674500381c806c0800e716ca41c82e2093b1003de080052f004b8481b008001010c842480024866d00060,
  0x80092500ed6c805c608cb40006194b8800040ad0100002080095518ccf480b4afd414006c0802f1100276481c802181402fe0800af1a140c0806008006a3015900802a0a7f4c005c7ff064006c08016d902e5bc804e2c7b8002aa32057400ba0523380056085148500022c801c08019db00e8ec8012c1e3f000e00808ce3002630806408018f5018018804e08033c1008c7c805c0800ffd0017a480183e6f9c000405a00c007804d4b4001e08003350096308074080016f08c5b8800617dc64002408022db0243c4801208004691af150803c01c26800220804bd90004a48012091b9000da0801871000af4807c0800419038cdc80f208124ab002020811207f944002a13b9d80020080156b006de880280755e801e608ad927000024809c0801fb5000f6c80a4695b4c001e08009590072d0809c08001917dc67880a60d6b3c03200800047baa61c8130,
  0x802ee70518b8800215050c00d60800355028f08812e08019c70010cc81ce049af000163e85e4004208f8e0004401e4a8002e272f4c00560800727703370800a08001850222548012080037785303880060800b65005db480120acf680014080055d693580801c08003b9119b08805408032f9009960803208231c5000b4480d801fc3400d017ced4010a06dc88003608033eb00bf448010080860f010d7c80360800209080059f0089a1003608029650d0b548114b3127c010e0c4230030208003a9006254817e03057000020324440016080001d0800049a1c401000e080096b002eb48046051168005619c114006a08008330ba2e88002a6622c004e165f0800b2bc87c4021e0d0ef800d62ca864002c08003dfc195d480100c1d940090044de4000e0802a9d0308a8803c08005290127c0802e080f9cd004aac802a0800427005af0804808200390001808012,
  0x8007b5003a5c800e100001140b9c8801c08003fb0350a0806e11258c00880800a3914b17c842828bbcc00120dfac0000408189c1000198803008005030066188056080206900181c80060a94e00010cc588000120801a030185f48018803f1c005a0801511031ae880080801fb507e92880542c95400024080ce0b00011880340801949020430809c0805c2f0023b884e6037c1400b6080089b0a5ce0803cade9d800101ad2b800022aab2c001e0800649a2d828802e111dd40050082159f00111480420766780010080236b002aa880628ae384000c02dd840016080121d038a6080380ed1300036024ac401900801843000dec8044086ccc001208011a1134038807008000e3b49c18802c08000c71bca40807e082aa51000ab48120080408700172c801608004eb003d6880020803497038974800a080023b08004ff00b34100121373c4003c08268d30006cc803e0807c8b00056884d8,
  0x81da23000108800232c74c002a080030508003a901df3100a81e5320005a111afc001c0410040018080202900080481ca08000a708003df06d1f10036703eac0060080273700193c800401bf540072080048100523880f61597d4001e08001250178b082580800b9b096c00803c08008e90139f8808c0800e3500575080dc080164f09e1a881f809d819f00001880200803dab00e7b8803cc271d00034080c031000138801231473c00262af0c80060080b8f900a1a8801c080035569984080e60824c79000e84800c0813405000124807e06f0e0001e90afc4006c080405d0288dc80d6080244d00a1a08020080c71b0022a0809c0800647003728812008002dd00c39881bc109bd0001612d8cc000608008151b5c88801e665bd400541fb3cc001a29176000540306c8009a080030104046483d4080a3a9000584807008007610403bc80d40802a97001b648010080a29b0012cc8092028450002e,
  0x808acd00f0e8801c566b2000c808017f30016d08120081089d0001f0828608000b301e9cc8248760ce400660801a0308b35882e203e32c00600808af1011a14802e08038d505b7e880965da32c000e08017d50bfbc0801c0800a630198d8800c4513b0001a080025f05e6b4800408025b108552480060a5078003008028210520988006080275f0014348018080060d0b169c803808056890035b4801c08001f30755dc8042283da000c80b6e70000c082c01100048880760828387000954805408001150800241059e75004808031f7014a0c80240811fa5003ffc80145ddb1c003c0800283088b1c800408008a56f88748074168244015608014a1109d9080581960e000440800bb7001808843805a00804200805a770017f8800408017270053a0802ab2d0f400080800da30b975c8052a0f75800022a12a4000a4b19800038030970003408001997c8cd8800e0414940006c68180001c,
  0x8003b901b24c808604a7e801500830ae7000848877e08001eb080057700a43500e60aa110002208448eb0002648030080052700ef4c803c08008bf0de0e4800e0800bb90035388030100000b080004f9f7a0900289aec18004208018c1000d448054080105100531c8006868d10004844b380000e5a4afc004207f3a00082a004c40068151c34001c01b30c005a0801fbb00072080020800ce300b5e4805a0800d130041a8807e081d2fd0006a48084082e19f000b8c820e091a7a9000048814c08026c3000eb08064293cb800146aa54000820857d330001a481da080329900562881ee0e272c01ba08003d701ee8880c6080796900132c8066080017f03eb20800cc8ce080012083e7d90000b4800c080095f002f04802a57ac080042083336b00012c800e082d2e7000458802408008e901ba30801208004e103ad14801e2d5db00004072c78000260d43c00180804a0f000674807208050fb002830803c,
  0xf24cc001e080051704f74080800800e95002cc0802807a8b0001a083d57d000214803002ccec002a022288006a1809fc003e16a9d8006a0800b8900342c80d2080127903f5408006343d4c0036b4c7f800a2080002b08000c5208b5540442a79e4013c03f5f4002608010f100c2788010c93018005c914920003402ec080008099e08004608098b10001a4801e0522600050080009734af8081ce534374057a08004a330ab908006080374901a1e4806e1380580028020418008608007c9866e1c81620fce38000a0be9d4005c28f744002808000ad08002dd0301ed000c336d5c003c08000bf1be904801e0800be18457008008080177b00f7308064080141b08e0f88018080245f03b4a88012081612100026480380805fe300103c8042070720002ed4e5cc00180800da30012e48014080d9a500052c806c04154c0046b527380012,
  0x8306080294080c919000e6080c00416600058080079d0dfa70800808004a331d86080820800581041e44802a080007f1dc6588012081f313000084803217fa40000c09f628001809da4010000088076c9ef7c005a5a24a8006c079680004408011830d33a8804808013930b0068844e914454003c08000df04107c8048080068569075c8024395e2c007806381c000e115c70006408004d5097668800e080011901ddf48016080335b029d60800203146c001c20dc6c0036080db85001458801208004a30800679003565008408003012d957c8056080035f0191e081183590d0001254af5c028405794c002432753c00ac07c614000c34f23c000803463400900800e7d00caf4801e0801a870eae608028614250000822e1000114080488005a16818403c00ffee401c60800c77020b68802a0d63a4000803496c001c,
  0x802ff903765880120873ac0040828a14002c128c7400041c7cf4008a026f70006608109f7000114807e0800e5d3d00388158086c1db0001a88166080035f00e7cc800c0800a812563ec80483c9444000806ac1c006609c0c8026a08039ef00195480a209ead000ae1a5d8401aa08d7000024053c78003405c19000604ffef00018080017b012ba081ac0db8f8003a6cc0240074080358d001834801208018b3005ba88034083fdbb0000608024080663b0073c880320801cb5001d9c802808000df0800577031c2d013e0668e801260800959013b0c80841420a4012c08016cf0048cc829a080033d3105d8806e030b9c001808046d303836c807e08013191ce94080820805411005604800208022f7011728801e0805cd1001a5c803a8197c8000204471c001e081b2db000698801208001f70232e4807208156770003408024080995300458880360588340042,
  0x807d590005e0812c08021c70156b8824a2f1c3c02de0623f800e4021dd000760800e1d00300c80480802b310b5884801e081fa33000468802a39b9f400300810873000c9c806e064e6800ca08030290234fc801a080085d1af360805837a310003208108d900019480ae0838b8d0000b08006078d64003401df4c006602f6100012080373f0291e480b40c5d3c00120e1840005002b22000b8080030115db3080300800b8900393080c8080292100104080a868f59000ea14f16401d203d5d800321244bc005e297588006e7f42f4006004ff34004008bf51f00006c800c096c1dd00000c80900800d0102efd48018080075117084480fc08010af14be248080cd68f400a609333f7000030800208027e3038edc807608106eb000120821e088078f00006481e43f43ec0056080546102cab080720800ad901876c800a080004f031818819a080610f00029c804e,
  0x3db8a0000e0552a4003a029df0002a0954e40006082a7c10000f080a20809f370046ec806036c9840036594540001e080110500603c805c076274000add99b800ba080199302eeb4801408001070484548004080f2f90004a4803c0f9744007e75972000080812f17002f908018188b60002e080411100cfcc80240803b7b0084b4802408119a500012c80300ab6d0f00000c8048080034703b9348018050d3c001208003d782b390804808015b5269e20807e080ca39001a7c816206cba001a404a118025408012af24a630801e0800c0b005adc8040080035f08fe2c80260337a800582118a8006c0805a7f0073e0804a08107d1002164809402f4cc000c08034f10020c4808a08015d706ad8880260800f47000fc48040397314015208023c5000758801801ca18000a0800a67d0ca4c80d80aa76c0026c3e2e8005408000ad08000c1252d61003c083a20d0000b88084,
  0x22c594009c82f9240018080a32b00406c815a080095f01b378808c0801e3d084e9080160b3514002608000fb01bd28805e1eb0dc005491362c00180d1ae4000c17c5a40164080008b08002ab0a3535047ed4a46800121fad3c00ea0853b000608481f0003c0800115019f68806001a1480044080043f1379b0805808001251188c080260c67ac0016080708d006e288008082bbaf000248800408003f55fa6308020083703d0006108030080172700545080be0805957007d94804e080161504c158805a0802273005c94804e0806ca1004398803851b128004c1a8560002a08301fd0001ec80500805aa30002a4803c07c504000a0830803000720803c08067c1000af8800c0803c4f000ed0802c0801c73034b6880d20802a9d00fea4845608025f700207882280800ed500ad9880820940b8d00003c8032080b04b000230814e080682d012f2480327d9e300006874e3400640801003035a0c801e,
  0x8a83a0002608017630c5d14800a080006d08002ab0f2941004a68943400d008002b33c60fc801e5a531000081250c0000488a6b8006c0803cbf00c060803008017c9000f00800e4340ec006008002810131b4800402d024002c73b62c006a080008308c5b0801811e8c0001e0800617005acc801a0813e91003b508150084bbe300005080126865040004038454004205010001c4080092b003908807008000bf08560880801bc08800e808006b9029cb880022c1494007e58ca78005e0800883005bd4804e0804ce7004cb081aa08009490b8284803c0ae06c01d0874ab4003a080048b008bb080782111a0008009171f1000020805e08001d3031b6c808a2962b0005404e678000e081520b0014a480480804c150258dc809a06ad28013a0a942402d0c37264004808004eb3f122c802a369d10001605de4c0042080006708000ad063ba1000e,
  0x1e427c00d208010b100336882bc207ab0004408006ad0fc4e881f8b6cd38011a0803ebf001da4800a08007eb002af0801e01b11400680840e6700018480340800097080050304ac0500d208027530203288044083bab30002b080be08003df088c8c803204e490002e023e14000608070e5000e88802c1025b000248058b800221039a40038080218500526c8012080f9e9000110804609d674007ec9ee980024080e915001c20803008006d900b58080240803a67002da8803c08005574cf74080185ab790002a080101f00a35c802083e234005a4c89880030752d0802f20800b1b079d3486620803cdd013540801866b7b0001e20da94006a08002f52ade00803206de1400280800dff001f748084080010f09d1ac801208025190191a0800e080116312e5548064080e40b001e6c8012083b0800081f6978007e0c5b3c00222a916800200801c3d000ed88034,
  0x804a7d00b4e080040802be7005748801a98441c002e04baf8001208007ed0035c48030080014b08006c500daad003c080147102bee4807208008c301e228801e0800f170d25ac807808000e508001bb07086d00740807295003f5c800a022740005408018370013088038080d247001298801c84fa50000c3f43c8000e7d8fb4001208001c908001e7054b09011802f5980074075200007808ca95d00007081b40801f490fcd08809c08003710130b0813408013d9009c088006126b8400b80802a25000774816408060370021a48036080026900b8b880345266b0001e082e82b0001a4802025fda400fa08011ab184680801e08000e5080011b063295023001cbbc00c659b708007c043f20008a0803bad0190d48032080080500326880e45588e0003a6cf7ec010e3eb9b0000604e0b4003208010a323422080d07507800080ab3880000c080384701a8a88010082883500010880660800ce300c86480c8,
  0x80ef6b002a7080286f6ea000143adac800227029cc003282a110045c9d0858053808357710003a8800606309c0002080215f0084c8801c08001510389a080020803c110004948024080020900dfb480420803e3300dd508022145644003c02ef5c00747d94040088080030508c51480540217bc0008080094d0bd43c803a0804771012b10800e08045110003dc804c079a04006803d604002e4f083000180544e0003c0800abd15c438802c080230300095080340ecce8004e332d9c006008027170a2d74818e09359002da08001cd00c084801e6fbf4003e003740000a0081d36900084080181335f0007a08001b78a5e6c8004081c0c001e08169df000198802c0805411002500800c0800b93042dd880182469f8007809eeaa90000088094030ba0006601a814001a6366e000700800503003240801a080010d00f19c8096,
  0x80b28b00227880be0800e1d0c6dec807e15cc0000bc3fda4800726334340048080016f043cac80460800f530026b8800608003a905dbc480da080067f14aae880c4080001d080009708cc41001401f4380088351b28000208058f9000734802802661c001e08064010032b88050080186705a62880b20824d750000b48002cbe6f0004c08445a90001c8809206add4000453921400060807b1d0176a0804408149a500024881780806e17008058865a7e600c001a0802fe70044c0802a022604001269764800340305a0001e080089f0f08648026044d68005837bb28001a08003f1c4c27c8012080d493004bd080ca1563cc00080431cc008208104b300022880120835a010001a4805015316400960801ecb039aa880b40800529010c70800c0a2cc8000c08004b1004de0800a05c31c003008106450001d4810a053a28009608855c00107861d4000e,
  0x474e4003c08064db0013148084080036d07d22c80080800233041b9480060800c83003cb880d20802cad0067b4802a0800761156620804008007270a4be0817a080092b00ad6480a849893c007208ac48001208005ab02d20480420810b8b000270800c0800dd333e4d881020800301008514808403adf4004a23784801aa0800a9f0020bc83407f791c000608001a3017e388068080205100aeb88052033d2c001808015250c6d8c803e0801003003b38802a186784011a0802f29004570801896d4e00034080f48b0007f8802a080fa7b000624800606ac08003c0cc5a000c208016190027f4815c0801d53153efc80de10d7c800280814a35001ea880321885f400dc9c49a400020490d800a60808fab00542480800805b2b0012c48034080004705fdfc805a08000e50a0f50808a081d8cf00014480a2080092f76ccf880c808003fd0066f8801c08035d500cbd08522028fec001a080da9f0009f88060,
  0xa89880028080100f0c28988038b88f28000408059db0077a0809808027e3001910822601dd9c01621c78e00048b17bf000b4080f86500016880204a08480048030c38015008036d104aee8800a6485ac002a13e990008c080b91500125880063d6c34002401a16400600801a35062b4c80ee0838bab0000d8823408002c5234360809c080c4910003188056080a1110021648030080015b01717c802a0800757001e98804089bf0800562f69d4000a092d41d000018808009c24f900000882560823641000ec480c8080055100376480be0800ec3017d90801297d2d40024080115f0cbd6c802638abd800160800a7f002a54803c0f20c40044080260f09cd34811a08062530031e882f445be10010c080102500fa6881e28a62a4001601bdf8001208005a7008e44800ea6eda8007e080ae4900026c8022080a6bb000d6880320831525000094804009bb82500000c8018,
  0x8013670026908376076eb4003c0802fed062cf480240802eb1007e548026080d4690001488072102cac00a008030e50619ec800c19cee40008073e640100080046900a31480380800b890762c4807608006a10404d0822e080006508000c102cf4d00f8080008908003df01c2f500540800b8d00605c803c7f95340078080063d21f1b480a6261018000e0808a850134cc802a0a9747500000880060806fbb00c634801c38d68400020800685255e90803405a9a8002a0803ec90008dc80920800065080028304e07101fca918c80020377eb800040800161080016f00a8f1003209203c004e2da3f0008205a20400fc08000c50399fc81ac080044304771c80340802d0700492c808a0843d4500012080c8313930008208036b90212ac808a2667180032758a14000c03fe2400e4081177f000a6481240804f6d000aec81be0800ddb00cb508252029ef4005221e5980072024e340002080089b359e40800c,
  0x80021d2a9040805a0a32640046080003504ce008014925ce8003a6bccac00b608017f510bb988046084898f00021c808a51d158003c080393d06dc2080200841d970003208052080078d00521480b0081522d000aac80480808015000244806401ea8c002064667c00100801f850bad2c800c04fefc001e08013f902dc30803c033f1800b60800c61011b6c810603c4e00008080e28700149081360803f590050ac8048082012b0000e4805434572c01c82c47d4010a0802e1f00093880ee0800fad076ca4811a08009ad001d8880260c1a18d0000048022080026b104358807407e4c000b4080048b00756880dc08126ef003c60804208bb42900009c802c0dd33c0078080125f053efc805a080388f0036e0802a02a88c003a85b6a80014d2f1d0000a01cf7400ce0804e1d000e808006080bf3300049c804808055a9000554802a2bda1000120807b71001a9c803408018a702424c813a,
  0x801b730098dc801e085eb890000a8802c0800c25009da080ee08001fd02b584801844cde40006080008b0271c881521ac71c002201c260003e080286105f0cc804608001f308004e100d3c9023a0800959009d2c80a80480b402ea01b7c0002426bd98003c03148000120800821026134800c0803d1f00202c8088080005305abf480300ace6f900000c805c158c54007c08cf4c00920801cb705410080b8080116909ba30804403c508004c140f1000660804645001be4800c9d7d8400f208044ad023558812026bb58007e4f104400ca3e0328000e080637f0002ec807e08000df042040805808009eb030870801808034d3016b6082f002890000d602ada4015e060a480028784698004208000e50260c480dab86010021c0820ab30004e88028080a00d005ef8804e0915b4009608008330fb0408080340f40002a080b71d001144800a0802da903fe58808c,
  0x8021c100224c801e0800a930066d0809059b8b000fa0a0687900000c810e0802077000cc080240800419286338801e05510400446f36a4043c08006ad0327fc8008080159b00143c800a0808003001338804e08003df10fcbc803803158c00a008017f507860c82520805053006c78805608003a101706c804e08d54eb000020805a080470f002a7c80b206ef28001e0801459002634800c080175d043dc4806c0800065045eac800e306080003c48af88001005af7800e46992a001040542d8003603f6440070136be4003608eb47b0000608374082104900092880700800b57008ec88054080edd7000210802008003372f0ad080168b4db400080800eed310e34804e08009d9019b888252080013902e7cc801608c958000808004ff00cec8800c080222b006e20809608001af12950c8058af5edc0014080fbe900275c80100377dc001a1f737800ee3bc724007a08021d7004a688022,
  0x8000ad08002bd014f5d006408010a511346c80ec02e09c00b434719405b60da958003208014d5017ee48064085fad300003c8086795ac000a00800edb010380801a0803121017f84802254b41800aa0c1f24003a0806719005040800608006fb00435c800e197098002e0834df9000114803806cc1c001e084f0fd00025080100801c4b001ef0802003005000240ae39ab0000088010080d925002538803008018c11afa4880060800f6b013d7c807e7f686000140cfc980004080148d000bd0800c0361c800c6080120d011154801a0800c950013b88040080b477009918801412f35000b85a0240001a08000c1032d4480cc02660c0094c0f8dc01e8053d14034c081e1cd000804801a1ef0100018081169f0016008016080094300393c809c08002bd080031d00d14d008c080079d02f83c8066110848002a081a7e5002024803a0614d0000608005ab47448c800608034f10016988056,
  0x7da70000c559508003c0bc420001c08007eb016038800c0809e1700021080320c6c9400405aebbc000e080059f0191f0800c0803b23006c2881c8080010108002410a34090294cb444004180800a850039908002499864005408b0fff00001c800a08341710008d08008056d40002401f6480022080009701a6dc80060814a29000138800608002e70306e48012080013900f0488012080011979a5a4802017a0c4005a08009a9010a60801c0800a630025f8803e0801a89086b9c812408014710041348006100001f109de8803201f2d4012c0ce914010608030910950708296080183709d99c80820841e001580801951050090811e19d2ec00f6336fa8011001cfb8000a0804177005544802008006790134248006d40a08006408001010189c0802008001f30121008010080025704332080180800c730012908024cea378002008074a7002cd8809a13209c002c0800a570130ac8018,
  0x47dcc4002a080010f018ad880180aa0a5b0000088012161c0c00120800d03005aa0812c080ac4f00c41881742c8de0046808001c9027f1081fe083d9f100010480c0080428901ffc4800a0800e9523178080240801297000d088054026df0005c080fe030001a8801c08000530341a0803c0919c80042080158316d9dc80020800047080004905d3e1000aac43c4003c479dfc001204dbb000786eb800000e0800b156fc424802408000ef01d4bc802446d8ac0012645e30004806c9a0000a080010d08002090268ed0096080221b06f420803c0203e8006008012df08f59880f008012af00a578839c08008db085410810808016e1001500833e036c8c001e051f9800700253c80012082757d00087c801e0c9c78005608087b300a4d4801808386410001b4801896466c002e30cae0001edcc71c000208024dd001ea080466036b4001808004cf55725c809e4adce8003c,
  0x805a11003f9880523ef04c006cabb724000c0802e19008d3c809c01d46c0036080032b01f1408032081048d003e0c80060803383002770832e086fffb000174825a04e2c000d001eea00212080ad050003748052080334107f068807e08000e503ea6c80b6080fe270005b08006080006b080007f029435004c44f94c0006080100f005640802cab7aa800300800a3904cdc8800c080025900daf0801c0809ac3000a08802008007bb0e5c88801801df7800460831a7b00048c80480472d4002a080a7bf0004c880440b6f3003040819c87000d6884b6082559500024c81323556080044032090001c1146a80072080046900480c80ae06c948001a080dc0d0008b4802408256b500044c803c0bca34006408039b30003fc80440800097017974802208007cf001cb080140806f1f00ad68801c0800f950011d0805c082a6af0000e8801608001eb0abd5c802c0899adb00007c80241a441c000a03ebc80086,
  0xd86974000a09a02000740800d7919584880300809c6500e608801808004a320ec18803a35e404002c979ebc001208539e10000b8800c0801051002ba0803634bc4c00360802635000ab880120800089048e2c8280080033b00468c802637bc28008831fab8000e0572bc000a080addb0025c881a4080058100b25080980800e0902e36080040800305080080f0074e90044080040769b1508012055dfc00400674c40006080021d0888608054b2ce4800180807eeb0010f8802c074710002409b9f8004c8401500014744c2801720a1537b00000c8320080fd1900012480b808371d50000e481460800e5d00696880ea0887e5f00013c802a0800de700a0a0800a0802f45036204802c08767e300005c82020803b45000e708006080274d03f03c800e0826867000ad880707862e80062080199304157c80062f5a98001c080280d000c608062bcf85400be0800d8500ae60801208154f10001448002,
  0x98f5680042080052f02711480180801f7b004be480120800053080025f0dadc1008a080033771442c80200801517005d2c802a080341b0033988018c43dc8000c0659f0003a01d604003e123fe000523635f4016ab68e6800180830ea50006e880be0808e7500698480021705480078773fa8003c3092b0000a02c9ac006c082592100018c805a080005903d230801e025a64007808008152d4cd4824608002f90164b8804e080f071002a5480b4086f709000024800608043ed00097880240800061462c608234dc7448000e0d720c00280801b8300564c803808025cf00a6248046080071f0b313080140808e510050f880a8211a1800587abea80318080594d017ad88014a456d00010701fd000200804c0f010a90801208c8cc0018194464004e080913d000280803c01aba8001e080035b08008a500611d001255ca7800780800b51002a3880180806d4f01eb48802a,
  0xc6c58020e58a424017a08001e708006bb00ff4900a8080008b4305a88002ac64d400160807835002268802604a2c40042080047f01cd48809c087dae9000080807ec17a8c002808002bd03d20c801e08b39d1000078800808228d9001448806608035b7013e5c801208018710044c880a27b5d7c0018082903300007c80400800af100225c80921549a000a00803c710037e080724397c40240080111500b154851e080134307c400801c0800371014238802608016930020bc800a7fa238003c02157000e408010c1000dc8803e418b4c005a08150c10018888016147204001a08005e766129880b4029b1000400fbcd000800a7f30003008029470144508016500ba4002c03e8ac009a286f080002095a7400e812ffe4007403b96c00fa0800277056898800e04a014061810519c00d80800d6900115c800a0807e2f0003a88054081209b004110800c,
  0x1055040014080023b526c3c803604d8c0002208005b303e6c480540662ac002061a4dc00580811a4f0000fc802a08001010105308080082d9fd0000b0807e1fc01c00180801b3b04439c80c41cd1cc019a04acd80208083378b00010880a4080358f007bd0810e080068509046481f20800cc70a8bb0803c08e4727000028800424c8700054659958003c0805b1f00033080960800e27323c0480200808c8f005014801608004cd12190880443f45d000281e7440002a07a694000c084f6df00006c8008307acc00a0035e1400f008078e500449481224debe0001202b3cc00525d8598000208001fd82dec48006080080f08008bf0020f9003c0802b970039d0802a0872be90000f48232080062f0575b8804e03d49400060318f0002a08014cb01046480320801837001c4880040800119080033b047b51000e33e66c00460800f4f1e4de880f2080074f0bef6482020e9e2000a4,
  0x8008dd9cb3b880020800565002abc807608029ab0622f8801a01b2e4000a08035090066008026080eacb00199c820a03cda0003c0815529001be88010093288000208036d10037e480a80800641097b9480280809ba10018248030083105d00006c8006080244100d2d8803808003df0c4978804608000a308486481d6081d300318b63620003a13b834003c08001fd16130480620c39500022080727700809480a20c0858003005e84801460817edb00013480100801e0b0a929c81ac0803aa9002a5c800639b948002808e098007a034d14003a0802bfd037bc080060287f40092080ac7f0027b0800a05d71400500801393000d0c804802b2ac00309cf6440016080062b033240809c08000f10f457880e627ded40342081002b0009e880e4080078d0b3a1080be0eeb24017c080963d00053c80be2b458000143be6d800220a7204b00000c80300800cf14cc62c8030,
  0x8004190054648084080344502abe48036089caff00002080640803b5901b01880c890914801f8974b58001008009057c2d9880f077e8d80194080025101ca90805a049514007eac1900001e08049e100176c80160936480054452eb0003008061e1008df080660800293238e3c81283e4f2c01ba2061000128085ada900007080840801e490098a880541000025731300c1200800f4f1085c080460800f5b028764806c0800ffb0d6fec80780ac22401520af71800cc086596b00007080760800059bb650c80120801a170565208050076a80002408004a3a10c08801c18c60000300802f2904ede080080832e7f000070805a0800101091a6c8022052e7800ba098ba4002c0800db70048ec80b2036588027682349400443e96fc006a087bc1300012082041ab87801100801f0d000d18815a0be19400680800edb002f8c807eaa9ae8005a0825b290008148046,
  0xcdcd280068084392b0003388036bee1240018080136714a524804242eab8016c6ec550003008017772c8e90805c9f1ad8002401e61002c26bd7ec000608014330012c080024b734c0030080206910534c808a0806631007fd8804005b21800560b33b4018001a36c000c4341740042080002508000950a9881001c08002a504e0d88036137e2c006608000bf1b105080cc0801f6700fee880780801a11001c68809c0801d3f00ea308044080042700b7388084081387d0002c08042384c940148080017f09815480722b3e48017a0800a4904223483561b3458001001ff68009008042b500208880e4080018d206d60803c08012d105b818801a08043af03614c80520800709072ab0803208006df0d627c801e1c3630002a08f163d00005c80060801e170086f0802a08091bb0002e48030429fec007201e3f8003008005d100269880462c0e5c002c080008b02ee348030,
  0x80e7890015e480140800f5b35a6d480e20886d470000a8801e080122b02811c802c0803ba50008248016124008000e1046b4006a0800883026e0881620236dc00148da8a4004208000e308002c50101f9005a084dfa700017c8070b6fbbc0030080202900074480260c4ee80028600b2800140806f53003590802ac843bc0016080142115159080144f8388012a080098f06606c80720806b41004a7080120cecdc003c01da540026080c59f0006b880b41f8ec0022e09c74c016c08003590b336483b60c8de0006c0800125024b0880046ff3c00018080621d000b7080a20800edb01ffa480028895f80016080146b32f3f4801e403aa00062023f240016081342900027080620223ac0006080e1290001a08064081b2710006d8808c0803659000940809a4f58dc0026080018d08001a502a1c1001c0803a7901f0c8803e11de240022053448003c04bcf0036c,
  0x80005908007d3048301008001c60003ea04c25c002a0802d490067a88010180b88002c08000a308001a3031ee1015003704000ae08085d5013d0c800c080c137001eec807c084d36f0001d480500802813000f4c807006857400320800c830426d0800a0801f850d78d4800c02c2740006086140b0000488042080349700081c80120899457000030812c080263f001668800608127bd0000e480060260a0000608e2f1500003c804e3e92f800fe4cd3d401f64e9b1002eea7e4ac00260800c61004ef880280805cbd002e38801a17e2a4008e080018d31e7c880b4080058f05bc20802610ce8c0040080242905cc1c80960244380074080d199002680807017a2a0003052efc0006e5f7a04000a080010d0800241098d31004a0c73e51000004801e456e80008208001c9374a0c8008080077300f97480303503ec00d20bcb1800480860d130000c88072842a64001208239005ce,
  0x15c3700024080003d08000c703d979003c19267000161d49b40024084436500006c800e01fb40000c07bf380040084ca8d0000488024080004908003d1084f61003608002a53b70e4807a080057708007b5004601003c0c2948000c080756b0001f0801208009550333748054080f48b000bd48012080704f000880802e0378e40360084cc4900014484444e4f8c00180801693014d6c803208004bd0637d8800c020030002a14e63400063973100006124234006c100006b1998f48016082d9eb000540802c02f4c80034080002b4f1a00803291bdc4001c080521f0002c480682936e4008270db5000560858d8d0002d48018080071302a40c805a080802100f200800a7bb49c006608000430800107166fe100240bc7780072081e8cb00060c80323917b0000408000530ad9e8805abba82c000e0803d1f000ad8800608016e500148480369170c00024087e6070000e8828e080ecf30041bc80ee,
  0x7288300066080094300d6b48018080f3af0008e48024a1877400a60808249004b00800208004eb00434c80240800b6f011fcc800c0806c59006914801c48ee5c002a56a4500030080001f0cc9308054104058021c0800d8701c65082fa080160f053d2482d601f95000201243d0006001e2b00016d0f76400201ac47400de08012df004978802e0800ceb006c0c80960800241add18080aa08012b519f7448070080154122d22c801208003b9091de88048080beb5002ad8801209e64c000e0598d80006148ad400368b8820003c0ceb78002401aea000e40806037002188803c0803749012be0801808009ad0022f080121b457c003410050c00660849f8d000408863202addc007008001bb0203ac816803714c00f6081db7f0000a88014a10b100024080a63d0062a8803c02df1000100806a8700195080680801d87003380806408001cf0081488014,
  0x30167c001e08008ef002d388016080157d001e5480140377d4002e08008590247988096081e41b000f3c801806b28c0062070f78002e3e730c014c080071f0221b4804830ed4c000a0331200020080015143352080c608041bd0055cc80ee08001d3080050b01b64903d80817f4b000a3880e42ce740009615795c0006084e353000138811c080341300f5b080a2080055100cac4810c0234cc005c0801147020d7c8018019fac002e08002dd1164f080601b873000504ffd3000dc059448002c0800469061cc080a00804bbb018000801a1d98cc000c0803fad017d648030ca970c008a0ff040002408039830004a880727abf1c001008005cf04659c828e080092591fa5882700837e7d0001c8808a0800313040d1c8102100006d4c5a208372084cbbb00003c8032083b42b000208801e0819e230001cc80120407380004029970001408027a7001558802a080642b00191c8012,
  0x800ffb1f587c803831019c0010d8db3c00022c22500088080035908008ad0042c1018c95e0c800ae080091d05efa4800208003e55469388028080006509d2d88032080271900fd8480540815043000e84806c7090fc0120181b0401ce0807207010d788012080b2d300373c800408d0b6100006c80240842ccd000384803c080002f0ecd9c802c0802f0504e7948178080011512834c812ec1ec08022608012fd03576c8030056acc005a2cd6480020100001d246b78801c080027731ab50807208212330001748030053dfc00080803db5034c2480460800e9504a97080020852a2900023c8052081964900136880bc0df730010608002690822848182081f7db0008c080180801f49005150804c0801607116868802a0802867009abc80f81c5f5c00400945cc00242254d4004a08000c5018188804eccaff4004621a230004e0ee8540140027ac402a6835528013c26b5300026,
  0x6d028024008009d90378988004b190f0006c01ce780006080095f2d83c4802a08009350173b8800caa80e0004238f0dc0032080438d000b98804608001c11c0a64802c1aea54001e0801b47007a688048081ebe100009880467313dc00080e6e94007e080e917005ef0808808d34e7000060802408016a90019c880020824cef00020c80d20809a8b009e50803c5505b800f0038a980186123f6403d026888400421801f800c2080102b4dfbe4807c0823b2500006c80e4080016708002f501fa05006c3f3ec4001a76d57800040809cbf004d70801a080074f20d934801001a8ec0096080038f04bc30805407855800aa08344cb000164803608003fb1a8b58811e03978c0104080083f077adc8058080dd5700039c801208022310022b080020801a511b7a8c80429c8558000a0802f090283bc806e0800593055108823e08200630007a481c46f71b400060805197000a2880b2,
  0x8000df657890800c081efcb000868801c3e3640000208019a321868c8030458bac00463482d00054030eb800060832ff90005dc803e0225e000166415bc005a0800287037d40801a081d6e70010cc802a04b098000c08030230299e08082080dd150044048006080004f0818d0801408068110004d8802a028364003a25b66000321ff0cc004875566c003c08039e50040fc82080800a631e3e4c80fc080019901985481aa080092b946d5882300891d350000c8838206dc740038d12b7c0010080188f00279c8026080fa2100038880100801387000c78802c02b1e0003c024d280018081212b0004788010b41d28007a080006d080050302b82d00f436aa7c001208294dd0005b8805008002330112e8802e3aa1cc003835d26c0030081f3bb0000bc801009ca29700000c801e081177f00075081381de5c000140801bf700246880d008145d90001f881f81c95d80368,
  0x3aa2800b0081172f001a98804203ef6c0058847eb40048080463903087c800cafddfc00500806b9500661480060804e3d001460803c0a295cb000008801e0831e5300005c804252ef380028dce618002c1af440002a0b89ac000407bc6c002c0801b4f00764c800408018eb05db64807e0b1888004a08171f50004b480ac08006f70052a480300800755002dfc8182080285100b3c880f608005cf1208848240080019908009e300931d02b215c5480186080007184ca2480160802da900b2b0801e320a84000c08018d7000f24800608030a90057308002080b69b0028fc8016ad41e000900800af1006a80807e385794008c01a5e4002e083284b0004b0800c0940c8001a08012fd019bdc8010080b7a900087c80cc0906e7d000024812808010a505d2e4805e0db90000180800049182550809208008cb00b314801e08021f504f1b0889201e0e4007808008ad0059f480240801da700ee748002,
  0x624d8c005a064fc80314080357b0024d081e0023a10001008036070005d080b00803acd02585080640823dcb000078806601e1d400420abc1800020805eb7004f4c800c0815907001c048016057c90004a0b9c5400c00878b210000648184cdfa34002a08000b523a0008066096f3e700000c80b00801625002dd4802808002ab05de3480560800ec30614d880100800c0b036ee8801e09a68c00d208cbadd000078811a08009a30187ec8188b2c544006a08001c100b7c0817003202001f60803d9d05e9d481400804db3000c9480280244140048046efc000208013df345af0800a15ddac0038024a04000c0826af1000224802e08000e908001df0dc9f900c20401a4001e3ab298008403c1700004080552b000678801408020770021a0802e0c25440078c62a6c01e808009f513434480480804e85001e4c800a0803b110101a0809e080006708001fd06d3b5012a9a353004a4,
  0x3d67c002a0800c9d00a28080180990b001181f296001b2080010f0345ec8232419448000208000fb03605c800a08000594479c0806007cf80020c150008000c0830fa10006b08114b47148002a02096c014ac9bec00034080179b1607e880180696d8000e080484700038c801608001f35332e080ec910e38005204884c0078083f00d00032480500f56fc00d80a15c4004062c7cc004208000d3080018d074461005c0921c15000028805806823800960449c4005a083c7510004088066080d74d0005648186117d8000842c185800840818875000330803208987c0042080f96d001b088388080017b024f4880b4081c489000210803c091427100001880246a0ef0004a01feac003c080332f0127ac807808510830000d48006081dcad0000c8800a0d80cc00840801675015dbc803e038d70005419d6680072123f14001c,
  0x18e384006605eb10002e0800269080043f01ee4d003202bb1000360812f4f000694801003069c0012021b400038088a2a10001108058a51aa000382a26b00022081c8df000abc80380807b7700344c80de01b9400090080125302e520804265abe4017e465a200026bc5d2c00726ae9500010113370020c0801b730020788060081a7050002a880180800565008308801e080070906a6cc802e029130000c02bf68008408002ab007a70808008783000240803ca704b568803c3a3df000d20391dc04a80806ebf0003fc800e08352930004c080280803dcf00633080080810975000160808e080006503042c808c311c9c00363e8f40002808009490066f0802408001bb102108800881036800761ff20c00080848cef000194801e01aaa0002816f830001e080420700516c80360dc7b8005008018d1093f888082db0da40038,
  0x399b9c00160322c8031a08673ed00005c80a005c06400320783a0004608007b50444cc803206fc10005e0801231002ed4809e080094921b6c88118080b0bf0016f88152189ed4000a068af000b6209c5c001e08013ff30d01880721c493c0028080114502c3c4801e089f799000018803c0800841123840808a0c996c001e08031a9019dd0800c0256c8004455a990001603ed54003c08022b70030e4802c09e5640072143ad0007e257a2c00240c17b090000048022be6578007e0800a6306539482ba080018d080051700fad90192080158f02b31c809408011270045b48026082da810000a0802808020690a9650803e01ed6c006a0800a9326d240841a08547c00ba0801b25006258801e0800e9b0011ac801a3b5bc8001c3fa8f0001415f988001603681c006e08001f3ca7ec0801ec99514004e0801607213d78801608000950dc62c8020,
  0x71c600001cc933a800960802501000a1480b618b29000120874d7300015483b4086fdc300004c80520810ec1002d0080320801e3d01ffcc803a1000013dc333880060800aab0039fc809050a1bc00ba056e98007204d28c003c08149590002c480c008012b904c824802a412d880008080015b00c508800a42c96c005403f924003603486000320800e3563c76c8054bcb1fc009c01d5fc01b0299f14001e4df6c00052c474cc0012587f28002c08093190004a0802208013491961f480420523080078080632f0054a881228dac1c012c08d71c01680800c2f0025dc803608059db015e90808208033830768e4800c0803cd10010a4805a08089d10003c080327cf6b400220802a1305c1d880d202d6e400680800acf0014d4802e01a9e800a803a9c8001e080045500606c802608004250dc190804032e9b0000629dbdc0020,
  0xc35b800c0bff9280084089aad7000030802a0800cf102b52481da648ac8003e04746400180cbe7c003c080eed5000f0480ae8f24480100026ce800c201d9b4007c0686c4018e0810d0f0037f0808e080088300d824818e08c811100002880a2043a9c000c043c8400104ca964000c0840c7500036c806e18e968003aa7c04c005c080128f0039ac817e0801471003060806008009d90041a08284084dc5d000038801008001155ac378801824c288001a24b68400344b879c02060802209034120818016fea000580801de1002e50813e084773500003c80ae08000b5372948806e195694004e0814e090003a080345d6d680018089800f00001880b453d8a0002a067aac000c0303fc004808000df06b85c807406f6bc0018080092f00625481960475e0012208001df6a6c2480940800de722d7e4800e7b9688012c,
  0x80bbf7002f1c807a08030a9008c3880480802ae3009d18802808030c70577c8819409074d9000010821408004fd0066a880ae2016cc010808000fbdd349c821846b58401ae0323d0007834e30000301b88e0002a08007f7001efc80260809ba7000800800608000ef010654804808004691148ec80a208006b920c9e0802e06267c0054080095f0042b48042080634f01a35880141426f000183e53c000120818ffd0001cc8030038ac4009008022f70014d4821c07168400340812bd10001d4805a080006108001f316b769005434ed200036dae7dc02606d2e14001605bf080006083e3f300018c805c08076df00035c80900803c6505e694816c2cd624027808009850cd03c80720806cb3003c88802430c370005a683f44000a039a08001808e9a410000188014098a50001c080008b13db68801e080d51f000dec8008080280d004664800c0800f29002114801211a0d0001c,
  0x8007eb0313e0801a08001e700805c802808002d7207a74802611be1002280802e970148c0847408009ad0aebc8801208005f308452c801e080141b02d47880642a1830000c080283100b83880b60870595000044802e02325000420a3efa900000c80b4080187100318c80120800853011c4080140801ec7024578806c0862e25000140804e080359902500c80220f1b600006080046300fbdc80362973d801a06d0508000a080a2d7000a74809008008dd0019a4806c080033b01de5c80321db208000a0e02a40036080025900a6c8815c25500000d40b831802bc0801c3303ada08134080544901e128800a08047870054fc80021c8020001008008db00564080da08adb40048083d3a900008c802208053f500c3d880b4080a7ab00033080180800aab0017a0800635273400260800f47054b38801c6cf390001e32c2ec0044080a7e300043c80360612e000c6080aa5900035c8048084a6ef00034c801c,
  0x8000b504d6408030080016700ea608018037c5000082f79e0000a037e6c00121ae2a8004e0a140c00066c5f400014021508004004999800fc03e3a0008453f268000601b63c00560680e000220803e410003e480020fd6880072065fe4000a08001f70356a080060802947000744804407ccac00520800aa9001d8880ae29e8e40054072fb400686343240046037f3800aa21ca2400ca080049d046fe080bccdc888033a0849a510001d4823608023290102688006080bfb900481c805a08006fd580ef880540c60a000464d76fc00125ffd90006009351f3000030805c1dac680022080793900546c80560800517005ca880b408000ef9b19a080a02383e000020a65940012080a28b00a8e880ac0800269d9b5a0801a080b327000a94806a7ea3c8005408198eb002130813808089270133808090,
  0x805e570003248024080146f10a2a480240800337055e8481223ddbb80012082cbf90001dc802a0cbcb0004c08000e30511f8805a080476f00065480ae5ffce8000608001b71c1c7c80720241380054080051b011d3080a208006a10023dc83c20374a8018c080048b00a43080ae0802f6f0024bc81e087ccd4001208001f7af52308016243bc40042052aa0000213897c00540801c5507d98480d2080023b011dd0803a08084e30130d4800c02d1d40006080004307f968800c080112d00dda080480800713082890801e163e84000e26b348006a0838f6f000444801249260000485ba85000320802db5012ea4804c01e654035c1391740384080175d00175c8052347190000608f5a53000024802402db64006e139ba00022ac9fd4001a08000955aafa8800a0805209026dfc80060700080018080037100f4c88036082085d000dbc801434c0040022,
  0x8000c50164c4800808064150003448076b50e0000325295040030bad62400221084c8043e02d35401920c44280108084a7df00010882c408343f7000240802601b4cc0018080089b001f1c801e08028d5001148804206d72c0012c698200006069c4c00220800071080021d07ce9100360810c6900096c805c080312d03b29480180800239008404801e06f38000180802263015170804e19049c000c9b16ec000c0802405000bbc806a08118bb0002d0805408005fb05e39880140801d75007820803a05bbfc0032080806500a508803a080130703186c80f028edbc00360805a7f0004988170081dd230009f8866608001f308ef6c802208000c10800551038029001406e290007244cb0c000608fcf29000040802e08039bb01674c80124f0140003659961c004e3e6d18009e0801445008ddc818609312d9000010801690d74c005010160c001c02be240018,
  0x10000118666f085dc080004908004c7079a3900b4de0d3000fa08041150046a4801e080d82f00012080b0b588c0001c0800623060ee880122a33fc000805ce1c000a08001cf00e1c08002039c4c001c0bbfd4001a081cd0005e085c1c7000234800618c9d8004401ca800046080f2b100078c80ec3f0394013c080eec9003f9c800647ecf8002c080164511854080060801db30d2e748034028ecc01880376e40690080025f01b41c802405d944005802e494006608005931d2c98801408004cf00d1b0800a05bdc400080809a25005bfc8004080041b015d1480fc080012507530c801408021b5035a64802207bba00018234bd0001a031cdc004608000e30800233018ff100180808a7701140080420801c271b0c848042130fc800120804c0701e7a48042021090001a0800c5b008fa480121126180060080cd09000338803c08000e501804080be04abbc0024,
  0x80015b2054f0801e08075a100199c801008049e1000534803c081202b0015b480f008096650088bc810248e028000608068690058a480660800025607020812c02d7f8008c08000ad58f570805a3741dc00d610a25001da083c6a7000054801801aa840074080098f0031fc802e0801e6d0d426880360800265007764801a0802159000d58810871bbb8000c35a16000b80860d000140800a67001bb88018023c780082080514900e69480020801b37010db080960800e6b3b9cb4816223f0600076d82c340276043ab8045e4bb98c00181168c4001208004eb016ec88010084d01d0002e8805a08001010134948006022f6800060283d400021231b8001c0800d81225ab080da02d59c006a01c3f80026080a9bb000454800c0ca7cc005802ccdc0014082bac9000274802429f5e4003469468c0090031194004208002870186788044,
  0x8002e300e030803a02d65401680f6c0c000204c598004e02c9fc01e4080132d002fc48180081c2310015b481aac77a3000924523ec0030080615700115480b4080146b0370948010080098901d4b4801e073bd8006809cb959000008802409d4635000010816e0802bf3004844817e3024a8001e0807e91002e5c80b608f27910000108054082fe510000f8800408002395ca960800808007450106d080340802c9f00148880600db318001e37e66c00320836965000508822203edec027a0960f3700003080de0812dd300387c80441a1034002808327310007d48060019f44000608001af0a81b0802a083b4550001ec8060288a4400020801d99000c58807c7743600044d667d8006008005170fe7e880481544d8021c080018d0e669080041f108800b00805d050003e8806c1dec30000c080a897002a5880728892ec001008000e317b074802a08cca00038,
  0x800c0b006d74803209e818000c02db30003a080044982b8c480a82f0ba40032080002f1574c880d80800b570ff128803a7d0484009e104938000a080e7d700021c80840809e3b007df480f014753401700801139001dec848c2e79a400f402c78400aa08c19d300003880340b9eb0001e956604000e400fa8009c0800011080001f29086100280800623014370802008025e1004ff0802e6c5acc00600800925006984801e0800239080048b0093790012094470f00000c8038056bac000a44b950008c080017f00975880060821c2b0001648030660a54024c389384001c01d61c01aa080a1e300118880c8080079d83b498818a080193104121481fa01be30001c2213b8007a0800607002b6c80eac5383001543829c800020c0044001e260db800281240f800446a00d000280800137435540802408233830004c88024080259305c4908020,
  0xba6c0000c0807e41000648803629955c002c0824421000724801e124a380048080243d00374880b20805f570040bc8038090adc005e0802f7d0358388056066a7c03ca080038f0134b881b808001cd008678800a1a27c4011008050c000408bb10f00009c807460ab9400121c0e1000100e1750000676d70c000c08001eb0c2ab48032080280d008428801084be68000208004eb054bb4800a1734f00090080016103eeb0804408042dd000cb8800604d7d40034084571f0001a4803e08100070003f8802a0807033003194804c08002ef0800425010fa5017c0801c27000a6481920634300588082cc05000080801008001157a02e0807408019a91c99b88036276a1c009c0800283089b0c8022080012508001370224110030080008b08001fd1ec4b1001285aafc010818d5fc00440816c99000fec801008006650342fc800608000e9026e9880120801c2d001b3c8026080009d08005570186c90034182b500012,
  0x80ba5f0012888064080359b00d440824c080abf10055c8801e0802f6f0039e4800c0843c2d00051c8038080810500539c819c080009502961c816808013d92c4ad48026080e8db000bf08004230c8800da6a3dbc003001b85c0006107dc8003c03d430004eb9bec4007801fa8c004c50b53c01460ce9c001d4080403101140880060578240016d83060000c080c6130002e88002083acbd0000ec8046083a00d0001c880300803e2f00058880e408001b10f807080500800223046870809408000b31076b8826602b2740210083ac6700008c80340c35f4007808010f30699cc80625a3d40004608023a70f33cc8078080059900ce7c800217b6c0000c080cf4d00045880900800679005018803608007eb0f66348058080914f003f0c804e36789000b6029dc401900688bc002a08000f1041970802603909401cc01e744002608039410029c080160800607005fdc802a,
  0x80b1dd00beb88022080157f000f24803c0540e400b4061fa40002080109d001450805806000000c80824e11000a1080282753a0005c0801fbb006d88805408001df0650c080a82491f0002e02b8b40024080028d05004c8068080a3310002a4802208052ab01384880980bfb88003c65cef00040084b41900003080660800137080024b079e3d01b00808245014f0480b47f587c001a2292e800640801b8300210080aa03c68c0006081d3050011e0808808018eb1d01f0800207f81c002a0a24280036378614015008845c90000d4804208296110005c88090a8d898018a0801fb5003cfc8014080265904105480166266a000446ffb3800a66b39f4021608030950037e0802c080035f03bff880dc080008308003df07e3f1013e080139125cc2c81e00c8ab400480219fc00080801247000f1480540801069003c0480060bab80006c08019a30d88688072135c8c001e,
  0x100008b1336ac8036080cf07000470806a024a2c004402680c0004085fbc004e08007550d0c5080140817c650000c88340080831b000a688188528688003c0fdbe0005ebaa0440014080033d056d8c80480812faf000334800c080089b00bb3c802a185e0000240d6588000408064ab001470808c080325d0044f8801c08eaa0004408094630026488036081551b000e6c805a0a9c4800100808329005a78809e08027c500169c805e0800f31002160800805087000120348040034058494006e642c88003c373cf0006408005cf006f18816a080538100205480ee0833ba50005288050961ec8000c08e78000100800aed006de0807208067510113f4807a0822bf700060880220a281c00aa61ce5003b21e64bc001e08019b1000bd080380804291018e20801c081b5690000a8804a083e89300004c803065458c02bc0800503003ad4819e04ef000014,
  0x8036ad000630802a1bba3c00780801247008b5c8006080085f031ce0809602466c00500c7754001808049730182bc8196080ab9d00a488804409e130f0000108520080006b0800277030cf10002080079d29899481b60800035b75200804e514ed40064070aac00540800e7501c2cc806c08003fd01449c800c08077e9008d24800602a9a8000214961400162d99d80008080139f001ce880661c7a0400ac080431f039b04808c080080f04448c80100a431c002a0800209031db8806060e0580002262eec000a0821a3f0000f0808cc90158003c0801ee300622080e40803fe9019c78858e0824adf000a64802808085ff000b048002042b48000a1eb4fc00122a6cf000020c9c6a500000480280800fb331ba448030080032b0e9994804e145020000c058f98001202f124001a08009fd0042108064080031d048d68804408636b30000e08076081e0e9000744830004e54c005c,
  0x48b30402d22f7398027c08005031618108016080004908001f307ce0d002622d168005e08204890004a4803c08dda400508c26b400a009387a300000c800208002b3024d00800a01ab8c0090080265300a9d48036085dc9d000060802a08009f50312b4803c06743401b81230bc00f40487bc002a0800cf704fa88804e09dfec00141b7864000a080da3f001650802c080303b010898804208007f7563b5480520800d8d013dd0802002f470003c943ef80046080135705a9b48128029eac001608000670334508674080493d0055188070080075100eb9880060800269703bcc803208002e7008458801e08003cb01255c801c0f615c00240c495c003c0807f4300039c812c06d97400180809ac3000354805c080022d03979c8040885b7c0042080001d1b1f2080c299445c001e08010f100b6e080040b0988000208033470247fc80040800293019b6c802608012cd0887008028,
  0x42a68c00b60b3a7410000088004080585d000c9082c6080f3d1000f2c81902efb24004a06b050022687afa402e208005a72a8fa080480816a6b000cf0800839fd000022080085d0bde9480084309fc00660279e0001c081aa9b0000d8801e07b39c003833cd6c00400bf0ac007a080003d275a28801030c078005408000670b6340804408066cd01a4b8800c080370300fce08036033dac036c04b124014e08005b3010ec080780a86f0001e0803605000e1c80560a55d8006008091bd0007a8804824275800a8080042d08006ad004269037e080098901196c8010080015b62a5ac80483ae7bc006e080f6370022c080281870b00042080039707cc14800201b7d8000c0e3ef0001c0803ec90147a8809002f9e80050080d459000548802208013431b711c80427302f0001e08010030603e4801e10a8c800081000011d95ed8c0944edc20005a,
  0x1f31b4010605a738003809fa28005e0cf81c001402b3ac00421d8cd0000a01dcdc0020080002508000358d28f5001e080422f02314080040801f7b0139f88086601034004c25178400180816f69002de4801808023630169d480c803f37401180aabd9100000c80020ad35000be0800e870592d4807e01a838000e97607c00280803577008dfc809e0cba1002e60805ced000e1c80560b4fc800521d70b4006e080576d01d09880100ae31800480800cb3172668800810d5e800188fc498000c0f60700364bf2578000819e718003c0401000040080010705a18080380802b4f0950b080480800bcf017a80803a26bd9400ea122e6800ce08009776e47f4803055001c00065eb4300006080004708000c70755bd005808004b1056664801e08001b10241988020080007f01dd58801825cf2800040823171000cc080ae,
  0x801f910498cc80020804aed000c38806a03acd40024082518100023480060800b5d0791d0802c04c078003a08068e100d95c800808040f9013e3480c61340c8000c861f50000a29b9a4003e080025708005cb00614100280826045000090807e08000c1080022314bb550020082f02900008c80f061501c0036874a08001e1c1584008208000e9895ab880900507d8058e082ec150000b481e80804d2f0055ac801608023ef000c30802005ab30002803f720007e15fb34001e0802fc3002d48800e0816dc50007c48030492ab4009408029bf000594804ac143300006080080f063fa48024080017501eacc804e42d000007808dd90005208003fb028efc8120081d7f700015c803c35bcec00260a6838007004e918001a0ba50650000048004080098f02b7f4801408055510014bc80120804159000a0080340826fe90000d88020080115f004b5885440f8a30006c49f9080122,
  0x80fde0001c25273800c88b1d68008405bdb000282c178004d608000a37aa91c8220082bc97000b94803008016c3036024804a080044f10ea6080600800239080092f0073a10030080037108003c7006881016e073f9c006004685c00b4080834d000bcc80040815ae10002ac800e2b9bf80016080004708000590ce695001e082e5a30000f0800ed661ec003a0800a3100bee0806019ab2000184a337000609b13f000320b2e7c00ca0827a5700025880180805ed9000318808a02f004009808051cb00191c80eaa577f0000c12a0e80054782d1000408472f0000c91db38000e04267c01901c395c011408007ed00459c808a2a2be003620727dc01981b43dc000a0763f8007e0811c030000fc80b608004ff0050f0812408039b3009f48804e39e43c0020094a5400780800edb025c0c801cc8247c003608020c500d878807e,
  0x2ba890001626a474000c08011fb003fb48056092c20003a7b8dcc00665af5a0009633cad400141f3a2400e4acc9b4019013cecc005a118710000e0805a95004d2c801e5d6298000a0801e2506a7f48098080013d0309a4803a77a7200066084f591000084807208006d34015b0822808005bf0261608002080166d02e03483d60809ba10006308018b63ac00032080096b0b5fdc8018086dac01144aa11c00b41ac11c009001c60400522906880078086278b0000d88014080135d162040801c080017b016cf8803c080962f000510800208080e700172480ae0571100018084081d00008080a00d2cc000321a6cb400281dc2ec002608011c53140c0803c1c96e8001e080c97d00017c81420962b8000c08992110000308026080035508005bf00bce500120800971130880803a0809f950013d4805428851c005c080444502419c8006,
  0x854a7f0001e0802a0801ead090774802608000fb34c4c083820807ce5001fec80148b627c0024080063d3c2e6c804c0800b5170a1848012024ff00048053e8000120858b4004a0800905008168803a0ad3f400080801ee300140c8046084a94500004880425034fc00f60801393000e888050ca4c48019e098fa4900001c8096415cc002d008001cf0557e080e40920a8003cc1ada0002e0846b4002a0775b000180800035080006b0e3e81001e08024290011dc80120804e1d000360803808000c70c563080700415500078448860020a080029501a64c802008003d757d7fc804c0800b998f3f7c801256ead000507cb1f00142080580f00029481e20801849000fe880ac58e9f0001a108d1c00708ac60c00f80801d9f00698c824c081258d000134805223505000020801c4500e47c804c1283dc00660800977011e68801208017a500135c80680372040012,
  0x2434400e408072b30003d4801e8fecd8003c08006171fae00801c080125f2d3be880c27996dc00482890fc0006244988001c08006f7102090802c0270f8015c08055f3017de080c608003350b22a48064080078d3f801c808c46022c000a902460006608000d310f89c801207eab0000c080d9910007f8800c2652c0001e0b4f54001a080f5cf0001108054080914f0084b8803a080020901719c824c0801f6704e7ec83c2930508001e0818e830009ec80460801a1102a03080960802ea5000e4c803c080081500201c8020020cd4004c6e8a940014048a04004c2edb74003c080012502f3ac80a40800bcb00bdac800a08012bf0045c0808619c1e4005a177b800030115ee0024c8249d800480800acf0b1f08800408162c70001b0800690b0dc008418b79c010a02b41802200803be3002028808c1ebd5000e40800301008cc88064,
  0x803c170163e880060c2d3400760408000002080d23b001394802e445b6000aa080065500490c800408015172e9cd4802413cd4c0008048f7400360801bc501f580801008001cf01c320816e080328d001944801a47dd30005808006ad0025e0814a08000a7080020901fa1d01fa08022750009c88208081f109000dc880140375e0001c1a44c8001a08047bf0029bc802444f4ac0058080321d04386c83360802e1f016230800699474c004808005ab00f09c80080801b2300094c801e08048b9002468801e7970fc008412227c00241ea26400280e16fc003648c5a00014080172301296880340a7b50001e21b5bc000e20552800180801a510231f880c00322e800040e36400084072678002608080d70029fc8024023af4038e080010107c78881680228180050036b080004080701901863080181fdb20002608003b90756ac800c,
  0x325b400700800a9700c9fc803c0803fd3018b94801201b1200068d14dd0000a081c391001e9c8050088a10300013c80600eb38401bc08008293562dc8274081072900032484da03cfd8004208006f7003e1c802003fa9c001e3b3248006a080f55100627c80240a575c0036080154321f30080320c001400d811ad540040080008b0f93fc800608004a300876080380efbf0001e08559f70001cc802828f35c00480d93ec00840803cdf00329480260801feb00bf8080160803ba500246c801a19f1e0007c050a480062080d32100061c801e080052f10c268802a020854001e080f6790028e8805408033670005b08114c59318001c08001f70088b0800808000c53c0c80805e080146f00545480e0080253d000d0485c225fc80002608002dd00977c80720acab00028080006188aa008014080150536768880240804eb500ea10803a04193400d40800313049354813e,
  0x80becf00243c80b003ae94000c080c4330002d480240af0f4005a081745f002320801608005930843b4824e08002bd08766883220339cc024e08d398002401e4f00010078d5000140824ec50000b88090264d580004080035f04c200800608456d100009c800c03087c001e08100ab0005a0808c080614b022e98805a0909fb500001480160800595c7a86880440514a0008e08004a30dcf5c806006000c0072080b3c5008220803008007c9021c00800235b33c0042296de8005401d8900268a5ea000356080588d00360480823f8f10017008137510023f0825608001a512a92c8038021ae4001c45645c0006080738d0037b0803c080152b0012188014080d7bd00025080180806fe30050c0801e65eb4c00281243bc000c17d2f4004e183c000008081a100054080470f0088e8802408324f5000500802804e93000866906140024,
  0x801a2f002408804004d8f8001408008dd024eb081680803119000e8080be3bbaac005c089bbf300009480100800427003ad4803c0806b2301359c805a080004908004e10af5010050080025f0083e0815408123e9003f4880a82f5c98017c08024cb0045708352080008301d0f4800cb0a5f4003c0890e5300003c80c8080adcb002d8c801202bcb8002a08131cb00161c803a4ac34000240800509019338808a08000ad4b49a4815e17a128008a302d34000c0c516400600862a0100011c800c1924cc007057d6ec003c0254dc0026080d259000a00804804ced0016e0800b7b53c074807c0800b2301e63c80ec239cd40004080096b75ebd4855a08000fb080071f017ac9000610f26400287289c4001e0262b0000c08206fb000168800e081ed67000b6c800a36d9380030342738004e080fc9b002bd48036738240007e0856adf00003c81440966ec500000c80aa0a0ee8000a,
  0x8001a508001eb02b371009408023e3001158801e0801e4f0f2724802001a024002401bb8c0088821eec0056ced08800b239b634003203e1a001da02035400ca082ccb100010880307650180056080029503e78c80540808bbb01226c802801fc74007abbe320012608361e700010c814a0800257046b808046080092f0033e4803296797001f008044ad000390816413b1b800300db608000625baf400040503f40048080069d00936c80a81171bc001e726588002408cbcdd000030801e080035547bd7c8006080454900052880320ce7ac003608001bb11de988292a91ae401aa080008306a380812818cf10007c134928001a08ff3c004e0805dad003538804e0800dab1e60a4802a0814879002038802a080d2e9000824804e0215a80046080f48b00042c801208001670eebd8800202cb54003a0802eb1062160803c0801d6300214880f8,
  0x1ab1802400800b7b0024e8804ccce340002c0829f3300096880461e494400b408ec8c00440802e330007cc801e08094a5009710802a08001b1068884802e51900001440553380216080ae05000864805a0800397009e88800208004e100517c801816e5d4002408005030504c4833c08008051bdc848016100002f08860882100800cc70558a8806608011812f4054809005a7140014319244001c071fc4005a080015d02dc188002051a640022cbf3d0004a08001b771d82c8088340fec000e0801025004190805808000bf057c60809607c9d400140801cb501160c815459af9c000808005c9277714807e0a5ef8001c0800fef00222080808f7aa00046708dd4000c08043ed0068ac809808048310024d480a003e754020c04a534023e08000e90301f8803008009490c2178805c0934a000660800af3138424805a04282000f4080565d0040c88194,
  0x8006d9047fa080180502b0002408001190a3338802a08000a359757c81ce08027b900328881c20a55ec300000c817c04436c009c08021d70997c480d808002a100618480061fe98800400804783015a98805608001f70261c480640801a690021fc803c026304002077d86c0012082a6fb0007a88082080958900021c80b4080006d0562d480860366400088a63bf0012c080290500061880303431880038080033d008a8880301d750802e6032d9c0270804a8c016e02d2a0001403b6f80054256690001008119a5000bd080120803c0100d74c801a0841029000148802438ee50004008019930025b080e008004c1003970806c080135d036e48801c080a463000fc0803e080139300eb3c80b40280b4003a080010d080013d00f289007a0800e0907f8dc80280819a6f001f2c81620215a000143c8e78006c02b5a00006027b2c010e068b48009a0558e40056,
  0x5e220001c08071db00169880a216be34001a2c3ad000e839cc600002c8c3cc03120800c2f00287880360804f250045d480460225c0005408012df0694f8801e08048e5004f14800e0811fc9000c408046142fa400d808001af08cff4801a01f4300028080136901758080380800a6f00271080127107f400040a14cc005a0800b8d3dbab08008080975b0078a0801808002cf08002e302827100581a2a40010208422d10003fc80980335bc039001d84c02880820593000b1480ac080401b0132fc80ce7f64f80094080003b08000df2375410056080065300604480040800e177bf954806003777c000e08031c70038f0800c0800e4b004df8802802ef6800c0083693b0001088012ace3240002413360003c25d69800160813c2100266480368853300060080045d1ad9f08026155d4400940803029000b7c803602faf0008c1af348006428000073b5e308018,
  0x80013708148080c001fe000014080443f049f48801808026ad003418801c454bf0000601fcbc000208047b1004ba0804616461c000e0800649004d98800608001fd08002f500b89d004805b9f400fa0213a800b03eec28009008005fb9572d8804e10af2c037e08001c904b670801008000b308003e5067a7100aa057a1c025209348800d21eb0fc009008024b509d04c801608006a300ddb88018080675b0068e88086080164f04698480ac06eb2c00180465cc002608241800163b4414007837a4b40008080d26500154c802e08e6503000030805a08005a7683dcc800c0802ce10384b480120801105003a808054080032b059658802a01dbbc001808055ed00039c805a05d1e0000c08016690d00988068062288001c0865fbf0001808030080121f005fa080d2080e045004efc827808004b1009d048016080560b003ba0809208021b30c9c5c80641d8404001807710c0032,
  0x80083f0367d880c4083286900006080082e885000420805bfd00556c807c1c641c00240800c9103e43c802a08001c1129468803208015b507cb8c80820850d970000f0806e63b3d4008a903a6002640800bdda15658821c08028ed029ae0801c03a608000c08000fb020490801808001b7072d20803038a240001e080028108007bb00870d00e408000f1080011b12fcb5017408030a300ecdc80ec028bdc0004a03524001208002cf5cd8708014205198008a090282d00001c804cac31dc0012327df800260800f4d58c83480160803fbf0431a0807e01aed400c2080010f663160800610315c00d2088fd530000b080360d448c00c0dd64140064080037104d2bc802c151484005208006074a088085b4124be801680801e2b00c5f880040d4dc0000608062e900378c80e661b36800900804b31023a988012084d6c003a27de90005a08015f713a844806c0832ae50006e480d2,
  0x92ca1500000c802429f66400020806283006e78801208016c316fec4800c08003d1003c6480be0800bc3004b00815e08043c7002134819e024b480222037604022e85b548003408000df080050901e00100080985ee500001080240801b5903c638804c0e5bf00030081f2c1000b1080660800199a341fc80c61aa19800b073a998001008011fb097f6880026a9144001c07650c00540800b7b00bbec802608012230086c8801c080440b001950804a0809043010c2480880800b8d02b9bc80200800e2702eb3480160724e00006c9066c011a081ae0001e0800527016c2c802462502c002a0805f570003488018037e180024163410005008068bd000230816c080042d2c572881bc0b6ca003260ce3a6f000004801e03d77801aa080898100035c80fc720e9c0046244980005c0a400f1000008801c0804f910254d0800c01d7480006080033d022d94802649a4a0003c,
  0x82f1950000c48054080083f002c8480100802e57005ff4805cb69d4c0058023b4400480805ca700b43c802c080044f054d6480a61384e0023a1122cc0126787aa001a40802267001e48802c0a8380007208030fd000bd480160896083000030807808003f5080067900468101800490800174038bf80014080ab0d00037080660812f1700021480ee0ca008003e804a7c000a080033705c77880560802011002d04800c0832fa7000334803c08028d5000adc8096ad507000781540a00030028a80008263dc1400840800151080042d02c5ed003c080016100fa148026080004908002390f629100661b9f2c004e081d02f000f588046080177b00156c80680800883003a64804203dc78033408000e50a38008096080a10f00053480f019db2c000608000fb0b302880140835b370002c08088080076d0757b0802c03c1d8001224b90c002404c684003c02b14400661d40980052,
  0x80013900e460804408023f30064588046080011501f41c80480409ec001a080bd9d0023c880585a64f800200206980022070d1c008a08001b70c3fc082404665c000240819b730023e8804408000ad031cd0806c08005db04f1788214cbdcf001b007ccb0014a03defc00081947d40030088874004615018000bc08067e50007e8802808136250007c880200800097148778802a08068c500716c8006739598001608101a50001a4808c08001cf01a14480dc08019b503e634819208314690002b882580468a800141dde20002e0287640014080042581d114801626aed000020628fc001c5d1bb400d40807589000a34811408085ff0009bc816e0a3bf1f000008825617f96400d4080b66f003a4c8010080037712474c809e16bf08002a0204040030080580f00038c802208002f9008760803013a880005c0800f6b0030f8803a0800aab0c141c8008,
  0x145450010c080091d0e9ef8801e08008830cf06c80620f0958009008112910000f8819808001f70800233007329000a0aad84010e2b6d580018d32378007204449c002c1247a40070080405d00057c81b653e6e0014c08074e100ebe8811e08a96c000808004a90c90bc8022331b78002a0818af9000234806e1769a800040801615017f40801e09d9e1500000c80320837b1f0004a0805a059f2c000c080358d046fdc823a9367a003ba0cb57c00641bc03c003c0804633002b44805a080019108001b10e22a9003c063c00002615ba8c004c4856c400b011b984002e117ba0014c6b6a28004e3170cc005412e4ec001082b75c008a0707d000600800de7068fd08008906880003c6e10f8005a0800dd3023e94804caeec1c00ae080004908000611319a1001e08631430000248006080094f013c98808c1c8d000010,
  0x8c67f900008c805e21afe0003c080006b1014a8822e0b0094050a08213290000a8801aa16764028c96f924000c08031c30070a480080941785000014801e0806e1700408880180933980022c85404006e299038005a056a640016080067981a5d880b60800eed5db66c80122be00800401ac448003208012af24459480120ea44000160803b9b00372c801819e12c001e0801fff015048802a0800cc734f56c802a088b00001a08007450349dc809603a82002e6653de401ce5f2d5801fe080065319a90481be08008ef005cc080ba080766f0002d4804e099b5000c409537ab00001880020a191400480fc014001e0200380088180000750ac188038080022d2378188030115a4800160219cc000608007b52079c0804e08000b501a1b4804881e82c000c0802e030006e4806e01c960004e06a23400c02d4ec4014a,
  0x80132d001c04800a08033cb0278408006086a61300003c806e08075910004d883222b8a1400ba025f20000c116e0800360374f40042085d1e5000258803e48a5d4000c08076db00a73c80123d7ce0004208037f30325548018080c203006df4807e08006a30021d08010084eea10000308008ab5c80002e2fbecc003e080090508ba388078602458003c08000c5024a40800a080100303b0c4802c921d9c00302009fc006c080016119495c808e0800595d1a48083f008006230709e080c208000976539e4838e08000bf080016701b901001e049644005635a728002a01e0bc0076080050b110aa8800e080e8af00023c80301ffa74006c03910c0022028740002c08007cf02d1e8803c14b750005a080501d03b53c801e0854581000080809a08006fb18bafc802a0800b9b04a7a8801a9008e4000a649fb0004408004cd00392880060d7af40010024f540050,
  0x8001b7691d28805608ea91900004480529620580050a8cf28006408002930960f080082900c00004080b9ad0001f8800c08006d3016c208014230c48017808045ad000ac8801e6bc2a4000208001fd760298800a082a03d000534801e080155f029d488048024198002608b79ef00002c802a082e44500021880360809b5100820c810e08006b916964080cc1be0f8007808daa803ca080035b8ed454817008002ab007364801208024f5103ca080100800347017d00800e08a618100003480520800047080009dd1fc4103aa150bd400484276c400127a4208002e08007f7d8159c803008039e500977480320464980034080040f00aad080260e6504006a08003592cffd08018417ba0002a080855d004c448012133a880048100ff80044046930000a083e3950000cc806c36c414000810b554002e0800641c920888030364fc8056602306c00300bd0f4000c,
  0x3e1ad4003e08000bf122b2880f008016af01319880e40803feb00082080b81087b00006aac544012c08006f703bb8c800235f69800821ec0fc000208000e90c3340802e080124701cc8c80320804d41001900804809b21002b008028490013b080360806ef3019404801408002cf00da74814e01e420026608540bb0000c4804208004c702fa108006531364002408003f5b7406c801c08004cf06af14800e2f8c78006a0800b3f00c1a480240804faf00045c805a021a08003208003e5006c4c81a22707b000260f580c0030088697100004480100a49dc004208d36000b6082ef40168071f14002e080011501d7a8800608035e70105e4804a10002e3004d7882469f6514049c025cec002a080041b931590800808002a516e2c080125e3394002801b75c001e041c70003c5d505800202c3f080070677e68005a080c01900150c801e,
  0x4084e000320691cc00660812c130007f08402030adc027c08002a5010f4c821046b52401b62962d8001604c59c00060bba70002a08069df001374800c080074f224754803208000b508003b302c86100522ec35c0086027430005e0b2cec001208002ef7891508014078898001c082ddf900009080180800b7b012540803c08000ad07cd888012080116301019480ae0800c7761ae98802408044ab006900800e081f907000134807e080704f0007a8802a096508300001c80ac01f16400d808000670800355022efd001e7b273001580ff6a001000800191440ca0805406406800565a161c001e0800b3f21be70803a0813e7d003c24801e08000893e36a0806e08000ef080015100f125002aa7a350026a28ff3402160816d3f0001f080120810001000244803a080048101e6a8809030fe8800ec08000671a34a0803c08aac2d000068816c818550009c0fd6c8000c05af00001e,
  0x800943001a10806008001f305b8308024131118004e19482c00720808a0b008928804807ba6800421f8eac00da08004c10800557004b2100de081bd0d001b1c8016083633700004880560816e170001dc80541e7cac002e0800f590036488024080353b00120080aa251e9c00040801051000f24805a0800e570029d0801408029d7008c18803c080c76300275081f8a17fa0036c080207d0034488034044ca000201688e0008e1499c4001208087770062a080140ff098007e08b3f4002e080008b0b57a0803608006b90206c4800c09eebc001e0d2d20000c0800b03240e5880300800985c4e258806c06ab90008c080452b0008188054080402b00b050807e0f54440028364d1c006008063050009cc800608000ad080030501ace90018113b38001202c97c00741a35fc0016080006b04137080720803c8900144c801e076b90005a0805135000d148080264a7c00ee,
  0x8004930074e8805608088fd0043dc802a08000a308000a70201e9012630441400400833b4d000054801a12ca48000407a73000de1fd4fc00487ec90c002a080007102d57080440802665008df8808284d6740104080144d1b462486a20804d05002c38801601b30c00082e976c0070080b91500042c801e0800d03004b6080420335340018084b86f0001448030080006508000b507146d0032021ae8000c1b1090000a08040b701a634804246a9e800fc080363b000f008018029550004e0801105003fb480385e9684000a0857b81000030806e179174000a23a24000500805297003ee0804002e6e00060080062f06a56080020804b0d0019b4803a8adc08004205d144001a2b633001200ddf5000cc0800d8d0754888160062ce8008c080001f10000e508ce0101e60801d99032d5c82c40809dc3001204805e7993500042080068500717c8002080010f160058801c,
  0x2824e0025205366401f208402190000a880849c00f000080801079000e00801e0822ae9000814801008005ad0d9464800e080096b003f6880e250cb740006080377f000f48801a135a9c005aa8ad90008a08006bb0025f480f008138c70001ac821608025ab06d8b080600ca5700010a96cb0002c021488006011d548003a9b95a400240804aef007d04801e61d1c0004273d5ec0036080003b0800133108ed10068945500001e080a7bf004eec804608003e52514188026ad4b0c002208013d5009c78802641386400280800185020ab4814c0c195402b008000890211d4817c08ba3a700001c801020661c004a08005a700fb48801c08002090285f08044080158f2e215880c008002a1010e2882ac3a5e50016c0818b15000b88803c083d09d000180801edc01940006075fd800261fc39c002a0801849003358806001c4a8002808042230356888048,
  0x9c918000320803a79003664803604a930004008058ff0079b0804808000ad463fe08018080356f002550805008021e50008f081380803847000820801c080039700ce28802405b9e000060800623006f54808008001b106dbbc806a080022d2de40080c80a11f75000010801806494000ac0800b5d06de48801208016eb00dcd4801406b174003c0271ac00c039c5ec00d008025cf0093848032037f6000100800757004980804a876d6c0016bc0ac00044131c680064081be87000d50808c0800b9b03b51884920234bc0004094d1c00120800565002aa8805a08452030003fc80080247f4001008004ff01c6bc80320978400012c1b6bc00e2274428010a08268610002cc80881d8ecc000805d1ac00061bc928004e080bce10005bc80ac080babf0004a480e408b44c008a0507a80002080048100613c804808008f58d716c8028080a553003f548222,
  0x8019cf045308805833fee8002c15b560004808ee1000409636f000de1ff0a4005c0804681005984801649cad00018271980006608000bf0738fc813e0802485041b08841c07b70000040803cf10502988060080009d08001fd24565900500807e43014578806609a29bd00001c841808032b7004a4c800808002410065bc800a080333503b4d88002080545300b02c805e0803e11003a68801427085000187798a000360844bc30001dc804c1064c4003c022b6c00720822591000900808c0963080016196344002408003a901188c804808b189500002480624d62a000040bad98015e02645c00c4080008908003b90608c50020021c74009c245b4c010e080e0b90004c081600803aa5001680805a080025708d75c80841d8e84017c361774000a37fa8800143c76d0006608ded0700002c805858632c008002e7fc050a0800dd35f3c008040,
  0x829ad30005888212204e0c004e5071d8003a095de4002a080025903d89080060806713009bac8068046484004e3dca4804120801a2d04215c8014080cdf1000184804204a368004c0804531024f30800e01f7b4005220ab7000321b268c00dc080011508001eb019bcd001e080002f1f18c8804a080364f00065c80780899e0900001c803028f2dc002e0846b35000048802c6149c000100800dff00e9a080ce0bbfce300000480426c160000160801433003abc80420802f0904e8d080f008073c100699082940801f7b0b1a38802c1fc6d000168e6bb401ee0b3408037210c354001ebe60b8003c05569000180b79e00012080245f009b84812c3cef5401020806839000aa080305f3140002e0808cc50014ac801ea2c3d80012b3adec0084573b6400240800053033054804e0b89c8000c0801e0b0f3480807808009d90849908014,
  0xb73a80036080135d000d8c800c080169f00189c80200482b4000608010510096e880968070f401d83fe544011a025158008a080064d0031ec8018120bdc0032d48540007e080002f080013306782d0022069300002408179db000708819e03a824006e0d1020004e08030e503421c80600209e402c208007f700774081760acf7c006a09ae0000267172ec004842c934004008a21c000e042f880042080794b010ab48046042d68003c080055d08af0081a008007ed03ab40802408139130010b88012ddb48c009c08042f1006f6480886db74400e4533064001e01d1a8005a67506c00ba022f2000260858eb5000044804c09c45c00180801e4d11d69c800208065f30028e8807e28a794003c01bf1c004e080112700de6880160800101080016f14bc5d00501c1e3401360800be107b48080620454dc03b2,
  0x807a7d013fe0805a05f394009c0bc13c00921286b002b60806fe900024c806e01ef880010080492b00088880180806fcd003fd8803203e7dc0016080079d02b27880a808dbb8d000018803614837400c802b12c01360816b3b0016b0833c149448000263788c004e317f18005a09a31df000014809015ac1c000a080033565f9d0803214df4c0012080c71b006d58806408006173cdc20802a08073df0058a48086080585b0086c0802a08008bd2bf62480460800095080010d024ea102ac08008c3007158807408001370800509014e610054245cc8002408007d3015d1080181cc480002e0800107146e8c805a08008f945501080721813ec00920800f4f5b542880040800d0f0157e08014d33d1800460806c5b01d67c80bc88057400060803541001ef8802a080092307c04c806c16ab1c0022075a38001a0f1b1400840810823002abc8066080cad9001ab083ca856dac002a,
  0x80005908000f1104159010e1657dc00fa0e0f5803620800101080016712652d0010bfcdcc001808a7d4002608017c9036728801683d0fc036008042890152f48150080092302bddc801a3293f800280f25f800aa080179b003a3480047f4844002c080214f1009c48022401c7000260813b3d00017c800a080014b08002e3070e91004a080283d008c5c8006a2f8f000040800b2d010308801808023d50115c88092af062400d008002ef05cc9480260805dd70005c8805408016b50420808012b552b4001e1f77e000480803373006d308036db07240114080048b07732c824401ab14035c3d001c01e0080276d0574348018167134000408003fd07c83c8038065e7c000a080277f0978c080141bc29800e80802b6f04ae98801203f99c002a080048b5ab6d0800e08016cf04a4a48018080024b00ecfc800408028490006b4804405c74c00643b211c005c0a6f4c000a,
  0x47f9dc0002080014b080038f01145900120801d23013eac809a05f8e001c80206700494193dd8001296b11c00040800e8708d74480300800b57335634800808002e39bb32480360802d4905dbe08036080033d15124480360801f51001fe8804c7bf8d0006e380894006008005770053e4801e08028970135b8802e11f10c0032034d78001e08000e5305f84809a0828bcd0002b8807e0804771025fbc800c0ea624004808005170092dc80362ad698001a027bbc0448080077306fcfc80c0080556f003f9c800608e2ded000018803808007bb00bdb8805a99098c0280080955d002f348164a193840028120b4c004a0801025002488802e24ce940008be057c0052091fc8001801e5880032080037100dfe4802803650400240800dd300495c800808005930427e4807e0800a8b001570801c0800a13001848802a0b616c00680812d870003dc800c0800cf72fab5c808a,
  0x24b7880334080062b0c82808192627f0c00d4080491f0005fc807c01c82400181fa81400241101e400545e19f40092080307d003328802e24d4dc0018514d64001404a564005a0a6190001015aa1000506a2d100010080003b177ff08026088b54900001c8072023b0000583d03b002f008001250a7f5083ae0200cc005a0826e4f0002e0806a0802ecd031d94804e08035a1023d9080362a75b4001a0e087000c0068bf0006c080079d0054e88010080021d080048b017119000e35986c00160717f0000201e044001008043eb001a1c80420803b53000fa8800608004ff00cd8c8096a0a730001209906c006005874c00900817cf30028bc804a0810a8f002c48810208318e5000064803a08013ff003ba0801808027b300093080420806b1100fbdc80724168680030080011b016f088014080293f007580804008000ad05ee008042,
  0x800071080017b0287e101a20800d1f097284805444d7bc00144985840004615cb400020806c1901d740812601ebfc008a033920000c081d861000ae88022080008b041f7c80361ad8b8000c7de080001208017e901176c801408433df00013c80580801a2f005d8480681edd8c013e08b378015c0800175039f8084181e9b1000ec066f3800041f5210001a080d43b000be480280802615000b1c80c60800d870fd0e080140808e250008688010080a21300a2d8807831822800420802ccb001a1c800e080014b06935880063d8f9400b8080d94f0014c4801e080025700927080500820cff00011080040800281835f9880200801625000ad8808808023a7065fb8800c72f3c0011002aa60003a16ac640012245fb800200801bd7036068800c08009d951b2f0803a083cf4002a068fb80078080373f0029588044ab83b0001e01d9ec00123c78500294,
  0x804fa9000ed480100c2fdc003e0803ca705a8488012041584000a08046270059a080cc06388800080ddab80004080152b07da30800808003290147e08034089785f000108800e0801f4b0fbce480fa0800fb30ca308800e020efc007e98ed30012cb6772800fc08289ff00014084780c231000262c320c000a08040910025b0800c0802f0b0029888006239934004e08040f9015c90821869ce80007e0adf0c00b4096d0c00220800ef9385c6880422ce14c00180a0494005a0802dd300063080120814cd100222c803808651410000bc80180802eb70023e4803c0801c2d03cbd4802e080ba2b0010c8803e080660100b824803c08008bf00d5ac80346ca53c02f04fdac4004c049b24054808329bd000374802e0e5398002c5c63c0000a0800101044064800608212a1000360802a080006108001cf0534e50008039244003c08041cb0008248048165cec002a,
  0x8453d70002a8800408003df1d4bd0804208000e30c671480080645bc003c10ef1c005a6f4a3000880800a13093f0080963bf2ec002408ce79500003c802006725c035a15605800de08a6ac000a090db810000188078081bc55000138803c0800bb900bb20828a309a5402a00801945043e94802e080972b003ed0802054d33001000801645291f90801e0839f310006fc802a080044389832080360802485015c24801408013d9001c04805802118c006208006110255f880040800d3d004050800e41a6ac002808862c000c080004905be3c80680714a4000a0336d80056816b54009a0800fa101bc4880c624a5fc035a0aa208039208006f700289c811408070ab009fec802208002cf04ad7880563533ec005208001afca9ed8803008a8b800721f5d2c000612b4480020080465d00666880284b92e8008007dbb8001808010f1003fb88012,
  0x8066eb000ee8802408002bd9590408048080006708f9d0800c08038cf0004988030087ac801161e5f540130080142f0513b480661e74a000083cb6b000120800bc3006c3480580809ba100a29c8086080213511b790821a09bb2c03d4157a84002a4c99c0000ac97fbc001e08006f1002250807a080030501d9b480180803103002aac80188613dc00340807a5f00363c804e0801039000fd88048080351700139880320a034c00a68ed5c800cc08006b901f5c081983661b000a81539c0002a08527750000548014080601100041c80a6080782b005718800e23aa24002a04f8c80040184a8800680802f4d000f3880067749c4003c080323500df3c82826f847001de08008f532d86480ea081b3e900012080084113b0003008082f10071f0800a2531640024080003566755480960802b55000b8880bc080166f02c3b0829408006fd005038806a1e99cc012e,
  0x80775f014514808408045c7019ddc801e0806a8d000df8800608eca250000248042376a2800721000043ac7ab4804a0802b4f00056080e401b6e800ea4add2400ea0915261000010837e080280d0b11cc80a061737c00e646889800604396280004990f600030080035b035ac080120bee0c001808064c1000f8480120ab0180072080019900d35c8024078b7c003208001c90ee5e8800404aeb0001808009ef367800803e0800cc701753480040804c0f00435c8078397dc40026080227f08bac0804c0357d8011429c280009e08000a301b41c8052080160903b820800808005b30c245080a20230ec000608004e100424081f2080027703f5e48070080028108201480b42bf764002a237cc000260227cc03903d6b7c01247aa9e4001880dda4004a0801b410adc1880060818e450004dc800c0802b310012ac804008085fd000c548006080113900a1b88048,
  0x3069c000c080555b0159cc8012080089b04c338808408142c90035108006080017b00f2ac801404253c001008247f100036c805a178ea80024080005308004eb0549c1000808010c92f6cb08022080073745e7cc80083cbdec00ac0801ddb001adc803208003b9005920802802ba10025e32264400420800c6d012810800815f28000420802e190069d4800c13e7b400400946b8100000c8038080061702d794806608002ef080045500dfd9000c0800065065bf080dc08002d7061068806c139c80006c0801c4f0146b880200816ee3000248853e18c7440038081eff70008fc802824e3ac00120801c8d004f988020042a1800180291e8004008055b102437880500a1b9ff000008802e01ad840054080016109195c80560fafb8006c08112e5002f9081ba059784007408230990000dc81d4084f90d0000ac800a8b23a8003208000fb080030501d03d005a080025f006440800439c7f8001e080421f00066c80a8,
  0x2ea8000347a70d80026083155300007c8040357c2400c6c9cfc00036080011500f8f4800e1719b8001008742c1000048801ab49254003001cb2c00c4032874007e0803f67019500800c08017a50f32e880ba0c2364001e080a18d000198800e0800dcd05135c80160800a63006cf08026457d6c00168323f800720800a97002f7c803205105004c801a7a00106080391d01d51480b4080422301e9e4813e0801b230e2e908024089d3d3000018802408000c508000fb4db26100127e92dc00080803a150198ac80700801bd100261c80565fcfe0007008000a308001f3017e8100140801b5902e79880b404835000541ce08800100804bf70005288030477eb8000e2b567c00c608011ef03ec60812c073ca8009609c70c022e263ec0002204bf6c005c2c678c001c055f44011a080051508007eb002bf9002c1a558003b208012314643648024,
  0x801357000c0c80500c9b3af000004806c0a5f8c00040806dc1000a5c800808049e50008a48066081df27000098807c5079c004f804b0f0000e90ac3c005a032e00003c0a6135b000008800608003a9183f4480120807ebb002668802a0809a610022c4803008ee5c0016acc7b8004e08011ef005f7c800c25b1ec015c688fd403660800d4f0143408006020a3c0026080059507fdf8801208092d5005c448022174780007808014a10017d080500ad710001808008bf06fd4080060801efd00228480286032c4005a080017f0359708030080610f001890801e0802d1d09f684802609cfb8000a0240cc00862d1dc8006c048bb00030cfedb0023a0800095080041906034d03e205df1800120800e8f1d0cc480449645ec003472555c0012196e00002a08039a70030e4807a039cb8001279ae540312663a100048045a600030,
  0x16a0c400080288340004080783d0001ec80360809e510070e0800e04adc4003adb3f300032080092b00259480120800cfb05b268804808001b7080031d008d69003407461000da0801f670018ec83180825741000134831615ab0002a608003d70080ac8002080163d000cb0806c080013300e588804608018ad144ccc80080801b230161a4801608031c7010ef0801e0811d53001554801e08284800a4080413303653080060800c41658e3480220800eb7004e008012a4346c000208047fb0004a8801808012fd000f98802e4175f4001e7b05d000142e5598000a01dc64006e01ef3803fa01efcc01ec080064188a6ac808a223458008c08000110fce0080060801e4f06eaa48006081dfc300014880040728a0002c0818f730019a880280802c9309694880080691b800346bb140000608064030010ec82d208006f139ba70800a2d3ffc00980d56940052c95e08008a,
  0x800a8b010728800237d38c002808699fd0000548018d24e240048080c133001b6c800c082d6430003e480060801d7b05e6e08018080135d00c810800607088400b4081bd9d000624803608016f90170d080960800f0b00122480060800c1159aca8803208057af00cdcc801604b618000cb865900024055d58004808006a3753258800c08024f50042c0803c09e5c8008c03433000340aad18002476cc8000444a8fb8001008003470bd97880bc0800a3dadfaa0805a113ee40078023d7c0030080020902077480be0800fe927786080aa01f4b400b808001a312678c81863ad6100540085ef0016e5b9ac4000608232a5000078801427e48000160800c7757606c80320808a350026f0801c1dcce8000e081fc090016dc80048948dc00aa0348400022080a6c10031d4801408002ab04de94800c0abe5c00180800b2d002e9480482f2dbc00ac,
  0x81741d002b988134baa48000407fe000006c08004073f8ec8802c0822ced0010d08030028e50006c08005abd313c8800ad6f59c002aab32d0002a05523c0078a7baf4002408003e5c555e4803e3362a8003c080602f0233f081560800a8b14b774865435020400105858f4005068581c0004080694700069c800e080392900c3b8800c2565200004080247911725880cc08001e701e840804a08067030068cc802801d25c00480809f89000174806008005090b5af4801840bf9c001a0806f61000208802209d31d100000c807208006470bd3008042be317c0006033bd0003c03df680050080125f00453880c008b6a80094089ba310000f080f802f8400150080079db281a0851c25b238002e8a4fd4001e5f7330003e5b8b8c00640800b15112bb480323272d80004080042d19dbe0805409a86c1000018808408014e3358770800c,
  0xa773070000088018164ea8002a21f5840030081fd0300028c801608b05b1000078800208003f56efaec80829b1570007871aae002c408021410c08288108080dc0d007bd880ea049af40162180000d3969908026031ccc00220801b8317eb608038080048b30cf50801808a885d000080804008003f500630080cea4e7ec00420370a0002a083da410000d4807e0800edb0ad770801036db3000081957a0000c0412780024065900001e15b2c4005202dde0009208000c1236a94808212aa28014409c690000817fb60003c3b98b8001808004bd0122a880460832da30004a4800801cc84001e08039b300112082f808001a5080022d0c405102ae0800e5901f5ac801e0807b2b000278802a0801345077c548094077b5c018808137c90001cc800a6e21e8002030b82800060a9d740024080f731001d2c80880800dbd14292c80201075f40076,
  0x7275d0006a0815f9700155480660aa13000323314b4006402ad7401a60800517024c58803608000710800097023d05001e092bee7000010804208210c70006dc803a0800e75074ef8806213eb9c01982d706400a601f9f8000e08002a551feec802e08005e70040808102080016101bd7482fa084588005608041b7049804804808222c100011c801c17997c0020172814004cdc7754001a0802a13003758800408003ad015600805a089f6c7000024801e081102d000f90802c4622c801020835351000514801c080038f0044c4800610f6b0001e0801ead0237fc805a032e8000ce0ae77c030a0b0010004a067c6c001e08006b904eb00807804c93000c008126ef000d10800a4dedf4000e2c6420002e02b02c001483ca7c002808173870009fc80540806343007944810e0394c803980802cff000538800408000a308000c75416510062080750700bb948072,
  0x11c49400ea0801e8f171140804c5e291800365cd3cc0014080817f0029d4808818399c00182ca6240048105a8c0042080015d210fc0804852a7f00060080004708000650864310038826f00005a0800233082cfc81b6086f959000020842c0800a8b2c832881180829773000618801482433000040b6bf8001a43d974000c0801d53003eb4801c093ff0900003c803c080022300bb44804e1090b0004224de3c014a08024a101039880bc03b20000880800685250b30805c080002908f138801e2ca13c0052083bae90000a88048406038005002e528000619b61c003402eb240012080058f05e0b081203ee6b000b0,
]

theorem S0 : RSFrame.seg 52999891000000 52999891997966 0x410400000110500114000114100000414410014410104104000000110014410004104414504505045504510451551454510555554111551155451554555555515555554555555154411455511555555555555451555455555454551451455455555511555551551555455555555555555551555555455555455555555555555551551555515555555555555555555555555515555455551555455555555555555555555555555555155551554555551555555555511555555515555515555555555555555555555555555555555555555555555555515555555555551555555555555555555555555515555555555554555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555551555554555555555545555555555555555555555555555545555455555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999890991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52999891000000 52999892000000 52999891997966 0x410400000110500114000114100000414410014410104104000000110014410004104414504505045504510451551454510555554111551155451554555555515555554555555154411455511555555555555451555455555454551451455455555511555551551555455555555555555551555555455555455555555555555551551555515555555555555555555555555515555455551555455555555555555555555555555555155551554555551555555555511555555515555515555555555555555555555555555555555555555555555555515555555555551555555555555555555555555515555555555554555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555551555554555555555545555555555555555555555555555545555455555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999891 * 1000000 ≤ n → n < 52999892 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999891000000 52999890991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999891 <= b) (hhi : b < 52999892) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999891 52999892 RSData.cov b hb hlo hhi
