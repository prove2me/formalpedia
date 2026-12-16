-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999934
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:46.382748+00:00
-- url     : https://prove2.me/submissions/9cb924b7-e8fd-4a90-b628-541b9cb2844c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999934. Every even n in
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
  0x243c3c001234d2f803960819787000594802cca7dec000c080a64b004964809608001f707bda0801857fe30003432fb680002172664006003193c006008003a90044cc803a080065b0df7d081520800c7701502c806c08002779a1bac82c21a10f000142e194800240411e00004046878005408002f900add08042094754d00000c807e89fc10007a0b41dc008ebcf0a0003601d91c010a08000e5080010f02ca2101a470265800400826e01000d388390081bd0d000258800205dac400061bb61800340806a3d000b40805c08001cd008918805a080a4b9009884800a08909a10000c0801a088a5e700002c800a0805ad3000588802001ba58001e08005510b2e1c80a80c6c7c001016bd4400381019cc000a03c3480048082863d000c18800618e40c000c4ce6cc002602520800400410b8005a080281300333c95ee,
  0x8081b3008fb88038080022d087fe8801803f6280096025ebc002e607830005008020c3006050805e04b08400201a783c00780807fb500e24c80100801c55002094806c0821d3f0000cc801a080694f00357880a00cc9d800c603db3c002406411c01d60804577008d2881008d91980008d9ba88001e080289f007a3c80580800b037b5cdc802c142dcc00220812d730009c08018082075900015080bc08007090a4a3880160800c31062e8c8014025ed40058080687101bef480bc03b5cc03de0817a000640800dd300184881e60824f7f00009c80261e6980004208021b30088b4802a026c780004088f8eb0000608006a9a31c001e6772f800c81e7eb8005e61bbdc00120800737092c2882a873ac48009410000178065b0803e080366102bce4801049cc74000c0800c612e836c804e08060bf0173a0804a1368f4006692bf40003a,
  0x8129fb000474800c08cab1d000084801a344ab0007e08005651027f4810e09a298004e4b111400301b3a3c000408059e3001adc801ebf52a800120837def00009c803c080003b080004323073d0014080260509d99c801008020e3121f5c80ec03f88c04540805f7b00063c80500800509008eac827c133e1401380800eb70022c4800a18940800123e2c44007a0800b4701db0080040287e800541bebb00096878154009808000bf01930c800408244f700006c8042080074f005f28804408003fd00ade0800408004c7075018808a0459fc004408230350003948046ca9170002408009d90159a881080803517016fc880968bc704001e393b1000206ce5d0000a0800b3f01836c800801c784005e0800cfb127ad080f2065d04006462ae3400681154d4013c0832ae900018c800e0f434000be08003cb13a124806608fb3800aa08037ab01ca5c83d6,
  0x1f080003814b21000300803c43002890801c0800db700d188801e0800b23006dec802c40a9bc0072080050901a000876e025954004e08006850c9cc88004080001d0a6080806027a5c0017c080020b08002390620a9000608019b501aadc802e080021d19dca0802c080eb390019188028ad6658004a080135d07ec9480225d8ee0002a080927d006c6c8038081f9f900026c80286945240030094a707000024803c080239500078c8038d5b03c001002664c001208014710a05c0808414af78001e0811237002f9480182be99c0054800934001e0ce088006841042802940aa9f003ae9e4584002202e6500024080782b006f78803c06e010001811b0e00006719e44004e08121cd000948801208005ad00b61c802c08441c0040111dbc00481b0a44000ea14ef00028021e40000608047fb001284800c1830b40030,
  0x88d664006202ff480304050730008608f54c7000044803611ebe80040080085d0057d88060097a81700001880140ba5b000720958fc000c0231d4000a080283d009660804e0801b6b0018cc8008080de6d001324802208007570064b080305ec7d00038080010f026060802e080655f002004801a0225100058094aa000020800fd300332c801c0801d7505d3b4802ab600d000ae0800209080047f00d465005a08002692a240080ec9e23e805f808002c5006c7881b82bc7980064080086929520080383cbfb000120806f170054bc801608067510008408024c391c80096082556d0004ec800c080076d0b745c808008000ad0f4d4480180804db30006c480120800d8704a6e0803016120000400800185080039701ed81005008016450042a0801008000b50e13c0802c0805e07015e3880220801d0900f3b4800e021238006a088681b000054800e13b268001c080006503d860800c1a01180024,
  0x8a114005a0b9d18002c389180004608016451f7a54800c08071f5000534804a0800c0b002f6880882a90d800600800c7757b598808c08000c7069460806cd88ca80010023b08006878605800280e716804560809f77003cfc857208004b170f3e8801208010b100184c8030080decd003a9c801647ecf800360801f010138cc80329b11e80030080f2a7000fe880340800067022c50803808001c9431200800408674ab000108801a0803805007594802808005fb00459c8002088f70001c03c168000c04c3e0005c21b848002e0801b9d002f1c802a0800a39001d288008080637f00f98880540ff70000181b0c50000608008ef015304804e080275500cf98806c080009d08000b507841100d2130d6c003408000bf16f49480b61b7a08004008012410061c8800201edac003a080959f0115e0801a0802a83008bf480724982c80342080a0ab003f7c81fc080078b085df48078,
  0x80015b080019100c7090078052ab8000e1718d4001c08003b305f58c800808059890019e48066587168000c217250006c5c3e88004e0849f4f0000ec807e080526d00194081ea0804771000b9480c6154b600012125a84001208002bd1a06e8823c154be0003a0803b5f0454bc80500800047053b048016080025925a7608140080020b0280a0800c080075104bdd880de08003591f135c8024af669401f234be20000608042f103ad5c80280800257080050b00c805004e0802d4d00643880440803ebf023e60821c080002b08000d3053409001c02f370006e080019100ecec801e080a80b003da88016080badd001a0480c2080038f00a7788094080827b009000804808021c71307d0801236378c007e080dfab00759082be08002330115bc81b8047af4010208dde510000208016080015d08001c10457a5004408b5b6d000044804208030c7031618801c080122327a9b080022242e4002e15d2900086081058300097c807208184310000e0800a,
  0x983310005636917c00ca08001f3093030807808001eb0189c0803c081be29000d98823a08057c50053ac85520802ae30044d0803eaf103c00305c54fc000a08007550195c0808008006bb939f40803404e678004e02d8ac004e033420002a065f7c002a080045501234880020801a89000d0480c408005ab234e34800208003d700f6c8800c080074b0026f080120814111000694804e080abbb005a50800c0803fd3000fb8802e08003a1b51d0c80020870de70000c8803408001cd00c69080200801afb001b7080604c739000300803ebd001010809041303000e408196b700057881800802f510365c880460fdf7404a616fed001aa081f2af000244800c083c30b000184800abdc150006c08000a7026d18804e1c1694000e0800737bebe80800a5bb05400061900e000540801369002e08824c04a2e0003c198318000808004e102cd28807008001755399b880660801f7503caec8042,
  0x79ccc0042147bc00040080004f080033d0bdb410026097634001c59559c008c1bb2b4001e08022e1000a28800a4d349c003008101f9001f7480240807621017a548044131cd400a6080075100583882a808011a1122818811408001c9bf61e0800616a7ec0052080283f003b7081160801c4f04b6a480820ead80005408009fd004818802608018f507aa2c803a1afa18007a08078590016dc801208000b502d500800a0801885031efc828208009710981a8803eb2fc7c00240801f0d000c1c804022e9fc00cc08026530397bc80ea0816a2d0005b884400803e81000b688022080d14100399c800e4d4908007c080024b020be08002081293b00210480a6029310004a4b4b440010080649301d8bc8072080472902161880260408640084080077916561480042cccdc0002080010708001190fa4d9003c08560710000a080280a2d5000620dff3c007008029a701e744809e2836f00040,
  0x80221b034ff8803608022e500d1ac803603744000060aad24000808005bf02dc8c8030080c1730005b4800a0800067080067f04ffb100480800dfd001320803c0801ce1003e88802a051d44008a081ff390009c0804e0813a3f00030c805a4a05b005a299aa54016e0800c5b0dbef0800410abc8004201cecc005a080061f5ce170807e02c37c00120800bf505a750802a0806d310003248012824e680024080009d080083301c23100060800a1f03402c80500800f0b0035cc803603eee80046080008b08002b3065545001808049e10247ec802a080076d0493388008080020b007b68801e32c234008208039910004c8806c080078d01f4a0806c08000df0372d880660800259080042d01575d000e76df20004008005570095a080020800727022a74806408000e308c49c804808006df00312c805c08001d301cf6c803c0572e4014a08024f50a1d8080ae1a4184011e08002576a11d8816e0800a7b008a0c801e080009705ebf080ea04adb4035c,
  0x3ba54009c1f43940014081dd5b0004848054080116314948c801c5a03fc00b6084d19b000260806a04df04001ec4251000321269f4002a05ed08000403b6d0000e080cf9b00043c8022080775d0008d080c8083b7d900062086104b4f8000d80dbab00168080000b080004370cb0100120804ed1000d44801a03983800b8259218002a04cb6c003008051490049ec802c056254001608006b90a680080320801a7b015a64801e1a74600018c301f000060f9784006c080399500ea64800608001bb33ab40806a13a8740012285d38000c021270009e0804c3300c52481e6080022325bb4882ac03559002821d065c002407f904001608004a90161b8808008000a3364fe881da3a01140204080d5b500017c801c0803bff02f3c4800c98ccf4000ece0e100012155f440010080191b000fcc800e064310001c,
  0x37041c000e080134f0062a8803608005fb00a5f480060800fef0035b080160800293b27c94800847cbf4000608024af0582f88006671f7400340800067080009508c16d003c0800e7534d9dc800802adb400be8e071000440298280006021b14005e08007cf002c40800e10487c0084184cac008aa0992802be32c05c017808007c30f6a2c8002080095900212880520801a7d000a4480a8081dd9b00132c805622e08800100800ae529ef988242080baaf00046480b201c4d00066080b9e7004df4800c023a0c00380802335000eec800c01fa840010b811e400020a0fa000b808001af03e910801a080027708002a100e4d501360800053080006d11913100ea0434c400507d17540060080002b07d1f4810208001f709ed08807c080001f1ba7a08242a0105400f40801c2702c78480387ea874003450c19c001a0801bef021d58804648393c008608005570fc4708082,
  0x24854001808001674a3fd48010b243f4004a0805b190003a080c40801115000d6880500801f9100f298802209443400fc0808777000d5c80120800fa100187880200246f800186ae598000a070df40078080335f0017f48194302264050a08008292098a88060080125f00221880d2066a040132080ed8b0019a0800a08000bf07ad3c805a083928001e59c7840068080127900ad8c8060081098b0006f4803607736000100805c7d0030c080180800d7912c7b0801808408c7000060801e235eb4006008013810708cc80780810321004d3480ce0802903017b88800a08005cf00c86481380858f8700005480023dd170002806af8000180801f3903c030804a4105e4005a08012310549088066080046902a7cc80f408084230022a48276a39f3801a608033830148fc81cc0b591400020f6980001008075f5000420800e3b4b84008a0874b75000050808e08003713459e48318,
  0x511c000820eab7c00380ada14018c08003010800455017b9d021696dd0801aa0801d750025e480b409a4fc032a07d078000402a270001a0285140036080007108db90802808007e1005d00806e036b9c002211dea000206fc3e0001c0800f29016218806608002e390be74804e044a00000c0840a8008a08005b34cfadc802a08016cf016f80802002f0c0004209e884005e080133702af00801e022ddc002a087d8df00003080246f6eb800c00802e6f00283882d810000615bc77883ae08001bb08006d900925d001c08001b71012ec800e080152b1f59588004080002908000ef057241004808005d5007ad0802c0803aa500137880284ffea8008c0801459127510803004ba70006a0801511080ea48048080028300a8fc80fc0911b17000054806605dbe800e0080340f005018801008daf8003c5d27f000060800cbb082a64801e1f885800ae0800b3f0084848014,
  0x2fb0c000a0800dc945742880c824aa6801ec0800dbd003c7082aa030aa400120ce6b8002608001bb33d18c801808b4b4b000044800a08a0180006065c34003601bed0005a080017f1d1c54818c08023bf057d1482660ab1f6b000008803607b334001608000d3080010101dc4100120837e7d00005480141f1cb4000408002f519db5c8078b1a8e40056253df000d80800a85005620801c080122b012678802008025270013588024080014b080018500d16100180439d0008808013bb00366081040c70880570080030500650880700800dcd04b5e880e408006550051f0804e08048e5000b7c800ecba0c801140800f6b2f23d0804807eaa0001c270948001e08005c93b4ffc80120ed88800560790dc0058069fe40012080041ba3aa4880660484740096080013308001850893d1002a030c9c0068053314000423726400266760d8005a080229f0209cc8012,
  0x8082810006448016b6cee0004e0809c2b000984807e08000471b6948801e08b0cdb000024800c0803d85005a3c803c08000a308000c50f44ad0018af12ec005a081d1c500046880180800d3d00139880200800259007238802a01c14401183b65bc035008000e54878bc801e08009f50359a88046080015d00ba54800c080c39d000c248006022398002a080049d00495c804aae51b0006a01a61c050408000f1019b248036022488005c12f110001208098b900083c80180d9f84007e08fd47d00002080460801e6d0b7114800c0840c1900003c8008bb04bc00645c68d40020080055d4ff81c800a51711000180800133080015d0194a1006208001cd069a9480a22449b800100801021000e88801408017b90046f080720800eb10981ec80a804177c004201b848003c08000a308002c50ff56100102e080000560802a6d0c004480300302e400064f2488001e080107b00368c80360a4e40002a,
  0x3430000ca17b3ec024209dfa8019c08edd390000308020032950006a085f8b70000b4800e4be080006a4680fc0072080428904a32880260287740046085e90d0001b080660800e7d01efcc80367b2e680188ac6a98008205ab7c026c084b619000154802a0800c6d0015f8800c080409100812080a608008e9c73cec80720802b3f0025508050080c77f0004d080060800c5f0a75e48066c155680058080013d85da1880022584340016080030522ba68801808b6d010000188024100006b0643e080d20801dd7000e1c80140801d7b00c91c81fe0e59180252a73174002208ac741000030802004d690007608014bd001c44800c843354005a253548001409438e70000108018080986b0001a0802e39f78c003608008db025b1880020800607017944801601d958009e080704f0013248004080017b0ba2048006145668007804fb7800140802875022600811a,
  0x800455156cf0806e0947be1000034801209a7900012080041b1dce7c81320a2a18011413aba002bc0806c7d005f28808001a5a800160800355080063d00722500480802b13006da481ac098fbc015608006071450a880243a1c6000280823e43000390800c0218b8001897fde8005a112464000e44d2380006082cd1100005c801256f278001c080004f182c70809056a0f0001e0800d0f0603fc80180802fd1000c0c817c0803c0d0056248502080059f15772880b4024ae0003008000c7080011b0be981005408011d100c5288012080052700a80c800804ac74000a080003d08002e70e19910048080002520df008044081b4a500008880c40802e5b01fd70803202a8ec00460800313037e008014080158f102ad8802e020ea4001403e06c00661d0fc8006a048294000608012370186a8806c74169000260818e63001d9c801c5e187400020804fcf0166e88084b1d9400120,
  0x8210dd0001f880025c3ec4003c080032991544c80040800d1f00bbec805a080425b0162c0806003b1000020386140001c083962b00025880180802d9d003bb88074080280300217080400800a75006210858a041764012a080393d001ab880360bc694004e0cb88000600809509000e40801808014450a30508008418e80003008195d10009e0806602c18c00582d132c000208881090000a0800c14441800520803a6300084c8006080887b000618801e43d3ac0116080a723000ad0802205d6e400c6076020002008006fd2bc120808a080152b07835c801e08006490192d080c030095000d0b98e300138080033564878083440801145022408822c082df8f00006080f60800ad900675c8048080c7390002ac80023f03a00006081cec7000a3c801808007bb037994800a0804a5d02d450800e0808e91003dac8070080059900db2480dab773a0002296d794010e08019b10d0a408078,
  0x808495002f2880ec08011d14367e0802e08004fd665574804446b3a4008802a8f4000208005e70177288004cec2e000922e6ea402b2080481d016378822004e288002403a6b000083943c000280804e91008e50802a0497dc0044080228700ad6c80ac080004908000c1046a6500a8082cc5d0000fc803e0672500036080562f00041c809c0800f5b58b1dc800415360c0128080250703389c8004080710500026480fe08021d7002390816c0eed28000204cb2c0030038b5400241756cc000408063eb00ef948006080094f099b288096191094006e0800b3f090a7086f6025274001c08050ed000f6c802c2c31bc002a08016db23c6808010080006512d86080480800d13008910801a0233cc000a052668002c08005fb0d02d080520800e6b4c4d9c80d808003c717ab4c8012080ce2f006fd8802c675ee0014808008c3001ef0801e08004e108005770051cd0018076b6c0036,
  0xa97f18009608008db00dfac820871bb3c02660862909000070802209870c007808005cf1205c4800c276a14002c64129400fa08004c70785b8800e089c6b30000348010080067f003384801e0803b5f000ae0800e0337f4006a08002a528611080800d9f100066080112d000ebc800a0a0d10004a4fac140088025c8c01c803dfa400660832279000090802a080d945003b9480420800c95010f688032c1942c0012acb4f000060210dc003008010fd024cdc803a0802abb024090821c080004734339882c008006f70307b88024080007f08000df0365b1001208969cd00001c8060080059f019aa481020452c8006a080f4030069cc81b808002b3825614818675b2480054089785f0000d08016353b2c00180800469005094802403c3b400189e784c004a081b4150003b8801c14feb0008a1e6a74000208004ff03a958802a08013d50c287c80ee08008270137b88048,
  0x8019b1037838804c08000f108001070a8ed1005005393000120802a6b08bea480340efc0400120800595239820802c16cd3800240e80400036081a8a30003048006b63c6800c415fb40005a7adaec0126b32bc000020808d2300e5c4803a0801ec500259880063800003658bfc810e0800a57002520802608023c90019fc820e2d1938012e0800047080033704d24d00820800b93011f58825212ce1c00242677bc00020309e800060802ba50383bc802e199500011c0800067080016704f77900f40816f510016e0825a053bcc005858962c005608ecd0001e033e54002a0800e4b00bcc0803008018d90010608010080024b080028103abc1001e1bde0c0012080014b40eba0809808003b34350508018080002b08000610dd6010052082a5a10007448036029790006c08003cb03b4d88008c4aa6800128252ec000c1080ec019808003df00478481f6421530014a080006b08002dd0289ed0032,
  0x80010f01cd70801436a56800280808233004a2880480800829004f3880b608031a9013834801695bcb0001e08005d50049bc8036080062b041868800e0800aab036f9480a008024bb06374480080804ffd000e748216622e500310080f5b1004f508084081b3d900025880020802e85004e64801c2b98b4003e08098dd00095080280800e872ca36080ce08005b301dc9c8004082dd0300009c83cc0800a671b3f548008080037702059c801c08014b106e60480300803c29016d7c802047a61c010208007e1389038802a1df4ac001208094e1000bc0806a0806785022a64807e08004b100cf3080300800e6b143e50806603870c0036080010714209880080824337000098803030f2c8003403bb8000840800593080089b0030a900e408635a7000030803e080096b110b648054c6224c002a0aed5800ea4f81e4004c0800c5b03de3c805408020b90016ec81225751a0016c08001750332588020080259301092881ae080003b122b2c8392,
  0x8055b1014aa0800a080181300d8cc800c0802ff50a4694804808030fb004194810a08011ab00ebf0813e1240840070086574000e40bf68001008002e3080064700c199005a082b12f00012c804a27a6d000ee0801ee302685c8042080076101b39080ec0830a5d000088801c08003a1037380800c08009f70a48c8806e0801b2506006480b20f583803de1b323400d808012af009ad480140809cf100025c80720806c97001970802403b2880004041a60004408020b1002698801c02e32000e00805beb000520806c0800b03001838805205435400660800e4b009cd88006134cdc03a408003f1d40264805a8d3a70005808068570009608008080030109c3d0800609443e300002c80cc4c67cc00ae4205b0000a0800eed01c02c807ab0d0c800040258c000d20806bdb000aa480603e034c00560ec59002dc0807219001328807e080222500a9e480044796c4000c0800aa90527ac8036,
  0x800c73007394806a080763d005280819a080566b0004248214080238f00d284801e08003df01ca88801402d7c00034080147502d3d88096080087105d594801e080af0001e080045500530480720c9ab00056080590300064c80060800cfb00327880a2080a3e1006164807e5954180022035b8c000808095e30001f4805238646000f808026c3019cd080b801ae8001bc26434800860801e0b03883c80c008000a302f1ec801e08018eb0045408010080009501bc608008080229d02b79080c4b9e24802d803f5a802ec0806f4d003c00803603342c002408140350021fc800e1236b0000aafdd9c00080800827026314800608002871df3008006080020b00b35480400800d87242fc48162080101f37fad080620801c5500bc8482461268e0000a07e83400743377bc003408003e502504480360846001000270808c080c731000148808a751cc402b808cff1300002c802408245c0006,
  0x80065b050b5880300801253011ff8801c75267000a25c3eec00080bd17c0112073ae8004e08002412d4e8480cc0817b85000594800608000e5c451f880181a77380012080a649001ca48006146628000e0807d45004b2c803008018ad1577b48016082f5a50002108078080118d0044a0801274958c002a3e24880066083adb70006e4804408001df1cee148064080c0bb00839481ec02226c00c608067190009a880444335a0000c08012df000f88801008001011826b8c1a00801c8d0106d881e4080024b84c5a0800c0800aa90383888048086c88001a62d514001e0d2358000c080a561000370809a03b43c008c080035f541bd480ae08013eb000b4882ca080abc01500800259080026902eeed0004080001d080006b1824e5003c080258d00501c801e9a5408000c2b4a00001a081e347000974800a080067f1ddbe8804808018fd0014588044d2f82000700dbfc00080080003b080018d0808410036,
  0x82834b0001dc8070080152501077c806008185cb0021fc8158080028d0229f481e00804d1b00ee7c804e5e6c70005a0801ac903edbc8034ab2e2c00120823123000810800208016d312211480823e55d800180800139080047f00c679007ecdd10c006808020770017b480f0080068501747c807008007cd113064800c01c3ec000c1dc64c001802ab1c00380f963400e20801e950044e881c208007550d1ed480f208046d50018d0802e01e9cc0086083d00300012881ba080017501032c81d45068d401140800c7764313480f008022e5004adc801a271df0001c080003d1b38b880029d36b4001009b334005486ced4001a5f5c5800fa0815d930001a480440806e7501781c801e0811081000380802a08007b500652c802808006f1d09e54803e9bb8e0002a04049c007808006411f98ec8120888c4c008a06f9c802642a0e00024008000830c8680802a081348d00402480a2,
  0x80043f004e6880060800e6b001064802a081eb0b0012e88004080028d0632d0801a08025cf0035d4803a080025139d5a8801a106ff4002408098f500de1c807c0205ec0050ae2b7c000607d348000c0802047002db080526cdb3c001e08045bb0016b0802608005a7097ea4801e087c8800160802531016494802c08009550022b483ba084a1bf000070801e1fa42c003a0772e000960827c9b0001a4801e080153d00cbe88054104b50006c1e98e8015e874b7c009c082b7930000c480ac082c8190006cc8044114db4017e08003290b2cc8818e08017e9002e34804c08001a500faec80380800577003afc802208007d34ea68080120cfedc00501db4d4003069c9040040080144d016c4480e4216354023c0461ec00a60800335013830807a28facc00520867dcf00010880ea082b019000054800608066c5000378807431e9d00022080023b0be65c81b20d2fb80036,
  0xb49b9d000008800a080116f061e2480180801139005a9c804e0800c2f076f98810808016bd01018880240812503001fe0801e01d4fc000ed51058002e080a0d9002094800c0c3954000608007571e475880b4080008908001330b71210158080c487001910806a6e415c022a080260b003058806408319e10000c080260803c3500058c80ac0a1e5c0066080077951a2908024080abfb001d88806807ecb8019008000590a5408806c06eac000bc0800371007be8800a080017b08002510ba055000801df4400180467d4003c0821d010001ac8034080097138862c801a08004bd033220803a0808ee70117848018c89cac0020080441701a62c806a08007c900f258805c43721001de08012cd00a9ec82ee0800025080008b0a930900aa0801ad700afdc803a08007bb053790802c08010c92525988012a957cc0094080686301167c803208006fd008f188072b080ac022607a80801d4071070002c0496b8002808014450028f88008,
  0x361d40018340adc00420cffc0000e080037300733480120808249002300805e0801af30226d48006080099b041898808608637e100007c80040800119080050901a64d00029dec20003c08ca13300002880664560bc00d208012b30085b880d807de28009a14e88400de0808ac7000498803c082920f000360802c080298303a4c8805acf1c0400de1ac9a80054cc6a1000300287b0006402ce38001408000591209a0802408013ff144b68805a545354002e098898001226358c003008001b7009b64804a0811351000310801e03a1b400a8241054003c080b201006884801c0802bcd00dee4802a0808eaf002a6080740800bcb002a6883ba01ba3c0006080095964dd98800c25b160000c0800d13002108803a0800bf5002184807208373370000908096a85454029035ffd400f0080006519ace480ae0a8b9c1000008808a0813e8b0000bc801c08000e502d9248062,
  0x8763850001a480721f73d0001e080020b0d8834806e0802149011e8880cc7e6920005a3a60fc0192080e6ab001a1882a60c852403662832d00096080a1ab00016480040806c7300132c802404bd14001831d9dc00482976cc00080800e2f524aec80160800ffd0126a880360800b570034ec802c081437b0001dc802808011a70050c4805a05be30000608002dd07b774803808110d70014cc802e0aad48003008c418005c0800c953997c080280801327009330801e2082e400120800a99050e50802a0802f4106e24480080805e69000d248070d3cd7c002a080119b1f2798805a0801073009f3c804804875c003c4c236c00720801093001bd880069d76c400500a52d400120801ae300099880a2068a5c019808062db006adc801c08002931fe5648054080006114c73c81aa08001df9a1be081860800f310f693c834a08002f5071b4080120806fd3001e8c8054130e940040,
  0x92156700001480367e09400096080058f005cd4801c31710c002407c8540194080007f08000e3102c4d028c0807b170056ac84140559bc00140806f7900023c807003aa3400080907dc5000044800c08027e300bfa4803608010e700223080829e6ea400420802f29000d98802a1324ec005c657134008208001b1080046900d7e900540800089087990802008002812354b0800c781508004608123190000e48074080161911977480420254800060080003d0422c0801e05079400122fa6e00052024f5402ee080045d56ee60833e08000b508000f102b5d500580fd08c02dc080123102f36480120801d4102a5e8800e878c6c000c0800ef9009df4801e0800d2106b108809001ce68007e080007102dcdc800a08000e508003550101e900120802b9902be248032080035b028270806608198af000124800a067bf000140804ee9010088801090a12800440807759008f00809a089856f000084805c08127fd00074c8010,
  0x8880e100005480060326b80012080c76300132c8006080016f2a6018800803c8c800b271d6e400a20478800012080194500657c8032080017b062e5880220a0efc00f63d9398008c08001fd009d30804e01eed4003c8c901400060ece30001c0ff018002008005d100353880e4080210d004cf0801008003550140d0800c08006a19e167881ee0800c6100e05481aa080010715fdd883f008013df05e1f880840803e410113008016067ac40042082eb11000210804808156590003c0804e47eaf4000617b63800242f571000b44d9ce8001e08024af048864800e08002ef17501080108edcd00036080a1350002348014080082701505c807614331000200805b79001f1080d2c49afc001c080e84f0006e4804471cadc011208000290800493138d69000609f81c0030130374004213bf1800fe0802905004e64802e080080501caa08018080081500d7108002,
  0x8005b300ea3080540803497003b5880080801d09000a7880ea0800493008a94812a08725d7000090809601ff8c006e9f63f801ec14f35000c608012730016b482b8084d6c00360802a55007ac8811808004a30090488006080c9e300027c802a0800da312121880540d4eb0001a0800053046ec4803c080071302a2ec800a0654f000180801a2d015de0805661225402ca1014a00028824d90004e0b4bac003208092c30038b08052080aca90012548092026458000a0801543005eec801e08009f79c48488030645468000c392c40002a29ab3400c008215530008dc801e080175d045210800e8049ac00103379a40018264624003e5f4268007c0522900026135404000a8c5b30012e14dd4c012608001eb0467d880cc08013d90071b0819808003df28ac8080a008001a308001c102d3c104044a9b7800460fda7c00060d66200096,
  0x8002f900574c80ac0801a170112ec8176080030100c050803c0801ad709192880e4095a50001c09e598002c080062f0025c0803008025bd0030e080300800a850a2d00801208006118201d4803408000130cf60c804a16b9e0003606620c00b8080425b0004448066080fed70013f8804e147654000608079b100327080029605b4000a08001750a93f880a84a8bd800560bc4d0f000004805a08005d50028d880ee7f359c0326082b9a50001a0821c396248002a080031300aa8c807803c3d400460802bbd0007f8804e0800175031d04801e0802cdb0015c08018080092f002070802419ee28003c27945000149eaf080268080af4f0001c88122080e63f001bc4802e08017b90a417880201303b80076080284903924c804e080020902e6b080200800aa90018b0801808072d9000200804608011ef000ffc80240802ed3009f24801e0800241220a1080360800a5734266c805608c57fd0000288078056b58001c,
  0xd43680024080019901dbc0801019956000021cb72400b211f6e8001e0800f7f035d54803607a610006e080658f000434803a1000053142ec080140804339004918800c080134900bf80804608297d100018c802408a14290000b4801808039cd027c6c8026080d1d700011080522b2d8c017655cfa0002408006230029d8821a786b4c0002082aa6f000260836a08004d5363f84837464091c0016031ab800684b98c80054080cd15006dc08028080855d0002708002648484003c2a3f4c00100823cf500030c80020800cf1002450801008001d33684f0802060b350001c0800595003e28800c080002f080032909c361007818cf90002c080227f008c388010080d2a30008e8800c08000890d6c20805a080b27b000234803208000b508000e301a3c9001e39485c004608251c30000c0801e0805701000354801e081228f0016c8802608001fdc122bc807c08030290061748062080d85500524082e6083953b00005481d0,
  0xc850b400f427d98c001808fea4005a0800f0b0010c88006bf1714001a9bc918002808000654839d8809003c378001a0a0dfc000a0806c5f000780804e13c4f4003e0801183004cb880640961e0000c0800c4100649881562ba6dc02de02d9200066080120d32111c801e08002570245688034268470003e25dd7400b2598050026c188f6800c4166ef000ec08161030000e8807c08005cb049aa0815e46c64c000c0801f99015be4800c08006a1043c9480100804fd900060c80540c5f7c0012392cb800503ca898005408af5a1000080801e03251c000a523830002408534430001688018421818001a6f8f9c00f408786350000cc80860cdbb00010080150504ed5080142155780042034724006c216034008e0807807000690838c08028f70018f8825c080004f08000c137740102120802f2700aa5481aa,
  0xd3ad0000e0800dbd02be5c80484f5a4c0018065bcc002e08002bd008958800e022eec0042059c68005e080023b017604801208002d7080042500d999001a08034010072bc807e295528008a0609d400a007bb1c00500a8134021008002f502e3c481920801ef7007e508024080062f02cf788004080215f04e7e0800c0800b8d195f18809c08003b3bc89508110080166d00407082c408001b1015248808e65037c0020042214001e0b9dd0003a08146a10000fc800c0803c43002e5c801a39ac10001c0b011800560802db3001204806a112e480012087d83700009c813a0802221069080801c080017f032f2880120800cbb0015e4800e026cd8008208024df001e0c807ea8bfe8005c028af0031e2b21dc028602fc58003808026c900075880b40800bdd2fec7081ce80fc740048081192300020c80180f4784001608001a30800251020419001413fd80001e,
  0x1f856400720822f9f0000a880020803cdd00685c807e0801a8701835880340801f0f005c1080200800c9d138f50801e1206140022083610004208011a703addc80180248940122080300d000c9881ce08058a9031a7480ccaf2d0c040208001c101b7608012687b5400460808893001b90803c081ae9900037880d408003d72f747080ea33943c003a05d858001a02633c00100800cb51cec3c807834e444000e03cbc8004008021c1029178800c080012508001cf01c351000e0a381400880940bc00500ef7340022080023b017c40819208f5d4010e3d8d8000de0223a4016e4e27d8002006f478005a11dd340030080051b00406480481485ac00180803103000704800408004271b359484da080079f243d08802c04cdc000300800b8909b5608006080fa0d00061c803c20045c00220801e7100e8c880020801f0d01777c801e0850a950001488064,
  0x80107b110d90802613aeac004004bf0c004a5e31300006080321502a1c4805a080013908fff082fe0801085007d64800208008290316908046a516d4003c08056390017c482d808001f714161c80b408749c01cc1ad204004403d60c000c08b57e9000014800a6ed048004e22c074000e0801583001f10803a20745c0008080091d6306bc801e0800f07003dd0800c0a854800a8080130d099cf8802e0e58b4005a08002a5009708804e7bfbdc00ba08032e900e20880fe0801a2f000cf48262086830b0000a8803808051a10013e8804c0809bbd0029a0803c128718001e080136903449480560800fb3014c808012028b4c001008001e7c56bbc803c080074b0078cc8366080d4c5000a08815e640e94007608002e3007e3081160821e6f00017c801208034af009e00805e1e19d400020800611003440801801dd50000623507c002e080048b9b8bd8802008001a34d202880a6,
  0x328f4053a08003f5326fc88024032260003408024dd000ac8800801c978005e643284005a0803941005298805a02034c0014b0ebc400060861700064081c171000378803c0806475002790800c0800dcd0065b8800c08037f101ede0803e081ce65000274803a375cf0006c08001fd080062b008779001808004c108004ff00cc79001213113c00420815f9b0022808006080586d0029c4805404503c000208003b306b968802267b564004a08020651127b08040080253d000b10807e5ab55c00060806f790002e8800eb24b54002e0802a8b00df50800e2a35e400220801c81002970808a2e4c1c003c19cecc045003023404980801981052b84803c08007452f9acc803c1e8a0c00149c2494003608001b7697370801201ad14000a16c3680014083a7a700011080f60a8a6c003c04384c000c0800ab50a07bc803a08072fd00cf60800208009eb0322e48016,
  0xf8c50003409ae26d000018800c08057a90266d080081a2a60001e0a97bc00342000003d11394c0c80800067037e5c803c0fe554001e0808b910009f8809619654400f043102c00760800fb51bf480802603ac64001808029750155fc804608097cd001968809e034b7c00a8673324003c4aca2c00900802a9d0050d481620804553000950802a08007f7015f2c802811a774006c0801c8d002064815e0bd05803ea0806f1f00cea4805e08008db030fa88012023544004e3768d8000208402dd000224803a08005290b30108036021114005408025cd07b75c801808051a300050480660809c4d00c1808060a9e84000480800e1d017c70802637d69c0076087048004802c088000c081d387000390807808003b30467a0800c7cf5a8004208009ad02261480622831000046080008901a13c80682a5aec013802545c01f229b310011a,
  0x81454500016c800c08084470005d48004aea11c003606d050000c70d568004e08000d34fe8948008080202d0105f48048080113901e0bc800a01c87800080800517015ec88004080005992f610803c08001cf0083e8818c08036bb000b4083aa17980c00f42ae51400240828e4001a1bf368001e082091b0000d4801e9f1990004208016a90adf848066293440000c080a24300c548805e13359c002a08215630009d880d208019ed10944c8002081c1ef0000b0801208052ab00035c802a08072670195b8813e0904227000014803c086014f00024480462c15280014080059905c990805405595800720800409006d7c8060171d9c00100801d391490c4800c16d094000608005ad00e040803608009d90039548132037b300018080d939000e4080baa5807c0264412ddc00620844053000040801e08cedeb000044816008003b3009204830608332fb0001c880f601f4dc006e,
  0x80477d0006b8801808068990235a8804201a20c0072bb5dc0001217e9fc00460830d0001e0805a4d005e5c800808001bb259414801e08013c31ce238801e080015d15aedc804608001195ebb4080184007d0000e041f24000408006071267ec801a082476700030880167408740012080034708003e50176b90066080c64100012c805a01ba08022a08018d1018494809408bb5400020800265103ce882260800cb901f4c4815c03531c016ec88cf80056b53f1c004e0800f310047c08046080169302861480424e4110008c08008bf0037d8806608001192d3c148046080d531001a4080aa795964000a08001395db4488062080b91d00497c80fc08018b90010cc8066080060d003ad0821c0800305aa6ed8806c03d54000120802e3901294c80043c890400ba080214f0043e0805a0801843007f2c803e0800e5d01a270808e09993c009801c84c0072081b82f0004c0842a09d4d0100000c8008,
  0x65628005a38550c0018080733d00d824800209bff000225e0df400365c250000a2226c4400020800223006e08801c265980006e080aea700044c8028080015d039b34802c338bac005847763c0038082c72b00011c81320bdff8001006bf580096527c0401d40802db300117c8110061bd4000a0806e950004b080a2b45cc404f208fc665000018809609d62c00320814aef00041880700800049080026507cb790008021f68001618bab40032c51d18007608006111f8c3c8084253b540014080100300508c8034080bcb9000234800cbf163c000840fd140010080022d0883bc805499f564000208008a5416420806008006d90438a08048030b500186035fbc02d00691c402c208008f93d36e081e25b034c008a0801f0f001be88040088f98001208006230029048054048894005a61de080038,
  0x8000e501faa0802608020ff0374a48024b6d5440022d78d580024085c2b7000180802a161a0c000c080099b0030b4809c0803173008a9c803202940800160820ec30003fc8018059c94006c33d1ac000c0803f5f00384c80ae08031db00a3b0812601c0a400980815b41001f6484725671500132080b3f90029c48032080f23b000308802e080020b05ac9c808c0c1814002e0809b77001e78806c080b04b00150080020802f4d00053c805e08000673defc0804a17e7cc002a08082b1000488800c080084100d040800a128a9c000237e638004c042f90012e71f4ec003a080004303ffc0802c058b28002e080091d003354803e080c5a7000610803a2fac9c009e0800713974c6080ae4ecff4021c0836d9d00004481f608023f90ab120806e08006f70c483480365785d801fe3a2fbc01c8080100f2730ec8006080006711a0808076084dd1f0001bc80186add9c0066,
  0x8006550d58b48030d26914000a08018d70011d080263e999c0052080283f093a8083e608007d300226480061b9c28006408051470016e080aa02068c001008011d100576c810808064490019ec808a18034801b00353e8001e080305b0005ac804408044a100074c803c0b0e8400c40800a39006bf4800208000fb204d608028ba56d00048080059f610140802002540000246bab98005208012b90852cc80b6080444b00e338801e0815295000284805a0b13880028080062b005c28802c082dee900047081142daa180024082edb90000a080960bedd4041a080007f028640828ec26234008808b08a500003c805a179b20000809d8901000010802807bf00005408faa8002012de3800583834d800420800fd1005454800c0802beb04617c80720804a89003fa88026149044001c0832cef0000b4809008028ed0016a4809e0801afb003658800a0837b2b000054802a,
  0x8769c300008880b8141408001408066cd000440809604bbfc02641aa49c00f608037450033e0805222ed5c0024053c4c000208f329300005080900801d090156108010080008b08000b535e3510044080c980004080026507b1e0802a875e8c00063a4940001e080004708001d30b9155025808001193a785c8374127ef4001e033e90000408001a501e228806678855c0012070c0800180800985408168803e04f4e400544db75400540817f51000cd480600236e4035808072f50034ec807804cfbc002c266bac00ae0800d4f161038808814c2f8003c0c6c600078081f9010008d08020080235103acf0800405b6680044139d2000060be9c0b00000480225c901001500804f2d01953080b42a1068001e73329c000e02435000fc0845b7700033880120bca940006136d08007208005d503124c815654acd8008a,
  0x805f470009cc80b008001c108003b900ba7d413e0206f000b811f520018c08001c10134b8804a0802405003b8c8016080031d080059300bc59000e080201b002ac4800a08230b10013f88038082b76500006883a6080163d000f9c81a00810cff0023cc800a73513800300809f7d0002b8800c0a3cb0002c08212db00008880160803c1f001644805a6396d8000e083e60b00005c807ebedfc00030080022d06ad208034080030100b838800c08002b34900e08104081d8010000f8800cde0c40001201b10400060573b0009608002390852c4803c02e62400a20809041000e3880d60800d0f257c4c800e01c96000369bca7c00640801231151ca4804e08008efc0a71080ae080c4610028a48206081c4a10013b880460dec3c00fc123c24000e0d7a8800348dc2a000300804bbb0261c080b4080099b008748821c0840387000120802008001f331aba080d00c87c00140141640003c06fef80078,
  0x100001389e5a8800e21e50c01fc08045ef01c85480300820f050000e4804208006a300ed0080260800c31001d44801c49d1e4006208001153eb9d880340800445008610807226ddbc01e620382004285b72900046080091d00f024800e027298000a05289c001a08057610307608040a5c1e00002080179b020c74803c60098c00348c76e40092082bbaf000388801608220e50001a4808a0800b29549c4880020227cc00280801381000ce4806208317fb000080803c0805df100503880880814669000e5880380807fcf009538803c08001b159bc3080160801f01007c8c80b00f3c4c005e0800071629e9883441b074000485ff2d00318080548f00c38080fc04f0b8016608008710676bc801208001c94975c8800c08027c101818080260800371005bf480120805c89015470800a082481d0000e4802a0205f8003c02355000960c617400b4080028308003a90282e50008080970f00037c8010,
  0x548fc4006818af34004c080092594ef9c8012080e7fb0011108044d08ce80004080b28b00354080180803e09002310800608040eb0105fc806808be4e100002c8040080177706572480980811d4d000a948258080113900946c833c0800cb3003c04801008921d9000024801a03f4880120081313b001628805808003ad09e86881f8080e453000498800e09497c00220800851001e18802a081f415000114807e6e2e18003c0800f59012c0081220800a211a7fd4801c0818c2b000fcc80609636cc000e6b3018002207be4c00200808c9f00197c8010080011505cae4834a05fe90009cae938802042014f00108090f42f000020814a02138c000608004931c748080280801eef0040508038080e7530008c08082080ce510050dc803608000e508002e7048cf10054cbecf8000e023fd400340800ffb000ef4800828348c0070080086900a14c803c10152c00060800b11007710801e1fc41c013e,
  0x8000b50653b0800459df78003c1131f000360802e8501eb9480d2080010708004a902c521009008013bb000cc0805c077ab80064080036d018e408080cae14000102a9660002008015490b5ae0800a086767500003c808608002c503fc408004080147100e2f8807a0800cc70d2604806c08ccfc0072081619b0007b88226080108700105c82180800d03043a8c80ac0a2e7c002c44fc5400c64015d002c8080063d9fabc0803608024fb002c048078081e407001ac4802a0803b89000e108044080457f0035388070080013d0cfaf880500800c0b0c6688804616e84c004e08036b90040e080420800295006a14800854f61c001208007c3018448803603da4400223c220802480843d7b000038844a02920c0028080021d22d3dc8032080178d000be080121b321400100804fa50117fc817c0818cc500145c8154080019102418c802c080035f01fbf48024080e2af0065b4805e1ed920002408264970003d8801e,
  0x133e680070c3a4e8002408001750800241012ba100b4080078b00a548802402a9f000a421e13800526a7304002c1abfdc000608005c9008de0803056b24002c8403cb00066080015111c61c82cc0edd34038eddf730001e08003d70800593005acd00607a957400a4080732b007c1c8060085423f000094805a0807e2f0142b880780e0008000a08009f5003f3c8008080023301c754800a0813b0b0007b080300800f67000ff0802c055058000a43fb6c00121e13e000089111d00064045ee800843fdf80006c0800fa702dac880085a8578001604c5cc00980960f4002a080a373000238803c093dd7f000010801204a48c005a5c3408000c0800295008180816c0801b55000c78811c0814321000e90809408001a308004c7024f1900e00fbc3801e008024dd01b3b8825c0539100060080017f050970801e0ab4ec0026082072f000188806c,
  0x80351d01c50c8432037608002408002a108967080144f71f800b40800209013ba08070082c753000300800808dba1b00005080120c617c00720801b050f9f0881240800b5d657ae08060615c60003e90fcdc002a0803d970029f080063a1b64001e080399b00c5f88018cea718004608abaeb0000248054963ce4002008006f10026d481bc807cf4005a08000e902a3f880040805293000450803682b444005002925400580800a1300300c82e408013870c821c837208909800340805b01026d6080ae607ac4002a065e5000369e49b4001202c0a000d808090310043b0803c0801a17144288800c51c6600014080266f02ca888040080157f04a5c8801a0800dc901bc4c802802d7bc0012080020904e030800c01b738000e08001a3093a3c8012020b58003c7e668000581c7370002a0924631000024807e080002511fb8080500be6a0000c,
  0x68a430001008020a1001b308014080085d5435f880540807a050015a080220807c810022d48002a11e18002a08b39c000608002090febd880420868ea500002c80360805707017e788036083d51700048480f60800e87003530809c0801db3000ba8804c0800287023be08050080009706b3008082080015b08003c700b8ed005008bed2700008c805e08016eb00606080320800c730080ec806a08000670cdfc880b40805fe3001e00812e2c9704053a0800f2902d1908054b9cb180078080f79f003928800a5efaf400380802ff500de1c81b608001c13ff24880280800b4704dad880422aaee40018080d32b00018c801e195b580020080e189003cc880340800611023ac0801a0808f99001274800611ea80001008081890005a0803608007ed004af48050080107b3c193480060800af309495880b208002b30a680c80060821b9b000828800608000a7080027703b13d003607b1200096080a099006924800609dc38002c08011812dd8d08088c55bc000d2,
  0x8013ed058058805451f6700006080b80f00412c800605d54800160836d630002348032113c18002e2a3c54001e604590000208018f507e914803a093c583000018805c228940000ad55afc00b408103a30006cc80440800a1f0b47cc814e31f26001280872d7f0000d081b09a9ed001a4686e8804621a737400160814d710000d88026082665f00019c80581631f400122a1ed8001a38666c0036080325d004ec880406744a8000210f38400283b32d40024bb63a4008a0800551328d28801e08115090020dc802a08000f13bfad8800c2d8e20005c025e08000a080013d00decc804a08036530041c0802a0e4df4008e08052db0012f08032658604004c080199700275480420af830048c0800e57734f28838aa612d40006866028001209f295b00000c8038036044000408008e131740c800c0344f4004a,
  0x39480000c08035dd028ea880120803ae50145ec80263f0958001e080063d0070e4806ca8e32c003c093d92100002c8016a431c000cc03b1d80036080b1190010748002263ab800e4093a0b30000108112080094f0cd254800c082179f0000e4804e080d217001a2880300207d8000c043c20004208000e3049d1c80480800b2301458c80320802ba3003548862401cba00010080a129001440803208122ab001fdc80340804a0f022434806e080127d010568801c08083570002a080065d50040026296c48007e05e2ac00b80805f63000804804e0801343258000800802b0f00028080052f02f520800203571400180c5ec40094bd300c007417eff40034080010f14786480d2080015b0101d080200803c1700ab1081a20800c110d661480120800dfd0010388078080035500e8c8810a23a964050808030c70006fc81920f95d000301f773000140810f03000b388048,
  0x803d7b0269b880080bef28000a080015b5c4054811a080004308000830b475100240f6ac8000208049df003b9c8018081604b001b5c8010080ea4d00012c82600d77740216081089d00063881480b8a88004a080038b00b5fc809a08f43d3000030805666fb3c00224a4d20002c03ada80046080067f00228c80480801bd9132c6c801e02271000120961c1d00000c804e08000f10800101031a11001808001d30369008050250660000a102d8c0038080062b0588048168080624b001f5480a808019a300169c80cc217b94001608003c7075c18858a08005c9005cb4801cdc5384008a080259d01954880241879b0003c0808843005b38806c080444b04bc0080080802b6f001db080220826f2100011480420dd568000c5d7cb0001e080069d00296480a808015970030848032080078d00302080ca080052901a2a4806e021950000c0e86a8004208016ed0010cc80367365e8001c4c99500078,
  0x203208003c087a50002608034ff06811c80d2bb78a0011208002a500b5748030038d24006e080148d0062c08054080eb80028040a28000809f1d800ba080037175a21c80343d68b4004804cf14002a0802a6d0195d88044186970006c0800209009d58800c080033502b400801608008f9015a44806e10910800c40422700320080011545e1b0804808014e708a8608010080006d0800397062b81002a01d2a40072821b38017601d51c002e080016109c600801808086a70009308372080002548e61c801e080d29d000870800e08003fd00493c80787634fc001c80414400c80207dc0052206448008c0dafe00006027a24005e10ed3800740800db73630d080b20fb9c4000c0f477c00fc0801c8b06489c800c033e04002c5921cc00700801b4f037b5481348d625c01800305b4000c1adc7400b2,
  0x809539002ab48014084ccb50003dc80166968e8000ea419ac00063c115000049d7868002c1c8d9000301b9d100018080161b0ac180804c0800e35001608809808006f701005880160806a37000354804402428c0016080254b05f7d8801e029ea400120f451800aa5c179c004c08003fb0612cc80d20800515189828810a080075701267c82f4080250100544c85466e41a00004080089f029868808a080235906ddf4802a08005bf6fc0f080080808dc5004d6080120800f0b00a99c801608000f1023670804e02cfc400300801f4b079d7c80180d4ebc001a22aa7000460804e2b002e5c800c059d6c001208e248002a080ed1f000c6c800e0800fe908c2b8802e0824b9b000bf4803e090ea39000020802a080076d00b0fc805e080016f6f6e108020081544f0005f08046080011b0c132c804a0800be146ed10806abba724021e08049d300946084843c5688000c688f80003c,
  0x78c600004a1b0e44003029a70c000a01ba08000c8948a000020801fbb02f26c809002707c00b409142fb00001c80d610144800600b8a28001e0802b69000aec806802571401d4080b6e1008264801208090c10001d080280800f17057cc08006565224007e63427802a081d9c8001e03ae3c059619d150001e0be41400422d16700016080178d0ccccc801402fcec001c0805ebb0073ec801a080eec1002ab0802e080076d006dec8036235e18001e08007b5002e44802c051394001ed60dd800060eb204004003b16c0032a7c2d8004808028130297e8804804e3580064297ea000020800b8d00155c802e0809cbb000b40804e0801697003fe4801808000df9a8a5c809203d790010008006fd00a29081d6080a7e3002f2c80ee0551e8017a08fc64018e3c28d8026e0801efd0c1d7c8138,
  0x801ae3000bec8058198a5c0048080a85f001074801a080089f007cb8807077b2a8003e0807c07003de4805a08043a500aa4880f6080051157d6dc82861000017987cc0837e805fbc01a60819b6b0000c880fc222200006603383c00820800269308d30800808000e5036be0806c5ab1f800040800e3b021240801819d3d00024041f58001e08000a7024684804e0800edb065790800222f42c001e0274100040086231500009080140800f2900a7688006080170f079a748076080524b0015f0809e07b994007c08f2bc00360917dd9000030805608046f90003c4801808002930863cc838a618680000402b848031a02846c000a28fe9000b48ab92800968017d4001e0b262000567b7454006a08005170541e0801408179f50000b8800a3b3eec00e47afcf4000608010af02ac3080a404a648000a08006d30028a4807a04f5800040,
  0x338880098ceb67802f40800be900142080220820f8900018c802a0801f91009198803608808c00a248712800840802c5902c130816e080085300600c8050098e4c004205443000285a2e800024080673f000ac880260800cb30011d4805a0842e570000e880180a38c80012b02354001208025f90023c0802a485134005e089e6f9000030801808004270800463004f810042080058f00758480240800b93017d5482c0080c4f10014548010252aec00360f9438005008163990018f880c4082d967000780827008004b145d1a0838011a760000c0819b67000128802a080031d03aa3c801208004c1004db08012089252d000064804608f160001408003ad00d8b880707a35080002084c457000214805e0801597009be8801e080fe8f002b448036080060d018cf0803c0802a83013f988026ccc69400340801c45110fdc800608b0e790000488020060ce80078a3194800180800fd10c58d8804e,
  0x802821099e5480780802c9f005a74801008011a703438c800e01a578004203ed8c00820801ec1082320800e038654007e040678001e083234001e25fc10005e080741b003144801e0f62b8009c080003d08001cd597361000e02563c001208a4e5b000020806c080221b001748800c84a550006c08050ed000578817e12894c035cbecf9c007e0800c7301caa8800a0804a890037d480660802f0b0008e88026080013301706c800a6e81b8004a08004d59d3694801205005000f415748800382b7668001204198400601f082c002208ed25d000030804808024df024ae080da482f84004208003c706933881e00809575000878811e4ed11c001e1d0b50000e08199f900040c803094db0c0058084e03b00030c800849a01400220807e4300cf90803c087a04b0000a8803802a428008217bee4004804842c032c0800f471545c480b2,
  0x80074f0776b880080ae688001c08000a308001e702607100780801c8b007f8083320801bc501f08480d208090c50087e880480800151080040f01f5b9003c08006fd00c0d08004080913d00067880420808be100030c8012080009d03e7c08024177018001e2dc0b4004e084a9ad000060803008002230fd5c0801e080085f00d6748036737958020681c41c0094080149904be4c80500800ec30abb4480d24b6c20004e0e2afc00045d9444007a08137f50038a8801c0bcc100006b4966c00781bb66400720c117000260a3e1c00280800f17002ea480020f7cf0001e0dd34400520c8250001402d4a800b82ab898008605a52c044e9846f003300d0c500020082888500013080b208000951a796c800c080165502073c805a1fa6a00024413e6800de08010a5220434805c080df730071448006a0b93800220800bcb2ad284801a542e600006,
  0x8015b5000a888042082e3270000ac8016081197500016882120ce98c00780800b8d0e482c802a080486d0164008060080518f004640831282183c00c408052c901c7dc8054080b7f50098048012080314500d8d880c8aec998020e03ce34014402d2c4000c4c7c34001a058778002a08008ddd7f23480100800f47040be48002ba8470004e8195b4007016137c0018044a9c00860803f7901edb880060800a1f773324805403161c002e080115902d9a880247407c000182ca690030c080481d0005b8801431aff0001008004c100933080360805455016b9c81a408014e3003b1c800807067c00c60802969005d2080120801c81001ae4808e2c7ea000540800151029e9880602dc64800a408002c5011650826882596000fe088efb500001c8054303a24000c0d8a7c0016b165b80050025e3800280800377080062f0081490042099d3ad00000c8006,
  0x800e71209b9480040a9a7c003202e6e800a67e97bc002046f624013c080253d002eec8272096047b000020815008003b308818080340801f4b00a6f88012a4cd24005c08022e10806e480160802813003f90804e083a1950003e480420802b4f01e7b08126033fb40002080da0f0001a0801008217e700078080a40800869002398802e0801d990f5b2c8036081cfd3000cf0808a08042050539f4802a1e20b8000831a7f800ba0673ac0066080009504724881e48de1f0009e1d17cc00c00800761035a0483840250dc007e0800355006a90803c06416803a014b4e80078030bb8000c01a310002a0a0729b00000c800847e49c000403282c0018027e1c000e0aa6f2b000008802e059d8400547286f4001e080276d048048804e08091c004a082fbb7000a4880b80801505006168800c08002330800241060cc10066029754001edc1d180050,
  0x806fcb000558803e0801039005d34801e04c45000280802d1d06f360803e0c5bd2900000480420800d7900ce20800608007f701259c804e0800e213461788016074cf4008a189588004201c71c009808020a10036ec80480802f4d00a62480c408000bf315684801e06a0b0002c029e58004c080059f028f8080fc08016cf000bb880144768a0001833f19000120807a4b00164c800c0806c59000f3480a808006a1007a9c806c08098bf00c9f48096080004f1e172080dc08030c707c99880508a9d28002a08021c7006304804c6b6c040158122d64003a02b45803aa03f28400ca0801c2d000870812208000e90800337047e6500581199340098080458f016814803408d8db7000054806e08012fd000c3880829b28fc00120e93400026080359b0007ac800402472c0078051ce4003c080aa4d002bbc803e080577d0090b8804608990f100009c8128023e9c01ce325d50004e,
  0x2b11c00120926ead000030806c0801979020e6880300801c730078488126080015b03c804801a09c19f9000008804897b4b80012080affd0001c4801ed58ca80034080009510a9a0802c080997d00fe78803a269e74008c081f7330008ec82fa46950800401911480014080211314c420801608029f3002634800c053e8c00a80800c4180cd848212080012501470883d80802033003ab8805a080b6b1005a44805808001eb4f5744805608052db020528800a254a3c005c01b8b40028136bcc00080413ec00a01426ec0018083c731000054802a0238f8002604f0cc006a08007d30a6968805a01b84c0096080146f02a318804208632fb000024809c080004f08003b30a5bf5000c0c7f44001e0805a17027ac8805003b138004c0381900078080010f02220080ae0824c5900096c80120800a816f8880809008036590056a0801a0913ac7000014804008030d1025df4813208003ad1a48e883f0,
  0x2b03fc0004080026b04c2cc81b80800e5716099c812c0808e69000c8c8052052ba8000601d7cc001208023c904711880180cd9f8003e080092f01f12c8004259f44002a080b281004dd08188388ee004de1c0314009004515c003e2a2738005a2e61cc00181d35dc000c08f00c001c08010c93a911c8006080766300c3d88030ab274800140800185080095f00b0010016b0a8f400120800373010530803e080028d080042d00ea5d005a06538003e4347ee8002808000e30800295039829003635e1dc00180811ae50001d4803608001b105fd60813244ad5c008c6cb44c000408003715170a480080801f390155cc801c08006f1009e7c807a08075a701b260800a0802605015b1c800c5e6e6c000c08024fb01fadc801808008f501044c8056080002f1581808004080018d2a9078804808005fb062598800808e3a8000a1c380c00966c7638021c08114b90002a08006,
  0x45ac80024cb7000001e080340107c3bc80364a5fc80012080012543dbd4804208006850067b0805408029e9049de880300525a800441503e000d80ea37000100800a9900f690801208265f90000cc8042080164f000fd880440858a000ee169af4003e0540b8001001ad18000608247ab0001d480721fccf80036249abc00260801dd701d600800a0804555004b3c805008c816b0000148076080029509ac2080a208163330000b480b60801a2f007330804c3c1fc8003208dcf5d000034807e160d38013608010911fc0a4857e758a5000ac1b2ef8002660fe14000c490abc0010081ac0b0018fc80b408012410011c4802c7a0a7c001c080b3450003fc800c080018500cf84802a080201d0180f080247a82a800300800d0f030108809c10a73000120275dc00024d56780064080114704e6c080740c591800180879c80126,
  0x8006f158a738807e08003adc932e480400800eef0810b4802a08000bf08003d702d079007a080028d08002ef0301ad00f008097eb000ddc8238080303b04d81480cc08002811bd76480240801d3f0013748002081495f0021b0805a1f492c002a08e4ac700005880d8085cc9b0000288082080486d01eec4806205dfd0002808000a30800107279721001402de7800c00818f35000cf880b2023afc000608b068002c080009d145510804c01f93800fe08001a501e9ac8162083bb750000f884360800e1d014e748026059da00070dd61c00018080052f0160b080420857d33000294803608109d50004e0801a85e04402700800d7960281c80b80808ed300033c808c08025cd01bc14800404197c001e08093c7009e40802608003010c623c807c080044f291a1480088856d4001c3da96400268b8ce800106a3d88000e0800f4d02fbf48016080006b08000f1042901001408003b9225998806c0808bbb000e0086a8123bf0002408025b100ced88010,
  0x814275003b64808ab90340029608009eb033fd48058080078b4856c4800c7373ac0032026ab800ae01b754007202de98006a0800a13002ba4801a080f773000160801e09781cf00001c80120800827016f408052082b64b0003cc8096cc66300132145cbc00500801945007274803608034c90041808018080004708008f503bb11004c0cc6d800b4080a4e10051f0806c0255d8016840e1f800240800d8729616080c2080509300b56c802406f97c00660800d0100917880660810003000f7c82920eecc800a40800fef003170807c08037a901b5e8805c080006b080018503d9a1005a0800bcf0025e480be0b2890027e0801d7b0a3b348088080406104a64c80ea080085d4a8dd0801412acd8003608148310002a480100809c0100ac1480020700a800ca08816d900006c802608d6e5f000028803c21f3400016080051702f3ac80800802ae3062944803a5de5e001da08032b3000bc4817c081b59f0003048006,
  0x1b8108002474bac0000c08b524f000028814a0bd9ac00a03b0a9c00c608001510285d881fa0801253003b44807808001e70bd284800a09cb70004a094430500001c80700803b9b0022748002717da80046d8d044014608f90cd00004081e608f5fc500002c80ea080023b0afae08028080004f03e730811a080013d08002bd06d8e5002c02a214000a0801475001cb0800e080701900b8cc80400e8854000256d7f000540802875000998801608001376a0eb480300b3f94006e0829e330000808252080043f03582481ea020f8800320803e05003ea4800a080b1650001508020c7db30002808003cb6b6400809008f30130000608042080494500050480c20800373004a98800a087abc01261bbf88000808067ab007fa88022934f74000e0802ba50081f880245ab240001c11d37800420800fe9005844805a0804f090021f0802a07920c03980800fad173aa4804e6ba3d0002e,
  0x80092b4ce358813e206b4c050a0800fa34f35f88078080048b003b388022080023b23dc6c806054ad1c003080418c0072182970004208001eb1e94bc806002b38c005408006410053648014080040720bfdc8024034354001008000a31e51cc809003ccfc0008bf434c00d80801aa7000cf4807e0397b8005e080028d04e27c8056135d100018090a2c9000020808e080518901881c802c7418d4003aa976280044080030103539080400879dbd000030806808000bf042f20803608004a900716c804c096bbb100000c80c80bbbdc00c40808b21000abc806808082330001fc806a080398b00486080900800f4f00e7008018080fdeb0003308048088e3f90000c0803608004e146b6b4805608024050826888364080137b03cba0815c080006519ae38806c08023bf029f1082f408aef5500004880120807a2701905c805089458c000a08003290549f0806c0814141000168803e08003a14dc1a48006046f700054,
  0x2d1654004608082fd000e4080380800eb70bbb50802e0713340006070e18001255fb84002a08000fb00e970800c01a8c8004e0f22ec00201f604c00e808699b900008482c410d3c4001a08055f302ce90854011fab0001603b2bc0026081c13900009880120804d8300d7b4805e08010fd053c88804e0800d3d00381c80060db3f0004208a6cf300002480120802f45000678805a1e8544007e061c08005c021ca0003603822400402f370c002008003cb5e8544801e01f1f8001c039fc000360942dc500000c804247445000845c5d28000208000619166dc8012082a1990000a0806608373db0006748012081bcad000190800c080038b0d9bc880880800b2301cde8803e0835213000244802205e06800620b285c0066080006108001bb02aea9009a0800281014a6c803c08006fd0fbf4c80f008126590005ac80e6080016f08001e7063ca100e8080080f04f470805c,
  0x80015b202950804201c9a4003e055eb000e41580f800520803bb90131648032080d73f000280801c12a0c8002c08001df00b050801e080694f0061f481983a76cc0298b1335400620815b570006b0807e3551cc000408000ad080010d2f07e500504d72e4004e08006d9003070801c0617b800c0080665b02311880a862aa6800680801f390019488006040f5400ae087cecb000110800a38b3440042080060700b808802014322800ee080079d010c148002080812f000b188058be04e8009208009d9001924804c01c49400481097ac006e08006f700da80801608004a300af5c800e0801b3b00a1d8804c0800125c2502081f808006c50976b0851e0eabec00ba05e000003c0800a8b028e6880ee080843b00306c8044081f6ff0006f4802a56a650000a08021f500078c805ab187d800bc19de30000c078e78002a0802e6f0039ac805854bc040014,
  0x800e8703e820809208013af002f0c80220802f0900067880060830bf50007148030081ed130009fc80020f5ee8001c080021d129150803c0c508800202adc18005435a7d0007808064430075408082411bac000e09a13c5000020809c03a748002a08000594c4b5480fc3d7e7c013c0800bb70589d48006080028701714880a406b690003402aa0801341f280000220812ed7001c44800811c4d4000c15b0540010584e7403420801b410e7cf0828a085a55900030480300801549002864802815c69c00800800c0b0778fc807808003cb02d29c8024081b8ed00011c80580800ab50c8a9c813e08318b500007880cc081a1d10003f0800e0800abd093f34802a0800011080021d1ff541000408012b3001c08803652c3a4001a08015bb0012288042080079f0252ec80d2241990007808013bb005000801c0801a210195a88068080edd90025b8804c0887f3100006080380947b000122229d400be,
  0x800727025d308108080b569001280829426f10801e4089577f00003080305ccf100002099db401027778d800540801b47008d808024080027766c3f88018083712f000058802443364000a203a36400a00826de900009c800c1c42a400185fe3d4002a0448e0005402e218006008238e5000f78801e0801c330340448068080a4b9002284806a08001330d39c8805a06b79c002c0252dc000a0800293095838804e07787401e002355c001a0800493029be8819c08000c70800151060bd1002c01b8d8003c080127904802080e408007d3afa8a880c40838c330003f0801a09fba4002e52a940006217804c0142307938000c08010690017a0805008003cb080071f0061c1000a09456b100002480260a1720003a0800a5708c97c81100e671c0106a2f0c0036808003970d9cf080b202760c00300803b2300b4b480a20869499000048801a082276500046c800a,
  0x8008e91ecb34801e95268000da03077c004608004a34a304080f208005950099ac80180807d8d01337c80240806bbd013394801c08001cd08001fd017fdd000608009fd017e2080920800053c8e22c80580d209c0066023a00002c0800a3900ff88801c6196b000e608341710000a4800a2fd6f00084080269f0289f880f8023a8803b4083492100037083fc080020b0df9588034080061f79e810806008023f9027bd0801e08038e1002e8c802a08052b101ba80803e08077cf015adc8024080028307e4548004080201100141c800612af08001e082285500006c801a08139b5000178805e080030101e6e4801e0805f6300054080742b13c800221449cc00180808ab300072c803208002cf01378080280800871006150804819eea0004235b2540068084ca40010089d66d00003c803208018c7009f388016080eac5000b9480240802f810040a480420800de7055ad080e408e09801a6c7ef1c001ecdf8800078,
  0x808af500c3c8801c08004ff0a9e30800c1fde98000e08083ed0010c4801208005ad0079a8803ab21394003609c0d8001826cdd800020803ebf05de44809a080169303f69080802fbcd0000a0800fe900339c80660801b3b0083708026093320500002c804c082a22700026480fc74061c01040da78c0174027d3c04120800065080006d1018e1003c080016f05c08880cc08005295505908002080520900c81480640ccf9c0084080a75700930c8024080082300b6c480a406fc4c002a23af88007808119ed0000f880723e3f54007c103b54002601acc000ac08002570bb218808a03d734003c081210f000b0480966c93f000620216ac000401fb54001a080a8b500095080180800905001c00800a08005c9019be4803c15c72c00620800c0b0c7330802222c674065036badc001c080134900d314802a08018a700ce40802003dd00006008020ef031fc08142,
  0xb86f840078080c433008dc4802a1187800016080089f01c3d480620800853009fb0836a080cc410029c4804a0801b2509f5c8801634416c002c75086c0006080006102a4b88022080123701473c804e055ff800060800095022d64806e029b900054083169300033884a214c664003208016e102368080d6081b0b90018548074080363b0272d480dc1eb7cc0002255cb0003c08601790000c88040080275f000a388038080123100a8e880702b7688003c08002f507ee7080300805ed900a050828808095b7003600804208001af1446fc803c08009a311922c8014065ce4007c0800a3d1f989c80143496ac00060805c4d000e50805a080143b310124802408007b504130c804642583800440801607002f608676034c2c0032080277f003fb08006080dcbd00208480101013ac003808003d100e984802a0ab3a000a04a01600044080202d0664b88102081758d0000d48064080ae0500057c8002,
  0x3ed5f800f40803127006690801808009c70092a0800c6446e8002c0812f31001c30800632aee40010080050b0036248398283cb400763f7bd800565531140076080031d454170802408035ef0005588092080045d05a75483960802ce10027c8800a08009233a72d4806c05ace4003203d8380054080015b2624c080100802bf9046aa0800825fe1000289ca4400006153954001a020f800054080156503a43880cc0713c0000a28ac4c000608018ad0011a0801e03f2f4004a08046450017f080b48b29e800520801f97000b7c81340dc934005e080e819000c60812c0801d5d00e6b8806643e78c006c08074e70023f4813208096fb00054080c00c42c000f008262510001e08390065640002608000ef080011b0298c5001208cf533000070800a08054130041348092032cc8008a06ce74000c0e150c002275a638001a02aebc0018,
  0x8006851be7988228080083f065708810608002bd2be20482f6082afb5000830802410ee4800046778e0001208000670800115082015008a08006b9005ce88282080020906abe4804802112c001a0c78e0002208010f102e8fc803c08009051aa444800203f5e0002263bbd4002c099f8c002408043f10084ac809059c92c006008021c70e9a64801e204fa000640844ae900019880d2082f97500009c803e0800e591de4a880d66fa05c004a058eb8007e9ca2ec001c215754003e08001bb080026b0132f900060800dbd00114480a2080254b0006f881a208000c5098094826acf3120000e1dabec00481d76d4000608002e39a940880041a952000080969f5700001080280803bc3000c00801a08000c501619c811408ea94100002c827002e81c0246099f98001c08003770240008048054e70002008014b10df810802408012b3001e0880040863f05000120806636c4d4006e,
  0x2a898000160c87e400a8049cbc0132080061f0b26e080f0052d40035008707f30001a080fa0b39f4004801e9cc00320c0a7800043d63b0006688d1b4009608196750001688090084e1bb0001f880440800d2b5257908016080224b000804801a0800859035e30800c08011d7001858800a08000ad08000e503a89d000201d500000612ab4c000c40a55400100801d3500186c812c55b924006e080032bcad2d8801e0800eed00f1e48004024f840032292c60004e0800c3117870c849e0802419005ae882b873236800f6083aba70000c48004080c22f00054c80063613f800245608b000a808001f700840080ae0803ff10043a48030085bf0d00003c800c080074b17b5548002080078b0034d8801061618800080800b510581c880245b9bd0004c080204700b298802a082362d00042c8006cf46c80072044904006e0800af1b3469880ee08056830081248032,
  0x277b78000808039cd00057880b808010b1079038801e096a8f900002480240801609116d5480120a25a0007808000e9021f9080740809bb1002b888006080023b06827c801808090af00199c801e4f7e30007e081d93300035c84620807d0300035081c8080023302fb00805a0801bbf04b5e4825808047c3000c2c800a08005650183d8800e027a7c001e0815fe90002b0801c02ed8800480fec2800320828d170002fc80760804be9000e8880480fe2f8000c080051700aef080300246f0006c08003fb9180488032083279d000604803a0317a0005c080055d025c888078148228003422b1b0000609abe40036731598001e0818fd70003b48006080011b055fb080de080485b011b5c802a08062090010808006d8b1b400245ab2a400421ac958004e4620b40006080029501d4008006080017f03ad0480020801c2d000cb0801c08005e76aa0b8800c08c029b00006080982e66d001f8,
  0x108118004c068d300032080062b04e41c80a20800b2d001508800a0f7e9c0066080021d060dc880300801b37007d888228410f58001e08024cb0006fc80e008008596aeae48034080088300891c825a08014210091c080700862969000060801804fe9002e808000252a85e0808ccedf9800480f97e8001e08024cd00c0ac80a00662ac00780820a5b00015c801410b0640054080013308003d100e1d5003c0844393000364800a099f30000e08000a701b614800a0801e8f0333c080080800bcf7cbf5080581d3100005a08021950289148032080151704fdd8808401dba0002a561fa4000a0804f9100adb882d2026af4007e080079f00ed5881ae08010910aa6f4805a8ef1e8000e7663ac00120807133000698803408a83af000060816e080026b00c51c816ab58410000c083358f000508801c08000b508000c10b69a1000608cfd610000848020080d015000a3c804601ace800840800cb3001740803c,
  0x8111a3003a18803408000b5026d90806c08030ef00efe8801e06e79c003e0809bb7001720802a080105100d72c81140c4061100000482d6314be8038a0808f9f00079480dc0850da300003c800c080098900513c8084151bb400744cbd6400647e507c00320800edb3a3478804008003df032418803608000ef033f84806036d2e4003008032f90038ac801a08002f501ef38805e080377f0175bc80300800623011094800c080015d0800233015e9500020b42c00078832a90005a0850c4500004480be0800067bc45a080960800a21003a2c80620bf8f000061b0cd4004608111790001c8802a0800e7506fb1c80da310c10000608005ab003524804608001395525b8824e080092506a42c80e204e31801e80801127001af88174080279b001220808e0801a7d01206c80aa34d890000c4a90c8005808004b108ee4880140800df300110080f648bcd4001802de3c008e0800e35004f0880121a9e44003e,
  0x4a6b38001a080463300195480ea1a49a0003409ffd8020c275320041e06bd2400d84bc654009c080042d12dc5c8002585bf80012080716900044c802a36e1800012094cb40078425c5c001c03bff4001e2ea058003e33cd54005a7bbfd8001c08002512205f08014984f9800700800853293088808672b0d4004e776ae00150256540003c0ee2580004080011b201540805a080bd6b0012548062080016101dd58805207ba140002088960b0000208024080002b08005270663c90280030d6802426ee85c025e080074f129ba880e259e6ec000e02cc3800040805fcf00c4b0800c3c0ca8000c0800bc3002400803e0819c39001b6480301ee32c00120800e2128e100801e0784c400043055bc00420800e1d4420c8800806e8b8002e053e5c01080800527235a1c801e0800b030ab4808014,
  0x80030100657081b0080e377001770801e08036ad00738c801409bbcc009008006a107db4c802e0800fa70019508068080143300466080be0810ba90002348050045a6c006008009ef05990c800408009491d8104801a08009a30221c8801208001cd01336480360800aa930896880a608061f10006e480920803edb00a858804c52a2b0006608002230174cc803208026ef001c408024080139f0297b880421c6aa4002808008cb0b628c8056080f017001928807c08018f501a580819a08c349300003481de0811fd10004508398408aa001c0080079d34a7608014dc4ee8008408045f5000c70802403a658004c08003f10068708044ca01a800160812a010000cc802c5731c4000408026cb000bac80321b66f8003a020634007833b634004abc64a0000a0890025000054809008004c1004d6480920801c27047668801c0800f4f4b45908050049eb000580822955000780800808004a90068f0800a0deb1c005a,
  0x1fc26400520df96800060800bb907f1048086293800004808018c71806d081140800a7f028bb881360913d4000c17cacc00127540e00002080035b00568c802a088b4f5000068803a09c37f500000c8038d6943c00280804b65022d34803808014991346a4801816c03402ee198ed803b813918800a813363800180800b997b8f28803c66aa100044080f079002dc880e806e7d8003c0802f810004e0800c1165f8001208035c301c7f4800c08004b1043794800e08018ad000bb0802817e6e000380803a6d003cd0804cb920f8000e0807a0f00097c8030075e8c00482b17ac003c080a86d0027a4801e3804e8000a0802417031644801e37ddd800ce080107306cee4800c0806e7700c58480480802513091cdc80d68e61b80018020b0800923cea7c009635192802ac08186430001c080d0b9a960010808003130c7a708270,
  0x81aee70003b4800609856800380802773012568806a059a9c00680f638c002e0801021001d88802a080023baafae4802a080856300054080060826dfb0000b480327f3550007215433c01ea08007570634f885f6080180703910c819803b794000c0802033002f6c8036036f28001c080065b4107c080020804be90019248028a03554000e0804e79000d908022080352d032994800608007c9009c00803e1d0a4c001808002ef03592c80220814c1d00099080ae16476c004e2337780078080002f080016f134a49000c080109d0182108002080325d0144bc803c0a351c000608004fd037bb8801c0800d212a3d50802c3fa88800e8420fd80018080008b06ab18802a20fdb400120800259006d80803c18dc680066080083f00b964800e72602000e413c2c8019c080092b0db2a0855402be3800707dff28002a0bf8bc000208007cf3b19408010080006b03c9608032,
  0x3a1d002fc08b47d30000688348153f08001208000590800443056e650016237e8800380805c0b00b9a8807e08013272ed6bc8022081dd23000108802cc651d00076080373f005424805a474c3000a8080008308006df02fa610002080030100ff14811808009f700aa648012080010108002f904c5a9003201cc1c003c1800059041e7c801008013190045b4801e08000c1034c50801e7cc59c00061dbc0800801ec09800ba038a14001008099850008ac803208042910066d0802208017bf0075b480bc08003b30cfd848318019e4400060801837035278803a0800aab00285c80020800b2d113320803405c958000c08027b90ce6a0806c9f2a7800600850e9f00031880060d3f14001228aa180096080298305b74c821850b81c022808cc25f00001480182cd32c00040806f650018b4803ea67278004008336e30002b8801218938400240800257029f1c801a4033b80024080022d0412308016,
  0x827abd00054c802c0800a6f3a9d7480060855c6d000248800c08186530000a080126c33d4010e2015e00082232584000e082f7b3000380806c3f2398006608003d10173fc807608009ef03c69080900852dd5000030804e083ef6f00027c80780801d410051e4809e0803c85005fc8806c1058f001000800d13104970801e1934dc00421ca250003e3c9cc400060802593004b3880a02fb4e800726cccb4007e08018070013c8819a040cac0246de0c8802fa0804eaf00cfc4800a024300002008003290097c080460239dc004e080019914b698805008008bf03e7e88010dcf278000e13b07400fa0838d490000a8809c26ed100140030dd0003608211570002d48028081331f000bc4803008000c108003f5079c5d00360801279035c58802c080191502a9b08010029af000420800a49002274802608001df07d0c0804067ecc00006080c91700393c8066080003b080010f0b85d9015c,
  0x80127d0acaa080ea08036cd00dadc804808012af009dbc80440808e7300e7c480600801ca300083c805a6c46000030082b69f0001a0802e0b19e400b608008db0395a880180acb580006080022d8ea51c8054080f9c0042094b1000120801aff0f04cc800a0803d73001cc880e008021a1002588807e969854043c2541240006576a680006083588d0005c480420e80080032080521b008f0c802a0800a39007730800c1429a8010c150d80002008099ad00074080780801073007cd0807e0804bcb011f44807c0dc9bc00243f1c2c00080800599027d6480100800b5107016480080800b030f8a14802a0801d69001880802e1edaac004e080125f4624c8801a34d2dc0012080010f12d070801c305c2800b6080cdd30091cc8010080353b07de8c802001e6040028dafc6400260800d87005b70809c08669804ea08003770097ec805a08003b30073b0806071d870005a,
  0x802e33000724800a080337f00ac98801e0a947c00ce034c100072d93234002e0801d75001d10806808001851325608024274d1800a205d04c00060803167005fd8800601fb8c004c092f7c00260a22b5f0000088004080006d049470808a0256d4001e01ef0000080c34d0006608000ef07970c805251768000060218c4001a0f3bc0004e21f20c00420ebd6002dc0d15d8044a0802b3f002254802e080048b03c648801808000b508002dd040249001a35ea5c0058080529d000d4480140824ddf000434800a08c2057000048803240b1e40030080065502a56c808208001b108003cb010c2101b879bfd000540a8162900000880be080037301c1ac800e08000e50f7270802e0806191011b2c801202e4700006547a4c00540811b670001148066080184301f6b080380800025080003d34e041007c02da3802040801ad5003840804e5ab3ac0006080028d009e88821c,
  0x80572300c64c804208b511d00008880708296c8001e038d9c006e08005a7009c40802a0817a1f000dc480a80263cc00f40800bfb0d6404817a0804ea1030cc0823c080037303e9a8802e084467700012c8002080021d01a49880280801f7b018408800ccd2f00000882895000a2051d3c006a0800a7bceaa6880142ba890004e0802fed00283480360d821800347ff5c0000e50d9ec00d608015650073f880380800b8d02a518801608025130443f4809601d1f001e008000e50667b083600804cf3011f7084020842ad90000b48002081205b003b78801212460c005410dd8c0004080022304d94c8006021d080038130858003c080017574536080487ee8f0000602ac34002208006c51fc3808038080016f093f10803408000f147083880080ad5180004081dd3d000570805c02d8d80060084f4870002a8808208320150001a4806c09fec4004a080c5510094188066,
  0x372ba000620802135117844809a08031ff01f27881c2038364008a080096b005250805a03d9740308082c3470003f482e608009a3064c8080180800d8d00aa70800e2c4e9c0022081374b0002108006200574007e97e558000e39374c0024082d79f0000bc80a88faff4001008001f3c32de4803608008155aa87880980802fc3009b0880240873f1f0000508036080ecf50043fc8082080179f02de4080260801a4d002bc4808205c370004208008f9a2bbd483ce59e150001609dca4001e08015910187988132066bac000e1d40f8002410bda0002808000d3020490803009da100078080c94100048081a008006df00ae40805a27295c002e0ba45001ec0800805ce1408802a51a9a4000e0a47c1f0000088036084584b0000a480520802221001ae8801a0803cdd014c6c803a08224bd00093081c41ec32802740802bbd000840802c0801e4d00ff68800a0800167012504808c,
  0x82ddeb000054801ebc82d800081e4568001e080a2bb0012bc801608003fb925530801a0dcec400220800f31007998803c08011390a9500806808023ad00fbf084660802921000864807408009f500418c801208d6980024221dd0001c08043e7034368804804a028006236c62c000c08014e3001ef4801e080082136eab0803aa0508400aa02b89800120803e33034ae4800a080099b005af08030088d2f900009080660803457011094800c08407cb00039c807e3b9730009808001af0107c0819e030f7c01660815ed10000a88038705208005208000591bed24818eacd99800960805fb300b14c82fe08054d1006c60803c08001330262f8805603451c001c5bdb2c0054284b740038030ddc00a2081177d0002a881481c92780002a590ec001e0964dc100002880a20804ad5029c9c803a082780f0005a08020081cc7b00022080162670cc007e08002a100ceb8800c,
  0x802e570a85648032083df150002608042513fdc01da0811a1d0000f880101e1098016a08091c9001964804607456806440804b1303c760805a080031d00a214801004d1840026080565d0004c08024081ad3b0000f8804e2d133c000a0803cdf057a6880660200ac003001d3040020080d16b0014e4802808001750183fc800608000fb08005e700f00100ae35f184001803b5bc003206d210002e08001c18854ec80185b0efc0018027abc01040806d7b008fe4805a08001df080022d086e79003c08003290111e080480800b118e44d0802e0800709006edc80e40801cf906f24c80182f8a3402a60800e2f003930826a08015c1000e1c802a0800de7254298805403ae60003808004a3058750803c02a148005403a7300078080a9070005e0801e78452c00b204c80001202295c001f208016f9099a1480020800985023c088012081d8e500022480240804a230234148024d33f9c0040,
  0x800373016d5880180800e950025c8803008003d110bcd8806e0800119ae3a6c81b608008710288d080640cd548002a080334102a864803694717800ae0807441001614800e0a6a500034083799f0005b88062089d2c00160800e8f06d698803c0800853040260801a17a7b4001c08004fd5dfb34801e0de4380038028b38004c080b40d0004b0820603b9e40496080071303a6c88032080305b000f7c804631672800120800c730c6cb4801e022e48006c02c8b001280c298001bc084a6ad00008880063a210c002808042190294fc801e51e010001a0800313012584801eca2100003a08003b30131f480145d4a54009a08058030023d0800825d5a0001c08001eb2a8b08800e08295c10005e4808a08007db0c447880d026f98800481042f8009608001cf0201848062080076112f80880de084f9630000dc80042c5b24003c08012bf03897c804e21b1c0001e,
  0x80141b2b786880120277a4001808013c32a4bb48014080178d00401c805e6cfba001b206058c00de080138b0019c081aa30839c0282bbf4780240bf22e80082080069d004cbc806e0b045a900000880100233280012030dd4001e0b992800600804207032358803e080188f00c6d4802805c97c006e13d62000047f1328001a080089f293164800407dc3400680805f65000a0481120559f800066f2cc400186599f400840807f8d009144800608035bf01f4288018081cdc50000a88038081b5e100011880761da15c00422a23e8002c081c771000fd0801008001d31322108030d70c700044b4eb280040081b2a70019388042029874020608059170120f881800800a7f045c08813e114dc4024c0800133369fa4801608003550604c8802a0801e1300110480267cb6b8001c0800577189f008006080139d0afd7c801e08001a3014f588018,
  0x3219c006601c98000140804121002788805a9600dc001c08345f70007748050ac264c001608009f50203a0802601f87c00ba08010c14548a0804ed04674003c4216f40034487b24010e25cde800420800f3118315c8122089a80013606525c004808029ed0450cc80e40800bfb11c66480260f9130000a080051511a50480c8080060d01782484560813f3f0001a0803608004c10fec0c801008009556508d4800608504c500004880802f4458001015c588006806ced8021401d0d000620c5edc00240801e8900075480c4210f5400127a32380050b0eaa8001c080b9f9000d2080200812fa30003e0801c080004f077448802c09b34930000108004096b58002a08007e1024f5480540806d7f0025a4807402029c0082082aa0000208085d500e75c800a0801609004f98803208176e3000344801608000a302362880180232680018,
  0x800d01001cc0841404a0a8002433e0500058080159b09642080360800aed0087fc800c0800685038de4803608001cd0509708036082c0390000e4808430adc4013422b47c022c082422d000144805c0801231002ddc801c76251c00ccaf254c0014428c4400a884731c005e08000fb0483c0803c4afef80030257b9800062063ac00140750dc00040683dc00141072ac001601b0780014064bb000280800ad9078ba08068080015d360bb080a016b8100042033ce40038075814005202b398001401f730007809f7a001000802b5500b5208006080439303f7a4805a01e3600308080086901f270807c08068630019f8838c0800251947840801c0800049080036d0cad29003c618e1000a429c288001008016ed0c1818804408c7e00052080017b09f4d4802c06056c001c30a554006c03c83400e4,
  0x1601d400de08003ad00ac4880100a32480024080177b1a5a10800608c0640032083b7bb0000a0803c026228007202374c011e08da680050080c23f007cd88040082665f0000a8801a0590240052041a9000060362ac0018080260b00c05480320819c81001b10802e0800cfb001b0c805a02df6000a4080755f01b3b88214225ff0021c080a54300b3e88464a1d3b0002a17659c001e08000e3064fa0801e08002d7542c848036080013701301880720800a6f056b34800a8354400020080028308002dd012981001808002875b93108058bd9ae0008a0803029006a2c80140867937000244802208018eb0078608006105d74001803bc340014080e1ad0030a48072080134f0066388016080303705607c802c080139f001c24802e1dc9280014061850000c0800151011908806c08001b7092fe080460806053026b748078080cf5f000834809614764800e00a5dbf1000008809c,
  0x80139d001650809008002870586508006beb81c001484afdc000c04aaec009a0442b000542b8288001808000c5058d28806602c5140062080098f9cab28807e08004eb0293a4800a0801aff01c6f880020800ffd00a60480d0b571cc004a0800cfb06c8008060080621d0257c08048086ab0006c080a4690004e8808e0800fb500300c804a0734680090080011902d0e8800c0801e2f00131084140360080030080c697000da880340800469191a00803808001cf01bc1080b8547260007225509c003e0800dab0035c080ac6c5b080038070a48007c0dbc00006e080481900dce4804207426001c808006fd0049f0804c02aa08003608004e1021054801e026a900036080206500ed9c80a20801ee300096081b8080031d0057d083240800e5d0dc3188082080479900636c80120800025080002b517741005a0800923240c3c811015de04006c08031f700281c80062c1248002a,
  0x5eacc005e0ca4a0005a08001f7080028d02d4150012d8eb680062a6e1ac003c080048b00b45c800a7ea038010e05de7c00380800083919f0c80100833d0f00030c801e080009d080026b03ca5100480801cb5019740800c185a48009c08007db02fdf080c808008210083e0801208383b7000754800a080397d005ad881d00801ecb08b3788366081714f00047c8156027a30000498815800200c9ba8000408046030306c0801808003cbd91730801a0804adb000c4c802e080ba7d001e00804867803000a201af340032ad06c802d0084aeb70000f88022080038f23360480240801837002ebc801e080017b1102e0804208107ab001af48026036050000a0800a3d01155c800202b4f8005e01b56400723f3fd8002c0800ed1002c8080be080011b03a4c483aa08205130014f081260e9f440076079de8000c098d60003c080010708002f504b019005a0801c13000d14800e5f37e80064,
  0x1c114001e10adc8007e0800b1503989c808e08107690022b0806221d064000a44a498002a080365902009480360801f670e7fa8802c27ab20001608029a700111c806c17589c0042080044f0288a8802c499dc0000608337730000bc800a080035f00dce0800e03d88c00162f3d4800087873e80016184aac00680801e6d00bf24803a080011b010cf880060803701003d44806608000f108002651114810012080075506ae0c80de080006b02e4a08068021190005a0803ab70059b480e2263fb8002a0810421000e648026080012525ca3880220809b45001efc8006080c767000e888008080c81d00012880d80804e91036aa8821c03a15006de0803ca70006ac80061e0c68000c080136d000eb0800a0800b03833484802a08005a707ac288038080cc89000508802812ca3800203f6bc8001c08015650115b0802a09e7b40036083f21500015080300877d13000030800c080003b08008c30489d9000e,
  0x80246b063324806e4661780076080d88f000bdc803008003370fd14c8012080004704252880ce08031990008cc802e0803aeb04b0f0809ea2f484000608009a31cb05880120ee63c001008001a304227c801e080048b00385880380f8ee8004e080103f0279ec80846c148c00540c1eac00160802b4f010a4080301079a0001a0803c5b04b784856e5fbfb002d85769a0001c1995d800a2080d60f001944806c0bf874002009110c00a8d9b6c4000a080016705ee48801208014cb34787480606964a400380801d8900625c8058080146b05946c802c025aa4000a119bc80062080006108000a707cb8d001e08006c5100fb88028081ac290009d8802a08004430cc3cc8012080013d0101d08018080099b5b71c0801e0997d8500000c8008080732b01a834802a0cd3a00024080b92f005708813e0918dd700001c800a080375d000df8807805047803263a894c009c0292fc04f8,
  0x80003d130278803c03c1b0002a08030950092c480320803533003ff8800a0800d135ec5e480120800d69024d80805a08015b500fb4c8092d59598002a080511100033480160ac9380024030ea0000e96d9fc0024028cfc014e74f3a001a001b32004980821eab001190802808735470000608050080db8f001880801e0814e1b0000ac806c749bc400100801051007674803c0ab21c00060806b390002b880260802a4f0008e4804e0800d2d0573a0809a08001b7272e7480180bd15c004a08029830108e8801c6d5510002a0874c3f000054808c080004f072124807e08003f1011f388034080038b459a20805a080042d725f4c800c08002ab08004cd00752500421a1a5000e608c0ec017408075d900062c84c67efff00006097795f00000c80380801a87059e54805e1186080002055dfc00220842683000270809608035810374ac801a0bc390000a0802239112b3c8048249b1c000c,
  0x4d980002214db1c000c14b584001a0800d130f7a3080160800581017424804201df4000b02c0aa00024080092b002378800a08000bf3c981c80121ef4200014517978000408003a103c210801ec9e43c023c0800493035b94810c207abc011609e63800fa0801ab10499448062046e8003fc328e28000411838000a8080008b08b0b08002082d6b5000074808e0800751bbd9d0802408012d10025f8803e080018d08001cf05aa85004e04d71000040807e2900b68880368f2f2c002a023e3800025c9fe4001c01d22c000801f894006404ba5c0006024198008c132d90000a08663bf00024c80440384940246291fb8041e8bdb140002080570501731880220802a6d01878c8030100008b26bd0480264b4948009a0807ba900224480420808b57007260800c0801feb007c088116080116f01d024817208000f1013c688048,
  0x8198eb000128800a060c2400300800137430b0c807208006cdd071008018997e3000246c85f800560801a7b004204803c0800c2f003b7480163a255800502471080010080d73f000b88800c080001f1b04e0800c019e78006604e7a4004e080183b04f260805c01cfd802800850380068d8c338002408012af035210801c0800407009e28801e0800e092379fc8440175f34007208473f9000038801c08012710150008006a1d1ec00ae04b288026a080180702edc4802a080003b03fbd0804209381a300000c80020801c3d00cd78801e1a46040018080586d00cbcc808250d9780018022c380002a8c35c002a523f30002808005e701aee08014291428001208001390272cc8090040874002e0801a890016f880540553b0005a059f1c0044080032912cca481480804a8f010464843a0800af111a61080ca08009ef00168c81ca156bc80024,
  0x80233306f79880b645a904000c080268f02179c80047c21a400b0080355100148480602c383c005a08cbf470000288016080023900ebd4807e08002690f2550800203b86c0052497aa800420da9ac00fc080bef90003fc82667a0d2004cc080429d002e9880e40800e4b72ba00803021bca00038232bd0003c08000e319ad388010080041b003d68802008076210001e8801248506c0046039648002c0800e712a9650800619ab0400180800527110e24801801de6c00b801f6d400b02c2d6c00060fedc80004080058fa9e000805c08033d303ccf8803a08013f303fe4c800c08002410173f4803e0449c0002408005090814d880220a3d0c100000c801a02f780001e4282b400b4080f87b001bac803c08001f70085b4801604369800e003198807d408004e10bd31080d8581960005801f710004208195850001bc800e054e90003c,
  0x807e43002494810c080095f2f126480c0080ac8b00066c80207058ec0042080069d00a37080960833b9b0002e484863b820800c4b8cd7000d2044094001808004ebaecfe4803e080009d093bc080b4080495502c218801865129800c60838b400c4080006b48eab4800228cfd0001e08004432f6a348064da84dc0062062648004608018e50194ac800e4f95e0007637cecc000c0804f1902748c8042dde248012e080052f003ee4801e0801e49002800804608001cf080038b00e6dd0054083fe9b000114802408003fd1c9ecc803208029e30ceae080480822d1b000710804c07b5b8002c7c57a0000c08052970004e88414080003d08e7e0801608000957e039c801e061e18012208088210057bc81e40805855000d4480c24e651801180a25280024080007f08001a30473710006080003d0c7fec802c0804bb3002c44807c08055b102226c80140802f7500f0948022080089b489d08804e0c105c005a,
  0x80bb2d005848800c080f787000220801602007c0008028ad4001c3abe340036080078b03b04080960347ac003008015430952bc8006085b50d00004880aa0801b2500163480840800fef003c64800a126768001e6347dc001e08009250558c0803608196b10000e480321833b000d802b0c0013e124f7c00d8054e2c00820261f000e4db91c8006c5424f0009e080569b0013cc806408020ff005db4802c0801c8d0014ec801c0800ed10016448030080277300374480ae026460019a5f308c034683dba0000c4aee48009808002e30650c8804c474000012c08662800f0080009d08000c706fc49000205f24c002a08957000180800a31003440800601ad1c004212c5f0008409c03800280638880026080044f67a3a480ac4d1b940006080006b239868808c356870000a059b5c001808005952b2f9c8050,
  0x119dd00028022620004421aaf80010080023308003a101cb79000c12d0e000625dda84002e45f6c0001a024a04003c08000b508000c5068435000a080120d002580802a5b64c40044080238f065f54803c029be40028029ff40080080b9a10015ac8018b4979c00460586e000a80beb9000c6080896300114c816a080e869003250831028cb9001760809c2b00a8048042063220005e039654031843aa6c0066dc3b180030080170f00c4688030080157f062ad8800e08003970389a4801208006ad2c08a880163c3a2c00201fa54c00060860e9300005080781a02c000120807ced0003048016070710000808003e51004e0806008009711d426080180802653003bf08022021a14000cbbdc3400a40800dab7aa58480a608239ef00018080fe08bbff700001c81d804cd4c01b259acb002a64051c400c008012b3001d3c80f6,
  0x8000e308000fb03f25100120cb8340042072d7800240811a00054dba7c8001e4fa3240004080664d00e9dc802c080552b000cf4808e0803ec3022c8080b40800617a8ab18800608000c1b133fc8030a7be24004a041e28011808001a57ab75880920801c4f0598cc8096481f7801ea0ab4bc000208000c506cac08174253ee804ec08004e104dc00808414e8c800060d31bc00340803a4b001344806023a7a400242ca774001a4f3c88001608064db0022bc8080080082100268480044d46cc0024080392300558c805a04d058001208005a7008d6c800c0800233b77104800209348b1000038804c0800065046ec080b4080421900b598801808000170fbb68806608006fb35184c80068c9970001808009a37233608062086a4c900005c804e08001bb04c0408046081c4930001a480f8d9729c028e1a298803f403c9c000f801b3b0017208011690037ec803e,
  0x81bfd1001dd08026080266f093e84801c08006ad03b9ac802066c58c005864a2bc003002f19c00543e5f14009e0804e5f0147f880ae0ca0a730000048024081b7ed00015480640808e73000564801e080112d0b40f080143ad2e800340800151944640804202e1dc00b601af900082b7087c003608377270002a080300a518000303ec2e0004a2af08c001c08094a5001ee480c0084d92300006c805409fc0c00c80bb8c07000004810608003a107e45085e8080a88f0048c081aa08003d70acadc80680800f950189c480104ad2040002097d380030094018004604200c001a080025700d618801c0800a9700af20801e1a97cc0014066d84001208006a147fb58802a08021dd000a04801609f154f000018807457c3d0000a0482c4008006482c002802220c000eaecfb00142096c6a300000c826aa5a9680014081849f0001108030,
  0xa902030000088046851ff4000c080729500021c806e0801567005668802808015110073c8808443c710057e02dcdc01d8a7207400e06c5564000a0802467000cf08024330978002006db08005208007570d377c80060895221000078802a13acc400840826d8f00009c802608046cf000fd0801608006470687248018a4fdb40050077774003452577400480ae99c00ce274780000a01f56c003eb210b0008a080154901c9f480600800b478b9b94810e081053d00040081c80800ce500e6f080460802fab000a8c85ea0807a15009730809008144950015b0802a08006d9080083f0025e500160b655000060b904c001e080007104cb48801e08000b31cdbd4803214b2c800600801ff30300c88004081db3d00114080420359dc003c08016d31a1f3c803c031944007e08000c508005c9025cb1004e08005cf17673c801808000ef080015b16dd25000603b5c800180814707000138800c,
  0x1d3d00020081d06b00031080ac06f738005013680800102a7a88000208057c500201480067bbc480006185cbc001e0cafc0001c24f07800420868e0d000054800c7561ec00e60801091003b608052080472f03c2ac8056080013945719080340809f2f0003488014080052f02abc080281684b0003008005cb00279080380f2a2000040a52b800420800e591b773480380800119080011b0150a50064080030508008cb005515002c08185d100013480060801d7500093880120801fd3000a9487ae08004070f664880080758f80006080005304ef9480606a8f1c000616e3b0008202531400267447c0002e08006fd023a548006031998000c0818e8300054080c0cf2f400062134e04002a0e18f8002e080ca75000b7c806e08021e5000730808a7b8fd400f48fea4c001a0808c81001340800a08007ed0037a4801e4764f00002080154110c46c8012,
  0x8024c500275c80ac083ccf70000fc813a822d18002e08015c5001c44800e096ab8700001080180802a1300cd60801c1a0fb80050080042d08005570057f90342b9bd8400ae13b448003634f4b400300812cd900017c80580806f7900cccc801e08181510006f0805408014e3003d98801a2adccc006a58338002248b6e58018c03542000e2080232709b40c80e40810edd00018c80620f50f0000c080091d00d628801c08000e90d54808068020f50001c01c7e8005c080006d3680c080420800199027a4c801c0805395004dac80020807f4b00b900801624e25c0060082cec700006c808608019b100c5d880100800cfb1fd5f880360801e0100144c801e080b54b000fc0801e082b0cd00009c800c8bf4f4006815db0400044799ac001206bdf0001e28c3140080081e73100154c81300800101080044901db75006c10136406300806ac02a2042058002e64e8640006,
  0x8005db0035bc810c080f53500207c8138080a8050085ec805008002c501a924812608002410b6bd08052080040f238c14805c1b7a6c003c886394005a04fa98001c02823000cc0842ceb0000d8800e08022a301ed24802a10ecf8001c08002cf087330801e084406f0003b4803c05f844010a18ee1800fa08005bf08006a300270d018008000a304d6dc814c0802b9900508c837c07cb24003c9d587c006e0800dfd1eca7080101024b001d62a730c002a080c72d00019080040800251102ee8808a080051700507c80142e66cc0010080b45b001ac4800e09c8fa1000010805a28ab1c001c57d88400200801aab003dac802a080c623000290801c03a668007e0800d812cdccc80566ca210000684cac400960800b1b07fbe8800c080008301f820800a0800b7b03eb14803ea27870004c0800fef01f6f881b603047401e00808a4f00552c80d802370c001a09a588002a,
  0x1da3a8008050c3980034080ca250007808090080771b0002a0809c08268eb0007f8806e084f66100008c808208d2e8000c0801997006e70805c0916a8001e0adb3c003008005e73814fc805a5bb5d800460801241123cb480b608018b3010a30801c0801a93005ef8809643947c007e044b5001040807ebb0013e8847e0800959012d1480b608854470000a08040082eaff000ae08042031d94004e0807d9f011640802a59f57400b66000002a010a2c05a0807eb900468480585b7c64003e08051cb0030e0800a083e50f00060c8056080422f0025a080360801ee3010d44805266ba30002408000a70270d88044080093503c8808072236e84004202ace800340800bc30cbbb0802008003f10065f08136080279b00180c8128559cc400600808995000c7481200800527018b4480a85daf8400180800e5d02464c80a609e0e803601ec79800181aed28011c080029530874080de,
  0x719d800109779e80038665b8800b85e3ae80024048ae0002c15f0f8005208003d108008bd003cb5000c09151d700002480660b3400004208001b700b0f48084435aec011408006bb003a1480c005b7ac00080800cb307b044805e080009508005fb03c6010014080118d236be8801c080007f048120833608002ef7f98b4827e080184d0138f88030080aa4700015880344218f000140800d03002b48800a0802b69009204807a08000fb1065408042080076d0025b4802e082c933000060801406a0e8001cb0bb00019a080224b05d43c8078751e340048850fb400123233980084046ca00058080033d1f25d080fc08002e360ad58804403dd30000608004070076c4802408005ad372754802e01eb400018080755f00111080300800443300ab0806208019a90044d48016080051ba3b6c08020080364d000f80829a120fac01ea8bfe4802be02519400623016280028,
  0x845337000348801806e538003c080003b08000490932a10006080230b0029f4804a08001190446c0803c080015d071c388042080351705dfac80040800aa90a55ac805009505402a60806779018fd0810008007d3688110817605fa1c00420d736000e80801ec50c30f08008080a301002680805e0807bb30091448168097c789000024800808003b31030c4805401a2240042082719f00048880343a7f1000420e0ea4002a080101f045948800c080a58b005160804808006a109b850801e0800683008d9c80b40f0cb4013e08b4d000063851dc0002c085a00016080737f0064bc804408096e5000244807808001b1031cf480de03794002820801f7b00638c801c0801381001ac480960800fd900ce58807e077a3c02301d389400cc0d3d0c018c08923c003c4ce76400eac350800058080042d004830804403d5580004080016f074c40800c0f7338003608146b7000264804a,
  0x8ab24006403195c005a0526200030080062b036e408006026f7c006e0806989000ab8802808000ef0292f881d408006b9012ea0805008003d1044240812408c568049a080fda900055c803008032ad010004802820eaf400260947871000038800640d25400f408006fd00570c806636e86801ac54d75000062dc7040010080033d0052bc802c0c175400040810a8300015c80ae048e58002008008336755d8804c2e275000de338a5400022020d000f63404a40090080034702923c80220ac0e0000e02f8e4002408033ad04526c80100801981008fc4806e08000c5ab4400807608016970039fc80440278bc012423aad4010208000f10288c08156a80e04021c080a8d700027c81f49b6ddc000c04f88c00060b68f0021a080007f22df34807a0ffc08001c0803d4300327080740807dcb00f3b8801808026f509861880e8,
  0x8012230506a080600271e00014340258003a03939c00d80801fbb006d8c80180802c2300294c80b013acd4031c03cf6c010a08004cf1cac7880641495b0041008000b50262f080160a2e1c001a45aaf00006080281f0bb514807808008bd00211c802e14368800e0535d78001ca876200042080392500252c802401aeec00183c1c14000c08001f301ec6c802038f1ac000a034c68003066460800680a5c201000008801c0800e2f0010b080480d9500000e0808aa30002ec802a04dad000720e189c001c0b73240002a9a450063c1c2a2800520800d213183cc80980807d0900022480280829a530001bc800e08044f9000ae8800408000df080014b063031000208001c102e2ec80280804f6d0026648036096810002c0898a11000038805804972800260821ae50013cc801e0801f01000c208016080f1fd000744802c0d08ac0060,
  0x861e0000c7b9e68008e3ecfdc0024082a68300009c806e0802eb1003568805e63393c0074080b8cd002cd4802a0640f0000a08198e9001dc4803c038acc0026080fc41001f8880042d5070009c0800bc301306880020892a7900008c8282080ef0001610fcbc00180882b4003208000ef954550800a07230c002a6867a801400801a11013ad880360810187003554800a080035900982880140a3d60008803d1d004c2266a3c00180807105004b5480962288d000240813eef0001f88014080b400018349f3000ba1f06540130148dac02060803ebd002710801808007d304d2008040080d37500018080320803d330059cc804808008711618f4800c0800529006fac800a08081c700336080060dd2a4002c0b1d5400c408014331a7024802c080fd510003948052531f1800080992d8000c08000a70483b0803c368d38007c,
  0xb97e88009c4bb4c00024080004707c128801829b128004e080476f000b3480309848c4001415f5a4001c08193df001524801e0c2d90003e3bb67c00302b2a940078437d74001e0276e800d82e71f8034814f76805b00803d0d05c238800202126c00283a305c0030b27ab40020080277f0c424c8010085374f00014480420f4d70002c08071d101875880102a8fe800420800409347a2480480802263007fa4804208000c70281a0804208035a100462c8054093f3c700000c8020080698300a924801e261718002808005a71a56088026271cb4000c08083d50035fc80b813640400740837a950000dc80400800283080051701074d002c085dd2b000194806aa76d00018e08002ef00649c8058086c26b00003c8086080314b00d2e8809608046d300300483acb8cd940218080b6590051f480300852e9d00002c80240801c8d00169c802e08334b10000f08008,
  0x8016551102e880280801b4f1083d880fe4fcf0c000a0c08e800e0080161500e4f880a608003596fab3c810808016db1973c4801a080189b009778801808001910256888046082cfc30006fc809808013ff007cf48006d4ea90001201ecf4007208036e90148188034083856900006080d21baa04004e5198a0024c37efd80090067d58016e01ca34003258eff80078082362d00129881c20806aa30002e4806c08009430fe06c80a20494f800f4021f90002c0801faf045388809a1b05dc007454d7a40052080002f196e78806e0285dc005217deb8001a17e714003c0801a21009044805a112c5800226190ec000c0804bd900228c805a08036ad002ad880720804d5900794480c20801ad500868081c0080055127ab008398080092504ebb0814208002f90fa85480080800bcf00242c806c08023350108d4805442b97400700801a930034a4801e29f0a00054,
  0x80022d01f650804a0801b6b02c8248004080a6ff001f4480240802141135a8c803883297c002208004eb10d298803eabff04005a9dbea8003601eafc00820894d80030356b080078080033d03f6a880140920653000020800629207c019001a91c002408009f700bb7486c6b6466000240f3df8005608030d100049c80301ab9e4001e341c90005a1dd0ec00be080046905fd6080a22247b4006c0d4d84002008010a50033f480362d1fa800060800fb501ccdc803a0800fe92055d8806e080595d0023ec8040080c4b7001bb4802a08050e30005b8800eb3c47c00820800c41003dc880500f5d880024099108900002080240806d0d0007a880280803ff1002058810e0801583015234802c02447c0010080552b00300c804a06c9e0010008000130ca9e081ca0801ebb001bc482dc0801d1b021df4803a0cf7e0000c08000fb0f8598803c0801979002a30802c,
  0xbabeb000621ccc1c004008011470026048014080b8210013b4801251fee0005855c8f0023a0808d4100218480b60800515006730817808000df0157e0807e03bd24000e0800a57013c888018329698002a0801ab91cb97c803c0cd4a4003a01e4c800d20825bdf0001d48038be0e94007c071c1c01ce080b1790018f082580803eff0004808056080015d01db3c80348067fc00240800f312a92c48032080f40d000940805a08175f90000ac8036080867d004460800a08068bd00084c801208009070611e88008080e41700108880640800a7b319ef0809808002570b342080b2080341b01d5bc800e08110870003a0802e2ca21c0002080164506338080122afd7c005208000a758e378808c0f802000ea08000f108001f3041c9d03ba080ed550004b882a008001f791f4d8815403a6b0003c0800449006e2880360396e400062e518000f06622e0003e080a35100043c806053c894006a,
  0x277c3400281a1774005408000650c6b1c804ec67608001a080dfc300023c801011fff4001a2e4d7000480800cf7617c00803a13a484001e2db1300012078c0c001832910c005608356710000b08060b3513000ea080274d00f75480400804e17019ddc80060b493000980800af300be00800408ca4800381406680058089d48001a085291b00002c814a0c781000460440f40006058ae8000c0800eef2098e080a804623000e602993c0040080259305666480d808016a9166b24823a2932e0008694a83c00b809cd3a700000c81e2136be00030029300001609252f700003c800209d34f7000010806a13a67c0042084944d00004880060800d210aadfc806230f028041e21af140044080a3fd003bec801e2bd1f8000402d7e00062080018d0800397008fa5001009b4fc900000c8066227c7000c0,
  0x80ea7d001414800c158a1400241870dc00c0080c7bd0054c4800a08006f10055c8806c08045f5000630803c2d61380020080005908a4a8805e0800cf70015e48054080b9b7000c84801835e97400504b4d5400420814b7b002aa0802808c6461000030802c0811f7d001138813c0808edb000cc082b81b699003421069ec01bc0800c770285cc8006022ab800de2015340012080f7a5003528801a19a41c0024080151f000d34804003fccc009c08007bb001eb4803204fab00018080038f0519e080180737f0009c08002f913560880303b54d800941dfd30000208005cf00a024800c0bbad400420804223022970803cab8df800160805d65001a34804e080003b39d7d0806808003f107430081621f567c05e8080b07d004b8c809a080025903d30880363d6b6c00540802e9d012edc800c0801a6b0a18bc804e08042070006f08012080028329ecbc804801ad3c0008,
  0x800b8d15419080340805419023ec8802a0806b2d00090c801208021c70c4ad0802455e52800b608007c300233c81b00805989004f6c831801da64000694d86000040806943009408805008009f742cdd880189089d8009c0811c9b001030802e080003b08000710ad37d0026a71fc8007008003b30116e8807208021e9023acc804408001a301961c802a0801ca5001f48804608028db024da48164080279b00ad0c815c0800269a7d6348018a4af940012080089b4853c88028194808006c08001fd00e2808024081b79f000198806eb63bc4001c217d640024082089d000204801405e5ac002811c85c003c0800869002b74836c080016703bf1c819a03d8a00042082238b00008c80b80800c91005c7c8054080153d07af348078080532302346c80740801bf7000de4808805ebb4012c080d0c10002948086bbc2f8005e2ecd64000602f790006208017b9001f3c804ea1bb700054082989d0004a88006,
  0xb579b000460800a21050a848026080033d04ec88801c081f3cf001860826a08011391f2234815612c960007a0801625001f9c801e0b3890000a080005312d23c8014039c440030543d64001c568854005c01cafc00400800af14b8d6c814002707c00ee080269b06e44883500800cb91381e880346cf5400020080155f0d89808042023a64003c08033a102132c800c03ab44006008016f900962c8010080e54b0003e480240813fcd000a14803c2ed0c400121034b8000606c5f4005a10db6800440800da30010a080ba07859c00a6138ea0015e0ff4ac009c4624540174294bfc004c084b2a10002048018080047f09474c80300801b590d049480540801f0f1152b4802608fa88001e08058030041d48034105a8c0050b9b47401680801615003044802802b98c01e66ec14801862ea34c000e08018a70017908060,
  0x77a660003201a80c00060f88d000061989440004023004001a08072b3006388800a043404004a05df40000608249fb0003ac803c080017f0800293033f7d002201c5d8001e02e4ac0054051594004820f88c00120803c0d000420805a080025f00867c800e6f9a90003ab976fc002c080348100acf4804e08000e501a908803038de48000c0804643006a30804208150a3002b6c80520801369047a188354080006517af60806c0d270800320524540036080374f004ac880f008011a501cf8880f4089490900009082540514e800460725f400120800ae500aea88006080671f0068dc800ec149300058435e4000980808ab5001330801e0813195000134801c080057700396c802c2601bc003c08819d100002c802e08015bb0ee2f08080080d48d000130800c0800f5900bf1880a217379400300824cd700044c804626fd18009008078a1018138808c,
  0xa23e4003e0801c3d0008c881da2d17cc000a080007108001a50f67b1000e03167c009408000970317048096ce4960003c0803e0504cc98805c08020e701ce7081188b6ec0000623a9b4003e0804945003778804008003f500d6c8800e05e954007e1779e00054080024108006b9006b39000a08391f100048c80189e0a3c002a0801ba70028e080780802717000f3080b06b6b10029254ab9c01100525bc009008006d9004b1c824419794c001208000498388008042080147500faec80d408078fb0035d48030165b9c009c06dd9c00fa0800283006ca8804e0883f8d000084803e28d8d0001c7a1378007413f67000220bac6c005c080076118f9bc802ed07f2800503cc698000a08023d50017ac802001ff1c001c080003508005cf0470f5006608001f7226bc0806208647ab00015480ee115b6000140800371b26ef8875c08002c50061c0800669dccc000a,
  0x80022d080033b020289006c13a21001d8080013358962080e00815eb70003a0801c098ec800127961ac004e15b98800560864c870001b4802808039dd02544c804203cf780030083e6990004c880a208009491bc114801408001bb1981c480120852e800ac08006a315d9208062080085106d77480ea08909b50000b880fc096a7000c602c99c02e2080017f029900829808217750000908006080491f0094d4800e08001f3d0014880040352e000960801f01040cec806861307c004c0800071135e7c8006025b000032080723b0009dc80220800161440b08801a026774004c080033509df448026250340004208006fb09b2dc80a803be9c0058081ef890005dc802a0d1f28000c27e7300042096dd4013412cd4c002e080040701f36880ce24901401540800b5d0b8e0c804a0800623033dd08030080685d008870826248422401ca080052709ecc8801c08042550039c08036,
  0x5f661c006e0800595003e0880180233180012a96b140016080007f08000b51eaf990006057f6c0032065518005276e99c00480cac44002c06e02400dc0284f400ec05d82400120d5b980706080e767003804822a080083f013a188010acc6c8001408a30850000508052066144003c080026b00b22c80022664d000122ea6a40042061a3800040800685011700801a3632bc001608154f10001e0800c13dd18001407496000280800fad01221080501d42b000ac0800e6b008e68800e080095500f6dc8046080038b024ff0800e08002f55a8fe48006032638002204d334000608037ab00b3588042080241902523c800e899bb80018080fe410027b880420371ec01060804115016d288080d91f78007288ff6402d01d3b0400fa08712000e608068090002cc815a02c82000543c75d80008,
  0x800d011aee50804230fbbc00420a58377000008816c13269000a202cc0404f801c314009c080260f016e0c802c081b14f0003bc804269d918000c0800905028550805e49b0b400060801181003a988044080033d4819408046435174004a080dc31000f208048b120f0000a8c12c400380801d7106b33c80280800737022254803e02ee40002a86c0bc0126082fa9d0003a0802a08020b112fb9c80762db2e000560800dcd01027480060c96580004080302300a26080860825d3f000b9c80420803ff1007af08022b8d6f400900800557216384802008009e300b92c8060080021d00cc4c8028080083320b4948050080009d837e4480a2080c6b3000658802e0810dd10006fc8036080293f04d13083303cf570039cb609e801ac0800d85002bc0803a08052130045848036080051500bfa0807a9214fc006c21155c003c080128f37e46c8016086aaf300021080e0080cc1d007eb08016,
  0x802a8b001578800603f534005c08000c5080014b4712bd002e08006df3f2aa8829607b23c045a138ca8002c3cd540000a0800bc3001a34804a0805789000428801c080a91b0027608026080017f08005d500f8ed00f6ab98d80024279b6001020800293012e24805e080003508000e5ac662100300ee5c0000c08104450001c8802408003a1086d60801a1e6944001018000170a8cb4802c74456c009081eec4002a0800119ddcd4081c0145ec0038a08001a537efb4806806488c00fa0802cdb027c48818008006d9281448805c36b650001e1126e400280cbf7c00240808b210009248014080832d00aa3c800a08023f3000d208002080f35b002264802a08000df08001af01bf69003603b8fc002e08001336aea8080800801c45003680800c024ea8000a3e16b400141979d40054da890c00180f664c00f60b0098004c038250003c080ae8b00a7888036080303b00fbc4800e,
  0x541a4045c0ab33c033c0800445c8d0b4800809ef941000014801808007ed00e924800a01de50002408007bb2eba08806c0f705000020800c251cb664803008002bd89ad24802208001c115f558808018477800de0cbec2d000004801e081b5290000d08030241fd000900df7b0010c2c6b080002b482ac006c0319f4004c08020690ef3f4800c080008908000e305f33500020508780076080352d06543c800201e098001c3986400030160b60000c0800e8f1aefc880320800241073514803608286030005188288080037701a58881023672d401e40c3fe4028a03d2b8002e081dc9b00021c801e1279b0001209348c000c080021d007e54801259e5300048080014b08001b700ac8100260802fdb01c5bc803609ce98000c080047f0037d0807cbbe048000e0c1b7b3000004803c08005ad01abfc80060800bcb047e5880d609b5bc00240801a1101293c8006,
  0x8083ff00d28c801211dec8005a408cac0018080138b009a8480120206c000a20830d7f000094805a09c698002a09b7c4005401cdd400060805917000940802408852c10000288004080624b008f108012080b40d004b0c801a0a2b18700000880340800d2b0069f0801e08009a9298f748080cd951c021c2735240144da656c06600bca1c00180806c1900187c800a1f82d000062941740006080353301a658803008007d32a8f888042080049d105bf48074027f74000a080091d08d6a8801408003fd00e65080160801bbf0065948002080913300a720809a08017a5027504801e080c77f008970801e17472c00381484fc00100e8ecc00140800d3d5659b48016080570b029a30805a026a2400300c15fc000203764800a808173d50012e8801608002f9c1575c807e080004f0f3240800c57ae180116970de400ac8d165c004a0481f0005e,
  0x8003b308003e50063e100c4080004306ac9880bc42f3a00070080021d017700807a0c9bec001c34fecc000e083edd9000068800a0800d6907b60c801a19ad7000340928680020080247901596880460800373011154800e0804799019de08006080943f0053cc80540d714c004605e2600336b55c840198061d1c01ce0233e8000e7c3a9c006008cbd610000148004031df4001808006170035c48132080028701cf50802c0f8788002408002ef0302b080181dc6600066a8a00c00302ab75c000c05cef4002a080006d680d6880e4080022d1db00080400802e9d076f80802c081c931000b98801e080064d0035cc801008b7b2f00002480180802dd301992c804a16adf8000a08bd7c00f80801d9f02245c80ca08040df00bb508318080341b025d4080d208053fb0035f4808008041bd00afac80940801511006e64803608039a1000a68803608015cd0011dc800ed8e980008a,
  0x818bcb0000ec807c01d094000808014450011e4800c184f04001e080155f029a9880580fe358005c080005902ff00804c2337d80018080042d0267a8805c905780012a080af43000eac80085c209c07d408ea1400880abb1c004888c65c0044311dac001c0803d2d01a544801a05d920001c0800577060828801a08153d100286c80702aa56c000e1e4348001008125b900034880aa72c9140036bfb538001207f84c005208c175d00003080080cebc00010604560001a039ee4001e080b15b0012b0807209328d100001c808e37e150000e080fc9b00446c8042783bb0007c55cdb8006240ba0c001e132c3800d00804a0f001608818803b31802b0080a649001158800c080032b004d1082a808003d7148220808a08015bb01de0c803408278a5000abc801e0800a49050d7880121c7d84001408016c30021ac819e,
  0x8028bd00128c804c080009d08003130e5e8500140800f9506fb6c800a081180d0017e8800225301c0096080521500450880d80878643000068813c0800fb5015d5082e808002e306864081ec0802ec30072d88012027cb400840837c43000384804a0941299000038802e1315140018080002508000830ad8ed001e080683f000660803806ec30004e50c8fc002a080047f0b1580803c08010a30239d8800408002bd0120008014025ca8003a080d20d0069248048080354100dcd480f80814021000454801208012b902a1c080a808363d1000070801e0801c2b09adec80240816b950005bc803c0811ef30016348028026184026608193db00033884a8080085104e7c8800208021b30029e4800a0803ebf002190801e09c6cc00d80885c1f0000848006084e631000198807e081d11d00029480080a0f6c0022071ec8002a0805297038ab4800608014b1029298809080c6580044080d3930005608060085de230001a080cca3aaf8002a0809725002ccc8018,
  0x5128b0018680475c01e6027558002a080325d07326c820c0800a7506c4ac803652f8e00072080033d01650480120816a1500020880a80802fdd000d78802a080028d0444448102080099b018ef0802e514be400180cd0a4007a06e2d000640809da9002418817c08002870aefb081ec83622800a6080179b015c5480180801fe710490480120806ef30054d8802cd3b7a000180808f59004bb0804c0800ed50079988102168b3400604105a400e6084a9c3000088808201ee940092080450500506083a00853017000060801a08288d3000214801e080657100b1508052081680d0001a4802a0800a1f84bbf88066080125301fb2480427b6498002c06037000100800089080017b0825f1002a080045500b994800208017950185088012077764003c080002f080018d4cc77500d008697c300003c812c1720140018122fc400a4084085b0000d480c005d2b4005e0801a35007ef0808001aed0002a,
  0x8127fd002d18800608089c300c24c80140821e29000104800408045ad000da4807e080001d0800059b31961008a3d09740060d91c7c0036080082301236080189aa3700084081fd4b0005b8801a0802e1f0052948076072be800fc08047bf000ff0807a064a2c003c0828dc003016d5640028173e14003ca1b5e40026269bf0002a0846d400040800b51084dec80062ebdc800a808043a5007248814c08003f50c6f2083ba0439fc00240805c4b000974803c01a4640046080092f01de20801e8e586400180afc5c00540744cc00680caefb700000480ca0825949000a9880565e4cb40052569aa80002080071f0e698c815c0802da1019ed4803a0800d2102d5288036080bcd1000e94801e8986800042255594006c0800c730cff548084080003505a12c80e61b8e100054081568b0009c8800a0b655c006e083a1d500030880400800a7f00a5a88054,
  0x25416c01e28cd02801ec08035a101bdd080220a2067b00000c802a08002090225d8803c0800f473eefe0804e0800083072c0c80b416f89c0038085ef27000044801013e444001e08028d500e0108026085e6bb00010c802a08000c506563080360cab4c0054022f04009a08004c100f2288066080019902fe7480624b8a3801060805435024474808c080042d05d5148220080034708005f3007855001e024a08006e0281e4000608135f5002090808a05cf8400ee0d872000cc080a45700835881c80fa4880032080061f00a9c480164c4dd8001a080143b18cecc800c0800acf0021348052660f48003e1e5264002e045f6000140819927001658808a0802ce3003464806450be84006e87124000b4080013d43f588809c08007db002e60801c0802eeb0326888014435f4003c6080107b574ec4820404c934013e01a9b0005808342d1000780801808002dd15bbb0803c,
  0xa67a780050080062b18c4a8801e08006112897bc807208116b9000448802a8132fc000408760090000e4808c55180c003409414c003039cb940002268ce80018080025107f528801008007c30bc688803e080019100bbfc804e080042d1053b0802208006f729accc800e080c6650065b0803494bee80026259dd4005a903268004830c398003008cf8710000688096240dac003cc21d4c00d808010af00146c81c0873fb4000208076b50059808042080020b0076ac801e0670c00078cc1ff000780805c6f0071208096080253d042af4803ca52594002a081ef800640800e5908be60800c08003471adbb880bc080bd59006ad0801c08018b301c36880482957b8001408012231d24e0826a0803707080a348180084cb650002a4806408001af8ea40c81080801ead09a9748098288cdc00044daa140060080262908802c803e08005f305b580800a080035b00f51c8030,
  0x86b68001a137a5c000a080044361faa08018080161b07d67080366b4b04001220d9600054038c58003608001b702f5ec8002314f98008e40dc7c00d808007cf02b11c803c3f632404760812d870000c8833c0854e6f000160820443617800c4032cd00008082e8000360804801000ed4801c0800595002814803608006d90d0ef08074114068000a080276d003ffc80200804a0f000d4c802a0893e0002408066f500ea3880160800e2715816c802401e9e4000c17118c00120800ceb010b78802c7e6070004c0800b7b456cd8802c0369a0001603b52c0012080010d08003d7038cd100425457fc002a032c58006e08042050049fc808e08003f5043680805a02039400060800257063540810a0800b89008734801c0809bbd00018c802a22a520032a03477c0018080460100d3748444626a9c00082a6cec000c2e034c003a,
  0x800515546514800a078168002a08008bf033714806e0801e0701b0e8801c3aef30003c080033d010428801404f5b0002209675c00c801f684043e026020001c0806a3d0029588018172cc800120801e4d1aa75c8084080308501536c80c8b5fe4c01140b405c016c03114c00080800dc904c414800a080001d080013d1a4d9900180b7078001408009a9009e00806a0832bb700012c80540807a2300696c807ebf1648019e08013813797c4802c042764005e4f8a3800080805cbd010d388012080230911be8c804c08022090007ec80ec08049b5020a4483e20800a990603908134080254f000658801208005110059ec819e03740800ae0fc02c005e0805fb30003f08012ad7b7c004e180000b200eb0809c053cb8000e20d47c0022080c7730006d8800808001c1a8bfd88036093cbf7000034803c0817edb00092c80181fc13c0016064fc80012282e4c001e,
  0x800a61017f4c8272080022d011c0881f208004a30074b4808208003e5079e90801e08048e50077648050121abc00ba08037450022c081c80820e79000770801c08009c702dfa880620800ddb00238c80d2100001f7fab7081800950fd3000010803605d524003408000b3d20b7c804813f8b400129f16680008088e7cf0000388034052e90001206684c00180800d2b003b94805a08146b9002ad8805c6824b0005e080281301e624807e0801843076ab880084810b80046029d0c001208011d1007698808c08001b7080023901f5410034080268100ab48801a0801ba70029b484500516ac017a047ef001f208025970218748072398b8800160800b23529764806008e9f3300003c801e7a47200012054bc400d419724c000408012310dadb48014729de40010080009d043a1c806842f3a4002202967000180ad640000c1f91e800080830b8f0000f880100800ffd0043c880b6,
  0x800515323bb080a4080429d000c9881c608069470008648038080e98f00347c801008a974700003c80a208000ef15ab48803c08015f7005970802408004eb358368802c0802b2702705080960801669000c7c803c080068370713480064ffb4001ba08003e50f03fc820a0af0f8000608059e9003414804a080992900e578800c0800061232100800608008cb002fbc80480804f2d00068c8016482b6800ba7843bc006817567c001c662454005a0800fb5079c08803208060cd00064480a20698e0011e6e76fc0206082065900012882640800065207b5080345f2e4800380249f80070080009502d708800219a98400161525f8001e0388a400c6080340f0784e080500855dcb00020080c60ae48400de08005bf03611880a60802db3001dac80480800cb500740480540800c6d45960c805408003d708bb6c800208019a9040df8803408000bf02e02080800ce0e000841d7128003406771000ea,
  0xda90100398080014b05af808094080ac5b0003a88006038a3c0078cd421400861b9d9000a0041bb0006e03bda401de0800f4f002e68806e0653ec007c052f14015808003370049548034080006502646c8054b971ec001a68fab0001e080028300a0b48030080bb2700016480723a783000a60801e07094e0c800608025b10386e8806c287100003e0b331400f408007270ffd8c8110080436900292c81b008071c00de7f73e001d4080152b007bc880240f18700046080485b000c24806e080078d023308806408c1c0000c0800049168f78803c,
]

theorem S0 : RSFrame.seg 52999934000000 52999934997340 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000401115411140011541500004154510554515041154514515514154504141454515454554514145500404514544515514555514515505105545555541515515154554555515541455514515555555114545554555554554554555554555545554515515555544555555115515444515555555445550555515514555555515555155514554555551555514514554555555555554554555555554554115555515555554555554555555154515514555515555555554515555555515555555555555555555515555515554555555554515555555115555554555555554555555555555555555555555515155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999933991808 0x0 D0 7628 = true := by decide +kernel

theorem F : RSFrame.finOK 52999934000000 52999935000000 52999934997340 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000401115411140011541500004154510554515041154514515514154504141454515454554514145500404514544515514555514515505105545555541515515154554555515541455514515555555114545554555554554554555554555545554515515555544555555115515444515555555445550555515514555555515555155514554555551555514514554555555555554554555555554554115555515555554555554555555154515514555515555555554515555555515555555555555555555515555515554555555554515555555115555554555555554555555555555555555555555515155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999934 * 1000000 ≤ n → n < 52999935 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999934000000 52999933991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999934 <= b) (hhi : b < 52999935) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999934 52999935 RSData.cov b hb hlo hhi
