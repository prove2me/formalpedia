-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999802
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:00:50.495423+00:00
-- url     : https://prove2.me/submissions/b69b41db-b8fd-4c2f-b3e0-3416b80b33b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999802. Every even n in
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
  0x819fb10005e48016cc9c78005c080124704018080e4080042d55a1b88360089e880042083f7cf00044c808208038350089d0800208000530fdbdc802e0f24f0003e0800b6f07720480160800653567d0880380800b1504f61880040af47000f60a1d24700000c801a081c871000d1082fe0976bc00e6080aa39002d288052081bfd1000084802408005f30ab564801e0e9d600032085512300005c800a08007d303bc58807e0a9f14000e042cb0005e082dbf30000cc80240862d71000084802004054c00a208183110001e8804e0801b911c96ac83d6649c80001e0800e574d48ac803c0805db900051c802603db80000c068fc800700c1b78002c038170007816fac0007008009eb1a2f2080a2101d24000c177354002c2dacdc0010222a5c003008066b900e07c80020805491000508803008030cb001558800c0802b97002830805e0800ffd082fbc8084032fdc15fa,
  0x8246790000b880420800da300bc0c801c0808acb000864805426ba34001a5af350002a08003a900ebb4800c3d92f4002e08045bb002f88804a5b8374008408035b7006344806a083f4cd000618805408166bd0001b080da637204001202a328002260458400ba0c8fa0000c080042705b3f8801a0d708400100800115080021d040825000603e9b8002c08066070062b080a008004cf39e790800621d6bc006208010a3001780847e7b0c8401b80810259000994800408019a300cbdc80480800b6500252c80da1ffbc800d008003fddae5a8800e11fc2c003008387fb0000f4800a080034700a6c8800808007c95313088016080005304d2bc803e12d7600054087127b0000b8818c0813b29000ca080a003c120002c8d0ff8004c02ebf00090080055700651080480639c0000e1ac03c000a08013df00b85080d80f14a0004e0801cb500b19c818c0b240400a4,
  0xa6a0a8000c0800cb30878c0808e0a3f14000c327234007e61f530002004a57000940817f4b0003488014467800003008043eb012e20802208026690080c48042c2290800ec08010fd06710081d408058a9020b2880d0053d1806a8080a597000198801a0801da7060784800a08001f30358e0802a5d4ca4000ca273ec00360b6748002a044214006e082776700011880300a7b4b900000880043d44900020080386f037270800608007090194ec803c0d5aac005e0807f310046b080240237a8005447cc4000060801bd7004efc8036080319900058880080ac78b10000088030026188002a673f94000a77793000140c7228007e0803ba700508480700800115080023b027ccd00260600a0001608056d5017994800e8dabc8001c14cfa0009e0802c7700071c805a01b53006a608013372548d480202dbefc00060800101026c788018,
  0x2af888003c0800059d78bc080c8087ceeb000070837008026c90da4f0801a08000b501e26c80c62105300048080013905e100808e2ebc54000c0876ba9000054806c153b7c001e1490b80008080019902b3b8800a024dec00c608017270056588194080146b099b20813ed2f9c4003a0801d5d0018f0806608191ff0000b480a204a9a0005c82979800900672f8000408020b1016500803e081505f00045480a6023c5800140801a9301c7f0800a085b94f00003c800c0d1b5c003847321c000c08002d7008534801e08051e301b620800a6d70f4017c1cd2ac0334080020b011b5c842e0812323000370801c0ac90800423bcafc003c080013717c3dc80440803e2f0063a48012080187700b09080340b42e8001a0801f7b00b74480a20804be900a4b0805408006cd00ca18809a2a9f9c00182dab9c0026087cf800161149e40006080060d0d2c008014,
  0x83fcb50001188288c2b6e80078080024b008cf881ba08000fb080031d08a0fd003608001df0487c8800808004cd0e8b888058cff1980026441c8c00460a49a0005403ca6804260800b7b2d975c80380804db300634c8012080014b11b8388006c6c11c00280819637002244806e0807a5f001a60810804e8f0000408043af01f488823003966800a6080040908265c809c01b1a4003608056b1015318807406f8f0002e080568f0005dc801444f174004e92d7300042059da400120b5b2800301d0498006603548c0012087f17b0000c8800463c690005a17ca0c0006080195100f8708080b696f000d204a14c00060864afb000040849801b670001c08026c3004d88800e0808777000d6c800a3cc3d80044080089b00a1e08022072e4c000e0826e810002c08004080050b007368802047a358002e080128f0c6624805002f56c0022,
  0x800907060a2081e608005bf00e33480a808013df046ac4829c080b1a900409c80704b8e1400a80b43fc012035dad4000e0801345009bc080128d8e84001e080c0470022608030ab0800005485b38800780800b930023088028d4cfb8002608000df01ab1c80040800cf70c6c5480320f6920006408051250015a8806c1ca4c0004e080b8390004748026080003508000e52c6fa900220836fc70000cc80080800089080019901ce1d005e0806ff7000e58808c4280500058080022302a000847a0780fc00b40800fb501a85c801462c19400342afc24017444a1d400441da754021c0855c1b0001f4809008011690428bc80180305e4005208000e994a2c8805c080150509bcc0809c08027b90011788034080010f080011b0ec221000c0817cb70001f8806c080015b2dd2f0802008033eb000cb08034030a68005408b326100006080ba083c47300005480442d239c0048586d74006c080215b0122ec8012,
  0x8000a711ca5c8016080014b04bc60802c08004ff0ba188802e046554000e08005930487f0801808a9a0000621620c002408268330002cc80060801e0b038cc0805e6e3a6c00c8087366f00002c80180807e6b00055c800c08023c500e114803a08005cf0048d88056083eaaf00011c80d2085d87b00012881261ae18401b408006550131948068bb44d400f60351e8014e047d54005c0800ad90a50148046080316d022b78803c080080f03a3e080500800d010adc008262100004315de0c802602cc3000701800005609390800c080042d0b84b8809c9f1ec000141167080018084da80064082e7950004e080800fb86000660800a81001594801c0d87d400140817fdd0016e4801206dd50000a13a034002a08067790249788078080010d00e178802c533d20007c08e089700001881dc0800b1525313080b80801b65088080800242ded4008a02f1f8000c080059f3f74b08058,
  0xaa92440042238788001808027d1017118806c08007790daf70804e080184d023b14807808006ad025cbc808408004fd01755c800c0806f610022d481a01fa58401723946e00038168e50000a08000290b4a44801e048960008a0801a5101673480ce0806845001ed081e00a09900132108bfc00820801a7d003dc8811408012d13b8620801808184fd000ed0805634ce5c00a230af000046090a8c000608009c701507880201d4908005402bb80003a080773500033c815008d54c0048466c5c0032080078b7d68d8803c0803f3d016300805404464802440800b571b411082f4080033b9b5b18809e22cd5c000c080c1e7000adc8012080184302a95080180836c00030080007f031ba0802808001c1011df080c203e104006c2dd85c00dc20591400fc0800e9b008514822202ea40000c9c04680060080f0d900010880021e085c000c,
  0x800a6f001e38801017ac180006080a26b0033cc802a7bc7680042080062300c294805408010731ccfec800c08000c7080013d054385007208001f7020bb0802a01af7c00185903ac00540802f050012e48006080267b00097880129bda2c004208025930006f0800c3ff228000c9ec3400056074f840010555c0c004a1d87e000fa946ee4006e080235306cd308186080bd5900016c807e0801fb5003b48801c52a190006c763c98001e080074519080c800c080092300386480500c9d3c001c080018d080030100f565003c30663c006608000b5112c388056081a0a50006c4800c080002f071a5c80280814129000fb4800c02cc94011a0800269026b0881080806521006498808404083000f808004450faba080f4080008308e60880aa0803b11000f7c800a0efc1000200800557002ff0808a7a34f4000c080208911cd14803a55dfd000140800239051728803a2e61ac000c,
  0x2303c000a080009d016c38806606789c001a14b738007c563d90001a08019a301493c804cb03c6400f008010fd1f69ec80063c0708002c08005ad03536086be4f617c003208000d314438080b4179ff800dc01f0e0013e0837f5d00027c801a23e93000640800d4f00d99880180fd668004a0802ee70006bc800a080f17b0017d0801e0806e9f000ccc80140ba826900000480460800fb501116080146b8798003087e308001c182460001a0801bd9002644803608003f15f49408010066d20000e01f69c00400a875c0006496bd8006e08005a7002d2c80f4063ad400f808008e1005d5c855e415be8008a080169317623c800a08007ed362a60801a0800c1100272c803c081312900021480100802a13015c9c8012080060d0184b08006055644000227902000ae02d874029a06c6b00022080006b0703ec8030080eab900291c801a,
  0x80eb63000444800608004bd042e8880360806f1700ba3c804208001f355b858803e040934006c06add400244c145c0018080232f00df1c80d601cef00062080814301390c80461ac52000ea0e7624009008022e10065dc83120801229021348838cc06230010ed0693c0046031ea800020800e7d01cdec8024080138b01f5f4801289b0b800040803e11006570801e01fe84004e0803497008d188192080696b007d4c80082ddc64005a08000e9080034701abd1004037fbf0002608003d13f2e0c802a5c0ed000e24ec21c005c08058c100500c800a08001910163e0806019f0e0001a0afe04008a0801e3d0c2438805808016eb00151882b4180b8000700800989007320868a12fb6400067fab8000080800463008090806c0f255800640818049002a3080202e7090000a08034190011f4803c08006850026dc801a0486b0000c08649a3000028801e,
  0x264dc005a0809c650023488048020fd800220bb9bc0024b4689400141757d401181273bc003208327d3000070808a43b9d400a203008800360f448c007c603864000803604c002a080808d008690804e029194001e080694301c7c8805e0433d4008a6bc418001e0217bc00240818b99000a7480020803cf1015680805810b69000aa08101c014a6736480522081044001608082b10002e8801a080067f0463ac803c080249b00187480340804997000cfc801e0279a8000602f43c003c0803f67029334802c0eb14400640879c910000cc8006083b1350000d880a29e57dc0032080042d00ff5080940800305005fe880b67c6ec400226be308003808014b7288ae8801c5ddb900054080246b0de8b880480333a8001a85cec400160804a0f03133881320800b297d5524800206c9d00016,
  0x4c2eb0009024aed0001003c03000540821d330001388018080002b08005270963d9004208086ef000ffc8024080689f001044805a08007ed00490880305c6808001a06821c0006184fd8002408012b90199108018019e8000221e52d4000c080044500675c802a080018501d9d0801a04d1640082082926f00082880184828980066a6ea7404dc0866e5f0000c483e80804e0b03d62c807a0416e00064080075129fec8800216ee9c002a32f60000060800e0903532c80046ff3cc00aa0f8338000a0355740006041e380008084ecd1000188802e092aef500000c800608001a3012c0080125f4294003803e2fc004c080032b0341348014080007108000bf02c2cd00ac05bfd40044080094300b0a4800408012970cd854801a0809c670086b0801e08056e700a94c801808012df00d8748268026a8400720801499002430820408016b5003e588384084dee10001e08002,
  0x1d2c0032e41394c000e2461b8000c0802e57009ad0801e8e7bcc00420800f290129d0807608052a5018a5c805c04d83c012c08001b7080033b00e6150012080df1f0063708016080146f0015548044291dac004608100b5005490805c1a8178005e02544c0042d511280036b624f400b009bea290000148280080006d08003351091050066141600001a34f004006402af0c008c0800cb500e564827c0801a691726e480b8b01054002a080015d00cd50807261c50c011408041930054248002257a20001c088f6800300559f8000e0800b1b0469dc806a0818ffd000228804a0804327049ae48046080080538f62880c0186e580062087ed9900012480fa0810f5b002040808c083e0830000e880120825ad100008c801e75abe8000408227dd0000c081163024f401b016909c0468080652f0108dc806635a398003a083a765000354805608004490045988024,
  0x4246680054068dc000261c6b4400100ce154000c7b3c0c0066930c30000c080d0ab001458804208008bf0022ec80320543d0022e0818ded00020c80640f042c001a0513b8025837a5a8001008002bd00ddb8800243672c001008439ab00009c802408042e30017f4807e0a33e00054d952e800600fb56800125321ac0078080022303d40480240c1af4000e05ff8001da0828bc100011c8078083c01d00005c80163fce70002c0801693042d5880520201fc000c08192bb0007d4807e08002331f06e0801e034bb4006009b454005408039b3010a64800c69882c02b2080ab110007808036940e9c001a20e5e0003c08206470002a880b40800463007300803c080035fcbbd08800428b480002408011810081d8800e0803e6501049c801c0907f9f00002482280816a950002048068084ebc50000d4800408067bd000eac803e,
  0x8001df08003f101aa050064407f7c00800803af303ee1c80e208008dd24139880ea09e974300000c82dc05d26402c003a1b400e2080004f08000e594c2a9001e16452c0014081e4e50001cc80287eec1c001898535c00680a8f04002a084f93f000050806601ba84005a180a3000580800095080010f03d2c1001417e378003a080d1d500858c800e08088eb00e0a880460807a05009c8480d201c57800440803599027f10800c08046a9001868805806583800b64b03bc00a602d39000201be810003cc0398800360728ec0046080089f004f20802c080425501ce988258080217300d7a8829a6ee6e4024a041af0005427ad28000e08023d5008c84802a08280070000c8802a4119bc002e0801d410b59388002080b629003e44800491ae8c000608003a1236e5080020866ee90000c4802e0801df9024b1080b4080067f166a2880fe06f034015c75b69c0046,
  0x806917003ed082842da6a80004b9fe20000208013d502ff6c80b8080032b08009770051b500380eef3400841ae31c007054033c007808005e72066ac800e080961f007c788034080092b0f2ee080a202aa74001a08317b7000058801611790c013a08026c305b208800ac668f400600800fa3010be4802a080017508003730098a10050085774b00004080280800a634afeb0801a11268400360ef110002808009ef048c00807e15fd44003208fc7a300002081960ab5c4011c0820f05000ecc80f603cd1001ae08093e50027b482181bc7cc028c2f400c00201c43e400100800bb70360248078081fa6b0013ec80300947f0100000c8032137308006416dc70009608023330957e48006950688001a0836e5f00071c801e0e20b8001e2d2a440016083bacd0000c0806e08010a5005f9c809c07a3d4002e1704f00086d11ac4011808051a300bc648020,
  0x180000dd496e8c00604e8c40014041374003603df2800820eccf40032080287505647080240880edb000098804208006cd0068248036080025149c558802e31a84400860c64f000280809bcf000240800836ca70005208041cb008e74808a0802c81082b7880140808e690008f0802e0800a3d00345c80560834c73000058802802ea58004e18c95400de0363600338080917b009370832204ab14005008242cb00060480121936780060020b58001808005d511337880a6083766100048c801805169c002008020e306502c8058083e85d00044480660802dd3071700805c02a9f800120800aab0a9c7c80043724d400ae23d6c0000610473c00aa05006000041ec708007a182b1c000a5374b0022a0a90b404f208001b100f5c8800a081bfef0006cc8036c1e8880030082d419000a68802a3922bc0050080065500f52c806a,
  0xc7f20000e108a7c002a03c8f00046081e47500009c808a080eedf000930821e3ef53c001e0800097018c08807e05ed6c00120807e7300024880e80800089112d58811c702a70019807520000160800e5d04623c807205fdf0005a0806401011214802c12c86c00665e0a480088080429d00052880da080085f0b314c8028b78c94007e04b40802cc345ad000b42441680046200f1c00320800da3007e68801c080064700ed6080f20800761a5b644804e12166000061de15400420808e010007d0800a08006a301548c80b48e8294002a0801c4f109200807e033a8c00489f5844001e31a2680008080004703bca8801e08001cd1655248018080050b00662c801c4020cc00020802203007480807636a34400de3eb4b8006e08012d101495481cc0807a2d0009fc85a8c28634007808c0f3d000014801608041f90318788060,
  0x907b80016080044f021dec801e080013703b730800c080074b0099788096a50f240026048c800058080025f0078f08030080008315a71080200910759000050805e084389500009c8014074954009401c22400480282cc0026100004943bbc880a0080dda10076f883680803cdf005c68802808e244d000018802c0e0b90002208005e703a35c801a2a1018006608045530024a4847e080098949dc708018080007f08004c70626a1000607022400180800049b6406c801a080079d0055f0809408000b508001a30b62f900920801e710007cc801012c21c003009a751700000c806eb5ac18000c1d8d50000c0362080028080152b002dd8800c34149000320d1554001c08036f7003edc81b8080bb5b001bd481540803b2d0064bc800201ec8800121ee404000c42e43400360816169000a70801808059b300a6a08010080813100c2408006080060d00d17c8074080346d01a0cc80540d1e1c0022,
  0x801565004e1c808e080019154a1d08024080969d0009d8801e0dee04002c18db2c00300701cc00065c793800281b4488001808c3ba500001880060800c5b14847c804a08002e71872b88058117948001e08016bd00ad3481a48028840368042ddc00f0080016f0233bc81ce054fb800cc16877000365cbcf4000a33cb7000e408527800020807741013d9c806a078210000c22bca8008a0800083032b148098080ed3d0003d4801e0800bdd0101f880120804e95005a34800c080092b6ce314801608059bd0152d0800c82f7880006080016f04d88c80a208018fd0201a884fe080023301f464847c0801391000bb4802a1000029080008310bb21000402eff8001a08002236b353c801e0d0a4800940801475006c00803808002399ac3f0801cb7eec8002004326800901a0908001816e84800100803d43008808803e4aa77c001220dab80048,
  0x80079f0798e881680a7043100000882e203daa4001c0803aa90084548006080013300bc4080740800c91145e8880168b7e740020080e40b00016c805e080091d099f3080421884fc0032080016100b7f88004080456101c14080180801639000bd0800c080326f000468801a0800ed50064b480820800f430bcac080aa3c5474021008037f1000aac843c08021fb0030b48038c000040042080625f0048a0801008001f308002e701a041001208b0c8300006c800c0800b7b10101c805a0800593004290812207457c01020824ac30009f8802e4ec5ac0008080385700407c8064035b8c0060020dcc001808054b30002dc80a8080002513f3bc8044020464005a3b186800240877f00112055734001e08008bf1f4a30802c08009eb01bda880e2080187f029cc480060802bf30023e8800808008ad0024e88034080006570d9708096088159500009c807208000c529d48080200247c0001608030a3002f4c80962bb228006e,
  0x698108008413d930004e0255ac006a0325800270c3ac2002ea1042cc0006080038f1cfc40802813f590000e08057d30091cc801853a4dc006408008e900672c80020863f07000038816c036780000e03852400300800133115ae480040ad04c007e080003b09150080080692b001da080085f00b18c800a0b3a78001205a47400c608007cd03bce88068087461d00005884740801b6b0167c0802a9d766c00600806fbb00143c8046080019108006b900df21000c01e01800f60c0cfc0018080c101000144806c08018ad0244148072526fb00164475e2800826584ac011a0800e5d015c3080020806cc700346480227c5d38008658de54003a0818a5d00160880e0a63e380114081755d0002808036022864001c08153490021e4809e063ce0008208003d13d6bfc810823ea1c0176080d483000160801008001f705b3808134,
  0x817b390001048108080009504b56c807e0801ebb0038e08004026a18007e08003fb00cc248080080b5690079b4814e2ba1000006080080f0065c480740327f400c6086f29500008082bc080013d1fa50881ca12012400a2228fb0001c08003f10800449009b29008608001850cdcf480040802ba90020f48018176694006c08000650dfdf480aa0801da505c78881020804229006c948010045b7c0074146c8400480800d130e607480160808ba900024080060804ed70248c4801204f0500066764db4005a080032b00519080840809fdf0013c88008c27dd800280d4f5800e00643b800c6025eac0312201b18008e0800ffd0134ac800c080095900decc80421921800054084583b000048803220609c019608d314b000018818808069f7001838806c080153d0b0ce0800608000e56bfc3c806c080d661001c3c801608001b108001f3042f31004209d92c00a82018c400c00803a150299648002,
  0x2acc8014a08000650251cc81ecdcb4dc010c080074b008874809201ae6000124508ec0028080489b00057c800c0829a370002dc801418431c006c081641b000344801608000c504f788804417cea001200f78a0008a01bc7c011e3fc5d0001e08f5bc0024082a3310000b4802c08000a7025894803c08026d50c49ac803a080037307fbd88014080018508002cf0305e100162fcf1c00e60800683175b08804008082330006488342080c07d008cc480e4080130d006c0c80080a226c0006080139112cf40813c05c328015808a41b500005880b408006551336f08024080064d005f7881720c7164002611b3d8000cd273a0005a081421f0000dc809401b66c002425970400ce080247f1106208040080421901ae20800608102df00021c804e08038dd00d4b8802a0826b4900047482527d7840000e08008e9a36bec800ac853b0000609129c00560804bad027e988096,
  0x43324c001c08d90cf00003c800254de500024085616b0002388060080b087008b28807c08219fb0000908074080159b0c837881a40800e872e616082f808b74c300009080304a95500008085976700014081124bd4f400240814225000fb480c80bc26400040806f530007ec800608151550002d0801e08031d501af7c801802b5b40026043dd800ba0800ffd002be480229a29c0007a08088f300767c8024376aa40070080040976170c80140c95ce500000480d00800aab043044807aa9eab8007608013f33ba7a482c008021e50f372480d008031210006e480de29a4e00044370cd800660805b3d00055c8154080100f3eadec810208008e105e4a081ac9b4038000c0d387000604149d000480800373064960801608005cb05eb848030080038b09cb1c80c20800b470083b0805a080254b000ae4802445c4640052145cb00048080006b14a420801808002a10800641005a3101740f49980080,
  0x80f0bf0008ac800e05771800b2080ebed0004bc806e0801525012448803a08006ad12ad7c80e0080010706f074814470ede4025208044f901f8f8807e08007e10b72848016ae7860001e083565f000384802a08003054d4990808002c1500168080009d07a80080460ca83c000c08001990283a48030080148d008124800c35f0dc00780800d8b5b7e1480b6da069801f2030e8c004608000fb052428805a0818e2900027c8030080507700198c8080840794007c26355c001208000e308001cd19b79900204fc228001008019c7000c18801e0800d0f1504448038057e3c000a0816957000378807e233cdc02fc080c8b700074c81904130f400300803dc1001e0c804204ed50000c0800089080010d70d2f9003c32d0c0002608006d915d99c806a0b3460003c080dcd300013880121db2fc0026189c28003c08000711becc08070640c2002ae08002a10247f480fc08005cb01735480c0,
  0x567b400a808006fb07067482e23da92801b6080155f1bb70c8020099df4000c08002cf3b634480423dd360001004f680009205a154001c08034010134f4803808132cb002074818444e68c01320804eb30200888072076a4c0024acdff400ae08008a550c4c0803263bd9400760820d2b0002d080980801bef111c40805a03469c004e0800683004c908004020e380050086238900003880604f1578001e08002ef02a9f482880801ab100677c80e208183770004c881f2259adc0014080013908001f3026345005208002ab00aa58801409545d90000208012080046915365c801247a838001c0613e00014080319f04be08802245b40c000c0801d4b0315cc8044080c3a7003f64806611649800040999c00032073774019208022090011a880a20209b4024a01bea0009801a1d0006408335e7000168805061adc80076080230301aebc800c,
  0x888ef70000448010080cb050007148014032024000c8d4c940018101c2c002e080009501f3b0802c0891380222080a4ef0008fc80f4d4c4cc01e80801835000fec8064080521f0002c4807806db6c001e0800a9700c97882221b0924006008161230001ec80e00c496c00060800aed0080c8801c0265e000300812ca1003c0080140810e4d001838804e4ef20c002a0807c4900039881ea0800449021ffc80020a55217000010808401d7c800463a830c00380958d4d00001480be0cec7001980c852000020800305032cbc800c09647d100001c809c30074c009c31f79c00ee1a5a8800bc07eb8001482a7ad00024037248000e08176ad000874803c100003bd53cbc80340e5f74003c080075501881c80206023d4000c08c0ec00ea08013c30054f880220800bcb00305480140e51cc009408000fb08002770a1f0500ea08000710571e080d2,
  0x80163900608c80600800a391e2eb480e80803b89000a14802a08003a904b720801208006b90851c48008080194903f044802a4f8b98001c03fae0000220137c001e64c76000581df370012c4273c8003202621c014208003b30773d0833202686c0064080189d0486b481c208061cd002a00825809619e7000030800e0cbb64001244d7700036080c99d0006ac800a08008db004f5080560a6dec0030080f0e30015bc8010140c7c0008086a615000134800a080071300b4c0805c1ce458001c080085903ba9081920805c4700101482e8080133707d43c807e1f27e000080a2ef0001208000c701a7d4801e145c3000a813a360001e02547400dc09749400020a002801cc020670000e0516c40046083f7670000a8800e08043a900c764806008002cf01a9548028080017b00ca2c81fa08006470037788004083ae4d0006c080f6080004904e96c805c,
  0x2fd54024e080346d0022a8804008002a103d398819e08011ab0086dc80c6412620005408b18a100001880080830eb30007b8808802b698000c1c8cc000020ecd7c000c080a2af00e30c806a0802d65004bf080720f20dc001a08377a10000c88012081990d001f1c809a0801885005ee080440800185012ef8800c1b0ac00048066d7000dc080022d08ad0883bc080042d015e0080c0028b80003c092e9cb0000388042080156500131c80060f204802b87cb2080030088df800d81a45680058172d280042081f951000144800e08006fd00ad68801005e818002a080011501d7cc801e7e8538000c0850dd1000060808c89a0e800580804d270028c880960800151018c548072c4eb28007e0c321c010226cce8034e3ba2640170bd0c4c008208071d1002388803e06a54c007c0f6ffc003e0800853002698801e0c243401ec,
  0x801edd0d5fac818027664c03c00801597007acc8012023db0001c036678000e0800683016c3480040803b710092ac8014b27bdc002e080464300315080060d4634001e2cb48800b60802ba509f874801601ef90008a0800ef90b4f6c80620800d8543e568803060e1e8009a0810519001e6c821802e8440172197f7000061078ec000e5e63b800160bd72c00b408009597384bc80d40800d550a324c80280808e7f00fcb4804e0800115089b20801e072d44035a080060d0d3e90813813fec0001e0800c9d608844801808001c10a50cc800e08020470071a8800608078fb0078f4806c081e10700016c80600809f6100de14800608040910022e880241b4cc0001e0802afb00701c803a080040f8eb330806e0504d400d652beb800500800e951cc4a880d09247f8017c04925002b2080055111ea2c80726a8ce80004317e80002408119cb002bc8805a,
  0x65478015e85618c001e0e2270001c080135d39a8a8805a0a8167500000c80fe076ad80094029400004a20bc0403586ebb6c024c03702c00680800cc7097f1c80309b45240022152af000120840ab90004d480080804451001784808a08001a5080035f02d74901122d96cc008a097ef0000208004c73e599c801602220000380798b0001208003ad56f8f4801608047b1000b40801410b5f80030081ee950000f88024067a30005e07c17c01dc08f16a500001c82b2080032b00bee881780817fcb00025880500d42d800760800199008c4c8006498ff0009010000b381c4b0801408022ed0587a8802254b04c0008080166d00af3c803626c3a8007c080122b00e550814c081400b001658825c4b534000300814d85000360804408032d1008188805e08009431e94bc8012137778004e275c0400142dfab40084080fc6d0029fc806c,
  0x53130019e080035f8c868c83a4080013900f6a4800408a6fc001a2da0f000340800df30456d8801408116fb000d40801007d220000e01d144006a08006cd0dd3d0801a24668c00241244a40012082cdd10005308046039ec400540853f7d00006c80e408092990001a480148cc83c000a28c2d8027e08001d3d982fc827a0808c5d0015a880200ace529000008809608020ff00659c805a0ce90800f408003358693a080247e85680008080448300cdd8802a033ba4000a0800649004fe0809e08019b5000d3c801234d140003aa4bbe4000e080450502533080280800d7915732080c008000c5073fe0806208003f5007834810e080021d0800617012681027c04c86800042716800026080ab010018c480120809a570004d0800a182fac003e08001fd18bc808040037800000e0800abd0017cc810e0800dd3536a28802e065454001a1daad800b8a5e5680060,
  0xd13494007e08017a5001da8802248cc3c00240991e6d00000c800608000d30477c0803208004930082dc824623c230004c1775880054097cb0000823a500004e0b8e66f00000480660800133b7a778801e07db7c0028c987cc004e0251100018080321500054080380811b2d000310809a082bffd00078c821e01f420018446957803c208010af0014bc80240803085000ab4802221349800120816e05000234803e02f948002208147790000cc80360b7f18000c0803fd3048060806c0800cfb0c7ed8807e0f9384000e0803d2d00169080780814065000100802808068630054f0806e052b8c00f003142401203cbcd4003008114f5001ed4801e0800949020d688016082713100038480ae0805f2700123080060800e3b003e94805404592400420800b7b01d3588078080060d52dd4880500803d6f0106588034d47ea0007e080010f244b2480840800a81024a2c8126,
  0x81c0e1001d7c83c80803ae50107fc800a08001c109d5a8800204daa400060805b0f0249f88010083c967000048806008acd53000078803c8a8e5000f0080013333eeb080260805e69015034815008015431e49c4824c08007570420d480100802359017664800e08293c30000708012292b74017a081b9f700009880161eaf14003c0202ec002a0802d0700b1c0802a0800737016fa4801e032850006208034c90404248016080441701a340809e3c794c015406429c007a02c528001e08012d1000c64801004626c005a080015d1214e88012080002b103224808c8fde0c032294090800541f4fd0004409d7be7000008800a080064d63965480123fb010006e0801f97006b6c802a092fc07000040801cb5e52800c60800e7d002784802a085b675000078806e0848b710001cc81ce191e9000280aa760003c9059880080080279d01d6c8800a0809497001284802c50ce940054,
  0x8000652fc420803410162803201d6248010031c5d800200733e8010e080011b02aeccc06c0802735000644808808016d320424c801a0800841002300805e04fa9400380803127003e6c800a1118400018ae5a9000180825c4300006080021428dc0022280d58004e080015b0fa56c80560801e95006ad0811417fa880036080fc9b0010dc802e3019e0001a0813f2700085c802208072950003188072080041905e88480140672bc022008010b1098a2481c20918a803cc08100070006008006080006d0885cc801416bbec001e1f9870000a0805b87000b7c80e060ea4c004c080210d01eb7c8068080028700925c802443c894002a1a4008001c098580003609461400141b72c40004080008902730c80020425e0000408000a30800115710149006882eea8000c4ef6100046088843b00003c805a0802485000a50805c16116800be,
  0x81398700166080100800c6d654480801205e6bc0024223d94000653eae80044080007f043e8080de04b95c003a080386f02bf50806203046c00dc066684000c080017f1fbaa48032035cd800a80859ec700002880163ce67c004808069bb001b3c800e0a67f0003421be98009618575400080800a61006b84805a08d7b8000c080030162aac080ca0810fd9005544835c6b8acc03a0080169f0c09cc800cc34554001e080044905586080664020fc000e081c1b30004b880480800551cb8798802a080058f00d7a4800625a728008808003770ef148811c0801af3008540800a08a71b5000054809c08006bb01095c804408674c002e088012f000030807a081b46900008c805e080028708002ef02b5610024025698001402d230000a1ff374006e080d50d000c80802a5cd61400ee0efb50015208008690a264c81680cc764007c08e24c90000548062,
  0x800665004ee4801a08002a501cfd0801008001cd008d9080480815b47001920804e08032ed0663b48048d332e40044094ebc0012b4bcf8001608000c104581c801ec035a0003618417c00e408001c127a044801a03be58002a0b51e4012a0873f3d000030811408000ef0588d880ea08055f300066c83c60578b8001e39ebec0032045b08002208005e701035c81a408018a700620480f208c41b30000288054330430001805bde0004008050930022e08008882e300036082ef0f00083c80100800565004344807a08004c708f8f080060802ce1021f94802a0800a81057cb0804008209cf0010b0805605eccc0028b75cdc00202f46ac002a0800f590b8220800601eb2c002a080158f056600804e08c683300008c81e00801367201df4800a081456f000690803e0803eb900280c80340802b3300543c819a0896a4f00005880dc080005308694084fa12339400341508c40062,
  0x48fc84004e0800347184500800208325df0006bc800a080037120512880380807dad000a2880040ec61000140802fab001448802408001610122008016239c4c009c09a09f300000c800c72f09c00f009df4400500801ad70189ac803a1b381003445bac0802520802fe70013ac82e608005cf00778880180802f51003c18802c0801ca30130f080180805e2b0018e080a208117ad0003a4804e0800167080018d189e010028081d0f9000270803c89be48001208000a70800313052d65006e0814dc7000668801e1a163400fc0b82fb5000004800a082ce3f000150807e080468d01d634801e0800025080044916bb59001808032e9001d28806608043cf00f7ec801808042190022a4800c080136d0012fc801408006f70d594480404e6b1c009026e05c031a0816789000f0883a222421c006007f0840022322f500092a7544400f4a4162400020a85e00090080f595000100800608901f300007c800a0802eb70004e080ae,
  0x80674501deb0807e3e897400aa080e0d7002e408028080ec4d005af080780805d79001e00802602a8e40018355b5c001c6e67fc003208ee54100002880700c1128001208001998e6b9c800e24c50800040817317000840801e0800e6b04c50c80380cccd7d00000480040804e35009abc800e07187000340d75080024080002b080020908ebc1005a084fad10000b48018190ecc0032230008023e08744770000248024080076d11382c800608000ad03577880540800bb703ac8080a425229800ac08019ed001860816207890c04b8039a4c0136080024103d8c0803c0be2480014080094305dee0801201adec00180273640004080d315003894800e06b018003408062d700d2c080265b1b7c00840805ad300289c80b21baae801520571ac00360b1b1800180813f3f0001e880225d990c001208c0a000200802c0900b7a080300409c00112,
  0x166efc00146ff2440016402ac8001e080040f03947480620b9608000a93d0a400260800a972c9638807807b638016804fb28007808029a101ef288054080029508002ab01cc31006c02e2b8003c080277f012b8080dc33bd1804d6be954c00049c1be4012c0811bdf00243c801814a2f40038080276d015b84807c082a1970000e4802a0800fb303fcf0801e0801c2703b39480023fadb0002808000950b304080d80fe6d00056080365300091c800a3df8f0003808038e10006e08054082296f00095880b408031910051d0801e08100c300020c801c0801367000bc48012153a38000e08080d700089c803035ad64004c7f125c003263604001185388f00002b75674000a080166d2545688072084199500015c806817112404b00857f910000c4836008003771a777c801c029a54001808018d1005a0c8032080149f169558802203900c0042,
  0x8001370800359036a41003a091a7c0096261ae000380e79b000640800ae5070f68802a0801f7b005c1c805a0664e000080827239000290805e0800047080018d05ae95003e08005ab003b18802408011591d06f0814208327050000fc81a60802275015f8080366ba3d4000a0800e174c6e008014b3831800dc0aa8e000541cdb98000853a1880036084417f000074800a08000c71ec108800e01fa14000a0816c0f000fd8802008008a5024298801e080112d009de480160800be9091dd080240802bbd017538800e0becde300000480c4082253b0001bc805c01b314010809d78c04de6e83e0001208001151a02a4800c08009a9002e2c8012517140001e048924005c0800aab00832c80760a10a000a408050470009688124080d01f000510800608639a300003c800c08043a500069c8024b4e09400183812ac000808000c70557bc8082059a60001408003f50809a8804e2c5ef40040,
  0x26c648000a0804bbb01b5f480e008f1d8100005c8058080121f0031748300d322ac00680804e3701710480420800335045700805408001d300c8f881f208026c300e86c802a0800313256e20801c0802cb30009d8801e081ec9b000ce4819a05e76801ba57a8cc0014080d45f003874802e08013c30211808006081c3df001d648008081ed8d0002d480120800727002bc0808e03eafc0042173be000020800b4700db4c803c276424002208000e5012d2080320800a1f63ac1c820e080615b01f8608104080007f05d5988180210ed8004c0765c0008408a28c9000018825407aef002ac0807eeb002e48802810000e518b1a880061bc5ac0024080055d0195e4806208012df0090d080840801813004c28801808366dd0004b8801608027350122dc80140dfa0c0072080033d0a9460804602e2b4002408648670000b4801e161f70005008012b5000cd0801e08001f749990480a00e32ec004e08005fb009d3884ac,
  0x800fa1020e80805001a9e000160800cbb18612c80120802755000c90803808002e30aafe0803a080011908001cf016825000c026de40042100002f4eca50801203db240002080094300f2a8807678b04c000e080013308c360804e08001f301acfc800c0260b40012080010191e8a880300803a3105fd58800c1607b0002a18547400be0801e4d012240801ea784f40012080632f002ee08014080854f00bb58803a343d4c000e072c98042a08010910eb92c81100a00dc005482871c003672a8a0000c5b0108001604c404009e082af7700046081ea08000a31da3e481081df82c008c0817c570004dc80f608001a30a99488004080292101fe3080ea08007276d3464803608015c11eb2b0800206817c004c0926ee100003c80082b0ce40028080e1010004148032082ae470007f08004162eb8006008000b33de7c8806e9b21e400f4080269f00060c8006039c480050,
  0x8030df0031a48012080048b063ab080a404d6d8006a019f8c0002446750000a3d238400a201fd28000808271a90000b88024021fe0001608000a7080036d066abd000808003a10fd6dc8028081392700018c80241f0bb400ce08008cb0607708012073bbc00400897c810000fc8044083c1e100053c802a036cb001480843dc90001e0863e34d42c01961571e800c8081acb70015288130080366d0163688024080002b1500008038037eb0000c080970f009a48801208017bf2356cc800c0801c3d03a274800c03a2a4005809d5af900000c804e080083f2f992880140801c2d04c4f080160805a1101281c80662b813800120802a73014304804801d304000618a4e8000c6893a0007a080080f00d0e48024080d37b00457480040f54fc004e08006df163e008020533b40001005f460008608009fd7747fc84ce080044900cbf883d008002f501015880300800623283ff8803c,
  0x20f6a8001208001a304f96c800a08070c300f2a0804801e15000240ff618000c0800d850056d080aa081352f00011c80302649f4001e0888cbd000140800a19e2040026089d32b000020826831e8100024080082317fd18855201bb9400e60800dd302711880ac5bd4000062226e9400340875ae1000084803608001372df888801e03a98c002a080370100a938808c08018f5002e40801ca8d8a8000c10000590582f0803e085623f000034802a088cc69000020800a080032b019c8c807410ee9c001808003fd0045948012080030100787080280ab6000104286ad8003c64bc80006697347400360c0d18000608005d10204d4802e091320000e0a90840042ce7d4004d210de2c01e80801c270372ec8010086ab5500006c800240080800340800223024b40804e080078b00aa6480feb74718009a08002f900876c803c080417b0479348054,
  0x960788003601e3dc001208000613b111880040803dcf000480801a1b1354001e8c70d00016080fed7001f74802409714d500000c80d208000ad32b098805a10cf8c000e080b4b50005f88060080018d00b138829808374b30004c8806c32a5a000480800107080017b031f510044080071f0409e881440803acd000c40804203af8400220c2d7800261594e40064026154002a084a55d00015080440804fd900a4c8802e08060f500042c80200800577002bfc802208001a5057e28801e068a6c000e080229d03c2f0801012bdf000443715480066080160902a1c4802208033c100325880480341e8002008152630012b88120037ca800d207f5bc012a080146f0023708084080684d000618808c0d4710058e080163d067844802a080046301688080580800cb350067080780801e071b546080029d0bf40058080585503081c804e08006cd01bd5080f0a7ad50002a88d10c0002,
  0x8008e1024968800601b43c0036080df550007f0805e080402b00879c80242c69dc00960bb50000200800cf12f56c08126c0da74032e08011d1183e88800c08001cf09d800800226adac000c54071c004c080008b12c7448018080028109c12c8024080018d02c934802628c7a800240ac0c000461a56a4003c0802881000a5c804e8098e000d20208440098083e7f5000254821a01d0e800b608c93c00ea0800b5703f1e88004080640900513080a208006f73c2ed4807889d5340038069244000c5c5f54003a1d3ee0008008054a9033fa0800c080e1c1001e28806408097eb008ac08062080006b080088302799500a0080680300048c8072bb0de800c6038bbc002a11287800de09c20400420801d21003048800e296ffc001c15ea6c00420227a00060161b20016808002230c1050804a0801a0300112482fe09fcc00194,
  0xa0fbcd00000880fa6be68c02ea32f63000f0080016f09d450809a080055153eee4800c0800a2100705c80960813a81002fe880304df77800e6080d559005f74802801d8a4003e0800b990015a0813e0226ac0064629eec01340871cc001e06beb8001c0814e490006c08060080010d07b600803c08248e10004f8801401c0a0003c080bd710002d880220820bc70003cc802477be6c006e0800ce314378080b408004ff2460b880060868afd0000648036080001d080024b0ca82100224ebafc003c0803ba7000bc480240800e590094748036053d30002c0805e390002c880169fd014007808067cd001ecc802408000e9319f5c81c2080026b0105908198062f40030e080045d0058ac8078080064102407c802a1975a00010492fc00072330c3c0012a5d368001e35cd8400a20805bf1000dc8800202c74c000a08061c9001b6080d808013f30022b0814c028c8800d8,
  0x801c190010a4801e0800e0900b9a0805a08462310000b4808601af200054080052f01a30880663846a40016080dea1000d808030080821f006ea08012071d24003608015c50019b080c60805197028014807a0836f000340837e13000108835c112c30005a135374005e081c6ed00018080205b2ac004240802f75022b78809808004cd0050188042345734004c084eac700015c801a08009590093f880760800305006bc48068080147500144480101717bc00540803a1503984c800c0800c0b01cf2c800e0800f6b0658c080280800161011cd0800c0801d23000ca88054999b1000540800e7100f558803c0689d0003c08017cb055d588090082e8af0000d88014080253d0333d0800c0800581005c18803c08019330097c0804608000df0c591c82480802351005144802e023aa8001a080085f0027c4801c0800a1f04a8ec8032080042508008cb003c39005a0801421222a6c804609acc80032080055d2363448082080b215000150802c,
  0x800161015b90808e0d84d400aa33ae4002bc080230301348882b808214370000788336080253105741480120800641006a6880020801b2f001b8c800c028f9c001208229810001d8808801be2800020222a4000c607504002816d0f40014b2d2e400a6039fd80024057390000602a15c00321ba76000e40801fe70031588024024710005e08009a91462bc800e0803d1b00c2c880240800ae502b730811408016450272c8803a081b6af000eac80140801127004e8c82c2559f0800a291bedc00c607cbd8006e080832d000394831203bb880006080019167fad4822e0813dc90001f080400804be900c750802646e40c001e2937b80016d8d02c003008003012ac0248078087e2d500003c809e1c47500004080bbb10001388006080819d00f0e48006081c5490005d0800805984001140b7b48014e050274002608029ab000af0800a,
  0xd0398002a08008f5005694812603ca08006e0805c0500027481c809f1c401d408000c50d8d9482f4024c04000a08003b3329868806808050c901098880125e7c5c010c140e8c0038081c6450009ac8012a5f518001008062090003d8801808002c5017808801a08029e90011b48006080118100d808808808003a9004b7880480800c9d0020b8808a080014b1a6f94804a08d08f7000020802810c9b0006c041da8003008057d10160f8805c08024af0009e08028a8e550001e084269d0001d4822204c05004987795e000bc14b7f8001e5c95b4000608068bd006da0800408002d7990b28810a193bac00160801f6708d1f8802c0807c81000a40800606f464000a02346000120801433113c0480020c40b8005a06d5c40012082faef000220802a08ea139000064802856061c011a64b168000c080c83f000e70800608000c792fff48050080143b000bcc802a,
  0x803541004758814008efd8000608030df0047fc80602820d4001208001e7007c28803a0800c2f00585c805a06edc000861adc74002e2bdbf8003e0800d0306a5648058080017f02871c800e0800427ae26f080242165d8002a0800e4b001d6c816008038d702d7a481980802af1003e4c809c1d1c8400f21d184800400808a5f00091882d601ee4c010e0fb5e0000808001370800239035c91001ea75eec0018080e3d1000b5c804808001e7076024805a080052f052ae08030080006707b880800c080040717753880040800a99c536a0802a08022a300120c8014080010f4cf2d480a20804adb001b20801e08c614001029e55400aa0800de701a750806a08009fd0066b480bc88691c01840d8324004403cea40010080189d00ad1c8018082f4e30008c480980cfe5400040829d770006e48026080363100304080a03a8000000808003ad207830801208006cd010f94801e0838900004,
  0x5937f0006e080e683005dbc801e080b1b90004a8801e0806c0500c59c806008059ed002864800a0807705000e888108080352d00235880743cb63000480800241698d80801c0805c2f000bb88098080ee21004c588064080055d002e508078080800b0029a0804e080092506ab6c800e0805a770007d8819604653c0008243d64001008009f5021c6c8026061000019823f87005be755c9c00369e2d18000a080016708001a3039f250008327c140030080037702173c807c71768400067aec20001e8ce704000c08024430010ec805a95abe8000808000df1c44b8803008004ff12c298807e0806d7f00b6848088080033d0044ac806668b170000c634938003c0800eb1003a80801a08001374d69e4800a080149f16d89880360800e750027cc803005487c017489fc64004a0751d0001801eec0003a080036d007404822a081c5bf000b0880ee08003fb00d3ec802a0806b2d0029888378,
  0x37aa0002a5b511400260800059080006d22dbc1000a08182150016bc85760801b31008c4080925f7a9c002e08016cf000b4080860802eb1010e448004b92af400240808e1f000b348032062300006c0805c6f000538800c08014d5002c30801c0800f591593a8805a235a4c0020167d8c008208000c70138608014080187d1acfa8800647183c00640868cd70001a480020801a890049a080422a728c002e0801bd11c9e00806c04a3b80030084ec0b00025881f4080007108002bd0717a100de029f8c004e0800d3f011558800408134d7000180801208016d90193ec80149e5ccc002e01fb18003805e1f8005a0801b4f0053cc8058080049d8bef3c805a0800565025dd08032020f9c007614460001a6080041b07c25c8048300f0400400803d7900108c80d2bfac00004808003355e623085700800e2f0b661080301a06d000f0080061703dd1080141000043277388801e08038e300076c805e,
  0x31f640060080030504022c803c39211400125c816000b8941fd000c00800599c093f080a4051c280046080028d0275648126c94fb0011a085b903000054801e080113933d260800e08143fb00010c818a08005d53b6df080b60827d25000e44801808008f9023efc805a01f8200090081831f001f0080e228e9e4023606fbf000060ba37400460801159000e88800e0b092c00642c1c5400080f48f400245fde5400420567b8002e080064d00954c80c00802f0900633c810e4c008000fc30fd98039e261ac40066941a80005808019a302a9908078080002f13b5a0807a058e3400880801d750007d4804217fbf800c808008050177f8805e1ade9400660803335003840806254848c0078251a140036080346d00d720800c0804c210006c8803008041f30003888102093b62900001480225c41e0004e08053ff00126c81f2,
  0x26a7e4008208014cb00e2988012080079d0032dc80446173a400240c9ac4007e04d91800520307ec000c11c10c001e0801b650f0420807e08007130577ec806c080a81d00c1ec84800c399c00360813d57000120802c08016f9000a888022081bfd9000d448008080081514ce54801e08427fd0001b8808a0800c734eb20c80ca0800fef0042908342032b5c002c08002c5015cdc801808a35ef00007480c407ff740002080062f0026988048445078000c0801529004c30804e07867400280800f0700159c80d4082b8710008248022093f1bd000018834a080016794a85480a00800df300864c80906a263c001a8df950001c26bc98001403b7b000400800269344cd0800c298ab800320800cc700a31c810e4401f800a808010870af83880ac080a49b00237082184f8d0000b84eda70012657c744000e08005931153d8800c08001671f1470809a1b8a2400b0,
  0x80166d029e00808476f208000a180002f074a3c800c10826400bc08001390219ec80b208001753ffed0827608006412e253480260801ab10026388004062910006073aa30000208009851d89cc801601c8c0003e0b852c028808137c50000bc82b008017e9175c8c800c0e8e3c005609f310006a08001c9013464803802a4f400940813c5d000594804a029410006a08003130091a4805608059210004d0808205010c001a67de78004e08653db00010c80b80acd4c00080643340066047b70006a0ce364002c77c6b40016080049d0048d880060810523000b04800e27df70037e086b84500011c81ba0800dc70a398080320845c470002e4804608005290824108036550c8c00da08039fb004810804c0b1c78034a3d2214001608000b3202c98802a8a8b5c0018ba2cc40056079e0800060800827001d9c800c0f5fe4003c,
  0x8006550524908012080068505b2dc80220801319007ae88012b4f834000c08040b70405548006080335f000c60814a01d8d400b60800fd124626083ac08003c77efe2880440e08c0002801e810001e08419b9000054803c0802db5000ffc8042051a98003c08000670480c080720923433000024801a028c78003a082075900036c80841616ac0008080340f005854803c080f7eb005bb4804c080050302b44c80368617200030648fc000ae3d88c40140272e4c01e635a1880040080009708003050d70b9000e021c340036080b663000df08006029614007008004550134ac805c08638ff0001e4801011f40c000e08928af000070801c0846bb500034880a408001df2f44908190082b6e5000390800e0801c270080e4805407fa14013c08011c3007794820caea9e4004c3d3eb40066080062b00241881ee0a7624000a10a7a80056080015b038cfc801612b4f00008,
  0x8003a95343f0803e977d140024080872b0034cc8252080c4b700023883ae08009f700fcc483be3dde50000808062e900e380803a080d67b00020480020819c370015688064080026b1aff40800803f8500048083589d0000a0801622bb940006080052912c738800c080119b02b11080180821d49000420809608009c700522c80060801e17000ca88032080438d00c1ac80280e121c000ebb6ee8005e0801a2f00246c805008007ed01238c801601c110000c1ee02800806608c800640801e2f000870800c204168003e7907bc002eab234000b64c201c00e4080080f00319c85ac080f99d0004b4808a080018d080025103d721001eb659cc0052080223901dac08030081c687000960806c01d3e8001408004fd01a9608022243a2c004e0802345051900806859d23001aa08b3e400223132780096080373f00048c803c08002e70079ec805001f1ec00120800c8900e4108030,
  0xb1b1c0008080022d00f49c800a12b3580002da4064001202a58000c0080164502ff00810e0bca2c00f60823ccf000188832a08030c7002f5480100802ce30080f4800608000fb390198805a0807c190006cc801208024050035a08018080017b00c27080740807b35000328801011cf5802de081140b00181c800a0817d2f00277880740dde30003c080d82f0008f8804c0809d610001e08084082368000208eafc007c0801b910022d4800608001d31b711080323c20cc001008005fb3d917c828a4f2dd8002a3b90240016172a8800060808eff0106bc80260815c4100026080040800083080f88806009b7780002080095912005c8076329b38009880cca8006408007ed0d04d080120cdc74002a0800a6f0061f880de08090c1000e1c801e08063b3000c00800c08005f30040f880260a9004001e0801a6b1c112080103c84c0003e0990a0b0000148094d0d31c0066,
  0x7a6c4015208038ff000c08817a0803edb00119c8540080051b017204804c0ddba400060800a671ce840801e10d9dc001e05da08001807a7a80014080394d012f10802205ef1402f0020ac4000a08001610591a88012080540d000f0c80440a463c000c081328f001b34801008b5b400240263ac007408a854000408285ad0001d48074080118d2fc344803aac764000481167f0017c080076d3733b8801c0800a3109a500800c080137b133008802008003d7054778801e0800aab1fab54806c0803cdf0063ec815408009d9c112a4827019151401020d6188001a4bb68c0040abd2b4026a08000b5ce8380803e08dc913000044800614c158004608020ef0116648054d815cc000229adc000ae06457c0024c773a4007c0800b112e413c8014560fd4002808006a3006abc809608023dd00468081400801445008e00802a03d3c40070,
  0x805b1900d4a4803c59b114000a0b5368003013a5f8000c070ce0003207631c005e0800a97004980805408000610800065191fe9009c080011b012ba080180fbd3000021286d4009613afc0005808021e9043d7080600804723004a70814602ab9c017803f78c000c0800b2d0871bc803208006fd20e44880780800f470081b880280800295088c6885ca01ac4c002c080205f0019fc800c459b74002a193240003a0805125000654801e7f053000140801d5300098880e8081ded30000a8803c01b7e0003e01eaf4001e3df1c8001e27d6e4000a080c0d7001a888056080a2c500134c80fa080132d19a898801e0801dc5020f94800e080d0bd0004a080040fb5c8002008eacf70000288094080267b004d7080aa0b9312b0000048028080574d0099e48006bcc400003c08003b306034880620802681001a8c801e02cd28003a0f31ec00020804787000ad0800a,
  0x4b66cc02a20fef80000402adf800320257bc0024942b6c0016080001f100002bbd61e100481fd2b0000c08004430065e88030113dd8007a02a32c00f40805b67020e748060080127d1f76dc81d6080288100151083960884e8f00013c8006080004916f95880602021f8001c03f1e00006080221b0100bc8020084159d00035c8040080015d13292480a80801a210138b4801ed7d978001e7ec9fc00aa032ab8004e084311500008c8022080faed0002b88018080457703e448803c08001f702d3f0801408407a500009881740802d07001720844a0801b830adc9c801008001bb1754dc801285fc0800600800de7189738802407e6c0003c0800d1f0290e880260837f0d0000a480761a6c10002a7eb25c002a438138001808005810e6ad8801e4d95140038c605e400227b0dc8000e0802d4d0269ec827c17395401740801ae3001c848018080684b01af3c803c,
  0x80052f046adc80140801a51024a048016080003508002a52d369100320fd7ec0006081183d001ba080f00800d2d07db008040080314b0067808060422f4003f20803a2b00199c805ad7ada801360800c8300140481562571f00318429420000208039e5000afc802e0800d81443b8080180801871015c908044a4a958002a080c9410022e4803014480c002e05dac8001e0800bb91e701480380c4579f00000480360809095000fe0802408002e3007448804208018fd0ffc44803c0800b230f8bc4808e1dd0c0006c0fa1b801340800f951463008258019f30004c25c4b8001a08015bb00b37480180f103c00b20802bf90277b0802605cd6401a40800c5f02adb48058081d7890000e4805c1d437c005e08405bb000498807e080050901e0b4800e08036ad01b820800407ea3800180807d9f0005e8801e42ef1c0020192eb400400801c4f00303c802a080004f0bfbf8802c083eda70002c080be,
  0x533200003c199ec8001c1afe500002080235305a5ec8024178afc004008052bb01806c808008004690040c480e88605bc002a080064d09036080c208018b900211480d851fb9c011e081560700159080500804e8b02e4f0807c117048002c0802543001600810e08009a90334ac844e0801aa70027d8814c080316702b27080580800083065400800c0801ec1001ff8801e08006f173335c8060bd885c0006069f600032082b3e7000494806a08000ad08001af0431e9000229cf54000c0829a2b0000bc803ac37668001e65b0d40044024554007c080082102190c80380269e4004827a76c000c037c7c0040080ca3700485480860805149001148825e3576bc0060307aa401ae13c9200144080005905b96881e203bbb40172080545500195080320800c9106b0bc80dc0800047080013304428d002601c7d8000608010bb18241c80280800bdd00654c801e0802e6f035c708006,
  0x8003fb008c588120030f480054022cb000182e6380016e11381400121dec8000326b63bc000601b4100024039998003608e90ab00005c803c0391b4002a080397901fc70801808030e5003920805a0804cf300122c80dc0805c4d001d34826c080045d00947c83c0654124001c0800a9305e7dc808a08003fd008bb0805001f6d0000a080016f47778c803608005cb006cf08018262e00002c08084950066e8803a08004096ad394803e32e8b800e8080095f00199881d0080082301a918800c112ab0005863bb80000213d7c400040291cc001208000ada01c108026080152b019eec801c0b4c24000e0811d310001d080ba0808b070041bc802e168ea0022418420801f005008802d008000ad024678805a2ad89c008c0802921001d848040087d1f1000114804e080122b000ff080020804f2d0022ac802809033690000248002080025f4f5488806c,
  0x806053000bc880e8229188000e10603c000408003555bdd248054051354000808483590001cc803a0800ec30a56a880360b98a4000808005270030d480364cc0a0000608005510800925002b0d00d6022938001a0800c89038dc483ac26235c026a080083f0232c88002112b64000a0800611011a30805a080013304e35480260511f00042081147100235c804e01b1d0005a2363cc002ace24d801f26e0ecc0070080055d1891bc808c01f69c01a203c738000602de1c003208038e10515f8802208000f10a113c8038066e240144080033d03e14c812c4da9bc004634bb58003808043f900fda8801608004d56ad574800c08149530003b4802608004ff8f1218801c040020004a0ddd5c01ea08033a302f80882180937a800c4080532300930080d81ce03000c8080025f080029300b54100c05737c00070180000b34c4a080602ca4200084,
  0x8020c3022074800e080098f033d90802e08000530e658c80cc080073700c1a4800e321260002e086618500005481fa0801d890022108288d0a380003c0d48a8001e19aa4c00100800443410f4c80fe1c5b50007891fcc0008e02619c0014278ecc001608002a10070b0800608064db00534c801a09379000280492c0000e399dfc009a080029500eaf0800608003c70171b4803c08057a9014f94804a09404f7000038802e08a527500002480960800de5311f1080060876cfd0001bc80ae080070902a2e880060338dc002628e41000ee080035977e9bc80840802f4d04f4f480321e2fc8005808027c50f8a4881ac080079d581b40800c08000fb05016880120c07ac00f48635ec01ce0d3b00047a247aac002a9113b8009245da2c0034080612d007224800e080709101a0b08018081fba70011208004247308002643222c000408003f1005934800e,
  0x2a769c003608004931150c0817a89a29c001e0b1a30004008008e9d13b5080726ebfd4001e0800751010530803c053448002a080016f4a0574808414b59c0020080738100ae048004080568300149480f6455a18005a0cae8400ec0800503b108b4817e08000e5111ea082a808126410003108046066f84006ebbd638002e49ad0c001e0801a21238b3080061f0f1400a808002570331d480020800bdd115970801c0805c0b0029e8803008012af0011588014d74f100046080103915ed848054051c9c001810001c9068ebc8092055fd8031208570650002bc80540839bad000134801804641400ca0ccd0800de080503f0094a480d8060834005c06efb40018021d6c00100802c9f0745a4803208003f500488083ae0809a570014a480160800d0137c338805a0ab7d8300000c80541a41ec00020f075800040c123000240800a93086268801e,
  0x807b802560a21d4006c0f195c00541e1d940138080017f05925c80bc080327700203c81549d638c008008076b700170c8054081cb0d0017e4801e0807a59002a38812a06449401c808107cb000aec805435f4b40008080c2d5002ef4801c0788dc0014126f2c00ac08001df093c9c800e0800e2713aca8808a03be0400068a6a18019008001b100c6d8810a641ca4008205b17000aa08029a109aff4802e3c6cc0001840f590004208779b90000b4802608000ef1c67c0802e0817803001efc80564175a800ae05559400c408002ef100824830208004eb0488f082440803059023c58800e0803bb900bc2480100800c07002d3c805008003050b05548052080184d000eb88048685c980014080a21300925081f0080038b003ed08072081dc6b00024c801e08004c10247b0804408000ad08001f304a8d90028080b6b10018188044081dd3700037080a2080028308ea5c80160800ef905de40804a,
  0x807169009d08804e08289cd000594809008015430535a4800608005290800685006d210002ba82f400163ecaf000320803e6500fb74804c0807a05003654803c15f24c000e08015d70464208030080008308000bf20c3810028080040709f8d0808c04b668001208002590c7ec4803407047c00482194d4001208077b3000438803c080078b2ec3e0802c6ab60801860820ee700012481120800d0f6486488476443b94001e0807a23001c70800a0802e0d0a30d480080804f8700061c804c063264001208011fb00237080020e6f5c0064083963d00075c801e0853f800420851d0d0000b4817a080096b04ea5080960ebbe4000208001d30087a0801208018d100148480720800c9d0137f8805808046c7002f58805a08001af03e364802c080094d00196c815a08040910272b8811a0800c6133cf9c801a2a284000060f00ac0004081723300033c8038080156b001564804608cd489000090801e080142f000c54815808010790017b48036,
  0x38c200040cc58e0029408052150003a8800808049ab001df8802859dd98003232ef54001c086fabb0000b4808c08652670001f4806c0800e4b0038bc805e08005950a5e70809c080006108000a7100789055408000fb01a5f0803008f9cbb00005080220896959000024800e0e3e100034075198001219a19c00180e5e9c001e72efb80002080071310a6fc80b428ecdc001c080010f080028101bd750008082179d0000dc801209e8a0000a0a14f1900000c8020080224b127c1c801e1c0bb0002a650f24008803567c0036080052752ae80818c080428903f4988042c4a8a400060230280026080188f06f4248084358694000a5dd950003e074c8c0012085f0f9000050801c020ce8007201cbfc00061d8ae800067021bc006808011c3002494803608002f50175a081b44ea00802e4297fd0031230d8d401b6080011902dce0801c,
  0x80f5d10001548052070e78001408016f701cc108010a3db50007e0800fb300215480a87b756c01b00800d810272dc80a40804b0b004fdc8126068c5000580457e0002a0800551010b0c80120800455006c4880aa080bf930004c4814a0808e15000500838808009ad002910806e08097c300491c80180ce6f2f000004800c49012400400807af900066c806c08029f3013f4480b4cf1374002a0842e1500004880384346f8005418b060006008000650c4ae082f8080012508001eb13f83100c6080a0db000234801808007ed00395480020802a55022eb080300d2ad00042080063d00a3cc807003f1ec00120801127141dc8805c64537000b809afe0015801ce500064080162500397880b60801951003f3481de080c881005e80802c185cd800d2080160f000ac480fc088bba90000f480100800d3d03ef94800e037fd000100807e2b00b310803c220218003c08079cd001a408030d572600020,
  0x1abb6000449ca5c800520363240056061c8800ca0dd394023a100000d65e20084f80801cf300a1108008080015106880080520803e0f0003b48008d00c34002808072ef0017048026a49890002808000670800095030a21007a080006505149480480800f6b001024803608020b1000850800a05d9cc0050073714000a08009f5275118801a55a684006410f92c004a0800bfb001fe8804008017e9002bf880aa08045c02401be67402e60dafe8006e5c78bc001608006490652b080020906e6b00002c804cba1ddc00540801655000b34816420461c035a080dde90005b0801e0e36b400360596d8000c17c8f000280800d8700876080180822d6b000090803c08000ef21970880240201f0008a041a9c002a02e968001e084c01b00006c8024184df4005a11be30004e0b3e8c000c08002e3006fcc804a08000650360b88006,
  0x913a000460800e270031a4802602732800acc582f000fe08031390034fc80220810c0300027080020800ceb00587c80a00a6442d00000c80e008001d315b7f4804c080044900a83c80c610fe480186080cf3b0004a4816e10c9200506080139d000e8480305c122c00100802069001b54801497710400040660540008080337f01d1dc8022080011901aaf0803c040c0800da087041b0000c480121ad880001c086e4d10000d8801a084eb170001fc80180e3b3c002408021f50c2ddc800ab213e800240800481330cc08162080d6870002f480380802ff5009cf480ee0801fe7001e3080de080090711d8ac82f60358d802e608001af00f12c801206247800ec08004e10da740801202206c002a0810d81001808802408011454a60008096080452b00a9c4805408051cb003bfc80040803ae1068f04800601fa8800060dfaac002a080224b09a2a8801e0810b2f00039c81a0080e639000944802e,
  0x80016100bbcc8004080510b028c5c80d805d2340030080fbc30001ec80120801163065040806608000590ee38c80d2080095900867083a40803e33049be88268974118001e4c476c00203f24d400763097b00126081611d00017481e8080254b06079c800604613800280837aed0000d880060eca6c00560820365000320801210924c00169f42f000141085d800540806869012c80801e0800a5701d4bc80f05e85b401d4912d240028080022d07106480260800653094660802a0843cc700043c800a210d9800e4080224f0121b080300800371009a508060daa2700012540b7c00fc080011b080029300eb4500122fa150000855d980012408000e308000e902e8a90006080010702898c841c08002d700e20480fa080001f0800047271501400808011811065b0803c090475f000038800603b02c000608007090082a08070135a800066278e74005018ab2c005408013492a87d48006,
  0xae5220037a082f635000854837e0281b0018c27d1f800420410fc002217c4f000245e2ee80006986a0c000e085fecf00016080040823d3d0002e88054080610f015c908008321fe0008e080002b52fd9480383db89c006401f3d4001a0800503003388802466dff0008208008ef2478cc80a808005291292dc800c080010704077c8008080075501c9cc8022080a243001230804e080035f049d7c810208038c9001290803c134b68007408004a333e3308262081c703000c24826034f894018411db04000e080b1b3002588809a074e5c00a25804d0026c080e61b005668800c5c74400046024b34003c02e17c003c0807f6d0077f4800808018b90183bc802208fdcb700003080bc08005db11eb288012080043f080048100e68d00180802ba900df6c8076085084b0002e8805c082a575000680801e08028210a6d14804c08001010469748044124cb400f40812cdf0003cc8020,
  0x1d766c009008092a100285c80fe097d0cd000020805208003ad03edb481c4080011b0139f4807008003c7009ad480aa080bc45008f0083461d6c4c00da0805047013c40804008060d90260408008337e5000c40405a8000601e4d40054080233500a14c80e6061f78007282c414000a083210d0002708014081c41d000c68809c0c81d0006056eb7000180dafe000601f8be0002e08001b10bf07c80660812acd0045a8802a0802b4f04bffc8006080013901768880500800cbb004448802a322174061042d6a400b00801fe1004ccc801c0800b5715089480d4080009508000ef02ce0d003cd4ab84001608000e3010aa08060030f60005608018490d978480be051d98006c4bc720001e08008c302a81c806c2cc07c0026058a80000a08007511d17a4800e941b70002a133a0c00360800151013250802408000f10800a1f00f6c900902bb068004608e6fad00006c801e,
  0x80311900901480100801b2f00288c802a080819d000df8803238497c003008000f1029eb4802a117ca00006213e4400660800277b78608800a2800003080003ba7a1350066066a980150080042d017d48845c0aa250000e12d8bc00780833b9b0000a480460b212800244322d0005608000e501b4f4802a080006b08000ef033b5101840801139011c88817414d24000de08000a708003a901c045001e0806b9300b0e8803808034010509d8800c0380c0004e16a3140012083508d000380802a0803f67000dac80640801edd0219e4808a08001a5a0ac70800e08011d1013bc4804208014cb0e7eb0807255c0ac000c01b1f40040c3861c01c85d1ee404ac0808fef001f54808e02bef0005a0ebe54003208001e70149c880240b765000184965e0001608247150002c48014169f640166080ca8d003780801a0e9414005438cf54002e08130ff004158805c0801a8920daf0800a,
  0xab42c03aa021c50002207bc840036036960007e0822bef00042c8086a482980060080a0b7001328807e080022d184124801e0551e000220384fc00608a39b4014c08037f7000f4480a208003fb06380081000800b57032a00800231769c006a0af8d80086228254008e0800269015300803608035a102d42c80200800fd30029a480ae08009ad003338802e08000f121375c800e080a1ad002d8081d408000f1c7dab8803008d776100002882200800b2902482880a40801f51006df0804c0800049080016f052579000808005ad003928804c059670001ad4c41c00c408000a302e82481380800bb9001b3c825e353d78002c37e610004e1936c4001c2fd15c0020064c1c001801fe7400dc625ddc0090080008b31701c8014080121d001454805208004090130388008080011900e438800c080048b01bb208040cd7d600356c616c401ba08024d90030c0804a,
  0x14fc8c004e08007b515c508803c0801163021710807094ca1000ce5d17a4002208003370206108096a94eec01d60f96e8016608004e1002d9c802025a1bc0096081c53b0000e0826a0801f910093a48096086f30700002081b408000a355756880aa734a64002a08003d11f81f0801803f6a0004e56d3a40016081b7ed0011b880420800c8300300c803214fd7000f421a9c8003008122710004088008080348100345880160800a214383b480600810df50000e480f0080582d0005348006d08000006c080c5d7000198802408029210070e080200806ee9000aa0828c080048106a698802a08005952eff8c80fe0802e7f0af268810e0814513000124821408008ad0027248014080120d008d2c801c69291c00060fa5a80018268128000e131cd40030080010d018c04800c0805cc902615c8066080cae5000c98800a024e34004a0665b0006608014590037b4808e080074f1d8fc881c2,
  0x1fd1c042e1476f8003008012cd4037d8800a01cb240014080075700305c801c046a9400360802f510010c8805c0801a510008e0809a080654b00dbe4805a1b4cf8005a37a1fc00500872c3d0000948066039968000c081802b0001c08028081e1bb000d50803e08010a300eef4800649de78001208e0b4002e08f31990000188014080349d014cc0803a0800f5b003aec802408000c1026ff48054088265500011480261175b000340800869065c888002080267b01a924811e0800067080006d443ec9000c49c89000da032654000c08e96c007e082b0c100005880665cdf640328080013d13e84c83900804eaf0003fc812009bea4002a0802bbd068718800e082e0930004e480040e4294009c08022250112bc803c080b5e700a32c801a664a90001805e70000f008028d904c8e080100f2d00001808004a900d1d0808c06aaa8004e080031351ec0c8006090a900006,
  0x92a8e8002008000a7053188830403c330008ca781f8001077eb7800181807f8004447b580001e0809127000a3c807c081bb810006e4801a08003f1080047f00476900a8081159d000298804008002938039b8801a01d494000c2d940c0034080790700066c80b008004630090d480b403bdec0052082678b000528803c0800c071b099081020800167021f54803c08217c10007d4802a080001f7b98a081c40802fab00e16880120800e9b02644480ee615978008c17a14000062e53f40364301f14006e08000b30ba3d0805a08001b107121c80066c39d0003cc8882800040814e670034b0803e0800493083b3c8040080cdd900105c80424f3b9000360800e2f018c0c806007da5400783af98c0060baf6e400da08337870005c08004026328005c081c83d000080800a08005510064a4803655e90000865f3adc006663eb48037608000ad080033d019b550084,
  0x80792500039081d40ea8e8014a0c68dc00a207bc90000e0804d5900036480181083f4006c8abd4400280800125030da480a40802c2f004264801802b4fc009008738c000a08005ad14ff108092091a7c300004c800a0800185089298800219c094009614ed0800720a0c240538173ff4018613f038002608059ff00172c80100884875000054801e28b1200026080179b002414804808b94b900001c803cc0ef44002208018ad0379f880140801c45003320807e0dfef4001c08002f5040dc48032157b080046042f6c00b00292640034080009512dfa481c412490c00460801b4708982080080804cf302431080220800f7f10f7c4802c01d26400c4095c5c300000c80ec080f071000e9c8030080032b041b8480180800133024e24800c44ebdc0028080320900b1cc808608dfd00114987c5800f608125cb0030ac803a0800371004c388168,
  0x80092f7ca7cc800c022e54000c0800ab5001fec819e0825771000a2081a4681a380018080064d03d7b880120bb5e400620800755047f00801e08cb87b00002c807061998c004e08709d50000a880200800301080063d005939008a093afc002e094ede3000018807408004490842b0801e081ea4300010481b60876f0f0000588390746eb8002808035bf000e88803c080002f24fae0808c37895800180eded80024080202d00c530802a080022347b72c80a00363b40012512868006821a20801d40800359046ae0807e080080f186ebc8036063ff800be047db4001e0801acf0e8ec0800c080028100b208800e0800c730014a4800a15094800c08af8b8001808002a501fea8806e0802777021e7480040819ecd001014802a1efe10038c02d478000617b1cc005a0805d13007778806a03b664023a1bdd70004802e920004808004c700513080140580d800dc,
  0x83e24900005c807e42f368003008487250002c8802e3026ac001408115270051748022036f9000382dee60000608144ad00014c801e0cea980088080025718c5b8806e0a7fe4000c04b344009c8c9d6401f60803455004470814a0800a7f0115bc846e080340f0888c0801883895000b0080264b019f9080220ceb5c00020aca080054080032910c6c0801c2ffa18001a89c0fc002a08079c900190080780613f000460803b71003ad480120ce8e0004808025e1033f9080de0801d3f000ad4815e0800115059198801202c4d401d408d288700002c80f00802dc70561dc802e067830005605b8ec00520802965076500807808276530006f08012080059f016404802a0800469b9a4f8808008000b308003fb056ab9020a08001390458cc812008003fd02685480521753200038029f50005a01a36c0088080024108005ad00b815005a0800853106488806e06f32c0088,
  0x821839000104824cad70bc04b608000ad08000df706649003c0803e09000440807e08001f702e43c803a044e50002a6ab33c003c0dc794000e08172490001488028080118308c26880060801aab00c7ec801408060df0008848064052bfc001208009eb056da88014080043f00d090803408099ad000f7880120800233040bfc80067e5e08000e08009a906a3b4807e02bfa0001e081a8a5000a6c803a08001af153810806017d3f000e6082361500069480c40806c31000414801804829405a608008230b1a20831244bc2c002c08033830017bc801e080035b0686d880100806b89000258800c0804fa5000ab0803808003c703718080483858b0001c01ae68000e0802195000a54802a0800e590014f880180801dc5002338802a08004e1013ed4805808000e9159804801a080260f00dae0801cc3a338007a080128f0040cc802e09fd0800da0801ad5000b84804208003fd38c72080040802c0906f3a8800e03074c0024,
  0x8000ad02f880805a08001614409f480d808016d301cb6c830201a938001c080cb17001020801e08001f7022374807e5ca2b8003893a478001e11bbd4007e080010701810080c60c014c037208001391cac50801634e4ec00c6080099b00fe8880480802e790005e8800c13fa70000608381310000b480b410000671307f480180802ee7000c9c800e2e025000600ce2f0003c08003011c6318800481e8b0002c88053800240800a39bcf27083f6074b4c0166058638000c080011908009a900d8c10006080089b01fdac80a40ffc7c03ac0800c0b004314802a08021f5006fc0804a0eeaa4003c0800ae5019d2c8064748c74002a08000679cbaa8804e0800b2908b6bc8054080010d080048b01ce9d002053e694004208000e30800137156e91005a0333ec003c09fedc10000148004081447700042c800e08038ff0043c080a6080910300cbdc80c60368e80030080674500052880cc0810f07000270801a,
  0x2bacb801f20ac44c033c0809203000c6c8342083693d00046880080804223001df8804608000710208bc801e08002939a5a50804491fe88001e08b6cb3000014800c080049d0e08dc802a08000e508002bd044b01001c01f4b800021a2ce4001e7e11080018080366b002e28801e08013d5000b74802a0365d8001e05ee5c000c088954004e26324800400800e1d02a10880320800ffb0032848010080a2910001a4802a080002508000ef17028100302bdd60006c03286800aa0847ee50000bc8294d6ba4c00f40823147000354810a01df300052080433700dd04822a70385801c808000c550b108801e0801849139304805a08007b50051b8809a0800419016e0c80182544cc005c08cc823000014802203529800180810979000b588002026cb4001844cfec0004081f9ed0004448074808b74003a0800d4f001a708060dc17300024080024b022a28802c0800dff0026f08028,
  0x966ad4045c0809e330066fc8012080bb5b00978080080800985261a10800a080f11b00012c800209f3e8b0000088028080164f006c788012024cfc00542d0aa400120800eb71eabd8800211dcd4001806fe74004622ff68000c080058119f14080507620a0007808002f9008930804807cc600006080011506dfcc8006080051501467880d07a2de8004e0802d4d0157d4807a0800b890e2f888624080508300059081b60804bf100036480c609387800b40da110003003e150001634713c006c0801229001b0c801413817c000a96a350002c08083d50013788046042abc000208006f100627880040b95200006080422f03042c809008133330005c4800c0808ca70032dc80720802acd033fa88026080356f02866480280804cf300228c803c081399700059480021cdb60006a028104001808057070262bc80060800419271d70806e080175d00a94c807801d36c014e,
  0xfaf2c0032911df8003a1a20bc0030080007f0fe394801408018d701363c80a00724d4003e0800745165d6080160a3b0c000e06962800400802da10007988006082ad8b000aa4809608040eb0086a0800c0810327000e88802a0808ff900abe4802401fecc003e0800053080019102ef9100640806c97000258806808011d1003578801c100001f08000472983e1400605a35400380805d05000554801002ed4c0084083b79d00009c80a20800223009a0880600804faf00859880082588c80048080bcd1000e3881bc0800185019ea08010333d8004285ac6d001de88fbb400f061f77c0062080038f01289080a20b8dec008208001f73df0f8801a08005d1008104802a083e8bb00050080044978f80012381bf400080a783c00d2082fa000220443dc003003084c0080042e3c003040e5cc001610ca70004a0810c4f00052c80720800655170858838e,
  0x80028d4d61c080325526040130080071301e63c800e0803509002d20801e08006cd04f75c800a08070bb00093080262040a4004002bb54000808002f901289c803a332ac0006c080033d0240788078080096b007de8803685ed2c000c0800b6f00ef348038081fddb00060480820813d0b000780811002906002a008005d1002de080ee3ac0d401980800b1504905c811a080118d06e1608030080044912318080140800bb7048e6880be59de0400840679d4003001b42c006e085ca7900002880b20872793000084801a08001cd1b7000801c02614800500884fd3000098800c08014710036d0805a08014b70d045c8022042b88000e0347fc00640806bdb004e9c801a0a1b000054080ddc50001e8807e0a0364000a080ac7f0004f8809208034bb00392c804c0408e400501c23ac003402040c00b0080007f598cfc8312080042d005900839676fb8c005a08230650004a08052,
  0x80daf5000104818608003e5063268812014baf800060881f3b0000bc8102080871f007a18829a4fe77c020a02f4e0011a081c9d90003ec808214e06800060801edd000e0480320804b49001fd880280939ab700001880ae081250900042c800208067df0150e8804676e21c006051c444005a17473800320801445087e74805e0800dd500da5880240754e000300df140007801d490014608397550004ac80ae08000fb019418807008055510136c8801e0ebe9c003603aaa00018080671f00aef0800e475dcc0052140250001a08070e500678480d00828ae7000a2c802a0800295b08f3881167764dc004002db34001a08001a50e82e8802a080509f0011bc80460801d3f001f68805a0801e2501c1c480ea0800b930d1e8080ce08119a700085c800408003370053648044c65f8c0118080108500213c82cc3214e400060d0a80039647132c000a0834dfb00024080c0,
  0x814eb4004e0801181003d688012184314001a0800277007a90801c0df5780002080062b34633c80420809c7f004150800a4871dc004e080009708000c703b8e1002a59e854000c08285c500045c800c080138b000bdc807890fd5c003609a080000c01baf8000ea01954000404857c001e08094010002b88020096280f00002880300239c800160809af300f03c8012a03d88000e080151f024a24801c08006a3131ab4801e04ec78003c08012d1298290814c0af8e4300000880c08e376800040802681003210800c080005308002e70602e901260800029080031322a43d010a0800dab0b006881420800edb204a7482188c82f400dc64f95c02ac08003ad00426c800206aab0004601b174006008000c703e01c80140802e0700f67c8018080582b000674805401f6240090080100f00c22c803a080056501c1108018080083f013aa0803c0800a610224b880180803cdf003d38802aaf9d940050,
  0x426fe40144083527f00006c81504ea9bc00140a0dd550000148030080137b0039ac80465f64300018021ea00002082976d000284810c08006498f376c806008000590b4b1c80140e7074000a08aeca7000018804a0c3b799000004800604079800160805209000ce4801839e79c003c08012b5351c9c806208102370004f081b0207ad00454089e1670000488014149a20008e08005db50255480060839ee7000078804a08074ab0038ec81260d9ca801ec0df700001e08018df02092c803468a9540030081870700030c803c64ebdc00900809ce90056ac8068080be93000694800c08009fd039404801c08504b3000054804a0f881000a6050acc000c08086a700da34801808000e922c17c800823e3b40070080074b0025ec809c08002574a9e44807808000a308000df09b58d00143f997c001c081834003c8705340066228120019a0800b47008d7c81da65496805da,
  0x8026f5007bf080620e3834001c0574a4004e080082915cdf883a407855000580fd62000420801849005de48536ba9bb0007e0800d7904e71c801c33855c00300c905400123a75f8007a01ce440012080315d0358608024090f68003c08011e7000da080228b4c04002a080013d2bd478800e425a8c001c0804393055a048030051144006201b3100004081ddd7000138801a04c6340034c7b384003e0809b7700047080fc148bf8002e080005308d75c81ec098096500000c8024080029306ed9c8168055f5c006608180170005a08008080642700173080600808eeb00a810802845cb4004d440d14800b6080094f0120a4800608002870148a08042165e5c00422cfd580094a4a7b0004a080bd5900173c8010080438b000864800c0801613027894800808010af0011848036080df67002a88803c174cd0002808ee90f000060808a,
  0x8051f5024c00803608013df022584817a158a60020008102fd0001a08106080227302e05c804e025fc800020802c4100b854804608023ad006cd881460802f8302ad648078241b34005a41caf80054080017f00e890809a08007c3d508c480fe50e520000a085a23b00005480060800eb7001d40800c0800223b090288008268c28007e0801feb044a1c807e084a26f0000a0811208034af0044dc81e008148df00018c8008a77034000a080dab30001f880b608031a9000e8c807c08148a30024fc82fc59089c004601a5b00186077a0c010a081034900137080400803dc10080108038c9ff200064080f6670005e8800c0805e2b0029408162144f3c00560a915000b4080489b000a2880360812e27000364801e080cac30002c080180808023003050802e080244100309c801a06b30000760805e2d011cac80740800a63094b448072039028000462d840001e080210d00171c8008082235b0003348022,
  0x90087700001480300807c19000cd4800c084fba700008c801208019b1129a88802432171000280806839013c8080e60643b4002e330108009002ef3800140805f1100049080e40828ecb000478806c08005c96c5b1080123fa864004006e25c00022afb78000a080005908001a3121465004e09d5d8000608010690ab594803208013af0010e8859808008e9789d0880800817e25000bf8800407f0b0006205774c000408004a90360b4804492c974003a0869d1f00016880080744e8000408005cb008a9080021707c40022a53b58001a08002f9080044f00a91d001201dd50000a0806fe300444c80380800db701afe4812602db2000582f247000aa381e2c00280834de70001a480b608008290963a0806c08001cd00c238819e080319100a09c80360801a7b120920800a08022670019a4809008021e507550480268994a0001c0f46380036080061f0c11ac804eda48a00210,
  0x80050b00b400800205afbc006c54d4a40070ab4584002a08007e10dcfb08060080018d397290807a0800e27047a348100081ffe10002f4819a4cea48000c080025f0c6e30804e047ca4002e080010d080014b03d909002608032090009348058080013912870c80120802c810123488006063624004a09d3d8027a6d5a5c009208034970717e0819c084644500016881f4080033b08003d100550100220569c40038588f04000c080015d08004cd01409d008a360e20002202622c00c201c4d800227bde6c0030081897d002094807a099c400084066ec8000a08047cb02db648018230e5c003e0268b800280800b65001d88804a1be8f400280800b0306111c8018cb5c4400062e591800e60842a5d00004c804608008a5001a108008a06660002a0a3aec00b202f35802a6080049d08e83c81f228d56803565e1f6c00580a73640014,
  0xaf0bcc003008005db03ecdc801801b56401b60809151006f1880327f1b4c00d63aa088035608063f50008448010080066500a6ec804e055740000627bde4000c080033b3f96848062080609d0171b8802e08011a50089dc80302c64e4001208006535ee228804a0fbd64001208005d50f1240807609af74002a080064d31c8008008086f77b00005080120800be100197c8036291160005a069d2401480ab93c02c46a8b34001408003c759f5b4801e2905100078036140004c08002bd080030500901900da08017330aa314804e083232300011881fe080040f02254c80a07040f400660977d0001a367bd4001808006bb100d4480886129240050180000d6a6edc8018230d1400a8080102b0b0fcc80d00803f3d004aac8006080946d000570804a06bb9c004c0818f6100170480cc08010f11d808c8032027b080186080187100232c81fe3a5fe00070,
  0x802c3500a5f4804e091768002e08011f50a842c80021d9908001c08003d10121e08042c73974000607e9f0005408003470076f880140283400028519b70000e0801ec503bfb480180500d402880800d13088e6483360868243000058820a39ccd4004208014750b65308078717e60000a0800a310619a480c00802507001434809208000c708002591485890004080005908002a5037c21000c137d78000663110400180a6f8c0114d0ce2400300801b650131f48018080088308e194801a556ee0002a7ab4bc004608001990ae9c0804808687ad00015080980805abb003080800608009050081ec802219cc5000e0123b90010e1d79040004107ba40002080035f02a5c88022040a1c006808052970004ac80103f6594002a080092b017ac0807a0801ab10a6b7c803a4558f8006e09595c03ba6cc388002234b6b4001408116590031e48034,
  0x91b31000280800c1127f60080aa0801d89083a0480a8215e4c020a080269b055c5882100800653a1d698806608005b30058fc80a2080b4e500495880520ac32c006208085ff000670801608006c56e8adc802456cc64002ab16c48000288ce34003c8971fc004c080010102bd7c80a2080089b333ed0807a1cf47400a05a12b401260801b9d1a841080542430180050080b2c7002f68810c22c77000800800d55248350803408007d3229278803208066d1015af4803408495cb00014480240826b2b0006e4800ec4c358002a222dac003a12bbb001f4080947b00a74880280800665780a08801208001af08001bb05ed95001e08001254d64a8801806bdd8000808003df003f28800c080011b7cad2080880800133019d70804a0800fef0963ec81cc0804e17018edc811c2bc77401d8206ebc003c08002cf05dbc48066080e681006ca88062080019932e36c80820803af30654f081380800a970537c080b6,
  0xbcff7005dc08000b3271c08800205df440084085560d00004480040800b230116dc8066080010d080028d0688f9001806a0380158083189b000058802a36347c002a02771000582d5280003032292000360a236c0038d2da8c0006040d780010080355107267880de50c16c003e0800e3500cc20804208151750001f480160f0d50001a080083316b5bc801e43dd40002a0712dc00ae24eab000580f53a0012e08020c5002234813e091e9800be46119c0386345500001208015171a4b848030080033d08004c100b2fd00120373a800b40800503774d308010080585b0104708054080103d002268808602378c001008002334fa3f48066021570000c0805cd10013c8804e7e912c008002fe6400520b59c800c60806c5b017c4c81ee080085358d83081a208001fd446a2480360801105002f40800e01e38c001008cfa01000084801a,
  0x80485900648c801208010a301a9408006080289f00a0ec80180f9c0c000c086b4070001a4806208025f700909880060fb98400120800119128bd8802e0d7994001e0b97600066092e8c002a4302c0000808001c956b490801e0fb194001e224a980078085cce30000c88036b8091c00180c025c00406b36ac0092136388007e040b94029a0800c2f0ef768853208019ab00468c80200641ec00284683b4007e08005f30400f88032d7d71c006601ca4800220800eb14659b4803837139c0066085f6510000588058453a0800300dc788000c041eb00018080b82700126080624c0b8c00125fd86800400801ebb001de880782bba08004e083f9bb00039c801a08000c108001f301e519002208034f10005048026080091d001b588198101308009c0800fb337d740803a37827c001408bcca700007c80160817e450005888114,
  0x56dcc0042080015b080025101f3b1004a6524cc007c0e9364001a096a9ab000010804286ed540004080139d001104804a0800b5d1111d0800c071d68000c08011ab1073208010081fa35000600800c0810dd10007088036080204d0180e480500d490c012c0802ed304fe8c843e0816fc900048881f28a9584008496b41400544b3c5c0042070030000a08079930039e4801e080006134cce0807a036ae4008e8477d0000e041524005e175e4800322588cc002e0808d230004c8806608007510132cc803c05d08400480800a211ae20c801208004bd005a00802a38208c000605d120002a2be06c002a08002e340d118802054c2f800400800e9b00925880060800c0b2396f480142a4a74001008047350004ec865c08318f700025483c4087b43d0000248002080017f00c4a0804c0803a510056b8802c0800b2d0034908040080005302e53080240801ee300dfc88042,
  0x801093008364802408007792077bc807e02df00002008023530160c0800a0885e0b0000fc80440801fbb01cda4801e1062880048235e6800ac08000bf019e00803c08029a70097c8801e06441c00d89a03bc001e0800cb910ed2080140f2a0800840804723006e3080426ad5fc05040e413c003a0487b00104082a94d0000c880360824d7b0000a4804c080015132c3dc801e0801a93037578800c0800581004350803207c62400161c01400012ca4604000c0877a7f0000fc809c01cfd40008066fec002a7208a8002a80c8c4001c080157f28c83c81ee08000df01f10080ee05241c018808000c50aa044801040725c001e080059f005d48801401b490004008000b308005ad031ad1019e767ea403f205d290000c0800359126b788004089b50004e05412c00300802ba50120fc803c444abc003e01de600012080082300292c8004,
  0x801b6515b1c080501cdae00016080115902c51480960800d0f002ad887560800a3d3f0da4810e080004f236b808018ae7e90003c0338b800aa087cfc30000ac802421e8dc00360823f5d000110802e080001d201354803e1d7308002408000e50800481012911004608001eb0337ec807a08007b5423bf0803c0800a7f150ab88012024f94002a0813f6d000140801c08020ff005bf88002ac2ac400300814243000124802a0806f9b0005f080b408000c708002810617d9005a08c3a0d000064800c0808eb100032c805a5d0a18002408006cd0482208064080148d00fc78806e080159100cb8c80420833d0300009880067a470c006c07c26400de0643e8008e0c0894010a020e48036c0800ab5937c1082ee733894004c1942a40032080015d01709880341f5d500008080002f08001fd0eba01000cdd8058000a9a0044000c080033b1d7a5c80420800fa3003d6880cc08000352348a08042080013d01f734806c,
  0x100002b068b4480240804b6d000a4480202d913c00527e20280218cb381801d8129918039c0809faf000a8081020b76b4003217ec5800a6080029302de34802a08011ab006888800e56c44c0006080006b0800305045d31001e08a05c00660802fa50198b880700d71a8000e1c256c005a0803e8100573880160803cdf0477fc805a0800a8b0cd66880442ff4b0004808002e3018ce080640ade08005c080074b182a2080fa085e22500011480f2221a8800fa26e494046404cbd402c8068b14003e080416b04bf80800608002c53e05f4805a082e3030009408022c656f400123b9d18007a02b3c4003a13e93000020249ec00068f31200024080321d00dc48801e0cd241500000480100822319000ce4801e08000c7080015d3f7501004e06684c0096080017f060f788068d48228002a080c8d500236c805e08000c508a52880020802dc7002e7c800a,
  0x276f4800b004c588003a1dd474004408013ed000e9c81260800301018f2080b80803307020bb08126081451f001ddc854e0f6928000a8b0b3c004a37ebe0000a03b3ac006c0814e5d00141c801a081ab8b0006808018083afff000070802808002c5030600803208110e1000164800caec58c006a02913000ae08ebe4007213df10009602fe1400662132e8003e0802443017e9c8058641a54003c081ed130000b4806e080c64f000208805a080109d012afc801e080197900dc7880041f2f00001a08558f500008c80d2080010107ece8800c080097700227082ee2c0404002a08038530005208088080156701617081ca029d14014a08222800522f56d400681ee7bc00ba18c7c0004608332d70001a4800209a96e3000010801c229908002a027b1c0002323120002808117df000630801a08000b5018fc480520887de1000048805a,
  0xb8410000e0f8ccc00100800f67122d548038244b04000a08001a3009330805c06944800160ac8d7b00000c80320801edd0010e8803a0801241002ba48030080004904c37480080804b3100293c8006049aa800a00800449005f58803c2fd8a0002601deb401243fdb2401440272940020080065503cd0c8064080082113df1c80084c7d440066080044304f6a0818a08021b5133f14801a6bfcd8058605ec140008080f5fb0002a48012abb2880048b552a8001030a6c8001412374000ac0800047080006b090949000c081cdc5000450801475e46800c00804fa90006c880040287a000b60bd0ec004e08000bf01322880060804e3d00209c800608040a3040100806602887c001293d4b0001602049c0020496f6400a608028ed004b7880020812d0d00052c811802025c008a08001fd07ebd080540807f430033d88068738d780028,
  0x80051706c3a4800a0803611022650808002d950002808003e508007ed005b810098080013908006f7015b31004808001b718eb40802a08072e3000434801208042610003c8803a0800527057c9c801808003b9003c0c81f808001b108004a9013df506e408657f10000fc8056080184d00c14080c4250d8800087e4a08003c0465b000109e1db00032080020900d85c800408dc97b0000548044024cac001c080015103c0fc80684d64340010080161900483c8006084086d0001088068083cbb10006088024080752500487080785ddb20004239952c0012204718002e0394ec001852ae14003e09149ef000050800408001910733c8800e7bb1040024270a84001c0d15a400086d978c005e0800a750039c0801408c5171000068802e0577ec003225bf9800f408bebbf000030840408013eb0016d8836c0802d9d0120d0818a08fa3ab00002480e607ccf0002808025f700522080242e57680024,
  0x3e828001c60338ac008c080154104f21480221794a8004a0800d1f002eb4806c1a386c00121456e802f208b36ed00009c83aa0804b3b0020308046080020b01dcf480080864f9d000044803c47416c008422a45c007c080b52d005c3480060690f0004a0717ac004c0804255001cd48012080013300c7208006121e54003016374c001a080024165fb4080640873b7d000048801e070d9400ea080018d00da2880080802cb300377880ea08045610312d480225c9c40000e39e0d400300912bc015c0800ffb0104bc86241977ec005208002336664e08084d05eb80012080006727e2ec802607f738003006de080046080092f01323c8066080217d03b5b080188fc9400036080035909ffb480540800347052374801e080326b0018308032080247d11853480580808ec7001be48014409fac008a2b8da000520989f4004e4585e0003e,
  0x71400007808782db00003080420e70e4004a080a1a500141880c40800a6f6d8ff08078082bf0d000a8080060802ccf006bdc806e08001a300e82880060f92a4003c08008dd9489dc801c0804997011d24800e0802a1d007c40800608af12100004c804038445c004208000a7045d5080a223c274007861fe540012080025141401880b40e64300036cc34bc0006141c1800062044bc000808045050023ec8016080e621000210807e0586ec000804b8e4007c088409700002481403a5f4c01cc0801f9700a70480c0054bc4009e7fb00800340a5510005008006470032b08040c7b330003c03628800b408020690912908372080016f29d81c802008000e300fc04802419c75c0004080e401002304803e080022d31de008064055cc8005aa5ec34000e991b98002a03497c00181aa1ac005a0800199020090804c080035f04b618808c,
  0x9a2bcc00220b5cc8000c08002cf024060807e11090400023a68200010080003b08000ad9b3401001808011f500afb0802677fa74000c08032d109682c80603a71640018069664003a08002ef4c25e8805008a3a35000028805e0802d4900737481803ab3fc016aaf9df8013817ee88012c08034ff00b510802803b0400078081923700057080380805bb10018e082f80a77f000425a149400620800cbb0bee5880280800823aa3ec8802608c06cd000014801608233b30002a0808a08002e30065f4803c4c87a400200be108b00000480280800c7701425c80500800d1300fb3c80420585a00078080035b044210805e080098901a3ac8006080069d00277880145e10c000280804a0f000ab0800208002f505b70c808a01be48000408000b308000c1470b51001e080043f04659c80f8290a7c00160c8bf800960800d5500447c85e40cd42400de080316d003158803c03c5900028,
  0x2e3b5c0034c5f5bc005c0a7aec006a08000d3749f888254195e300028082a4fd000060801a08009f7004bdc800a07aaa800020802b2705070480c4080880300024c80140810b830032fc80360708b800a61d657400f6080f529005b80816e07fc74005a08006a162fbb080080800ac111c66080540692480060081d413000fe8805aabb5fc0282080756b003d4081800806faf01dfc080a0bec6800006db3e7c0002080cfd1000790801c02857800c203d9e400280b982c0080080011b08001910dd2f50088080173308715c804809309a300003c8048625e54000c42c57c00085b61a4004208399250001e880ea08013c30035cc801c0d86e40234080134901d2d4803608298130001388006073b3c0054080049302c3ac802a2c20e00008023b1000b80308a0001a080556f00aed480d8034f4c006a0a3818012edae29401c8,
  0x8010250028bc801a0805381005188805e227ea4014605a4f00294080094d0c81f8819c080009d0629d0810464a438003a035394006829fe6c01660800a99104d4880ae0803eff01113c805a09b568001abd15140004080010140a1fc8050222ddc0090080018508001af016c35008808188830002c48018032cf400b00808d0d002e64806a36d1e8004808052ab02d1c880420528cc0038a842f4008a17014000300800151080032b0209e100b20802f510014c4800e07a960003c0a00d800e82d9e880026083dc790001c48024089c77b00001c812602f6d800b2080042d137e1480c6022a5800ec55ce10026a0802cff0072a481ec58774c000a080eccf000270807202c8140014080bb270009ac80220863823000060803003a98002062ecd5c002e0804a410025c8803605c9ac000208026530078c8801c0316b000060800cb900129c802c,
  0x801c4511c0cc806002ead40028cf461400a8080008b056cf4804208002650c2b08819208029c300470481926f0c6000f20814c9b00022c813c5c475c002c432dfc000a0a45c8003c084388f00006080360806943002afc80660801ec7026b38801808003470ae46880f008008050c9648800e41e0f4002e08211c100042080328bc934001022c64400800803707002f2c802208000fb53b2788008087b00d0000c8800c44dc1001c008007f71520708072060384001a080149f02fcd8804608013870339b4804473f40c0054080184d02944c806c08012df09bb54839608002950dfe688196080b4e500015c80300839cb90001ec80c80cc2ec006003c3c400fc06690400160801fd3001488807a0c5808100000480280809a5700e16c801249b750001a01ea6c002e026be0001808022750a4c108002080085300814c800c084d45300004c802435d9740004694884003c,
  0xaa3d400b866f4740078080bd4f0022bc8140082714f0000ac802808001cd080052900c475001a08001c192c0208018080560b000df080041f762800203d0b5800360245ec001c0801b83000d44800c0805e75006b4c805408006559bfa84803623e45800d20803e8700761480f201ea30005416c298002e083e8b500014480380801835055384802808048790006cc804e0aa4f000380801de1000ec0837e080e21900076480100800517c3e1fc8044dca3b4023a133808018491cda0029c082d77500072880480800175b03128801c100006730e160800c080f5db004998800c2ebe700024080028700871880d80991995000018801205fc040006025608005c08019c7000f50802208003cb004a9480d2058b180054080023908002e7050701002408002510187c880680c9e98003408001eb07008080020d0dfc006c080037700e5248198081e6c017408016c301e71c811a02c5280006,
  0x80df5b001f9c8090081fbeb000784802a050ad0001e0ceca4000ac88e0000269d57fc0010080264b0040a4800e08433c700026880288ee1c8009c08000df0686d0804a08005e70030dc801e121be000162ca4ec013e086780d000048809e08004ff36806c80ee11bfe0001a196d54002e08000251369b0803288a914004e39c71000b40800eb90e5478816c082170012e080050901198480b80805b1900183c81e2093800013608002bd65ed34811c55667c004008abdc000608002872088f0804a08052e5005bc4805e2db580003008000d308001750302a1009e85b4b4002e08045ad0006a880301c43b8002417a36000e608000e5080010103d2ed006008000b30b59fc804c14463c0026999830001e7b6d6400781ba33401da0a8c1001fc2e6ff8004a4b0f4c001c132ad4004e08000e30a16d08198046e00021e,
  0x80061f005a8081f24a3dc402be0805e7300116082388c469000080325a000161df514001e08bbd8007e0395c4001808000ad014bec805c08019ab08f6fc8046239ec80062a55714001008004a3007be48006080210d004a5880081b21b800fa08055a90005f4801405ac4c01960800d03070980805639a8a4002208002831695f0802c06f488006aa19afc0084080161b09beec800809df54002a050528002208010e700168c806201cc90002a0822387001114812001a95c001008031270096e48048080086912a9bc800e0526f000180800469023b60800408043a50004f8809c039060000c081f73300007880020809301000bfc802e0802a1d026da8803e0a1997900001480be1d4390041a0801669026f3483d8080a1fb0047348116158de00010080052903bb80805002f0e0004ccd9a28001a080009708002590c8655003a095fa0006e,
  0x80d5670030a48348080298f00770c801008000c7b1b4e4806808027730d051480121c4ea800d8086e5f7000068801e7b2e54002802f6c40056081794b000340801c021df8007e1da5f4003e08001c90d06108022080116304d34c8062080017b0147388010080008b080016704cb490054235ec0004202cf9400aa08002770eb8288016080220f0106bc802608009ad002270805205f49c01a6080036d25390080be080134f05d7ec829608122470042f8804c08006df086c4080ae0800151080020900bcdd006e08add804240820683000240802c0802afb000b088048080006708000954acc490048034ce8001001ef180036331d7c003c09348c003045f63c00080dd5fc0042080269b07699080100800d7900dc50802c08010c905e64880243e8a50006408014590029b8805008032990019788190084a08007a4f19bc001c0800779006b1c81347f1a74000a08001910382e0804a080ace10004cc8066,
  0x3d4d0000808017e9021d40801208003770098b480640808245001c2c801e685f98003208185400660800815005488807c0800089080018502b291003802198000180d1410007808071210024a0801c080044509f7c8808408000b3080016101d1610008a682500132243a7c001077033400d80800649007d6482a008013ff005bd4849e08027b90e86e080500801b311b44c080180800d0f0077f0800a0800115080017504a85d0024080003508000b59ee945003c08e14c0056080025f006ef080340800be101324880121b31a400780802b8d035a0c800e0801f0f13d728801808167350005d880180808281001678801208024dd00c40480c608010f3020258802a047fcc005a0800d1f012f2080781123d0003604ecf4005a080026bb5d8f0800479f99800cc08004e117ffd0806202164c001e0804adb0023f0803c0fab68004e08005c900855481f6c0a8f000800800a610c30b0806001ac30004001aeb00092,
  0x80020909918080da3bc35c000a5469a80030186258003608002b3021eac801e08dcf970000308032082910500016c802e08000430a2990801e08008cb00d494800e2baa08003c028720015404753800f808007e100ad18825601c3a400c2080357d0074f880360801945002dbc8024080b03f0002ec80960800c8900149880ba09685c007608004631ebc2880240800137074850800808001c9018dc0800a0800745006c9c805608004cd0344008034dbfb28000c1fb180004e821e14002608000e90164c8802a05eb64014218e04001c260c2c4020a0800419080043f00b2f900440800529005c2080420805419008f2c802e082ecb50000c0801a08e5bc100001480280800137080035900f7bd008a080014b3168a8802c08000a70184f080ba0802513034d448112080089b6ae28882e40813c430001f0801c080060701cf9880900801b47004e18803801bf58002a0808cab00055c802a08005d53bb100800401ca880054,
  0x80009d08c48881383b9a58009c080094f0176908010080052900303080120800ac10015e480300802b31001194801e1b07b000020803085001f0c80120800043062ae880540806c550003a08022048e94007e080645d00042080242eee8801bc02baa00120080001d512e2080c608048190012fc804a0804f63002740802eaa553c008c06ae64001e08003f502053080720fd43c00d0080230300084c83c608012fd001c80800c08128e30027d8812c080017f080023904c7710002029a14002a01bda80018080009d0228c8803c09151d500001080160bce440044358a24004608001f30f72f0801816bc60006208017270e56dc804e07984000c008020ed02e540802a0ab1ac0048082963b0001c4807e08008dd0cec2080549bcb7800541f909002620808f3f003a4480205a7a44006608201d7000c40803c085fac1000098808808006f700328880480800bcf1c9c388140080705100822882d4,
  0x5f8840022080444b02aac8800e0817daf002b1c80840935e810000148012057160002ebcd9540014034574004e08005b306b50080dc10f0c800380804f1900aee88046080004325d91c801a08a0c8d000038800a0802e97006624804208056b100078080120804b430076a4802c212e6c03c60806037007e8880d6248cac022408000890e0074800a170bb000ae030aec00084c55b4000608036af0711288016080000b080052f1c8cfd00f2080035b07df68803a0800335004e84804a04a2a000123dcf9c007608067270199b080300d5810000c08083530013388002081b1cd00115c80063ec00800340db0600012080006708001f7084cfd0038080690b0002ec8088456654002c082ef0300025480ba081036d000d7080042187a800060815589002814806c039b7c0476030d18003c08005cf2ca1a080161276d400320800f5b0013708046080230b007af481e808001010800119038e3d001e,
  0x334a1800c40d16a0003c1215d800d408130ff0002c0816614a6540270076b6c0024080187711a42c800ecb23d0001e080283100533c8012098450006c08000b5039e68801cb0c1c001c23c4104001ad3064800220805ffb018da48038080236303d3848006080da7b000208800c04337000120f19dc00340800abd00162c80084002f4016c0800b5d008b5c82cc0200e400041b273c00e00831e9500007c8016080090507ac1080080396e0000601b1c40040de201c00d408001250c6e4480fa08010390084a880660953dc00080c9e14023208a8edb0000d8807e08028f7000fe4806808008c300499480600317e40052082ad670003488026251e7c002e0800097080033b02a7e1002c080112d0157b88004020e80018c080195b014298805c085f16b00005080a00802a550964b0813408002931252b8800405d300037208000490399b48038,
  0x572cf4009e2882600004080188f0f0d088012080263501154480207fbd24006a080013d034e6080380801537008590801008006ad8ab5b0805408002950a3c68801225b9fc006208000c701cc00824608004255987cc802e036e8800860801145381a7c8016080033724eb20801808013d90504f0807e080def100063c80181cb1ec005478527400480800c91063f6c8014081d7cb000094832435187400d2080068300d8088078080017b0128f881500800871018278825c08004ff17aa50800c0802d1f00b748800c0813c0001208053fb0017348012080138b00175880201059c8002248bde400145a5a3400900837b1f00025480820800d69002b0880840801583003a20803e080370100653c800a0803853001650811a08040430010748038106f940070080108705bd948020083790d00013c803608002dd04e92080285718300048080094d2a7b008018080002b9f183080600800a21024630805a0cafbc013a,
  0xc9fb54004c1cbf0c00360800e8f00b0a0802a9b99c4004e13d19002120c9a9402ce08005090ae8d0828a1f9e740016434c10003202363c00520805bc9003ee8800e080025f03e3d48006455e000018089750000408001f7c08388811a08001fd019d04801403803c000408143d70022448018080a9850007148024080fb2f000174805c08013670434cc81f84c549c00a65a0168005c0801517002a40806a08002e7a186a4801408ea0cd00005c8028158d5400720391500024718de8004a29132c003408009c700c87c8006080001f0b1e40803e0801e13033bcc802408014bd04943c80540286fc00a609d428005030ab580004080153d00ff6080841c3d58023606c76400180800083041a0480f6080083f007670812c5bd99801da04e4f400ea9bc750024605d8cc00040925bc005401e6fc000c,
  0x44da00156089146300010c844a080045500f22080060801085039dc4800a0806d27000fc080063f20f400a80806371024e94803001d2a4001407ce5c0036089f57b0000d0803a08a1bab0000848060080386f01f1f4803825c414008208171310003d881580802581002488800a0800aab02a99c803e0801b65013178801608006a107424480e60807603000e508024060998009a082d8b700072c80300409d4006c0832c51000114826c081667b000a34804002640c00060d5df800560800c6d032914800a08124ab000c7880c87d7688009a0291b40246072d0800d20803f6702f81480140801b9102ee6480fa0800d2b313f0880260801d5d12d03c818016b404003002024c009653dc7000ae08002dd16dcb4806408041bf001014802606c22000100321c0001a08004d500826c804e08013371b895080a008035510082b080660809a4f00323480c80800b6f032704816c01bb04002c,
  0x8000890800a6101a57500e40802527003eac808a025080002c0800cc701a438878a1739c4014008dcec001c08038d50018b4801e08002dd028020800803ccd00070080064d009a50804e080003504ac048002283d30001008012af0058508032030f7c00060802875029f0080060801efd017e94805a08011e700b54080340802291000be880380806785005fd8801e08013f3005dbc8018080359b001fe480ba0801b410110c8802808026c9003ac8803c149ac0000c2da48800260605e4002e0800d2d002a00815c02cce802cc08001c100ab108090584570004808017f300100080461dad740038080006708000c50472ad001c0803e33047a9c802aa5ead800bc080050901df00840008000a3080013d2e8301006e08185cb000ae4801008001151401b48036080ef6b0003a8800609ff6c000608026ef02a480800e1d38e4001016377c002408000c111efa480a4080023300c34c8028080021d17673c803c1b8c340026,
  0x8000fb0800167010c7505d608015250b3748800608089d100048c804adbc36800100800a21aa7978801a08cc017000014806c080ca09008d44800408002590e1894800c0800191543d5c8006080836f002fd0803e080503f00c57480161618980026099fec000a0805827011bf880023bacbc002e23269800a4080103f0c3040803c022ac8000a05b9bc004408012cd01fb8c80160800097844200806c081400b000e5880b008085f900abe882c208020e7103c74801a08001a307459080125fc2b4001601c5c0002c16a9780004080024b1637a08024080040f00f79880e6190c0c05ce142170000c95eff8003827966800460800ae50fa314800c080059301bbac8012080033d09fae08014080202d1165a8802a080008b08000e33477a50030080222b0007b48048032f14003c0640dc001220dce8008e2a60fc0048080245f00228c80f8080003d1d0434802a080de5b0002d880c60800eef0027748040,
  0x1429c80044080281f0c2380803401bc480080080021d009538800a08540cd00003c8072080002f08316080380803f6502b570806608e962300002c801616c5a8016208006a10a4ebc815008003fd057cfc800e0808c530005d8802a08de563000064800c3789c40006021f4000420800ce56051f4802e0526200066080042705bd1c818c0245c40072022068008c171e000046151ca40002080f4df0002f080249d25d800640807019012de0805010ff4002f80801c2d05aa5081ec089a6ed00010880200232e80054695650001808000590b4f20800a01c4ac00021641c80004082e9670000c0802c080023b01451880460803ba700ee2c80780c210c001e0805b00038082aae50007c0800c080134f004948805eabfeac004a094140900003880ba080260f00227c82048cbd74001608003fb040230813e031434001808013ff19ba5c8056069ed80022,
  0x48805c00ba080004708000bf15a871000a08001e7080044500c9e5005a080357b0004f8802408001d3051cc0809e2a5bc4002e0801169000fd880320809ba700b77c81000801d5d07d85c80b41ae26c00aa42dee8047208006f108493c8032080800b0001c08018080e663000fd080580800a8b00906080a808163db00093081080800d6911fe80801e08000f11af1848044080074f04969c80220cde1800fe1846fc0096d9a510004008002cf0372f0803008039410004b080320893895000064802209de780018d279c800140aabd000a60806cf5000d4480084cd24c000a01da00006001dac001fa080891b0006ec80a6803400003e08135310002ec800a084ba5d00003080140805e1300056880481abe38001002bf9800aa08008db098c7481ec080109d00190484301991c40050221a1c000608109e7000aa08016235194002a32b560003c1107780006125bec002a,
  0x8238b5000a1c80a2080045d4a75908058083213700018080320806fa30003148010060aec000835e08401f0375444013a08a6a8d000058814824187801ce021984005a0802353009bb881920802c170056c4806c08071050026f4806203b038001603b4e400320271b8000c0800c5b010970807e080016108001cd03cc45001208000d308001a3185c51003c08007d3002cf8802a08019db0f768480c0080044525f354800618000115d9b388084023a50000aa3e3b400960807f630002d080fe0831e290000bc819e08448801ce0800b6f001dec81ae1f48200012789c84003c0803b5301a1cc804208318a90000c080322a31c4007c530b140038081e305000e6c837815f7dc0016260148002408000e501b9908084080103d01b4f88024088fa650000c08020822f800004c3c3d800060db5c4003e080c8ef0030b080640808ef7001308823c0f0f70002408003f50089a88012,
  0x80f9a3004b3880a0092ef1b000018803852ee380030672158002a0801949000c4c80540800cf114806c805ec755a0000c080033d011a1880543126600014082a3b5000538802408058550181908010c05a30007208492cb0000fc808a0804681019998811a080726700d254819408970cf00004c81b008027c10034e480340801af3179b7480060f07c8000201b724000406b94c0006029130001e01aff4017c080003b080004f18266d0522080545301ac688012080051501ede4806625e6c800360ff5540016080033b020c1080300800067080018d2ccbb100a218f6b4004a1d3308004601c80c003603c8a0001a08eff4001e080074f00619080040803865019f9880180805a95022e788030089d78000c080033500a4408050080334105a2e080280801fe7000c90801e080012508002570150fd007a082e4210005e08078038d5000a6080258d0038f4802a02a9f000b406a848001a,
  0x540b640030025f140036072618001e08001a301155c8032032bd800340729f0004408001af037238800a080df69000114803c1cbc3c00e608000fb08001eb044331002a08227e30001c480460811eff003690806008000a305f3708036080029316dd248056022f88003403e430005008074a7000890801ed8238c006a034e00027008003b300d9e086e61ee33c000c17497c002a04c778002a203d8c0004080043f00eba48056080531d012aa080040367c80086080e6ef002054808a310c180064208230000201f8f4000c0817dfd00199480360b6f71900000880160802d9d04a7cc80081298a40016023a0000485818b0001e0800b6f00588c8008080062f0191a48012080065500cb00802808082f9014130805a080e63f000f0c801808002e30064bc801e0800f290930f0803c080009d0644588006086c0590001bc8024081473d00237c81c808001a308001d3010eb503e6,
  0x44ef3c01e60c86e0000a17de64001899c53400540828c69000cb4803e08107950024b8830a080ac1b0014f481ee0e9b28006a0923f40006080017b0285a8800608035dd001a04800c0801edd02d42c80440801c190f7cc480120800445024ea8803c08bc7f10000208088307e3000b045b410001208004a9071f2c80281365cc009c0801327000ccc80b408060f50021e4801eaa8da0001e4d1294000e8b4ac800f04f61d80040c6d968005a0449dc004208007eb002610805a08077050002c480501aa934001e2d75a000360800e871980dc807e152938005e02774400ba873a6800200a728800c0758b28009608155290000ec802e027000001a03d3ac04604c407c010a0800737461b588366052724004608027950023a0802c0806475002218803a643194001408d791100005c8064080009d080010f48f72d0030,
  0x4c782403700445bc000e0803b1b004430800c080cabb0079d880107c80a8000c0800623015fc0800634df4c009608016b5055878801808001e700e1a8804e06999c018e093cc9900002080b8080099b0225f080f8080003d443cc080160802f51001cbc8042080008303d470807408004631a2348801e080089b023e3c8024036ca4005e080045500b808816408000ef136d20832e3d0f14000801cb340012032050008281dc740012080003d080055706c799012c9e59500050081d7710003b0801696567c00ae05383800860ee064000c0321a4000c0801f9700d14480820800c5f10582881200800223447bb88152081014b00397c80b8080cca300014480aa777500002a0801391011104805a03ab98000408080e1000630802a2b99a400f8025dec0066429fa0000c08016e51957e8802e080015d0333b48056080025f01364080a808000e51868b08238080094301a400804a,
  0x80044f014b14805a08d17610000188060de2058000c08016970104a0809008050c90006008006089bd4001e0800017080003b0cd489002a0912cc0020035fa400d003bea4022408002a18d18dc8076080074f0038d08018060ba0001a05c5dc000a5e7778003608001150cd8548030082b90f00038480fe080151f0882b080ae08089950023e480160801591101148803208000ef08001510a904d000a080051500a23080480550800020080b9dd002540810e067d6c00b49d57f40198298ec40058080384b00137481ee0800581057100802e080d3b100012c818012d3a4035028045400a00800853006bdc8006024648005c100900000a71799c001208019a30302e8804a56cfcc004608003470238f8802698bd2c00220800f7f006bb88032081aaf7000e448006681b180034bac6c0003c2d1cc800080809f8001c0ae48001f40919180186,
  0x8003b9007e90811c080033d00b468809a08084a9003c24800c05184c00900eb6ec00300806e7b0019d480e40811359001f2c806c080254f0057fc80320800e8700e72880404d56c80218080051102fa28824a7dd7a4005aa4adb00134a8da480012abc6ec0022080035526880080081969100030147df0003608d154300001c800641b798002a08001a50334048034059154000808002ab0250c48010781a1c001e71b890023c0802f27075b98813808003b90077488060363cb8004238869c00402552f4001e1a50c80018083d4800080582280022080540d00e42481040604ac003a080014b02d9a880060800fa301de2c803e02a58000180a4390004027f9900050080d0e700095080eacd408c010e080048b007340825e082e3400520800095034da080305f2c800072080018d04a124800610d0d00072,
  0x4b6a5c005002b424003a080009d21d488803e64bfec00e414cf14009c92b3cc01d208020fb0b3fe8835a08086b301362c8260080085901ac84800c020d44002a0559a80004088708f000150800c01b288000208008db56482c803008001c1a8f05c804ec18aa80280080023b007fc880383389a8003c0804417000cb08012082af1300009480280aa2d4004e08004ff00b5e0801e10000354146b4800c081c3930016ec806c0882f390000b4804408002654659148070080183b07641c800820f644000c028eec00220801b6b0068a08042080b07d000dd48170080059f011d4c817408000c508001a30168dd0090045adc015c1a391401ce4d8220000608000d3a437c480a20823b2d000490801008002510479d0800c2d6a68000801b6f8002e082ce6d0005f4807e01b210006208005a701be44802208064c9012678801215e3340018080105107eef48018081244b003f3c802a,
  0x53cba0003408024c500061880080800407009de8802a1df68c009a0289e001020262740056080016708001b71512d10352089b90f00002481280bc8b310000048006080a5e300073080221a0b140042081858009e083b9410003c48040632eec006e0800e2f0bc3f0803c416818002a085558b0000a480280800517017db4800608002ef080039700afc900180801cf3002928801a080433700044c801604630800a228dd3c003c08009a300b63480da061fd8022802775800eea8c594004212d7b800380810d3f002c7880060808af1014384802208b7880096083a7fb00005480b40801cb702787c80720800be9002f4080b63de7e4028803f4fc00a6083c8bd0001c8800e08042190413a4802e080142f1a4900804e0800161090264c09cb31dec001808b35c00c608000b34b71708018080080f05f1c080082a3fd00030200350001201ba340006309ca0000a,
  0xb3e10003008008cb005450801003d9b00126c632f400c627ae480168082c1a700007880300335e8031808000b390a308815e08011590021ac8030082c1c700007c8072080fae7005ae880340800a8b7eefd080a408070870105c88046040d4c001a0801387001e5880a008002771bc0188060080098528ed08800e08f6cc003001b08c007e0813a570006108018087358900004080100c876000967d4e7c00020804fcf023c30801e737d8c000a080721900df208030080273500204080ec08005cb1cc778804e2f905c020a0cdf5800100801ce102023880ea03132c0038b3ba3c00b208b23d5000030828e08005e70526ec81d608001912a42b8801040c3f800187079b800300815443000168804808001670cd4b8813212d5e4001a61849000245cdfc8005ea89ffc001a08099850043a8805a080002b06e7bc804608002a5254b0880ae096681f00000c800e,
  0x414d0011804a1c000381fde7002460835bf70005a480f608000fb0247d8805208014e3011d3c800207d270000a43d34c0032775c78001e32668c002a0802e370022488088088ad5d000078804845b928001e080020b00d80c818c9d67940002080080f023b908040224c100018059580003c081f59b000978802427f840001203d4f4002a893bc801820809e1700067c821c0e0c2c04500804b0b038adc80300812707000afc801c069f3c0012080261502f7f08072072e04006c2955cc004a08004cf0044e080100e3940001e1e08ac004e08061f1003678800c045c900008080bc5d008cc0805a05c2fc00160800ec301ed20808a02250c001e08002cf009630807a0800eb906d4d480160c4d7001c22bc494001204df58003c080085f029e50800821bfc0007e0803d3f000674804608011d70126a88014,
  0x2dd5180006080314b054a4480140e44c4003a080010f080044302d481008a1046f40008080b599000a948040129ffc0096080003d0774908050080012500e0308076084ea090000b4805c08000711efa2481f208002930107988028080095f0017e8803c04efc0000e080480b0004f4801c09392400a20800d3f0084d880300800407227628804e194d6c001816ae44007e01ef000030080fb2d0011a080380910300010082f78b00069080540810df5000f1881320803e29003da482d001e4ec002c0800c5f002ec4802e0814c11000a5080e40800a392052a880380c08a8003c653200000a022644005408005b30544448014080521300433c80163b23b00080048e30000c0800d2d0142a88004080836501263082600800985005f908276080019119e5cc80060fefc80016bfd54c001808002230071f4804a0cfb18004c08003d70123f080180f95a000320392d40006,
  0x8000e901d9ac8096c807a8000e027584000a080366d003378809002e2d800420852eb50001ec81e80801c0901ec4c85bc080035b00657c80301ca8d4001a04bad8007208217b700007480064a013800420bedd40004080330700a41c80181b237c005a08008c30102d8805a22ad9c000c0800137080013901efb5004e080008b08002f9080b21000e08002bd03a8ac800a456db000441a2e08003603d9c4001e080446f0540808010080028d3e29208036078d7400503a324c008a16c940004e13112c008408034f100154c805a55cfe800b4080daf5001a80845c080af990008388258024ff8005e0800b510145ec800c081672f000894800808008bd017bb4802808002c501c5e4804e0806b0f000ca8802c081b8650001d08022141d5c001a48fb780006be0d5c000408013370a87448030149c64003ead240800b20800d550405fc802a6b9c100054,
  0x6f1a800ea080b5d5008eac80a8cc0c1c02f40872e7b00003484da0800eb100dc28805496e3e0004c10000295c398880480807be900112880140800a3d2ea5d080700806673000450802c0800db701ba188018080065b38747880120ec144001808006ad008c5c80040800e3b00135c802a080011b0c1cc8805a3d1a6c004e08053f30055f880360774e400d2235ff8000c080010d2559c0800e0804dd700e564807016b2dc001e213018004e0802629018ad48020113a14002202fbc805f0b98bc801a8080025700d158803608044170416dc8014dbc9d4005a07db70002a01bf2c006a0809025000258805008001f30219088084073ea00012080085100544c801208094b500ce48801ec5963c0004080073702daa48012412170009608837e500012c8026029c180016943554005012a0ac004008024df0c50f480300860dc00920967e80052,
  0x55e00003cafd628000e0800727057fc480b40802867000d7c819cc5a96c00240290f4004e034ba8000608010f10053f480062089b000020276440028020ba40062080078b042158805203377401f20800a61b6dc30802601d47c00a2970ea001cc8971c800689b909800245d7870003a08003375787548312ad5e78003801d498000c08003c7d300d0800607ab0400665b65f800940801e4f0008d080241e0738001a3ece840148080353b0033fc801a04b7f00006096a6ab000014805208039fb000420801404f9d80042080eaeb00083c80f4082e99700018c808c0801a89005f2c80164f5dc8004a08003710056e4803c0802c770008a4801eaa74c0002a0811435000154801e08013bb2a431080540a43980064080524500d4408074080a3e50002f880162b878c007e080904f0001b0806008001c9730c508074,
  0x8003fd0073d88004080c1db00015080308aa4d0002008008dd979210806a760efc002412cc0c005a080fe4b000360822426da7801f618408c004e1a613001d608051a10010ac811e081143d00010880de5880cc005a08000b508001b72877d900200800aab954b188052080aaab00015c801406df1c002208392b70002e8802c0805003000350800c080158f004618803c082f04700010080040803d37001878800206de5c001e080a81d00471880a0049cc8003006145800ec9d0cc0000406b808001a176bc4001008000434376dc804acfac70010808000b30e4dc0849c0375d800789c3738009808094e7000de8803608030cb03314c801e08008bf42b24080127ca6d400100445ec000208006df00f2f880340800493009cf0800c79c488003c0800e350b5b008032080006b034f3c80400800d3f001b9c808c750eec0028ab9504000c08003df0e25cc804e,
  0x5c576800360a30c4002e08000df015f008062080744100c2d4812a0804717000708823a08cbd2900003c804a0803d7b011920830a8a9e4c001a1a468801240800851226d7080200801b6b00c6d0802a18c4f40022080b263000378801e080017506a9d4803e0800a6f032b4080cc08030790031b880d01a908801380801aff0d249880260ac5dc0016391c20004409a8b8003a0800aab00d41c800e0801343006cf880060800b0323107c8022092076d00001880560801619002bfc804e080203309a730800c27adf8001e0805cc300067c803c08021f10035fc80c602bcd800365e8bcc00b2080004708000952a451940b40801445332ca08030100003b179a0080542a1b1800b00369580244cc95100056080b3270001ac806a08009070e3fd0805c08007db0022e88088080013301aad8800c08000351bd050802c0bdae8015c08009a9003100801218cf0400c62dae700018089f0fd0000208024,
  0x1ff1c000a084930000e08010bb00b65c808e769878010e0801ecb0aebdc802cd306dc01da1a4ad00264d5cde8001e0800bcb120c8c80520625c8000608005771ad054803e1041e0000a05427c002a080cd63002478805c12da800006031f2400be090fd8005a01eec4007808005a703ac14800208001330adad0802808001191d9d00806c080005908003d1116689021e0365bc01d408003350cac248058082001d0000848036215148000c12aef000308c21d0006c08004c701add8801e0803c43002724801e08001e7080033b043da1002aaf7e5c0042043cc8007e080009708007eb02634d00360802a250721e0807e3094bc001e0800377032fb8801408001c902f140802808548a50001b08102080991f0098348200022444002408015650152fc804002085c00180806f8500aa348024080127d03fc6c800e08008f9195bf080040800d13077118801e038f4c0002,
  0x8000292ab52080205b4a20007e01bca40046081bc3700082881880800a3d0b64b8833408000df07dfa080300462c0002c080094d291908804c0802e6f0017d0805408010850949c881d67377440120080023b0076ac807c020c940036068958001e08001c15931b48020083f2330001f4800c0829a010009148010438954002008011e70318bc800406672c0008080d4a5000184803a8acbb80018080274d0366a88038080a11b00075880040816ecd000ed0801411dd880010080051591cc38804a0951f4008a0802363000ec0806a02fb4401fa280828048c083f62b0000e08028080003d08002230880b1000c08132f7000168803c080018d3c7f80800c7791480024084ae8500012080de5008d40026080013308005f3012719025c080006b08003cb0ae4e1010e080004f3346ec802608002a54240788012080e9b9000a0c80060800eb702eb98804608003f10104ac801a0528c80018d3ab8800fa08002e3027d2c8050,
  0x3c384012e268730004e083555d0000dc80360803cf700aa38803a04e21c005a207a8000aa0804c0f001cdc83226455880060b4d72800180804f870388988014242cb00018080986b0044e0800c0801871005258808e0804f090064ec805a1105c8001a033b0c000c08003fd003dcc8046,
]

theorem S0 : RSFrame.seg 52999802000000 52999802997514 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554140445404155150005105105155515545145455554145155515155155515555541455515555554515545045155555545515404545545555145515144555555545554154115155555555155554555555545155545541555555555555155504515155545515555545155155555555155055541505555154555545555514155155501145415555555544545155555545555545515155155555515155555555155515515555555555555554555554555555145555555555555555554555155545555555555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555155555555555554555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999801991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52999802000000 52999803000000 52999802997514 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554140445404155150005105105155515545145455554145155515155155515555541455515555554515545045155555545515404545545555145515144555555545554154115155555555155554555555545155545541555555555555155504515155545515555545155155555555155055541505555154555545555514155155501145415555555544545155555545555545515155155555515155555555155515515555555555555554555554555555145555555555555555554555155545555555555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555155555555555554555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999802 * 1000000 ≤ n → n < 52999803 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999802000000 52999801991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999802 <= b) (hhi : b < 52999803) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999802 52999803 RSData.cov b hb hlo hhi
