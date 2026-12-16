-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999898
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:17.387068+00:00
-- url     : https://prove2.me/submissions/4e455ecc-9472-4b8c-83d2-43f45e2d1903

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999898. Every even n in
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
  0x2e23c000c080137b0974dc80180fb7540032083337d00068080184224500064080128f0c3df88042080055d411fb4803c080004909675c801e65e2f00008080444b0277c080122b5a0c00346f275400440824d55000e24808a0800a990061488310022c08000603f7a4007e0952b3f000030808a080953500a854801a02add802820807b7700b8248316098aa800260800c9d012a6c80720800bf53e02e8802e079b3c000c0806859000fb48098080083f002e0c80060801f7b005f4880063bbdb4006a01e9d8003210edfc001815cd24001008000ef0b29bc8012080cb71003120807274981400240960c09000024801a0800e5935e480800a08002a52d2e44800614b0e0000e7bd304005a03a970001008056830002d080500b0770001608009ef2391fc806c0804d5100030c800808000ad0af2148072080061f045148800a01f4c4003e027a481628,
  0x151c98001a080012508001370e1935001c64f32c00260252b000a20811dad002bdc800a258fd8001e0803079069a74805c35f6fc005826d9fc00140801f97006f4c80160801885003ae0801202c514007e15dc80006001ee40010e080232f0008f483e4080bb27000a8c8044a03eec005e08000530747d880029a32a4008a08025f90006808030080002f08000350c12a1003a080166f001b0c80a4071d1c0426080009d01c1f880280800101080010f15e35900120803805000fe4801a08006fd00563080040800b5d02fe38808408000d308002770245a100080804135009170811408038ff0006588004049e60000c08000e90311e880180dcd5800b608131e300097480040800a5701545c80560803b9b000d488052080891100042c805c080679101d03c81902ef3a4001409d08404fe08f51b5000038800a1cbf6c00482c6c6400300a5d1401e81884a4003a340fb0001a03226400b8,
  0x345930006e18dc1c000c41905c014408011fb28fccc800ada24a0002447f4a800182222b800022246ec00ea080038f411470809c0801ae30020a880120802ee700380c804001aae400202130dc0312084ad47000050801c080da800540802a6d0b8770802a080abc5002b8c804e08003f508006c5004981002a080017f276ad4805403171c02b41f479401e0037fdc001c08537e9000204804807fc74006e16c0d8001ca5c780001e73aa9c004a0828057000bb0802e080440901b444801a0612a0004c080123112ec8880308b5b58000c1f59f0003c0801bd7096d98800c080ae4f007c80801e0802773000da4807a0811881003950800a08004bd4a7ad480aa08000890a81b88082080107300720c819a08001b70143f0825e0810f5100049c800a080002908000b5c599a100146c5908003608007eb00398c81ae080078d8495d0809233d8bc02821cf2680010,
  0x8065c5000240801a08052e5009d1c80160855ae300006080424d6f040060430a7c0314080671f01414c81e63e7ff800b8081b3dd000c788038080ec210032188034027f60001808007cd5801d080120800d810049448056039fe0002e08032290039fc80082c588c001608005c92050688014080362304e22080580800f4d001b90802a081757300078c80060800137080085100e011003208017770a1fa4805208061f1005418808465670000683c74b0028ed8ebdc000a02910005280d4d9000fc051138005009e8eb500000880281a728800260804aed01c25c802e08004633ac3e0800e080275f003934800608041ab007d38803c08dc80000a21732c00540836f250003b4800825c9ac003408013ff000bc48002433b98002e18cfcc001e1936b0006c080520901a358803c08053470010208048080cd25001d10806e080ee730009c4801c0368dc0018934344010e,
  0xc5c9380012443374002a08011c50075a0806602543c00780806ac1001a74800608055d901c138801c1a26e0000e05528c005a08006bb08cf90807e021d9c002809b19c01b206bae00030080092506a5408090080305b02b720813625effc00360804c93001368802cdb2f50003c08075eb013928801e08189f50018a4805a080961f0002488172276f0c00500802737000f948082084dc2700018080120802e03001914808c08a4e4000a4fba50007a080ff4d00514c8016153270009e01f864001c0c240c00504dd6a40012086ce870001e8804c08002ab460a4082ba13589c0034080c91f000174800808008518688ac81e608284110001888124471e400032039724000c0804a81018914800a081a8a5001650801e08000c108000e30ce76d006018204c0074086eaf700004c82b80800727007c2480302456fc0022073a5800600696d8009c,
  0x800e4b03ddf481fa084e6cb000050820208007450046bc80140801c2700f6c48036040468001e1e5be4000a10000351de5d8806808c6ee7000098800c0910a1d00002080c40800293006888803e07ba240016080cab50048f0805a081f7450002c48056d7e150001c080137b0a54f880b40806d93005f708018b2efc0005c0800f17001228806c0544f0004208177c70001ac8024087fd9900001c80220d2f600020026660005e081cd830000cc801a08004451795d0801c060f7800380303c8007e080009d080010f2c414d40fa4acec802e20819655000a5c837e0cc2e8010e4d28cc002008254bf00085480361647d000102e8b700006040c2c000e08605050000e8804e05950c0016080134f105e40812c0b7dc800063bc3c4002a080096b0123a880083878680018260c4800223a541400320d1120005a03054400424d8b3800a8,
  0x23834002208001c1338d488024d2aaa0000c03b5c80008080128f3b9c78800c08043cf000d6080300803d4301e500800408001a54ff5188012995b4400d80a19ac003ed1ffd8013e26e1bc02141a7174001e080334100520880900800ed50af54880a40795a00042149a8c009a0664f800420f92340254080141b00bb9480840b75a40030080037704444481420283b001041dec580058080029500d818803e08066610034ac8046034590000c080010108003fd015349003c069e40006c08002d70a1508804808001070618a880620801f8507b5bc801201ed7000d008000e902feb0802c060418004c080014b0cf720801e336d5c024e0a7a35b0000088034080001f130ce0804a0800a7fae87148028438b3400c6080045d003a508044081362700011880369c3c4c00060801541002030801c080169f0116288032327bbc02686fc75c00f0,
  0x80052f008c64800e080092300301080100800a210397b080a4b2ae28003a08012af15402c810a358be00004052b18000608021af057f0c80541c96ec00021750600046080020b555ccc8026048ef8001e0d4ad40058080db17001b6c801e0800b93a26a2083600821b4b0002a080ec0800469010298827428536002ee094c7401140469bc000e08033eb00284080040800d030824b8801e18c81c00323bfc7800480804681001eb8801e0d19a40006080477d00d340801822a89000220802755033774801a0800e3504145880a8165638001208000970641cc80280307140014080005908004810cf38d00840812157000b9c8006089372b000068800408014a10b9d30801a76649c005424925400a208000ad79073080a00f0e70015c08060bf002ce880aa5532c400ee08021b500598883ce0803b03013ef480c6080024101eca0806408004cf09a8788008080025f08006f100a349010e,
  0x804be90154bc801808002ab0081e4800c08151630036248012bbcf20002a1f6a94000c21b1cc0020383da4001c080025108003c7008485006e0800eb7001fa0800a44535c001e080015d00ad10800803340001bc136858047202492403021ef0200016082662300060c8026080010108004070217b9001e72c64c000cd93bd4000408000b5023b74801a01d528001c01bae0000c673fc8009c0800b5148a17080020f70ac00341cae740006047838018e081d55d0010dc8082080010d03cdc8802a080031d8eb444801e087ac800260802a730460c480f0080b165008284800c0801df90024a48012083fa01000580800a080307101842c8006100003d06dda0800ebadeec00ae08003a108d2388244080d1b100072080bc08016070032c883dc0a1f10015e0800665a5f96480180800a57076024800c088ef930000bc804c08024f503438c802c080e12500022c802e34c920005a,
  0x8088ed000bd8801c0800593002d60803256161400460800337004ad080120800841ca8ec4808c060eb402d0080189b000c4480c6167c48039a0802cb30173f48002094ba39000010802e05115c0024080ca5b0095948026060b2000240dcc280034080dee30022b080e6080132700319c800a0802bf9052cb0800801b4c000b40802a6d01f498809638c5dc0028630a4400380b3d7400b80ea03c0006080050b00e7f0801808016251095c08072048f8400a22aaba8004a2f665c01ec07630400ae0911f0013e04b88c043608005ad947118802008002a11e19b8802a0806d2b01466c804006c86400060ab5e8001204089c001a08178bb000e908010453ff0001a0f73dc018a08003df005b388018080001f08004690b0029004a080139d09443c808a0fce90005207c734001214c0580030043ba800360800095080016f045cfd0048,
  0x8000c51800e080580800065080025f02c371003c08103a300175884b00803d19010488802a623dcc047c1c5f7c000a024258002a0527040008090374001c5636dc003e311c60006c08000e5080078d013ad9008208002a111efa480140800445004dbc80180802d07010f0c801e0802ce9045890801ec55d840010080153700c86481860800fef03d7e880200800e9502aa28800a08006794b8e8c802608003370052a8800408038ff000420801e080153d1d457c8078080177b0084cc824008021dd005a3c8066080136d09acc8806208085d50014b484bc2108e4001208347cb0001b8805408000b30800293128de100a6058e6c003e0738b8005808003fd75064880141a9000001c080005308001370f77b90002080c473004ccc8030080082100be2480469aadd800020302b400520808cb10008d0801e080bfad00141c801e085e1fb0000a8802608028d5032c448004080146b009a8c808c75a48400180801a690019548016218c70002c,
  0x8002f52db4cc80020800c0730059080540806fbb0006f885fec0393c006c1bd26c009013c9440080080eb5b001094803409d5f2700000c80560800581111b60807053094000121bef0400543d9c5c0032080159b0475f0800660a5040016080ff07000eb880c6becb0c000c0805197006b04801a652b8000664aeb74000c2b30dc001c02c754001e0804faf0009d8800208001f303158c815408ac91900002483441e8014042608003fb0edd28800a2c7c84005c08017a50028048064bf2a64001a0801837000f208016080018d9e52b4801e08000ad08001611b1bd9003602ae64000608002e7011d00805a1be694003e080009d1c85f080be0803127000f248066080042d00ea48801e142b6c000e0805da3005590803603124c008e08003f1ca1148800e0800517266b84803408000f1080048b01d22d00020800ef9013160800ac21d7400200803c65017dd480420d22f80054,
  0x38e88400a22e38000030022ce0008008000e301bbe083884ad9f000080800727be6b8080ac028e18003c080133700eaf08038095840001008016db000ae080320898a1d00005c801c06f98400120389a00026d2c004002a0856af1000140803a4fad0c00020800239010e2880e4080005908000c518c081036610000497ed5948060039a8400cc0803fbf0019c4802805688c009c1d41a4001e01b708003c08001cf2327a0804e295a940084024654001e08011a10537c0803631076400060800b2d1113788030080521b000648800c0803eff001650806e038aec00a6036fd8002615565c0028080260f000f0c8024080654b00096c804e0800185080048b0167e9006e080011906b8fc80965ca86000c60813f0700053c8016088cbd50000488006223824002402f3c400900808551009d2c80660800419003f48800201bd54000a027ff0001e,
  0x32ce5c027c08022210ed78c808408006231b10d48044080013362008c800c080062b00535c8048080275500e32c807e0800337050288805410cdf00006043d6c0006dccb6800400239e801b0473bc8003e176aac00c6082e9b50005f0801e0800cb3307064801837ac84004e0802f05001d78803408004b10518a08014082bc9d000058803c126940002e4c836c005408000e903b3f4800e0800e3b0f03e0803c4c2c980042080015d017fcc800a0854685000030813e06c7bc0074a5c50c0322080480b00f618802c7833b000040802ba302e1e8801a069434001e0802029000f38800a0ac0a6b00000c80080805f5d0024ac807e1a6428001e08039af00748c80520800119061a58802c080031d1a4ec0824a081a7d100021c817c08224090007e4801e08079730005788036081f10900063481a84ae68c002c0802aeb00b4a4807001a5bc001468839c000608030cb0106d08046,
  0x85f18900021880104d9aa8001208050c9000c848056160fb8004008001f70394c88020174ce800880efbc800680b08580112080035b010a1c800201c8e0000a1e6fcc000e080094900f6d080360802dd300686c801608009f7002508805c080274d000b20801608003550c94a4807808019db01134c80c806a6cc00ae08110c90000f880707790e8020a08002950275ac80d808055b70034ec803c0804de10021b4846a080123100f8c880fa1f08cc005c08007bb002b0c802a9751b8000c29b4b00078080491f032120804e6568cc000c13774c0010082f86f00021c80320516080054080175d0077c0801c5d2a4800300800bb901f2488062080690d007264807e08063c10054688028ac9bd8004a0800bfb00ef6c8004080328d0006248078080232907f1c480d20800191048708800208017ff00104c801808005bf2ea7f4801e08004fd00a40880463ebf7402d60801241029dc0804e,
  0x697f44017ab3b620001a08064ab003c04800a080bd410019f88006088fb670000b4804e08670f9000030802a08003732755ec803e0c5c20002ad5aaec00060800745078140803a3bc10c00ae2d63f00038082580007e081d7bb000404804c08005f30cf33c804428d704000c05b4b400460800a8b09bdc08030085cbe50001208200081460f001ea08028136d700032058e4403221b565800fc11ec50030c0574c8002401f950000e0793fc004cd2210c003003d9a400021d4e08000c08202930005e08006922504002406541c004608002510a710080680804be900629080be084a2ff0000e4802008034550049fc802a080132d00aa208048085a34f0000b080300539f00058080069d009d808030264960001408002bd0152c880240800d6900cb90815c71124803a2169b3401020813d8d00019080640807b17001e788008,
  0x81a8630007bc8062076988003608060df0003c48016071a60005608116f3000e7480220801b6b026af08024c742c8001e0803ee700189c801805e89c000808001b1d274fc8136080388f0004808026080044957d49c8034080058151f12c826c0c502c05760732f8001c0826933000e70801808006830034e0802605977c0016037548006653313c0014aacaac001008005c9002db480300a22e6500000c801a0800d21008d808004243228000c08000a7080016f17cbe100c2086033700002c80280c9dbc0014052fc4001c0573cc00426a0998001aa3921c004c23a8ac0008080022d029e2480040acf6f900000c804e080006b08002ef16b139009e08000bf0800241014da5013808003fb15c82c822001cdc40060080dd230005648356080470500995080ea689d94000c08017e1048cc48030049a2c009a082bb9100075080240806f8f003498802c080d0a300667080600804bf7041ef0808e,
  0xead08000c09f48000561ab40c0060145e94001e02d6e8015008001f3130d08804611dfb400ded382d000300cb9d0017a0a014c01aac34a5804be080269f0007ac80060802b3101e5c0802208000251653248006059130001e08038a700c03c804a1c376000ba080c1330018dc80b20911295000018800c08183f5000bd08006080c71b00012c800e0204c800240800e2178d3408048080425300f5b0801c0849a590002588062d297e4002a0801ec7000e60803c0804061000898802808007bb01afb8800e01c84400100583a400306567b40048080007f10a4b4807a0e988800a80f5ca80852081432100010480a20674c0002a02ddf4002e0801aff09b550801eb5d13c002a080130d2bcb008002081688900055c8010c7df94001814bb0c000608008151294e0801e0800071080025105562d0036080160f093ac8804e257f940030,
  0x80163d0012a0802e3a5c84001808069a30005c4803c0801091003abc80260a4dd0000a0815f0b00210c80661e8f10000667f56c005408007c3003654804205a40800540801fbb003210801208140fb00021c804a4c8cc8004639fc3c00085b6e5c000a08001cd046d28802a08044a500183c801e024e5800562000005080004f9b405d4028784d940002084ce9d0002d8802a09567af00001c80a01180a4015e081d18b000ae880460815ddf000f84807422da1c002a8035c006660800aa902e66c81261325780012080032908003a902180d000a029550002008011d102f6308006323624009a080a91300b49080060801945045e348072080d1bd000a80808a02d174002aa6bc1800240649b0000c08d073f000018801e08001bb0c792c801a034078000a080017f03df4480aa08015110ec120802e08003b90129fc80540801e6d000b3480060803067038250808008001eb0957d0801c,
  0x828dd50005288044041cc000221e38ac002607a710005202c1840032858e380118080037702ede880bc0800151080015b241d0100a20804c61000c8c8016080015d0270f0801208010b1059f0480080803ae50012d480f408002a5057e64804208000ad08000e3030ed1002c1811f8002208004550a3e84800ea08ed8001615ca7400960802947001f2080560805b190006a4800c080016170bf64801e0805c0b0002e080f606bdec058e3980c8001c0d76a0000208005ab060dc4800a08000f18176f8801e08004272478cc807208009550165188038080c37f0013888036b52fa4001805c50c0016080008909489080ea0800aab218ab480300707ac00060800b9300acb0802408073df003fd8803242f47c00361668c8002808052730195d8802401b240000808086a50035f08046082f17300051c819a0801d9f0047f08012083f38f00015485be03d1300016080046998111480800ecaa400a2,
  0x8627bb00017080160803bad063324801408169e1000b8c804609b310004a026654002a25e2980018080147507d81882100a51a80396080254f01a0a481200806ebf00270481ce080048b00a190805a0812943003d548004023a9c001208136c9003630800c0599b8008603ab7c001002c994003009e990100000c803008002830dd9dc8012080021d0078188090080309107e82880de114d2c0026080006d08000f107da4100a80a9b500012081000100010c80721c86380006092f0c000a8ebe88000601f2b4001e080010d08001af0ee38100a408172d500015880164719540096023460000c0804d9501441880d240d8ec004e08036bb03de78805a080004904194c803c08005570cbe448090d79e14001a0b1c38003408002ab241560802a203b5c000e0214700018080fa13000200801c0805a2900043881688e74480084088c5e500003084229a13d40172,
  0x800097b98a688024948040003008016930039a0801e080204700124480acd7e614001e0800a85003570806e08002650601e484e00808cb10002b481560812a51004498802202a9b4004208000f108001f701d8810090021420001e0a78a4004e080019901e64880020814ef70021dc801013af4c001e0800097036498804e10b714008c080064709bbac800a0803761049ce080ae0800d79058d4c801e08097c300d24880080c9f680064080132d02be3080205d7c10002a080240b021a24807c08010af08b0bc80b0080a42300245c8058072a8c0066080013d192348803008070270005b880e40825817000d2080724205ac06a80802c7700cf9c8108b83f7400300d03a4009e7bf880000c0824db10005c8800c01ae90000c03b0c8003c021a400006a0da5c003c0dd0a40022080098f003798806008004c1008a4880080a76d37000008802203e8d400a83495cc0002,
  0x8003f509714c801e0801d8903f7b0801e0932e51000024801a0809b59000a00808a6cc96400366cdd8000820a6160700000c804e08005f336a920837408051a100635880040800a7b0030f08066081925f002454802a084ae0d000090807408044bd005d288250036588019208002930099cc803c1f772400740801ec5000acc804c0803c4301f97480080800d1367e6dc8030080759100175c807808029bf00a0dc801608009a90037e08030080006d8d2340803202498c014a08a9805000028805201e4bc000219a7a000300578c000a20802cdb003b8c801208018b3050ea88082080023b0345b4805a0a0ce0007e080102b0d55f4803e17b588014802d40801bc0806b390157e081280909795000010820808007271c01408150088b5770000608024164dd8000204399c00341c8924004a049fa80006080f373004c24803c13e1dc0148080a1110012548116087e57b00011880ee080011b143cc4801a,
  0x39a16c006406d5e400666307680030080082909dba8806608009ad05f76c800e08000b30676a080e468d368000c09d000003c0841029000058803ca4c7b0004202c72c00e8988b24000203575800420808040016555df8006603b96401d6229c100064085d08500013880140562a0001c080078b021bb8802a38b77c007403e29c006c08008cb0182d480060233d806b48837e0000c5c058800347c53600006024c0c00304566b40018034ee400060800c5f0e7558800621a71c0062043d18002e083788300018c801e0805c47005d9080181b58e000141db59800786f6b7803728140e4007e694088000c0808c8f000ef0804c2d7758000608682f10000248014081b565000304806405ffac005a08007e10c04c88054080061f2636a08072080016f18ad348048,
  0x803d330016848280a7abdc000608140f3000af880a8083c7010001088014a244c0001c2cb57800620807b1700ce0c80183f5404001c08004931bc90c80320800e95079bf880120804b0b00097c805a080257300dd2080640801c13005688800c080b4170012c080a2080a765000d2c80800800d8d4614dc803c4cf5f4017408003b9856abc806a991ff8012e2cdddc003408008332294c4806c0802627008bec801e138f30004a60b024010208001c10121a880942bda90017408032800b410cce0032608009070029b4804608124ab000108802a08697270000b4802c08573e30002fc8006055c300012080fbc30048048010098c1c0014838874005a0810bbf000110803c084d38900006880400815bed002fe88092080264b000c8c806c01fc9c0312080014b0c704880a0080006b3ad8c880060386c4004e08005171e2bb080020f8b840076377ac000c608006ad0067d480bc,
  0x8037610747bc804e0ced08006c080035b162650802a08012cd0484e480340680ac00440801e7102d9ac80f0182cec002e040d10002c08220a50004a88030080049db93f98801e08001c1126ed4802a05e118001c1a01300036080051b01a13c80380800d7904ae0c807802222c00a20801b6b0053e080300800d13361f0080d206494c0040080362302b08c80cc08000fb08001bb1d268d00840aeeac02b40802a1d00096481b6083b5800d62fca3c002608000c5015eb080700805107002af08008080031d064580801208046d5000604800a08c68650000788048111678000c080050908005e70071a10038080008308007790226f100227700dc007e8b8f30004e081d5750005f480b60801e95062cc8803c080e71f000230807088797003120c2e44000c080010106b27480020c9250001e080161b00227c804e08026b30824d8803a080019102c90480b6081122500057880480afd78003a082ae0f00021c81e8,
  0x5acf000600804c21003750805c15e3680096080010d00da54806008001b70353448160082201b000f3c821e76f5b0004e05300c007c08673e1000024805008071c3001e4c8028231e3400060800737007bc0837808059ed012e70811a6c51240020550d540046080016701dbb0806e6772dc003a08007cd110d008032081ca40040092b1a700000c8030ab1c44008059671c003a0484f800140809a8b0001a080240805cc90164c8805a6a414c015c0812be900190480460810607000ba08032226f1c00280800679013f2c807408092a1003b2c802202ac00001a0b12bc001e08016cf01b610800a8b20e40002081e8dd00084882bc08115ff001e00821c038ec80338022e580018204bc8000a2551bc0066080c64f0017e880180800d69598db8803c64b8a0004a08301db00007c8010093a31b00000c801a0800eed0031d8803a08002e300633c80b0,
  0x81a0a7000b24805a1cc8400016080025f0eb77c8030080157d03d104803e50dde800ea0803c1f0154cc804033657c0014422b64000a5ff2380024080059f00b6a080060804b4900950480447ce7ac010c0801147007cec80f21a515000820800d2b0032c4803c0807e6700024c80300350ac000c08001df036e4c80622e97a8001c080648d018de080065778b4007440126c00c001a8cc05ce0801ec70894308092082449f000ff4801e01f370000404baf800020851c2900010480722c7980000a4c2dec000e25c670005e11856c00081fc5ac00a008002a566939c8018080258d060ce48044080485b00794c813e0808249008b10825c31d3e8002c080003d08002e3074601005208000e30218f4800c971ab400a20800047105000806c0861d290001f8805603c224002e65eda0001409ce671000008801c08002d707a7c08038080098501a5708010,
  0x923dc00380805a010017bc801260081800640800a57466bc0806614da740054124dc400060789c0002c080671f024db8804c080161507e99080c808034f10104c0804c01bfa8003056dc78006808357070000b8803a0805b2b01917c805408001a500dd94827e0801367083a2084740c698801060801af30089ac80128e3f680024080037101f800800ed68d9c004608006d312af688062082c017000a6480700804c7f00078c800c080010f08001f30449dd00323cb22800187974b80018084f5890000688084080014b080015d0112f1006a0802d9d000c6c803c0800bb9003a5c802c250804001808014cb00e6e4806603205000b208008697253c4812c371844019201b030006c080014b01f00880b0083ffdd0000588058bd5bf800b0082ba45000aa8804205b834010e03b378041408003d71d8ac080040a339800b408001b708a630801404e9c8002408016af2c37e08036,
  0x44aeb400dc0fe85c01ee080078b00d72080c008012792774208018054b9000d6080003d08000530561cd002a0810b7900015080300800af100189080120813f49000564800e083e0330003d0803a8455a4003c0802cef002694802a03f0900024082757d000ca88018028db800300802287007158803c08010a50c3cc0800c083f22f0001f880060801e2b05b98c800c0800b030029c4806003c08400500d17bc0046080999b00a4e8800e0810df5001e7c80a00d02e4001e12ca8000f60800ed100602481f40c5624009c080dc0d000454800408105050020ac8050156be40022080077300394880a8476aa801400867ed10001b883fc0800175087140805e3f7194000e0801ae30657b8804c0356d000181256a00006063c240060bdab3c000cdc6224001a0a1eb80040094d203000018802a1e896400120803f5f007050800808019a3000a008046080179b003e94806c,
  0x1da8002140800cf1346368831e0804f750003b480e616f190000c0801613002f08805408000290868f080060802e93003c14801601ee280026a49174004e1394f00024080f72d00071880580840e710001388044080068500c2b0803c233b880022044cc400300783e4019a081e0310004a08016081827b0000fc8006c33408000808013df382f788004080023b4ddb10808cd683e8008e082c5ff000a7480441682b400100d3ecc003e1737e8045007c5c8010e174784017a01acf8010208034570114048004080ed5900195c80ba6e3e0800180801003007218802c080422f0013c0804c080017f16b91880180801aff10b4c88018020628008408003735d984080080991b19000010803a15c8f4000c0800d0151270c8012080007f037c80804a2ace24003008052c30023cc80780804ea100d0b4804c08003130e29bc806837115c015c07d44c00e4,
  0x802e5701ef8480a444dc4c001e08000e3cbef00804e080170f002404800a08009a90059108008020b400066072ca4007c33d71c016e344220026608001917d5e64803618069800b4084c2df0001008022080016701116c8002023cc800366e0674004c08000b508004690311ad00bc08005110a87ac803c4803a401d208045af027660806610f6bc03540805afd010a94801a0801d69136228800623e8f4006a1114f8001e065bbc000e187640001e081224d0000c480ee08005ad23fd18802a080ffa9003c0c8038081cbf700071c80480800883001b4c81a2167b5000366713ac00860a2ec800a63522840152082753f00008880a24c324400460803b2d000c7880069082ec008a082b001000378800eda8424000a080058f0054a88038189538003c08005990b54e08048ab58100018080001308003f522dae1014e0800c25003b64803808014e7003d2480ea,
  0x12ae18001208008f53a409480024de390001208764870000648022c331f80060080b3110086888018080010d04d568804a080016f00c6f48018080269b0e8fc4806a08001f7156360802c6cb818000c080afab001cf081ae08001150143dc83f204b9d002bc0a91580008050638006c083772900005080cacdbad4005a22d1780030080127d3967c8801e1aad74005a080096b0325c8802a6286d400da2163d0001c1236d800060801a0500a82480260ddde000420805cd70019048072104918006408001750146d081340800595176f3880180801b4f001c8880180335a80022092754004808bb0af000054870e080009d080018d08095900de2216ac0098120a1c00300800ae5001fdc80160801079004d40805a60d56c002c033f44002408068d101c934801008005db05d354802c10a084000408012cd028e3c8014054adc008e08016750010688012,
  0x8000e5080023b0102fd002c080f7a5002a64802e08011a7349c98817a0c663c0188251a5c00be0666480584081a2db0001708052081f4210002f48014080189b006584805e080d780020080158f01f478801608028ed0021cc808c25a39c0028062bd400449dd21c0034080138700447c803008014b7005ba4802c0800241791fb4801815a75400180800257009694801604a520001e05889c009e080068520292881420803bd700291c81aa08000830d6a10803c080122310f9c8801803592800242f3fa000140af25800540800593313e7082ac0800cb5206e8882140801087058c508020339430001008000f108003b901ab51000c6c4b480002080425b03cfd48052080007f0233108018081340900180080f208017b302ecac806c0802ed300ee64807e0800dfd05a8a882800803df3041a4882302278a8004e080050900613c803a087e18d0001688012181a3400c00d95e4000e0805efd018e1880d0,
  0x21588006c08000a7057e40802a3565d4013408001070800133013f2500b21c04a004a6080335b080e6482ca090356d0000408028080ed5b0009f08032082012b0003ec800608005bf008800800a91e03c006808129dd00460c801608006f701d490806c0803d6f0415f880da08193b5000f64803a1377f0001a2c6ef4004c0801c73002db480320805a0d0076c08018138050001e08dea4f0000348010b30e5c00960bce080018090be8f000018802602e44400284b0e7c008404b39c0050081e0d300155c80580805a4d000b34804e08030e50250f882f60803bc30085dc81c60800fa13d857080f20823e401860800bfb02c5a081c00865e000bc04085800400801a210101e8800e0801ca5001ef4805a08006bb07a308803402c3d0003208017a50b992480400803995043a64800608002c56785408012769674002008015bb00debc800c96ce0c006a0f67500032c85afc0070,
  0x8525d100009c804e080063d00db6080121c0efc0084053afc009e0800e5d0016e8803c08491ed0001c080100d82a0001a08034c9001cfc8054080ba6100127c809a080a39f0052b080180800065041ee0802407a298000c1f8d80004e74f04c00061f0cc8003c0e54a002ba0800a6f0024bc80421d3518000c0569f0003c0ae808000a0800a6103375c8068198b14001008b428900003c800e0713d800040830f0d0005d080060e43e400720800c8301134083b008048e50011e0837202b36c002e1b6de000488f48d0004e01dcf400146155bc000408002873ad6c4801a0805d410007d080c608045610024c4800a082b2b3000cf0806601b0e400260809ce3000f388004080015d1393508024579a08000c05ea1000d41723180084080015b00c640800408017ff135258805008061f10008a8802e080006717cd248008081f4c90007cc800a,
  0x8000b508000e305bb2101f839091000c004b9b0004808080e7012820800a6fab9c00a22544a800609fe95800480be518001298b23c00180805f7b028b9c804e08104ed000f18802a08033eb03c5ac80b40801837003b34809c0809fc700120c81e20800bdd076ab0807eaba7e400cc081d2c10011d4803c2fa734001608004fd0c83588060109398004808b976b000018801e1691f4000c08009fd00d8fc80364e4ab8003e04e7dc003a08009f51efcd8800c0800e9502a6c0804a08000e505a5fc80468b8720005002c200004608123eb001b5480240802333020724800e08041090006708076080465d00060c800208019b100b9208010080009d1fa40080308af4200072080064100ba0c8002080172708ab68802e080009713c4dc80a20806e9301b1c88006080011901095c801a0800239020c088022082604500042c802a080060d13ac4080a808020e71161f083080816b83000a60828e08000bf09b81c8004,
  0x29734002a035668008a08001150102ac807008000ad0424d4800c025efc004408004a30133b4801c0800829004fec803e080091d036bc0800a0e490c001a0800b2d02a448801e01d62c002a08000c501dfd880040800251045ea08008090c3ab000010803a6e2134006208020e30821988016033edc000c0801a17009e6480803e2dbc006c08066c5017b0c801608001910800269034531000e083233b0001948018080a6b50018a4807c29639402ae08099c70003d0800641ef0c000608009590051b8800c0800683038a80802e05cbec012831ca2403c609cb080270023d5800180804a6b00078880160803143000d5c800e0801c73003010801854d040003c07e9f8000c080071fdd17108028a8a020003001fc80002401a358003608007f7018dd48072656f28001e0803a5b007f8c804e080061103a6b0807808000c501de20801e080098f064e24800c13ec2400b6,
  0x86989500002480806bc1140066115ca0001020a840000603e40c006e080017b00c2f880a6080039701881c808a5558580024080064d0ed450800611b8cc006808003710bd25c807c8c77a4000e080079fbe0340806c0437d8011869c378001e0800ceb1cef6c806e318da0001e080085f03695c806c0801bef004f54860a080368b000468801a06bb34000c080132d00103c80060c6d60003608000c102a494801c080139f0062ac80806bf7dc00ca73a89800a808006f7060e5880d2081c35b0005c4801452eecc004802ec84001e0801625000c80800c0802543000d2880063c70640004cf663c0012ce6670008a9b3514001a080e0b700582880300804d41005ae880d208012af00c934805a08003b905d8308066334c9c0058080174100cc54817a01e3c000fc7fd328062a0804f070094d4805032f3fc00120803835014d10802a,
  0xc54414006c080357b00054c800231fad8009a2dc78c0014081dc410006c4805e08006bb663f30801e08019db0a22f4800c5bb3b40030169b0c003c08056ff00036c802c27fbe4031e08000e3042ef080c60cd70c008810ed14004e08173f3001b18802a3fe2a4001a0800c950064f0803c08115010004d8800408006df011070802c084a16d000458804c0800b2d009720801e0a029c003008035c30066fc802412db9c00143e0c8c00b80818c070002f4805a086594d00009080120803857014f64804e0801e1703585080725afe3400c8080013308001c10152ed000a080daf5000588810411eba000060727ac080e0814129000258800e080bbed00439c801c0800dcd6032ac80500dbfa400123faa200018080510d00fef080042933280020080009d02cc688028869688003c0802a01000960800808014bd0cab10804608006b905ba348086935498001e1182d40028,
  0x76e584003c0c1b64007e0800f290022d8804e0802813012094805e1ef8d0018e0801e0b018434817e0807d0900022880144ffdf0005208263ff00101480180a8f5400f06d68b4003656acf0006c0800e2f00502881da90440403c605b2480026bd5d4c001e08013ff0a3d3080600800097068350803c080185501b8488060080100300219880180b27f9700000880040800035049bc080741048d8001808095090001e88048046e88006408001fd01f3b0818e44d5fc0214109884003009ecf4001e080088301d43080240242280054080acf1000a8080b608004810cdeec803413200c00260801051006fe0801c0802831000a68804a08007b501207c80060895cc500006880647a8bc0001a0c79d0d000004852208003c700c4a880100bb4e8001a08038cf00071c802a080b7550009a0801c023e3800440800f31359a20800c03d65800701136880012,
  0x5e0834015008000df080015d04728503ba0cc3e800220803ed7006834801802bfbc003c080010f01488c810e080071f002430802a0472140024080279d000654803e0b6d68008408003c7053a10802e05e4ac00f240af3001368f0c4c005602238800183aec98002e08004ff076e2480060800455534000803c08012470180a8801e080317f02fbbc802c080139f00277c810e080095f003748802208072a300147c80381fe88c000a080004f08001150e74b1001417f0680072236e94056e080644301285880300262c800080813435001b28800a06b124000e1dc18800760800c6105fd0c8008149d74003414d69c001408003a91bfd3c807c080280d0006e481080a1e1bf00000c80f00286bc01dc08001f33baafc801e01d3e00010080008308000e30465010062080017f01a4ac804c03a644001e0805f33000918801a080008901aaa480d250f7d000b8218be00032,
  0x800053060f8482bec63e70001a059f9c003c08038ff035ee48018166eac019e082b033000c9881e4080013900f810807408004cf6587f880840384a0001e117cf4023812da1c002002560c000a080134f15fae0800c08083d7000b88803008002dd0138a8800e0d2bfc001c028fbc004e08084af0014288018080018d00b1d8805629728c00662fe990003409fc48001a080df3300204480360800f530026f88198080020981bc9881a20752c40066080f0e30008288008400498027a08000f104560c803608000a30ff0d8806674d18c006242dcd8004248f4b40058080659301bd74801a094960003608038d700074c8064080035508003590053050042080016700e1d8801e108dd40002bc004800540836ee100038080045354e8002a080024104fefc80260812dd3000ce880d607275c001a080477d0007e8814e0333fc0026be96f00072,
  0x26f69c00ca08004fd046200816a080045d4c16448058087fe3500017480063995d000249f9d08001408004eb09ee0080d8632810032e0800509003744803265f2f000a60800b155ad3a480540801ca500087c804e0800ad92e17008026250ea4000a1379a0004e080ef1b00018c801a0498d0006404e3d80006087834000e088cb1f00002080420801ad500619480460806341007ad08014042748000c0814699003550802e02928c001e0801297002088801a08b0cc059204f560005a25fddc0108080052f1a4bdc80608c4e34000c080273500fcb4800c080c3b5000bc480680806e77000344801e0803df3002560801608000f1080015b01d9ad00a2549db00098386b40000608051c10119cc804e08029d70014a88036161614004808809390000348018080006d03680c800a08005f30f5538800e075974001ea19600001e084379300021480340801ebb17e8cc8198,
  0xab637800b4080146b19a280803c08052ff01e7f8802c085cc8f000110806c08006a324bab880580800161278f588032080011900d804801c080177b00231c80061cc680000610f0a4002c08290930000c4802225d388020401d6700224605b880046970524000805ff14000a08951dd000078805408030cb020d90803c0801bf70008888446080008908001c90f02cd00100b2ecc00e00801e130008ec801608009eb0d1e2081860807e7900cbac801e2ad3980002080179b001cc4802a6ad180000a08000a308000ef0e54dd00066dd3a00008081e1f30002f0803c080021d0078f8804208011451fc2bc8046928b180008080cfb50005a8804c08087dd003ea0800202d35c004608030a30031b080fc851238010a080008b08000e30476cd0070080a7b1001374816208f74a70000608012a53f6c0020079154000608000590cf8508048100003ba61f608006080058f003b8c802416973c0030081cd1b00007c824c,
  0xfbeb4002808002dd03ac14800c92a81c000c0805e0d0084b480180a88640032080074b92e8d080040801471003828810208018c1195a8c80a40220e400a8084d36300005c80340a387ef00000c803201b10000d60806817006d44814050e16c01240800071128694808c080071f024a0481726166b00116080017b08b8ac81cc03aefc010408242b300058481540884c40110094314900001480342f4bdc001a08008c308e2a08034420018000e1bf164006a093dc8000e2dffa400280800fef2c68a480141cdb04010c083e1b500054c80f20811705000b38816629e94401b80800e4b505b4480f608061c70047f0804801a54000400815edb0024c080960e0a3c0006043a58005c080337f00dc908010080fe4b003ab080c2085006300005c80ee08008ad03b5b080e6080153700625c828e0803bad00099880a804811800240800d8b015ad0800a92649c002a,
  0x8019810023c480260816d75000aa0805a79bf440028080222103edb4802a08002230c6f78804886461800540800277359a908042080017506e094805608017e905d3e0820a089cb750000f480780a18cc007e0b7be00016080006d04c6bc80360802abb02e008801e07d5ec00240801e1709810c808a13aa300024062b680068c25958001e08011fb003e3c802208110d70006488074080bfa1000530802408002ef0404188072dd10c4002e0806697002a7880143043c0009a08001bb69483c8020ac99b4001cab16a400360cfb88000608005bf0034ec80aa0800d1f857f08801024f28800681654a802a00a278803cc08001cd0d058081b008006f704aae0800408005170b53f8800c22ec00001e08ea1c003c081d393001af4800808037c9011fa4807008008ef2e6d64801e080010f164d608048080078d1b01b080a252cecc00180802231123c6c813a8bdc180012,
  0x807f63000c0480100800b4739fd8c807208046010007e0801e0800185042b0480260a0918010e081474100022482620834a650001988128126388006a125bd4001a080095503b420808e16aab400140803f3700ae7c802a0e9c48001e083c4130001348006080065b134c008034088458007e0227dc0048080012501b24c8054199f5c00362ce998004a094f1c01780206f4014c0806d9900071c80a00800301322f44807a080015d4037f880100800b890b005880321407c400100800035080004f04f2e500561fa428008207928401b808008f5004ccc80a80ec0ec0124193fd401266fe100005a08004c101305c80e0080340100950c803608000ad08001b705f1a1000c7bc808001e08001eb1141c4801c080134f3ccf3c803c080b31d00077480fc0816933000c3c8050082b9f900067483660801d870671f880240800029194fb08016083144500018c80260da22802ac081fa6b0007a0803a,
  0x276a8006044df1800e6080300107f10c832808001c11df88c800c07236c0012080055d040710801a7f35340006211150000408966a7000048801802a3a800360b06f400804c070c03e808295d300021c807208001af00e7a8805408006c56c3c30809208103f9003ab480460800d0f009a20807408697b50000c8800408004fd04d5b0801e0f5ea40018080094f0064ec801404abe400f011a1dc002208005d1007b78800208c73f900001c8022167c10005008066cd004990801e080545f00612480be118d2800a2088ebad00012c800808033250046c481322ff3200310080399b0027c080902e7e20001e03a95c00bc5e8b5c00460800aa915e0a08008039550003408000e5017fe8804a080130700c0ac803008229f30001948484506fdc009c04ec9c0008180d7c001008138a7003744801a08002d70766d0802ebe1f04004808fcc40020,
  0x80013900cc28800404b510002419d7a8005a08084610050f48054448854004e08001d33db3f0803c08002337db60880140821c6100037080ae13d8ac004608f80db000018801a165134003408004fd0df5b4803e14e4b0006c0805ffb0146f8805a7c9ba4001c49113c0078bf91cc00142ae20c001c04641c005a10723800b601c084002205c0b8007e038e14002c08007130161e4805ac9ee300562100004923fff48024080013901b90c802c03f9dc00780c0c3404b008020ff000fac800cbfc6d4004c080fef300021c801208f609b00004880020804e1700b4148022081a23f000d808018086d879000150802a22f59c008008001010a17a4800408001c90091d4804e0803ec300868880143cec9000227f404c001416211c006006bcec003c080421f02f9a48022080008309205880441efac0003a134b740072,
  0x19c63400f008006f74bfb2c818408a14400560800e9b0090c8810808000e9019478805e08009fd090bac80020801387000c28801e080008908000fb01d715004c17e31400b408002c500e8bc800e230200003ab614d400a81dccac006208007e13e373880340801f6705e8308050080074503101080e808024bb00d26080840801597019f9882e808016ed26b368804a13db04004208062530005b0800617ac4c01c0346a6404080802f8100ab6c802c98b934004c082b3730003b4809e08001eb041e28800604f52c0004043f2c0006080075107c5a88038124268000402673000180801ebb015960801a706c9c009608016a9000bc080100535e000921bb14c000c0800c6d0189ec800c05dac4007c08001d301f3a480240804a390016ec80a808005b3003ef480ec0884b0f00002c82200800ab50f38ac8134030e44044e08003732cd660803201d4ec000c0874c870000948036,
  0x80132d03110080be835cd4002a02d210001e082337100063c8006080079f002ad880364a9e8c003839332c001e65db90000ad3668c0560d391d4022c08006b90088a4801208001f7007680801a5cb6640076080009d0719a0803c097a28017008036ad00dc28801c0801d21000f90801801e0600026080015d01a324802a3a6d000082576b1c001e9cad40008c434558006c0800283089030801608001615a810c800608022f70dcb7880240801369001470800808000590625408046080003506f8ac801e098808005c08e96d100004080a00637800134a3cbc8017e08018e5017e14815e080003d09dea081c83335b0007c08160f70002b882340818fb90001b080740831c5100060880040247800018080ddcb000750802408006fb2c3268804a08978c0024080006d080007fbcc1ed005208a0121000078802a083b04b0005c48008081b9c1000244805a08028c10b9f50805a,
  0x819aef00009080960814e4900020480440806c5f00090480241b86d40042d2cef000761fe9b4007a0800e170012b0803c080c3e30004188058475b48024e080474b00a75c82621a1d98018808004270a45b88096080399b001a7481987367b4009408003d1014f64802a0801f99000c0080568a6d6400100800cb5002e8c806008004eb514b54800e080085d188ea880040263d000482736c0003208002d7008da48028080011b21ba24803640a52000320c7e1c00420800029100013d085a49010260dae401f819787c04b00d3a9c00de080160f03c4e88058080110b1522f8802a01f014003602c6e8002408069c500ab308042026304017662768000dc0800c2f07e4388008080230902afb8801c1c908000304544a0000602d72c00180814f3900044480181ac49c0002257930003a08000df01d19c8006080250103b670806ec14efc002a,
  0x1c1340007408005bfdd1a48804219337c00220808369002cd0802408004272d7008806608b70cd000024806e080285b0512608274070968008408064db009ff0841a31f854004408007610067ac8018d2c1b40054080480b009f94803c5019ec000608006f10023d880243e6570006c30c59800ea06253c000a158e50000c0801a7b1538b8804e0802e9d00a74c803e0211a0006c08304090008f8805201dab400063c3b8800360816df30003cc807e08000e9027e7080203e2670002a080277706107c807e08001010402e080760a5d4404a608df8802dc439a9000040f3e2800120a862f500000c801e0820080002080841100721480060818ce30022d8805e0800653002f648036080696501f410804808000ef1b06c08036a81014001805def400cc0800fa106432c80020800dcd016d38806a0577740018081f6930001d4805047bc04000a,
  0x8020b100908c807608019cf0c4a4080020804a6b023a2c800a08013f3001e18803e1fc1fc005e0803833004c5080e008003d111d3d080300805a1100217080284fb78000961339a400120e1210001808059b100390080300800653051ae08008088610005214d78c000e3b7b5000a808001af98f7808174145298000a082b43b0000548072080008908000c50b74e1004a08001fd008bf4804e080395b001c70800a080b0bf00021c804e0800377006240802c67eae8000a0ca8cc0012081c0ab0000f0803646f29c006008034ff0069b480fc0800bc3028b2480da0800355029018808e048084026c10b4c4006608172a90007d880f408022db103050807208164ad00044480bc142c9c00582ca93c00d4173edc002888566c003c08017e100747c800e046658000408004b11919d080240800251081f1880067ed4ac001408004070648348012976af0005a0810fa300010c80be,
  0x800d1300645c80140801115010f3480282968bc001208005990e6100800c097e2a7000018807423c8000192aefae402d608000fb0359f080100407d0000801d90000be66fffc008a01ee10004e0370a400320801e2500d2d0807e14cbb400d20805ebb000fd081de0821f7d0000e48044c04edc00300800eb100f22c80466839a000240800dfd218c8880144cd1700010080004f0a5c30804e08051170280ec804a938fe0004e0800469010bbc814e437a4800c6023fc4008a1135c800480800c110f3558803201aefc000c02429c007e080006508000df028a0100d208005170fa56480823b2068009608013d9000fb480aa01b788025203655c047a0800f0d0c09408052080078d2c168480441f8c2c001c2c42f4007e8054a0001208014cb00291c802a19a658000808039af0012f880420800c61573b3c80523932d00002,
  0x294b90000c0800f5301ed1880d202926c000a09276001f20800139059b8c813808039cd0027cc81ec080098914331c80603128c40014335e3c000a026b3800500800233886b98800c0800425502dc080c008003355c68c080a80804283007370801e0811237001d44801c170afc003e18a400002433d6180022080da0b00072c806e03c818001608091030120e481fa05bd38005a19b7340054080afcf0002a480b4353624000a08208e70013e08014085b7e9000238804295e034010e0383d801de05cc9400540800b9b065c1c800c7e27e4000608141a3000ff0809e10e8bc008808cc6a3000024804e0ad7d8013e08001cd01d394806caaaa5c001e0802a8300bd7880140800607019390800a11163c001408480c00240805db90033bc824a08002dd2f33e8827831f2980012081badb000104807c08015430240b48050083a3510003bc8028,
  0x8003b32ffaec805a0802d4d003f80804c0f66a8000c158130001208000952729dc8026098b0ad000020804008650a70000608014c45de80058080016103b4488020080183b0859e880066bf324000684dd50001203b0cc003c080b79100088c803c0805d4101d0bc8030aaa244001808168f1000784803a081d8f90013f8805a08036f70132fc802053b5bc0060095da4b000014816c29dabc04820f2cf8002a0c478401a2055ad00036080119b031e5480ce6c1838002acc31840226080179b1d224880124e641400320800ad9008140802408002bd006d7880180f3c98001001e3d80014080116306b780803c0fc6c8004608094b50017f48012081c171000198801e142d3400a80524040258030ffc002a080152b22c87880563371a4001808006851182c4808e0801b9d0017d0804e08000ef012c0c80440800d69535f84801c0a72d40002,
  0x801df9002798805e08016d900606c8054b510f400da485e40001832d3b00006081390d00080c805265ac600014081f46f0001a884240804fbb00bcd0806c080161b018498801e08016af0ba0548018081eb6b00098480126a29d8008408003f102748080140800301832f58801208001f301c964802847baac029a080f0cb00561080380801511027bc0806408034d3000738810a081140100071c8034b44f8c0080021a0c001e1410400030080416b00e3608028528b70002408620030000d8800859055800840803d21000d308036080428904f99c80844d5e7c000c065a14001c08000bf0b00f480ae35f79000140809b8d000608807e029374001c3cb514004a0806d25004a20809408006c500d458804a08095b1000a9c803a08007bb70af10806c205b48018070a38804c8084d281000378825a083333700062c802233387000080803fdd04a800803a080085900a014802c,
  0x749d5c003082b83c006a0800a1f020718809c0800abd01b300816a063cc4015408064f90002c48114080183701803c807a08003ad0800565006d89007208375b500014c8030080d74d00331c800c0511b40082163b48000808147c700233882ce0800fd3004c2c800208008e90c08d8802a08031ed001384805e0802f090102d8802448ff0000aa08072a300056c811e08009070303908014080092b072e48803415b0a000660801d630f978c81b608000890a6cf881462221f40018080626500aeac805a0801147000f5880661b75d401308e3734000e0f241000be08308a70008dc8026081032b001018801c9d5c300002080028100ab048112080345706feb88038462e1801e4080003b08001b106efd1010808000b3080052f01de81000e7cb6dc00ac2988cc00c208c8689000038824a8d6e3400e608275230000f88054080044900c6808018879c10002808006bb372f0080021396f40022161ce800b0,
  0x80060707c3c880f0060168002a069c6c003208313010007308066184fc4001c0d7a3c002608004072bbca0802a062bc40004080285d09fb1c866c181f44001a080069d008be88030080413f0021c88012080a5a900060480120f0790001603a9bc001e0800b990031388020027ce800240801915003820803c06347800783e397800060862c3300014c801c9dbe3400263189b8000c080249b0a2cd0801008009250c5190801402b888000c080014b0d74b080b40803d75000e3880ee0cff84014438d5ac007ab345b000220800bcf832b6c80920801a1700cc98805a080023308002e703295d00584392b4006e080015d08002a5049119008a0801ce10723bc800a0804c57013ce0806ec8d854010e0800a570eb5c88162080766300155c82b00d385400601ae59c000608007cd03e748800613aa24003c099e1c005c08000b5017cbc8082080017f0800455017f590026,
  0x800df301dba080120802f29007804804c0610a4003208008c3c46e80808208185170002ac80b0080026500eca4831608000470d01108192304014005c080059901b3348030061c6c001267db30000a1f890c006608005cb01d6d0804855c020006808000a7073bb0803498cbc8002c056150002408bbad7000028803c20a670000c028d38002802ab8800207b1cd8001e08e4ec005408003a100495480520800065080017506ebe100d40816207000568808e23711400da08126f70018f881a2081c669001e3c8062080008b080028d1af56100160236f400500809031003b9c801e3ec998003408008ad009db080a203114c00260a07e006d8059950001e0819247000cec805852e5ac0008bf66d4001601be280002080391d0008a4801c0800259160b6c802a5ece1800067cf254009e090d12500001080ae0644d4006408015f70b17bc8042,
  0x800a6104c008800e1744ac005844febc0048073b6c000808028bd078c1c80d00800d4f0031d4811c0809b6300023c8246c3f17802700800c5f9acef882fe17355c00302bc98c002408018d1180414801e0801931009af8804812c7f8002c10db90004609ecc400b40802267004974804208006f19ac5188014024e50000a3df91400121f9cc800360f552c000608049d300ea00804808006a3771a50801e08001df03bc7c8020080050b011264801c236d9c002ca238bc003c2395ac00060800eef00122080b408017a5034d78804608000ad055d34808401eb4c01823d5ce001260806ddb0033bc822e08019db20c2b8812602277400e2159258006608003df02a6248048c966b40006065f40000c09037800068a60fc001a0b8cd8007e114e3c001c08078ad00cbc4820431c014014408001eb008e148002,
  0x8029e90015a880d4062c6001501cb88000a2044dd403ac041b5c00020801567004520800408003fb023e08800c0800053486fc0800808004bd003ef0804008021f10017d08030080c98f00393080083b7c40000aabe5d400380800f25005fec805408ecaa100001c802839578400140a0b8c000a07c668007414e220004e0f421405700811aef0034ac804c08001750597cc80120666a8005408012b50cfb40800c2061a8000608f4e4005004b80c001e084940001c383b680060161058003ca685d0001a2781ac000402a36c0180322d940014052f5400220d2468005a081bf230002c4804408551150002bc80340fd77c001e080b2c30010f8803004cc9800a201d49c000812604c00960800e2f0e1898804e080a52b0015dc80060236c00058080ddfb00135080084000002a38400c01c,
  0x1a968c002e1295e800300801307107ad8801e083c82700024c80aa0802b5500105880de0806c6700dd4480280801051009a2c804a0800dc90841a88010102fd80014080173300f8308018080166f19706080182eedd0001260fc3400461d4480000e413a4c00304ef9d4002e080037300e9b880380808d8500021880d066649800428db6640018431bd4005016ea340046495e2805d00800443bc35688026c378bc003c7e22fc00468fa8880020080115f01d5d8809008001b718b368804603dca400a47072fc00343480b4000e080d1ff0012b0800608001a302e52c80d2b748a0009408009a91f87c880a267d07c00c203dc3000220803aeb0228b4801a080169f056818804e0800b570945ec803c040cc400840801727000fac809402168400204f9ff4004e07b878017e08002a509edb4801e0de660006c,
  0x9783c00d8080227300110480140808281012364809c0800115034e7c80fa0800bcb001e7882d21d8aec00b4080d4e10015ec829a4fed58012629e7ec0168375f1c00100800b510118d480026c1088004e2457f400361d62c00006083b45500041c800a08002dd08a7e080360aabbc00060800c830021188002b9574400163f6a98004408008050a69f08046c04824005407f7ac0030080014b26c64c809602c6d001160801d410015f483340800fa301002c80fc08035a1001c1481e6100014b00bda8826c051880001012c420004203bf4c00442005c40018033f3400100800151089124804a08011590071b0801c0b3e98006208011d111e49c8024080032900f7fc80060e74a00082080b8850007bc80140803bb9012fd4801ebddf580034081ebe900081081e608003470f45e4802444309406680887f3b00013c801208004eb1ba4388042,
  0x808ec70003b880b2080d8fb000564810e08001010323e881b008006ad05cf2881380857bfb000048822409d690003008030d7004f108084087bb41000058802e080075506c72c824808000b51a79f4800c05375c00220e3ac0003808125c9002db08024080392f03c5c880120801b73000b748016a19b68000e08011a50039f4807c05403c007808014e30df8fc802a60a8600050080014b0422c0807602445c0014786e2400280806c35002bec80480808c3900030c801403468400780aba7c0022080035501b1b080560830cad00010480d604b3a800420809a4b00e22c816a0802fe7038b40839608001d3008b2481ec74dfa400a009d4940038080b7d30002548004080010d0220148062080003d08ee40c106600ef40024080009736e004806008006d903f8c4803005c22c00440801d7b005d5c801c31c65c0054080413b00531c80ec6519bc007e08004b104f45080040811213001668801e,
  0x8000e301ad0080ae0802aeb00081c802008e6015000014801c0824db100009c80180809d3d0094ec803c0496bc00260804b1300af28800cb38ca0001e08012b300914c80e208000c71193a0803204e9140070c1dbbc001e080e7e900276080020800557008374800a0801d4100cca880084bb2e8001c081cbf70000c08014080080f027958802420d950010008005b305e650802a5f324400260642d0002287572400363d57800006613bfc001e8254c800a408003370f5cb080840829ed50004d880cc08006073985d0868e02d0cc00240264cc004208031190607388050250798002e080406d0050dc808608252af0005e0800408023c509d8a880680811a23000158806c15487000480809815000c20808e080986f001e9c803210e1a0004649cb24000e08031d5000a48800a080035f10ffd4802a1b7bf0003c0802e2503bad8805a08008efba426c80c808060110006a48066,
  0x808dd9002ffc8024030854005401e22c002417d0a4000a0801cb5015e288020080244103d91880c00801981193198801e080e8db0004cc805e08000e50118e08056176b840078080003b0cadbc8478081edbd00009c803c080a8970001bc8048046f14002a088db1d000048804e080010701c23c81200800257080037301413d018808039af00094c812408005cb0080c480140802d4d00065c80780807a9b005074801208007cf2035788046bdc234008c1a2214008e08013d50131888062080033725be6c8034081386b0010bc80380802e9d008474803c1cf6cc00d80446b40078716744001008050e3002814804e0800043080065506a849003e0802a6b003764800a08000e30800295073fc9004e038b8c002abb8528003c37bae0001e080248501cc8c805c080e89300703482f40801d75000dc4850e08a236500004880421085f400923895c00006082f9e30000dc80160808413000b588014082ef33000220803c0713780034,
  0x800be906aa4c817c0b616401900800161030edc806e0a2e0801ae080ad6500752480e60366400058321c300012080b6330001a4800c0824ffd0002c480382fff2c01ec061954009aca81c8000e082077d00013480060956803000010803665afc4002a0800b1b4961508016703044002408043e7001f14803e046a00001c0803d1900754880140417e0005208027ef005f6480c608003fd0126f0834208021e500a4f480f0075e640038986f2402e8029e0c001608009250020a080180a6a10011c237a28003a080064108006fd0033cd003088fa1c000e4a208800960808a1900499c80e208014e734a6888020050e88006c08011ab12be40804208258170005748030768b54000c0741ec000a0d7c10001a6549740016084450001a3815a4003603a6f00010085e90000c28000053b47c8801e089a03900003c802c,
  0x8094a50006f080d20cc954006008001fd0170ac80180d21bc004a08219eb0002488066110b340004080204d000714814608027b3003368811a081e7690000bc811a0807a110005e081a20800b7b3e430c802602cab000120816055000e14800a08000b3053b08801e08a6429000054801e0800ed50563a0800c080011502f5f880c0163db8001e0801ca505aaec804e08051e3000c30814c08008210058b8807008006a1002268801250d744000808000130e377480b80801eef079d7c8026080157d002638848008028c1003008819e32fd7c0174080033b0149ec80460837f3d000078800c26cc4000260826c3300017c801608065e30002b8800c0803bf5001c50806c09262800984a5c8800060f76ac00461800005080007f46695100360db1a400ba08004eb7cb0f08014080062302e978809408016e1004620803e080ae9d0002e480a208021b3011ce0801608007e104035c80f0433254002c163ffc00540cb8c4019c,
  0x53008000a0801e490aa39480244bba5400300800dd500555c805a6a1bf8003808057e5009658806c08fe63f000010826a080002527016480a80802dc500dd0c81d8082179d0000b4815808009e3a365bc800a668fe80012080033d02b11c800808009eb03724480224cb2a0003856c390001608016bd0428348014083e7d9000574808a0800943006ec880643663c0002a08001331bcfb4807e05781000020800d85008764804008046b104e864810a111a4800222f44bc000e01bde8002e2f8cd400f8080003d11fb0480ca08064210007c8810e04ea8c0018081828300045c81c4088e08d0000648078082fdc005816b9fc00381379a400e2125f7001e816952000281539f00006080298704dd8480540a398b100000c803e08016db004ba080042274a8006208006410066ec825e04fc28004c0802221044b808062d74ba400101a802c0006,
  0x802f8100af448008051dc400040cafec0036131838002c2488900028080096b01b00080603705c000360a82aa900000c80301c0b9c002c34566400220806e7b00d0c8805c080010f0195a080040d84980054304050001e0801ec108a7448002162830009a0800281080038f0064bd0096020f100014080063d050b5880a6031efc00d20815d9d001d88817008059db008a88805208013371c8b9481c2080068300fa508044080024b068d3880d6039a74003c69276c0020080fb7d006094802e08002ef0056b880e008003fb1ffbe883b20803f6500201c81ac41c5240034039594002002a46c00461513680006ddf3640014080038f013904800649f7d8001c0668400030080f7910001e0800c0800047080028707693900143b4820000a18e7840008080048100c3648048080146b006ee48178080b821002574823a083afeb000678806802cc780048,
  0x801e0b00bbec803e07b4c0007233332c007c177b6401700800fd9009a4c80581d9e8c001408de2400460801aab040f2082fa0f056401561f9b00035002c42000280800293008d90800208be44000608023ad005600809aca3d1c0014361abc0060080010d01e434802a080125f354fd0805208006a305a66c80062147a0002ccab7480042043c1c00fa9f549000aa198f14006403c9e4005c080042508005ab003a3501b60fe870002e032bd40038036664022008069d30002dc80321ed76000040804531009ac880180800295014d18801e0800a390030e4803e0213500022050f7c000e0827c170006708094080003d0dafe8800808006df0041d880346f63f002a20809af7006c7c8198b5ca14010e080028300a7e0823a042e7400120800d69043238801c0802e0701e030800c0800a610b5518804e080010f3872948018,
  0x80052914a21c804e206a30003c08003b308a888800e03a67c018c89f71c00f44fe5f401c45f7ff40024024c5c004008b82fb00002480360806f9b007f20807e023c340008080953900acfc804608000530bdbe88168470f580350028ac8008ab5a9fc0016020508008c0800089550f0080400800ac1013080800e9b00440018080025f080027705b6dd004e15c9f800220801b0506510c8024a3929c000e76e830009a080090712bba48014db8aec0006179ae80010029fb8001808000b5080013d283699012608023ef03060c819a080ada5005e288192250b5c043c03723c004202c268000e0467a400d002649c00060800ddb00b7f08018d30620001e080008301c4ac80300258b400200b2f1c0084082260d0002fc800a414be80038028618004008059b3002c288026086353500013c810208004eb0502588016,
  0x85cb000380800133c684e08042080b729002b0c80040800ffb06fb4c80561c257803100804b25000558833808652e1000038804c080042767f0808012084de5500033c804e097a40000e94ee74005a01c990000a0816ba90000cc800e0897e35000040800c0495e8002a080037326a8ec8016068aa800721a57f4000208075d1000640803608237c001c0804a7d003b64815e08000970e17a0800c0827b830005a88010080017f265cc8803e080146f0010e4801c0802f570005dc80bc0800d3d00208c814e021ea00224086351b00002881420801b7300153c80060800b3f11d918803808072cb00de9880960916e0f00001c82b27430a801aa0801ca50017fc801808151e500256480040808041003dd4801e283a40003808012cd01be30802404f498005a0396d400220883a83000090807208019b112252c80360e03400080080c4b7001540805808006a3026850800658eb4c003230d7e0006a,
  0x5f38b00104da9758016c3dccb0000e4c1824004c0803ee70052ec802a350b3800449474e000160ac83c003608419e3000138805610000670f24f4807850f384001e1a9e10007c08037c90012788068080058f00f3b880b408004cf008b0080f00801d1b016a60804008001b1016f20803c081186d0004f88002083e42b00059c8006080009d08000c70230c900be02d744027e16d72002460800757011b84800a080064107e900803608a3e4007406dd44005e0235b00072b700cc0054034a6400a8080048b00a80c802064c76c02a451900c007a08266a70001b8800403a5900074080121d0f2788802208006f701b6cc80082188f40096774ff8001007e918006e0ca2ac00540807ce5001c6480dc080ac15004014800808198e50003d480905fb0e4000608003a1004e70801608013df000c9c8096082b780288d83588006c,
  0x840c3700004c804e0801b6b07af808040103500003208001f3044e3c8004080d98b001b24803e08005fb002af88058045ac800b61122a4002a022798000a56325c003c01cbe40042169d2800480801eef0007f8801808007ed00b5c8802c227f800046b8605c00200474dc00400af9bc001e0840ee90000d8801e1e30b4001a08023bf005f788016c44d2400242145b400020d4cb000b4037028004008001a509b448800e76ab6403ba080002b08000b549b839015408003770094b082ba04a70400160800bb7005c7080840801ca501e768803283366c000a0802f7d003b70801807c020004808006fd004dd0802c080b6e30040b8804e08006f7006adc805a030ba80012062c3c00b803b30400aa08004c700508080b4084478003a080058f026c7c800c07332c00e003566c00100c543c045c0810391000f3c8072,
  0x3477e8005a08078d30014fc80064f4918025815a4d80082081a56100044482040a8adef00000c80240800511633774800e08011a70159088004040e900018034a4000323b6764000c3f66a40024080009d024f04802a05a6e800ba0541e400881c8e9403260800779ca6a98822608017770088a4808008053f501d96c804008372b9000054803801cc94002e0843649000240805008037a9018aa0809608be495000044812009fab400b4457c9c002808005ad3fa46480420826d2f000138803c0800061080018d03f0010036080312d02f9c48002387850005a0558440028081ad310004bc801e08011810e87d08054080260b10a718800cb73450003e11cd5c007808030d7003d648024bbe39401ba080043f5cce9881080805d5b00ed7881200806bff0002b88584081856900011080180995e0000c0800c313bc7e8807c100003d080008b0b0cd1003c0448f8005408035a1009090804a,
  0x4234080042082a96b0001a4800e0842a8001e9169c400f626f200014a0800b9b044b9c811a080296f00596880dc08000590820808032081d28500007c8286080ee49005430800c08001f3080038b009c19005c020cc000c408008c3004de880de08be8400362afab00176659a7c00fc08000493c503c80180800d4f009f34802208040b7001de8802a1b7d1c00903800ac001a089f30001c028518002c03ce0001b60a0e4770000148124096837300000c800808b6c170000148030080004f08000596021a5001008003f504f11c800608002cf00ef10801e36ea840018080097100acd4806c080100314fc4c810a080052900f08881ae12bf340038085367700025481ea080015b080025900c8890288080a4e1002c28807a0800a4903698c801c137724003808a826b00003480541b95fc00520805e270063c080180efa90004a08050c9001714806003f44c001608774370000f0803c080246b01c9088020,
  0x216a001540ad568007814a9a80062bcbf540006080006b6f437880aec76ebc0078090f20b000034805a83129801507518f801a808000532e9c98805608000c196b8348034048ef4001e0800907774a98800e08032b701dcfc800a0e605800900847fff0000a88002866adc000a08004a90087f0802003a69000fc32e9b80040084e5630002b880180807b37003b58805005a8680166044e44050008000e30a6694801804012400400800595847d6480660800029285780810402c58800b208040a901134c801408002b3017e9c801801db7c00160814a29001050803c08001bb0dafb8800e0803419022bf4802a7b4828008e08100a3000114803828fbd40100080017b08001c103153d00362380b0000e075c8c000608002a500c17880d608045bb00063c807e0800abd01bba0804a2b0474008a02cfd8005e556704000808027b30019c48052,
  0x7df000040043680000e08a0cf900003480d2080036d7ce44080c408018ad0039d8804208001b712bb8c81c20649b0013408820800042738400026d9a4f40036080020b07da88803c0e1f70006c08a1693000038801e0c110ad000004808a124198002806763801082973780050982fa800060802c2300062c808e0807a0f000fc0805a0802a2f01983c815e35725001b004093000d208003052b8c1c8006080474d001cc080b8080894d00045080381635a0001e03cbcc000a52b1b0006c08011d7223db8800616f9bc0102ce6fe80026080010708001f70688e500660205f0038ed4cc9401320788d0002a02286c000e0b8960001c1b9eb8001a040b04000c7d594c0012d73f68009a080199900f78c81141298ac003c33422400ec5b5844011e0537f0012c08005b308006bb0048a9002c,
  0xd08ec000c0804fa9000a3c80d00af3ec000648e250001808006cd0226e08014370b8800160357b4010408005cb17f2dc804e0810d81000ab88064083ca5100042082660377cc04260802861074228818c116cf0001608300a300009c8030080214907f9a4800c7b402c003008137e10014dc800c080108504ad84801e0805cbf02551880266adeac00de08021e500245080c613f484000a5316f0000c0819c930001c8809c080add5000660800c4024c800081370f80016080006b0cb19c802008034690012f4806c09876cf000014801c0800d1f130fd480680948bc0042c8cee8007c0d7f10008a08000954f0f748008084a60300005c801e080014b0f88f08088080682d01188080080a6329f00001080ee08006fb003c3c80900800527011fc4818608a1d05000048815230c34c01b408002c55cc2ec80de08020690041a0800cc5ed280008080015d0f8d68801c9b7cc00020,
  0x807991000e408030385fe0009651a3ec00e4107e5c007a080c613001fb8801208010fd000d6c80361fd9c8004e3f0994003a4218a8009c080092b0031e080ec03603800cc034010007608027c50131f484b8dd5e8c000c080118d170344801004323c003808010bb00136c802e494c10003c02b5480032080902500a67c805205a57001ec055bd8000e22528c00180803ec300476c801203b998005e1867d40006c3a8c001200800083080008b0c4381015008089450007e082a20f67b401d295dc180006080121d2437a4803208002e30a1e28803425542000500800a9700478081420800125064c2c8062080f661001e08801209c72eb00001480360800dd30d4258800a01dc3400800803e0900ec848012082870001e08040a3001b94801e0820381000ed880a808007cf26bce880a60864c9f0000cc80802761b4001c262bcc0008,
  0x806da5000b0c801c080007f08006d302bddd01700800b510b6b8480f49c69fc033c184fec008a020c10001808000ef01cb0080180349b00038282ca00060080007f080057705dca100ae0effe402340802b6f00596c80460a01700006081846f0001d4803c08007d3002d5480cc03ddf400e608017a5000f0880220804be300bcf48024024cb40018080065509eacc8020192d4c00ea08246970003c880106c0fd8000e08b022b000034800c05549c004008003970da604801809a9a4001a08009430018a0802201f35c001e08003adb195a0800e080078dd2ed2c80a0080010700dbfc806e1602e80042092b54000608007cd00708880dc0ac1a0018e080163300221c83160805455017058820009ed009000008806a08000c108001b1203425000c463adc004e0800139693cf0800e08017e10141ec800a0800b510202e0801e743c1c001a4ad530000408018d902b96880c20803ca700065c8112,
  0x80044900891480280802135000da4800e02526800fc08000bf908f8082e6080156b00504c806c08030d70004ec808408050a100051c80920800cfb001b50802808041770004e0808c170dc800340803cdf00e2e0803c0800a310a4da881620805803028224802c0e5cc400ba561bd802b607c6bc000c080457d0378fc80aa08001a51f09008018081120d0002b08022080007108002d706c4a5000e59b510000a30222c001402684c002ab0d820005e100000d6d782c8038080156502260c807c06dbfc044608002d735f6f0802a0821419000214800608000e5269ad0806c0800d690083388004080421f000c90806c080732b000528801808003b300514880b408029bf01cf80801e083dabf0001ec807807aebc008a7569c0013408001853c0938808a0814ce70004cc802e591b8800262d2dc4001c0803b390047048018c23eec000e08037a302c248801e0801d71000bec80a6786f3000080801bc5000d0080a2,
  0x81eef90000e4803627ba600030080003d0800821040741000e08395110000d480186f36ac004c1b57cc006809babc000693ef00007e0800dd523053c8048094746f000034802e0800d2b00691880360801307000f6c802008001f3027284806a080103d2c8878811036c2680010c8335801d608002dd48b9ec80ae0800c0b01cff081c05c481001b008073c90062d0816e0800fb3027594802408009a30110ac803c0ab348900000c80245bc6740224119a5c007208045c70024a0800c05a7e800060822531000c1c8036080585d000c70805e18dca4001a3999e0009c065a6800220fad64005008719dd0000bc802e0809cf1000618804ed1ee9c015e0800ffd01205082ac01ad08003a08014e333122480140d771c00be610da00002080183b171a0c8034080219503d71c8014080224b0d26c480880d320c00360801f0d002bb08014a99b98004e080007102a1c48174,
  0x62cd0004e08000bf069564800c0d9c14003c3487d4005c55e46c0046020fa0001a01cfac00281c26cc003c08000e302c9ac808a080022300c090802a02cf4c007808254f300012c805001b8b403b80951fc005608018850d4bf0813cca126800f608005b3025ecc803e0800617003730802419dc38000a08003053bd98480020415f000480801ad5001c40804e080018d06859c80d2445c00006c7a85b800160a3aac001803f054005608300f50000a080ee080058f164a3c807219cce00080080052702a9e0804e0806ee30146b4805e080069d05701880060809a8b00018c80200800139013574817a03b5b8007c100170015608065570008f4800e080c9410001a8867e23a244000a081731100061880080ad29f5000008808e080265906552c800e03233000100804f7500be50800240468c0058080139100c774808a0803067089dd8801e,
  0x8000df07c05c80561fb6e0001008044d7012f0080620804be50012048006080021d01af50803c0800fad003248807831bd18007008a108d00007880e616c48403840800e9b0111d480d2386b70001667c4ac00845666dc00080530cc003a66a1e8002c080266f0d222080103177c000300806e930043e0800c08053830023288020086ceb1000038803adc33a400362926c8004472f3e002f41d9f08005201a70c001e080038f1c3d88801e08009fd3ad34c803c08020c300dc1480540800eed00789c800e2a81a0002208018710e3a3c80c80b827405ca02102800063a055c0022080158f0013f88006080317f02351480120cf3d800360b4f6c000602c580001e080329f0024e4802a080003d08000e56a8511004e08110e100114c800e0800b9b003b98801608009ad00eb44802c08011f500127480ba925b400018080cac30015508010080d4ab0007508030,
  0x804c9303c1d08120080385301fb7080760802875000654811a0801bd1005d9080603de3f0000e0833f7300064c8012080033503fd9080460c3bf400140801b7f064d84805a0806e1700345880040800bf510dca080ea64dbbc00a2080004704a448844408059210013808008080009d1c7f50805e080486b00c6cc802c0860ff500005c80060800b2300fc50801c0ad5c800080933c800120b22bc001e08022090022188112203a9c001408014e300137c800602a8300046522b4c003c0800bb907311c803c0810a33001ecc827c1aaf8401d619e95000060f0604001e0809c4d0001b8801e081cec700071c80540800a21001c54806408005f300312c803602ead0003c080215b0090a88014080005302f5908006c4a4c4002885c02c008c02a2bc0030083b09f0006c4803408276bf00015c803608017c9000b28803c080063d0037b080d80a2360009c11c17801d00800097080010f04abe901de,
  0x9ef3c700000c800e0801b91007678800c0800373407a40807c0fd1b8000608036cd000fb480e001c31c00040800985007e6c803e773878009a11262c006218328001980855def00005081c0079890001e05e764003e080025713bed8804008041f900eaa8811c080125f000da0822608016af000ccc806e07e958000406add00032080044310120c803c0800053080007f0981ed00060adacd300000880e808015410037c8804408033d300cd108022c4f17c006c371bbc000e07ffb80010080f75100124880c808329110002f882b6080922100024c8284069fa40006bfba48002806a7880006083f10d00029480a208029650601c8804e0a6eb4000c0801945007c14800808017a5026e6c8064327fe400c80926361000014801c25113c0078120c6c002a3b8e9002fa46d07c0032098848001c0d41c000084a357000068b2c04005a,
  0x4a9828004208045af01651c801208451250001d0804849f48000040802c870009a88090080051108005650055f9001a4b8104004c020544005a08001fd4cace880021e4f04000c2aacdc00d866c7f4007208025930056a8804008b2e1f000048805a13650c01740802f1100056483a208002931b1728801818ab18002c080052f003a4080660800a7b138bfc8046081686d002238803602e47c00320b2e2800d287273400b408132e90002fc801c0812b690004bc81dc156b2c00648dc42c00200820cb70001cc803a080a3e7006a208048c2e1100054080346300517880180803103020628800208c0db500001480cc081e265000d548012047db8001208120d70025e480e401c1e403229d6908008cb475d00142080034704a61c803e17365000580800dff001c8080f60800359006a7480ec0829677000094800a066df8001e084ef5b0000548026059f200016,
  0x80753d00a560801802e47000800823fc90007308048021be0017808075890006f0801a26586400224ef348001e0807dd5000fcc800c080091d020d3c801e08007cf020aa8806869c03800300a24cf900000880520851dc06200806b1100171480e4080477d02051c803408002b308196c800605ebd800063226a4007e08012af002fd0805a0801345001a04805a0800295138738801404ad8000180302900010080003b08000532852d100026fb66c006a03f2e800d28e190400200801b7307d564801e03d2980090241868006a021bc4003e0305a80094b01c60000201e914002a080267b00de38806a88827c001e080047f0625988012080094f01121480f208004c100361080d6080068300422482d806f0ac03b803140400720800101080019905bf81005c080175d003ae88034080003d0aaee0808001b62000160a81d4002a08034ff000de08014,
  0x496c40003608004450044cc803c0803f5f032df4807808004e113a1c48012081370f0007d880a28e0c6c018c0809c970002bc806496189c00d4080138b2f503480de03794002a4080069d2190a88078080e6090009d8803c63dcb00018080263b015d2080120801f0100d71c80a208001b709910881860a5ef4004a0812973000ff8803408018ad0b0e508066080063d28d70c807a0806a8d002f50807658080c006208000610a28008034080020900bf5880080e1f28000c0802abb0a19b08052095d48300000c80180806c59002e5c80e60d927000100801e25129e70808c338d880120245ea8000c080010d00f4c0807cbaf3180048125c28009e8ad24c0402081249700012881f2080265900311c801022827c007208019b1000b70802a1c95cc0044080013300c0f480de043e88007c08017f3035a00803614d0cc000808b63c008e08212f9000c18801403d4c00010,
  0x800427283dd080060a3ee4011c080db850073cc810008001c100a8fc80980801d2100488c818c080045503095c80a236344001620800223078394807c08089ff0005048020022c7c006612a6580016282b1c001245c078002a0809a1b00075c800608001eb0541c880e4049800003c087422b0000488002080059f03d50481a808013df006e0481ee0801aab0e93a8800606957400364ac92000180800b3f0037908052080003b080004f1d94b5001e080f0470052b0806007d910003c16c8a800de02283c003e080577700b32080580819dab0006f08182081d0770000ec800c080e4eb000bcc802a0800727002fc0801606d85403f008000492f52fc81560800577237f7880540805c750077a0802008002dd014aa0804008011830085e08050898580005ad55cbc003a08000675d514880420803d750426cc8018479bec008401e3e400e417c4cc019a080353b00bd20801e0aa20c0012,
  0xceb46400420806ee301e5108180080217d042b70805c08012fd39f00880780800509086fd8801e0802b990c187c804e5571b000602d7930003608001e7080080f0099f500720db44002da783924006c0e7edc001e0cf198005a080028d08002cf006145006c080051b008784800241d1d800580299580024d36e30004a08007c901aadc816e0804d33008f0083300876ab70000a080dc080274d009df880082e7a080042080088301694c80d6080103904a478800e0366bc01360802ab90057608012080a4f300317480320800b1b009c6880521483740060200bec0056080263f0005d8821a01e3cc00c00804bbf003abc800e094e55500003880462149bc002c035d44001208002870318d081e409fac8001e080070902f39480a4083797b000124821608024290073b880ca0801c2701cf14801a08001157a91d0801e48b5ac0070046fbc005a03786000128f217c0036,
  0x8001a508002d706d6210006080138b002b5c801e08059b1009a38800208021d7000e5c80163049f800ba288264000c8fb89c003e0801b4f001460813008012bf3663008066888aec00b408003e50086c48020081dc89000254807627a92000020d5004001c08011a7020814801e25bc78004e08002951523348014052874002e08023b1015e8880421307f40008498d6400242d022400a0030ec4005005ea54003c080017f0800259011d7d003a4343a000e601dbf400486fad14002e080016100a578800e026d7400460800c61024f00807e1a2c8c0032519fa0000c0803f8b002308802808002393eea588288243d08015c1bac50007eb8b2040008c44ca4005803e0940002082da4f0002f0800c080009508007b50293190004080065301281080361041e400c0080110b025bcc80860800925002908802e0800b650015b4822a0805761001f88800a,
  0x820f8002a0804e1700078c80ec0549340058080953900195c814c080cd1500051481c2080002f080041b0cfd0100f4da4498001a09b8ec1000014800c3f2a34001e0813af50001d08060080013708001cf04d09100161293b400300a4fdc00560a5e080054c8edb0019c08834b5000078815804073800760802f570006fc80300800097034b0c82580800827001be4810808003b900872480a8b3352c005a08008150055988014085e3cd000170800a08048cd00057c800c03051c0044080051b00598c811a080e4f500167880304c0618003c080013d08004e1032651003cb8a698004208d5bf500001c800c1704bc00a820c0140066081e7af00032080525de2d400840800665005724810a084552d0000a082a00a60a0000627cc04002e085c8f3000108802c0fb320001008001df00ab008006ce8ac40012112d70002c0cdf1800840800b5d193cd080ae0258ec051a,
  0x81e8b900136080f438d37801c206e16c006e0821649000f5880040287100036330d14000208001371cf420806408105250004688008417e48000608006d30024ec80600497e400220703680032080050300866c8082080c8530059d08014080150b138208802a03fc14001e494008000c08000e3013c00808208001b700e4b480920801b7310abb880a00800ffd0014b8816405fb70013e188bb4020a08027af08c5c0824c0800a31034e88820813627800b6019ed4001c029dcc001204a010001408016f900b428800c0801ebb0011f08046080095900b4cc80260805d130002f8800a0806b39000c6c8066da9fe800240810337004890804208193b5001ddc801808127bb00018c800e08000e93383c080e408002bd19b518809a080010108002770a883500620801525000e0081a20800a6f79c49483ce0800493007fa08004080009d01bb88800204179400725ac4f00018080010735ba008004,
  0x801127064ef080ae0802c5901a6c480020803653007b108096080402b0048ac807208011c312b680805e08000b308000bf036bc5003e3d9fe80022062ba40038080cef5005ee4804e0288b8000a0808a5b000da480247a65140002080952700048880480802e3f00972880c608006850699c4807c0800a57006f3c82840d8254000c080043f00418c800c09746c00640800cc700168c802009d324030619c5e8001808003d11e31a88046080486d000e6480600808bd500207c8014072f2c004c080143300ab3c80080803bd700154c802e03e070002008000590c0e90803c0a061800280802f7d00223881200811933004ea88072080017500f8c4806035a68400aa0f4bb00004080010d00f4f880e40815e35000780804e5cdbac006831671400300801f91006964802a8880200016080616f0051248102080f25f001fb08546055e3c0002087fe000460d90140008082baf300016c8012,
  0x15dcfc000608001a50235a0803c0800c4164d728803a081836d0028ec80247c3914001208006df0ba858801ace7c2c00420800551048230801c116cb800503f89d80012080bd9b00634c8018081907b00029c802402a3640012080472f000e9880060836cbb000574801c08007f700ac74805a0804e95027fc080e4039be800862e92a4005e0800da301c7d08500187f70016e0ef49400a04c350c0152080148d002e70801e0800101080044304846d00280c8c7c001e1687c8008c080450000a1bb3ac000808001c10c83848046080ecf30010e08050080078d0966408012080a76f000454808e080004f08005d1039301000e105844004c0800241566724803c292fd4000e0805e2100f328802e08005f361e84c805008bfe85000064805205aee8005a080c7190054cc80da243470010c080095f00c7f882ee083c80500015c829a0800617003d38801402d9a00096c0f0d40022,
  0x805297006684800c33d824002480361c003c394a7c003c3e349c001439592c0022078fc000300800a671d47e0807e3e6604003807dd7400780805fbd00c1e4804209fb0000700809aff00516084a40800551009df884260802135000eac80560800aa989ede0801e0b29340034073cbc0008086749b0000ac802409454c004008004090063b480140314e400280ab090700000c8006ccb76000240808e73003228800208002dd05d104801ed98458001e02063c007e0801051001120802a44887400820800d2143c038800e35e0fc005e0801b551193d0801e0800dd31c1874802c080010d02ebd480120827bbd000f28812c08009f70029e08058080017f1b35d0805c080017537c6e882800802ba9057a0880e0084b4bb00012880224aad14001a0800167080040900b0c1002e09ff24008646d0c803be08001f708003d102685d022208000fb022f988054076b900002,
  0x3c384c006c0800067028f74801272e5200014048c88005a2a137c00ca3948300024080a6b5000228803ca7d990000c31c518005012a048002210007d3009c9c80240805761001eb4805408058d500405c823603bc68017415719001c0108150002c0889d80012084e8b90001ac8256050f2800e60803ea1004ed4803a0a4dd8002a080010d080023b014c1d004a08011d10161608004335aa8003608004d507107c802029693c00280dcb9c00360964de30000308032080033518b27c800a0d34e800b40800ceb0442b081bc3433680012080128f189084800e9fce68003c08000c106776080100800025080002f06cc0100da08008a5026cec8028433d7c03f2283858005a0804fbb0087ec83a208007eb06fda0800c177118001808018c1001918803c5ef720003c330b78001213498c000a0800d85723bd08038069c400022,
  0x824839000168800c08003973069f080420800e59055b9c80420841ef70000d880540397e0005406da580066081619b0019bc8012019f6800300865a4d0002588014082d5e9000140803c01a338006c3ba770001005661000740f04d80018080035f16f528801008001eb011e68800841ec2800400802a6d00e298801e080135d0022a48008080302901f2348048080d157003ab48256080000d492000802a0ce364002004aadc002eda29b000842258b80008c0c538006c0800eed0773208034ce56080044080e4190001d0800a9bcf6400384469440004080062b03042c805408125e700027c809e080095919424080340802593005bc8861a080048b0271cc81202b8aac00ca080030102e6b0808601cd5c000608016db0f2578801c080103903d80080300230a0003c078ca8001e080081500639c8062084491b0001e8805e5eb7d400380801f0d00245c8010,
  0x1a22c0020080753b003c8c8030083bab30004ac80240851ec50000bc805493b01400d60895c800024164ec0112080187d0061e0802408004270c31988062083118d00004c804e0811a730001b8801c3e0dc000660800607096834801e33466800ae08053f5025f2c80145d9764006c21443c02d001b23c0210080157f0ab464800a08bf143000078803c080006b04be10801221435c000c151134023c080100301c60480760611700018081d9c300024080320813af30001e4802e08003b39fc180803e0548fc002a080cf6d0013d080400803be10028b0800c28e948000c080012509b400808c0ce908001c0805f7b004fb0801408004a327a628801e080227f00100480407e13a400a808000e5060e1c801e0800137011640804208001a302613c8032100001f0800049127599002a0d32ac00b408002874da10c8066647930079e08003b90aeddc801206d3d00004510ac80060,
  0x10f454002a10812800223e8af4004408002a114fe5482460804d9500d720810008000291986608248080020b013bd080780522a00270080001f360800c0820802bbd0007ec80060878ffd00009080181950c000d80802e85008eb08012216e1c0042080067f07ff38800208010af002b34801801bcdc00580803745005844806e0e5138008286eaf400623e936000042548f80032084794004208024fb0020308192a12aec00ee08001251486b0800c080e2c100445880260800907008084802a0800679033728808e080156701f68c81b608002510075f0817008001eb14a0508130080826f00075081da03faec0072140238007492f4700042080067f328f0480240808b5700238c808230d860004e1e2e440228089062b0000b4802c085d2c50000d4804208036f702f0a880120db3ec0034081113500065480022fcd6800a801f388002a02fa2c0010,
  0x1c54f800120806485000eac80660800859028398800e0803ffd0008cc80066323b0000c26b298004c080006108004270e2501000c046c0800ae0800e6b00240c80060800e2107a58080200803623003040806608071cb00dd8c80360811975003ba880640801cb705e5c0802a08d20ef00003c802a083b10b00022880ce080c03b00670480be0800035053b8086600801697002940828e086f39b000054801acdf870002808000c11b4860800e079a6c00100801733002f1c803e5b66a8000caa22d0001c0507780056080063d210ecc80605dc2840036028cc000042e5528000285d7bc0022080186700ebb0801e080e98300024c801e08004ff003078802a1d298c00c8080061102e5a4803608006470233788054089f8c3000080804c13795800080802ff900e3d88010080134f0013f880861954f400124dad280018cda2d8006402f070001e044874005008002093994248054,
  0x806ae700026880460d2ccc003e0804681000370806c081702d00087880180800bfb00380880c40ec34000360806b95001ee480120801ac9014190801208001251a0b8c800e0800139080017b079f11001608013ff00225c8030080006d02229c80d4083d2490002d482e009aefc01da08009550517088008080d1810021b8802e08003350267cc803208026650040b8805408001bb0249108256080078b0025bc80486fe78400320808867000ad0801e0435dc008231a73001200800ae70069f080180807b01006000806e026a1c003a0afad000202603b0008208004ffa080cc8080024e0c009c01f99c00de08003f102e3d8800404ac1000cc661c68012808010f10d2f988046080038b0800641006f85002608005ad03d510802e081e05b000edc809c08007bb044db4801a080074f003b38801cb352f000aa6de2bc0034080210d023c9481227339d002140348d804ca5ad09c000c0fe6b4000a,
  0x7f3b80023819a3d001401a3590001608003710334d48092a15f40008a1ff3dc00c40802d71000abc80120821775000a808030080006103e760804404ef3800484c22c8001c057c300018080149f00882083bc0802e070043e8806a080004904479c8060090693300003c807202457000621889bc00122c9b88002ab3d5ec0010080080f00252c80200800d81030f5c80040807507000f6c800e1cc7f0003c01c7d800720801cf309200c80700800647044eec81d40800de7001584808c296324002e08d84c90000188114080ed410005d0821c08008716eb3f8800e953f9c000608084050035b0804c085b4cb00016880020810957004d5c804e6f83f800122800fc00340801c2702e3ec81d003d21c02920802063008f58805c04cb50001c0e188800b08b3d6803940816b49001dd0801808010f349cce0803c0aab98005608239710009dc8072,
  0xfd728000c04a490002a08000ef08001fd010705001201d6b80012080298701b68480844a052c002008c1bd10000748006d2e9c00046089904007226be9000a80805723028b00823622f23400de0816223000208801e25ac74000408064a30089ac80267d522800160800265080039700ab9d002c02968c00a608020b900391880560af21c007008004c1598a04805c1b65ec001cd27eb4016809bc13300000c8398080d5fb00014c801208320830007588040daa438004208092ad00021c802617fff80018181798001c08004fd027ba0800808065ff022e50807203db6401ec0b4a0400ba3bb0a00016080831b004a048006082698007a5fe6dc0076034848022a0800c5b2f9df480120866af7000050809a0800f4d0551dc80240803b110017ac8036080019902ab58800e0800cf1004f3c800a59cf58002402c8b0012208010690c58fc8096,
  0x354000014380a88001221484400060804c2102a17880c419da60001e3acd64002603eb78001008025f70040c8803c080dac300090084e806a7500040080014b2bbbd0805432aee8000c8c7f90010208040a9007c2c80200803e6300349c801e09f30e100001080280803b71003c608038080058f03043080180802ed3048c80804e0805125000cdc80760800137080017f03eaa90200088fcb100006880a20388f4005801d16c00600800ab5219f0c803e1362f80040772728001e8646fc00560854f710000a080342e7148007e080348b0012b4809808000c708cbcc83f608006530027a081fe08140dd0003c48018080006d02a76c8004080154900252c80060a4520003608008bf007efc802608084f700e76880463721d4005a091758002c7c1710000a080006102730c8060080015b06282c800808287f5000854801608000c70800223084e410018080dd69006750800610269c001e,
  0x3612c003c0812c71001e2480e630a8580046080747b00e5bc800c02538c01d008034630004dc82940817beb0000a481842a5cdc006e0801a870069b8804c08000b3281e80800c080263b0b2818800c0800fe901497080020891567000044800a0800853006918801209785400a8061bfc0026022028004cb887e000aa0803c71008bb48054080389900055480060808447004ce880a804d0680046080083f00566480301b678c00bc080151f00142481ec080023b00b57c85280800fa7017fd481620818e710024088088083c4d9000078800c08000350457b0804205277c001e0800c5f001c508014081f12d00017880100801aa7000d6880b40801a3500a8608050027d00009608215530004e480301fa654006a18d0e00006281e740018080d5910005ac801e0ac398000c1ac610001eca0f44003c0cd71c0002082b3d50000688034051cf0004e08004cd956ebc802a,
  0x1319340042080016112ed008050080007f08b420800408001bb8036288086080009d08000ad3d540501c62c9c4000da02dc440036b919e00006080071f440e1c807208d890001c0800209010938801a57c724000a08000a301fbf080f0080005303855081f40802d71000b3882620800ad9004674801ac9625001aa01d45c0078506cfc005408003d7017a74806a0e2b30004808302570002a08020080074502b7e080460801a89005e5c80440810ae90013f480100808a1900221480fc08008db5e8954800ccd7afc00120800751008ef880360ac5b4006e0800b155d4370801008010af019b90800e021a64000a080003b07dd6080120bc4b40024b39a24006608003fb0043088018047ef800c80813dcf000f98806408c53fb00006080e0080f1a5000a6080840801b370176d8813e5d071c0034c5bdf40036080003d08000f1387349003ca9ebd00030080103f000f90801208001b10d1e5c8030,
  0x8000490618908264020e68002c1e197000249f4408012a080149f006654802a1721400050082cccb0000a0802217f4840006080002f08000c709a65100020802263008384805a625e280016080a28900156c810a0802c57010a18805a080010f232f1c808a09af96500001081120a76c4d00000c81c804935c0024080d8910005f48018080ad4500a4ac80a40803e410027f4800c080b56f005f9c80d2080094f1cc2e0804008017b30269a0807a309b0c03f00805e4500086c80e2089028004208003051326e4805c154ffc008808001f300867c801a0ca628004c09fab0003c0800281028ed8802a0ea84c0020083f2b100016c801c0800241409734803e08000c108004eb025ff100062f8a8c0036080013d025bc8812a080569b0069fc80e62cea080186c1371402e608083e7004f80806008001390792c0801e21161400685d7694003c0806ca1002744801e080e76b004f0080b20802581009ec4800c,
  0x80b68300079c809a02ce68004201dc94003c0800d2b1781dc802408f124001e1000005b0be18c020c661e8019809044800040800607003e40801808000a703bdf0801e22076400682b7f5401ba0811d250003f080360801a6902e8e4801e080017b81f0a8803e08011ab00d0ac801c08db64002068ddb400480cc3fa5000004805208010fd0057c0801e081ff6f0007a48044819eec00f002deb4008408073bd0014a48382080019101b7508012080283d0f369c804e1f7490002a08002654f6b54800c08645130000cc800c08002ef07572c8056d8f860003608d9ec00882de22c0054084d50900006c80563b0c900198b0db200018096c10005a0bc0dc300000480ac23dc0c005408206630004a4801a080b50f001498827c080308500d07080d61a5164009c30da04002608156470020208010080018502cf4080a808006ad01bf908030080268f000c308120,
  0xb109c002489a834002a0800595064aa080200800af108de608048080222b0080b08022ad0e14003e50d4d000040804409005aa88050080e5370018c8801e080028100c0f4801c0a09d4003254feb0001271724400168c35800002a2b1bc004c080061104025480540813b40024080082100d14c815c3628d402f41882a40242039f10003403efe80024081a0ff0001e080720800fe900720c809e0833ba1000400811a08268ed0008b480581985c4015c0807591003cb4802c01f9ac006054d60c001c0800b894c25948048b072dc00da0983b0003c080031d0b2918804608007270324e4800e08001191117708042bef4cc0006084b0350002e0801008004d5a23f00800201cab4016608000f105ebf0800e0b2384005a0805d67008c20802e0859acb00003c806ca1f22c033608028c10038408140080008308001b7385cc100e409a1080006,
  0x8012b9005dfc800e100003595acf8801c08005d5080096b002bb1003e37ab6c046e081a6ef000278837208006df1a093c8036bc657800220800ef90047948018c7758c005c01c57c00061c543000160800b230148a480081e6af40030121f04004608004fd012af8800c080efdb0000f080a208006cd0e38d4803008005a700e664803e08005e704bc10805890f060006c022ba8002a0a071c0030080ec51001314801a08000b330a4208012089f4ff00002c804623d6f002be874c5c03d80721ec002a01bf30001808011270035408024080014b0165a8802002c81800d80d9da8002409f64000069649840030080458f00122c8028080015d01689c800e08000f183df08802a0802b9707e86c8018a502d400240d26bc004c0801f85024b1c8032b72aa0005e080973300cfb48122046b2000d80e5970013e232edc035408000e549c47480e8,
  0x8008290f9bf080be08007d30030fc802c0800bdd0c6a2480103a7dfc00140800fef31e23c8096080021d080040f011a59006c0801b590079f080c408015f7001c68803cc1a850001208217450010d4804e08003b901df1080360824ff1000d2c801a08000b54f05b0801e0800469a54204807c087a5c70000848024222edc008008006cd0022548054081b70d00188c8024094059900001c805208000e50102c0808a08006d9003f9c830608003d70f25208398bd95b0004c080f1fd00109880a40b83f000ac01e2b8000e0806409003e54808208016af01486880a401ec50001c081c6ed001e788012159dec0018080033d08003fd014f4d001a08064db0004d0802a080006b05de448072082f32f0006f880a6080013d67398c801e615d50003608007370030e4801e1d6a480062c4f984007e84ff68000a084ea2d000174803e08064f1001838805220723400245544540042065a7801149cb1c000aa5a38540064,
  0x80886100d838808465f0200012780d04005801f20c0036080068501f9e080180806a670003f0800e080080f1efc3480309aa024002808069a3000294810208012c1009ea0801808002e7043950808a27978c029c04d4ec0048080b8270021d480524da33002240800f3100246881e00802a4f006b08807002e6c800840800101080062f01ca41001a0484cc000408000b315993c801a04ca90001c0813ae3001b48800c080005387d200820c0853d7f00012880282ec3f800140800a7f005c9080225ed67c00381739fc00640505ec006c0806caf008514808c0801b73157724802a0802897000d10802402a058002208003ad13b17480324e17c001c01ac1c0001447dcc8006c08000c16926c08028058a70007208025310089f4809257aaf800640800107080015b0c0c61016a6fcd3c02440ecdb4010a05671000840800e21002d288120a59dd8000c,
  0x5cc7000c8080028101c94080a8080416b005b9080360802c9f070b4c801c080020901095c807e205e3000541fa86800a2114474000e10f138012c9974f0016c0ee1b803b4080003d875cd0800c1704d800561f2224002e080585500099080320825c3900019c8006447460002808001e705b770803608001370cefac80140802a830a9b7c8046c86bb0005a053cf400740cc6dc0004080008308001fd095cad00a408308b70007fc80229e73000020080065b143cc080be08021f100c8948026497698015a20c7fc005008ba64f000034800c081068b0003ac801e28f0f0005a0812a99003b2480043732840036088ecdb0000a880d208117ad000594802a045510006235bc6c030c08e1fe500004c83b2080035b014130801e080026b0800287014b450032025ed0007608025bd0cd5fc803008033d30006cc80145dcf1400be08024f7003a20802c080296f07bda88030,
  0x1c9b2c000c08000ef08002a10e584500360802e37031360809a0800bc3548de4811c242434040e61eb08012c04fc400270d8c9e0005e0802335000d74803e0877575000028803405bd40001a080a81d008a94807008036b9006aa4800c081d471000c9c80480809a0f00024c800608005110057a8802a11d5ac003c080032989fcac80961bb28000140801db7005368804c070a40001a080124701f97c800a01eeb8000618ed54002a0800043305928801a0801d4100155c804808003b321370c813635dd38000c0800f590014d080243197e8002c0a567000102e485000328c10dc01a4579f4c016c02cd3c0254457574013608010af017f58813a12c19c002843307400300800265754374803208003350ea0b0801e469754003a080078b006e408042454cec003c0802f570012b480a4038aec00425c7e68008208aa8330000248012,
  0x725fc002ecad880000608056ff000f9c809008000a76ea2dcc0aa08240fd000200800c081c71b001d388004080006d235fe0808a72774c005c0801aa7034b04801016dc1c00120d70d0000208001c92979bc80280886b3100003c802608a2e23000070809027f8500052080875b0002ac8162044aa80282080008b08000e302dfb5030008009eb0096e4800213ef200036354acc00f010e4f4010c080e837000abc81b6d310d000200811357004e50803a24e154003208009d9001ec880042b5690000e08001bb14947c805208003d7022fb080321d621c003401a4cc0020080d0ab003ecc80060800281080071f009a89004e0710b40006080259701a33080640800191052128804a08000c708001a302a1e50036080211309c448801e4f4054001e08008ef004570807603d0a40014cac204004e08023f9000d408040080b43d0006c080249e6658005a0801e3d03b0dc8038080112d47311c8018,
  0x802fe700848c802882d84400f00802a73001434800621ecb80014080029306358080184a2cd000b4d047f8004c0801e070162308084080011912e6e880720ec37c0012080075143e24080080801b4f001630806608001a30a9a5c85260800d4f0b0ce8800c0801583001500800229360c00540c2f9b30000048010080088300273c801a951a00003408252e9000cd880323641e4007e0ad0080016471774005a080089f005a78806826bb08004e04fdfc00be429d50002a37bdd4002c0807939000af480e811709c01ec3f411c00020801e13189bc8801e03f104001e08004c70153a0804c080690d002c8880800822895000338802a080fc3700107c803a9f5dc00018726bd000c0080033524be5083020310dc005808005a7036f54805008006830c00ec80160264f0008008002338bff3080248f97e80394081b01f0006608060c242a00002,
  0x80538701071c8008167d1c008208054370014a0809e89758c004c080229101d76c80ce176e7000be08005ad00585c833e01ddf8003c0803e0f0085c083340800eb1008ef880e6021f34006c0804505001e4c8064080064d15312c800c0801d7d009bdc807208009f77a9d30804a1ec2fc00403909e4001a050008002a024e8c003a083be0009208038ff00310c8018121a3c005e08600eb00021081a4425028001e038de4001480cb1c0016087b7b50000a8803821bd5800340a6f2000260800761002864801869c6ec0064135e64000e080100f0025c080880804ac503f3f0806e5784a4015436b9340248080121d00be24836c0802c8100077c800a0806983005d90800808002bd00a4208012080156b01b83c80220bab280050c32d88001c08150e3002e20814062b8a00058080079d00c990813a201d34005808002773ec7e48014,
  0x13d114007c0202a400240801a89083c7c80020800397005168800c08036b900c73081200801b83203ff0837c08263800b40369f0002008026cb000f10816e080095553b2a48156080949f006a58801606c33c00c2b9409800520800d851131cc802c07c9e4001008d256b00003c800e1e43c000420803af30306ec8072080170f0a55a880100800c076e9178809608001a3011f1c8144a3914c006cc47ea4000c08007ed07f2cc800609fd08008608649a900002c800a08005cb0281e8801203686400020d7bc0051c084e0c7000158826406d0c000a608001b100a2e480367a20f800060801c2b019cbc800c08002bd1b85d4808a08849fb0000f080080419c000400801aab1d8d40801e087024900006c800c0800e27043d1c801a080297504067880ae07cba4001c04898400260801d53000c088004641190001a560f2c000a0edfa8001e20934c000c,
  0x4c2e4c00a223647802de08000f108001fd01b40d001016b96c0068082789b00007c802204f578006816cbe800420344b40072081c50d0001c0801e08032f90202dc805808003d70426e4815e08004b151dd0880dc8a20a0021e080085d1a63bc80247786e4002446e71c00040809743002334801804c1ac00020800f47002308801c080170901f620801a740864005e08004930062d0803c0802d9d001c38807a03238c003c096215d00001c804c13b92400860a1348000408071c300f4e08014028138006408001d300b97083024b641c0010080e72f000ccc83aa0800a490025d883580c13f8001e0676a40002080010f2198c880189fe3080010080052f0054d88002080f0430002ec8024098a7400360800f4d208ac0801c080064d88f7e8805401ba2000780854e6f000030803808007cd062980800a0de42c0032332228001274b3e4003c,
  0x25eb800580802531000738801808076df0078488048080035b4627f8808016374800280803bb70211088048780e28015208cf7db00004484c25a8b10003c06a56800520801297081f0c804e080011508004d502a379003c0800e35008ca080180ac110000e03940c034e867688005a0800449006a0c801e7d9f08001c08029210718b08020080011b015ad080400801cf9089070803c08000895d37388042455ebc002406d524001e08048590022b0817419d8f800fc0803eb90003f0801e0807af900042c801e06fdc8001e0e00ac000e6be460000c406258006409678000de08008cb00a47c80420800067080028123de4100e6156424018608031db00099880c0080035f16cf88800408001150d5060814a08025b105d38481020802c9300e02880a209311cb0000248014d134d40030080993d0022b4804c03d8cc0020d06ccc003c080046300678481ae08325c70008708012,
  0x693880001e0df484007e08530e9000038801e062924001c3519b4005608024a103705880101c13280030080033b006d6880142dab8000a00800e5901584080506f9ca000781068700010080b9930001b08060417c900012a2aa34002a08304af000108814a0800065170a3c80300804fdb00c56480020803659000560868a0802a8b000bec8126182c0000484c58f000580800f6b0e67c08006087ee0300015c80205cad64000a080fe8f001860800c1c0128006c03093000444e6cc8005282c56c002a080052900c570800c088eb710000a8801208f07c006c08067c100da348036080092b002070805a0800f95001794802601a71000304433b0007c08100e1000978802c08024b5039d4080041aa918010e080022d0112a4802a322cc8002c12aa90001808a9645000040808203126c00480960bb300000c8080196bc40012,
  0x2a0cb8006a76611c0062af1e10000c08c0f80018080055d0090288082080092300305480ea0801bc501e990802a0813c430010bc806e19d4e00082080b0cf0036e480f621093000c0080336b01d85080060cbb8c017408004816599c480440801dc500581c801608aff39000078802c088330006007f210003608005bf10f90480e40803c1700c2cc82760819cff001f1080f0080074b00391081d202724c000605958000680807a690010108022064a34009e1a1ad000220949bf7000024801a0d5a4800c60b9b0c012408128a100012c80e608041ab001a688058253d58000c03d590003c080357701a298801810a23800aa080957500055c802208016b500759080b6080045d215534801661aa780080080066524a92881301dca7801042e705000d60805395002ab481d6080565d00033881b0044408002808014990c6b88803c385b300008,
  0x8005cf0032648036080013d00c4808008080cd1f002390801c633af800f896e4380106080d71500012c805408112610007a4800e0806c5f0026a8801e29d2fc0022081b13d000228803c08007610c2e80801e08009071a8a34801e08000b50800481034099000608006a300fd2c801e03dd40000e1116bc001208000654b0c8081360800af3006c84802a0800eb900234080500800c310f18e080480806a93001df080100800751004bf08072b2ce5400869ee88002aac632ac00500801a4d0034e4828e13b0d000280801a2d002ca08018097fb00042119e2c01020801ec714644882468f1a8c00260803bad000ef080c0080206507f1b08022080036d040ecc80181218240038588f940042080092f055108802412016000521341cc0020113b4c0094080d8730047348062080020b02ee508012080bf71005e548052080028d0bbc38805008003ad00bb5880760804bbb00e7b4834412815c0036,
  0x8000bf0479d0802a6f29f4001808236230001ec800e3e85b000420818a2b0001e4800608025e1036f208024130a380036253c4c0022080250700d038809c08000d308001072680b10060080008908001374f4071000808003ad6250a080245cf638003a07e8dc020408000bf01a81484563f5b50045c080121f11a9d880061b1e6c003e63a93000061bbbfc0036080385f000ce8800a210a2c001208008dd73aa00806877717000240801229139d68801c0800b47036390800210ee9c000c07dcd400300800dc700193c80040812ed1000f548018080a0db002b14802a0800329080061f00c469002602d874007e081012f002fe0800a02eb9c006819d27c002a040448000c0824ab50010108064b326c8008c7d80d0007808017bf01214081fe0800e9b32abec827610cc4803780807d0300165880300800ae7014a68800a0800b57125364801e032fb8003613df7c0030,
  0x80136d1b7d9c8006080427300506880901e6188000a080229f09cabc805c16bafc0030080109303946c80229ab0d8010abd6c8c01f00800c7333e31c809628fe78022a0803bb701d9b480ae0803d6f000b48815608034e10028ac815402f73c004e0641580002552014006a171600005cdd77d80034083537b0004e0803c1f02a8006008001d3045b288020125968002a08018c124a28c805e02ddf8010e7e162c00180864dc900015c80080804e9100e5c4801825442c002e080144d04e3908050746ad00090145d50002e0800f59015aa480ea06cd8001140802f570007f8824894de18003a18017400aa08000b3091700800c0814ad90006588030080927d000d88805a0393ec003a2800003a9f56082f608499130000a480ea08005033a92a081020350d4001609566c7000030803008007c300393080781cb7e000080805c330042d08040,
  0x80d60f000480802408012370022988006081e3d7000b04804a0807d33000c68806c14df4000de36520c0006080199301eed880120c2b5c7000004804c09479fb00000c801a585778000a080580d013c2c8050316b2c001633e328000613e5f400201660fc0034080033d0e9de4807e0dfa58000c080012502e4a0803606bb44007808009ef06d20c80c60800c2f00d51880aa08181f9000bb48622080043f0274e0801e0801db70007d4805a08000c508003370629710038080019900cc8080100803059002d60805a080532302ee9c808cba1d0c00240812adf003d7c801c08007272a5e8c80200800259006e3c80480801b470107a480243c04b400b408009e3004bc4800a0865cfb00018080600801faf1479c08060654000009e0aba9c007e082c6fb000058804c1d52900008080c92f009be08006084636d00020c807e456758009a040bcc002cb374e4007008000e30c49148030083b4770001bc808c,
  0x2a5a3400940559a400f80801e9510075c81c608001eb08007ed007561009008012b5108c0080600800233010bc0801a0802db30646cc8016370b600074038e580024080061700d990804e080051b0060448060587c3c00fc07af4403f00858dd500002c806601d650001c25efd800601fff98001402d490001c08077b9006cd8801ea68e64004e080076d01d880823ca9fbf800640800239ad1b408038074c9000d8080269b0038208100080108505b4a0803c080010105ce688048099798003808052090089688040080109313cdb8801e8360f4000c08070f9000e3480306f0da4001208004fd0098d08014080052f006dd88094080004f07ce008036a2c0cc00383d92f4004608017e903d5d88038084afe1000068819e08013c3000fbc810e09e444b00001086fa08016750244bc80140802443003724800a02e7a0001208af81700006c803c08018d1093eac801a08001cd00a4508028,
  0x801d890064b0805c080033b08004070060b9000c5c87e000ac08003fb004e18801808000df5ec998802c0800425080042d00f681002408018d700f33881140881b002b608005fb005e5c800e08005f303c54880644a4e40006e01ad6400640800c610ade8c81d402a0e4000e083ba43000248800ab212bc002608004b1ba1718805a06e0ec0042049e40005a0800503003bfc802403aa740004080178d00aca480b4081164100039c802008221c90010cc801608006f1003af880aa08043c702ed5480460791e8004408002830d8b808048082b31b000070800a080450503eacc8102080130d082c08875608001c93804e480380800fa3017c6c800608003770958d0804808016bd08a0e0803c9b89b800480fd8880018080125f00b2b8803c05a1f000ea0660dc000a04ced8007a0802911000b3c8076041f880002758b940046080765500607880300802ccb009d988012106fbc001e17e2d8004a,
  0x80073700324080247205e8005c08038d7000640802808017b300159080f20800c11004264815a0801afb0013c8801e0800ab5011a3c80c83d68bc006008004071e9db4805a77ba1801aa09927630000148016080ecad0017288006081e5b300042c802006af7c004001d8a4018e01dc5000ba0bc2cc004208c22803101aec3800180800bcf002838805679a32c00043699fc001a1fd980003422a448000c080bf8d00090080503e43a00024080085fbca3e8805e26649c00c818641c02da08063b3003ee880c007e70800140800b99001f30800a080138702dc0c801a08001b7124648801e0f01cc00dec68510002e97e15c00180800f53007c2c81520800eb1002300811808011152d663081340ff36800ba0803215002414802808008bf053c048026046468002e0802479000dbc802c0804283013774815a0d72b00066080076104e9e4817a,
  0x8046330121d8809607849c0040085254300006c802402916c0014080041906c994801608019810016e0802a0802b31001e54800808178250005fc806a0803d370015a881fa33469c004608009c7003378802408000b30f23a080480802275003e7080de021b6400320500b00060080637f022790848008001fd091790815610ae0c001008032b705ea4c803e08101ff000a1880285af58800c076e0480044919c70001c080285b0decd880ae1b834c0008080e767004f6c8010080056500bdfc8006080014b179a00804208001c108001fd010375002c080551b0044548042081fdd10004608072072454001c15483c001e05347801ca03e1ac008adc7ce000a032a72001b00802395085200841c0803bf50076d880848642c00076080033720c54480b00800fb3001ffc8004080021d0c7464800c09ac96300000c803043527c001e38eb4800242040f0000208078d300e1648016,
  0x8964c700009c801a08000e5165f50807008000fb080014b014eb1002a033894001433922c008a080183b002080803673753c002e1142e8002a94ee1c00080800175080039702d8fd001e037d48000ab5a9dc0048111834000602cd78005a7e3b3400067576380024080024b01ed20802c0886095000038801003cd980090080037110048880180802149000948806008006cd02d138809008033a3006558802a0800c5f12d73480a42d0f74027c6cea4404260e9de800280800241056c58801e080475d0178bc800c09b81c500000c801a48bc000028080032b00d4d080300801ebb0b1ff0803608a555d000024804808360230001d4808c0846ec1000044800a08af8d70000a8802c08083dd000f108028080007108004cf04cc81000c782e6800120816b7d00093c800c080083300c33c805004757c007623dc6001080806bef0003f080301738b0001412e46800720800fad0baea4807e,
  0x2c092800b40321f0007a08ed3c00700802da90006b4803c07d8740026080183501ab5880162485bc002608007ed08c8c081060e814c003274a0d0014a080008908001c10218d50346080132701f3b0803e10342401606f7704003808024190190b4801c0933e41000024805008023dd00dbf48034080243d00a1f4802a082acad000210801e080f5d10054b480e408000d30112ec80360800061050b80823a27b1e4000e7fbcd000102c9d3000900800347009690805c106aa80078131618000c0f7ff00066081548b0005e4802e0805cbd0055c8807a2ad98400760805b4b000618801e080326f02ac2480140801b550088f48040260db4008008dfc4000a0a79d000200833cf1000290806006c25000580800851011ac080ce10a63c038a0804ec10007308246080122301806482fa08013c301b770803a0220a40014080d19900101c80160803d750010f88012,
  0x80157d06c264801e080c1730001e0806606c15c00aa029840004808021410007f080a009375000382fbc00001606f42c005c02f61400060f9b50001c081ac80018356328006e0800083090e6c80881015ec003c08000bf080015102a985000208002b305bf408072080ecc3000ca480be050d60001a08000a3080013908aa0d40700812811003dbc8026818f8000ca0800a7b00950481fe0812acd00033080a83526e000303c8dc00014080827b003d2880340800b1b07cdd080fe021454063410175400260800185017200804631f68c008c0802d070011bc800c083dfdf00040c803472fdec0026080043f08a650804c0572e8001e08c6281000054800ca93b0c0014080013701f4b4800c08010bb01376c800c25c5bc0004d7c5d400681b1184001008063e90062f48032080933b00f4f0800a0801b2f0028d4802c02d404008e0208980018,
  0x8001330beb608030080009dc015c080d27b45e400b608011a1013210801c34e2e803fe0cf754022c082bc3d00006c807806fbf401b008000d301719c800c624624002a08123bf0002e88062081ce7f000afc800613ca48001e504334000608036e900f01080b8080147507d9a080207fa1200048082a935000bf080f0080224f07687080a208016133293ec80720805ffb008888801e080008902cffc801056f2a400a4bd830c0040277f74002a8568f00068030ec000340800c9100e628800c08011a503d74080080800b5d507fd0802a29aca4000adc3488003c080089bc9de30802608005ab00445c808425005402b8080fae70001fc84c60800017943e00816a080de97001094802803e4e4001e12d3e000080820c21000370800407dec800542b2ae0001808002570eac3080148a7e08000a0801837001c8c8038080285b0e62c48004065cf40030,
  0x807897000ae4809c08001fd0513f48004a5ae3c015c1e551400a408014bd03270482f4080041b13eaac8252080049d38fed080180807c19000c2080241bf0c8002e09a0ec001e080004708001af13e0c1005a0800277752574802a080c99d001698800c0800a670089a080423324e401c408e902900004c80c00807b17001894807c0a737c001e080123734cda08032083aabf00005c805208000431641a880c0089c580030080003506b238806e080e68d0009c4804e1cd00002f208060ad00402c8350080008342629c802a0617a8001c6f0db000300800049080022d096ed1001e080022300c36c8024311b8c00ce0c1250006c0e74e80040ba8ef800063e2aac015008003d103402c80063175e0004403e188004203c22400240802b8d00fab4803608079010003e08018303110002a0800c0b00d5d480902d95a400180800167015b0c8066080018d00c800802a398c9c0046,
  0x7b244002408001d30428e48076080120d00a65080c808cd057000020833c1cb62800160800059b22b1c806208000d305b568814e0808231006624804a021668006608a3231000064801c0800b930014f4802413a7fc003208022bd004b88802411bb1000280801a1110d4c080200800bf5005a8080124a32c4005a0802afb0448b8802268418c00fe0800949001be8815448cfc0000608441110003cc809c073dac005a084039f000078801208009f5008244800c4f80e4005c080b983000b5c854cabf0dc00de08006110c9b80815c080335f002728802240e2f4000c0a5984001a08b9e2500002880580945d8002a08000e50d3eb480320804339003f70800a080021d127cbc800e314da0001008001671c4580801208013570052ec8024080009507b5c480780838de90002c480605c77a4016a03b950004c0801c3d013ab880200800a99008f98813008bb55b000018805402fbb0004a,
  0x3f0c0002c080c065004648800463f660001e081479d0002dc801a080ce990020f08058080004f04fbc08038037270002206cc8400080800f0d0054c480a00807c6900191480300802dc5005f34801a0a737d9000008803c08029750472d0805a0800f470bcbcc80360806be1000350800c08318590000c88034081212b000570816e9d62cc0186026bc8004a08006cdbb09fc805208001a33400b0815c4c2798000c08227fb0001208050080009709d400819e196c24001e41405800280dffc802ae0800c8300763c803a1d54b80062080b71300015480360806997013898802805026800440800cb30042a080c0170da00054080048b6f4928809009d8880006080068508d314801824a6ac004c0805aef00068481fa3da2f0012a25eb3400020a857150000088010080b903006c488018080036d080094d004ea900069897fc006c08014e700810c81100aac6c0118087052900003c8008,
  0x267b8005208003711034ac802c06358400043c43ec0024080ea2f000bc480ce0804cf101aef08142040404048e080016101927080c0080002b13a51080300470f0002808004090ba66080b025780000120805db902ab2c800a8623680030239f88002601de4c0054080004f04567c805208005090ed2d0800ec81614009a080051708005d1006d81000c03b6b800540a0bc0002a02bc1400180c1194004a08082930006f8819e080a8fd00020c837c564f9c02340caf14002401d364003008010f30182ac8014026edc001e029500001c078078000c08175f3000210801208000e503951c806c08497d50001ec812e08001c10534f8806c39bc800018886130001024cc90002c080287500096880100374b8002008007db18251880181ff52802f808c92800d8081cbd90001688032080bc8f0008d482ee08014e305d0988154,
  0x4cce80036080314306afc4802408751510001cc804031dd54010a0800dfd03868080541067a80042081b6010002448046080125f000e88800c08000e5080011501d49100380801cb5010840805e02625c000803b6b4003408003fd0f8b2c80260283c00040080006104eb4080381ab0300048080028708007c9005e41001208024d7051a04802a08003770be1f88016049224001e1790a000380809a570009b080960bf3240238081cf5b000f24802008493af00008c8154080026b005c9483f20949ef90000288030080274d0055d8804c081a3570002708068080230b07dbc0811e08001eb60489c80a80c8b44002455fca400666a96e00026583a24000a0800e9b001ec08014733ec800282fa978005a0872df100018c801a2c0360002e0c275400080bdcc9d000004813856983400de08002590069388048080692f00414880420805917000334804602f9b800020805dc70005cc8006,
  0x5b0bf00038080010f020740803c0808e7300051880180a35ddb000008808e0c7ac40156d3e8d000b6058ef40046080074f5b5078805608ce9c002a088917900005880ca05654400785d0abc05a60803a150034f8800c08001d3077850801a080c3a70011548004080059f009f0cc04408196e100008c80340801f9d000aec800808298d50001f4801e03fcc8003c0802b3f01360080cc01eae800fa4e4e6c005403fc8400de08000890647d0800201e854000c08002950380fc801ca18554001a9af898001608006c50029f48018023afc003803302c00540800bdd05eb448012080012500f8b08016080013d29ffac80380a5424001c09df8c0002081cf8d001d388048080044300a14880d83461f800ae0cf19400602a7c24000c0ca90400d608020ed13dcb880c6a82a84000c0dbc6c008001b9340088296c04003e,
  0x80013901e5a0807a2520bc01920802f4b0953c8800608000a7080011506fe8d00121601f800241d12f0009a0456e400f0080038b007764821802a14c018608010f106fc808010080802300096080180802abb015990800e038344009a080094d1fbba0804e0803aeb00182481bc0802e0d0129b481da080006107df58802c1855c0000a72aadc001a66ee18000a0800b110114fc80360803d7900b118804e080201100fb7c808c1253cc010208001eb24f4c08018080015d0800257024b91001c080edf5002aa88044658630001e081604f000284805e08010731039f880b62bc15c02bc0801d23003204801208000a70a1070808c0c116800d21e6c7c02e204ff1000e8279900001e0801ab90010448006081282d000a08800c080091d601da0812e03adfc001608017f504135880d20801fe1001bb480140800259018584807c08000d341460c807a10000ad087fa0803a080240b06cf54800e1be4700010,
  0xbde5000404b8cd0002408004490402a8801428e1c0000408011a501c968801a24be3400540810e1f00382480ae080038f07f280806408066d1003a38801a080031d00de4c800a084e8210003f08002081990d0000dc802a1a74d8003c0918ce7000020804e085ea2f00008c80302632540028080055100744c800c0814a470035ac80502977b401c0082aa510005c4829a08028d90078a8835c034d9000c6080bfdd000e54806c07d6a4005819e66c002c089eab300002c803c0801997005eac80160814d55001260801a019e4c001606e340000c08005650030a88014080006108003a1096981001e08564fb00027480be0394380024080000d38658080f00845d6f0001e0804e08013d50072e4807805792400780806751000aec8014081598f0000ec80880801393011e7480e409bc78500000c803e446e18000610eb54000a49e37800660800e6b02892c80ec065c44008408000e902a27480be,
  0x7554c00180800c5f005cf4801e1a1438002408000bf0154b08002080078b002a1c801238cb58001607dfdc001e0806df70041a08084083636b0003a8808a0765fc002a08001fd00bb50807eb81db400844a72ac001e2a21f00014050f78009408d7a490000608032045bcc003c47dc6400be029d180002a04f9c00584eeb74002a080163302b5c08018083790000608002cf1a0bbc8012080082302a420801e08011c3000f84801e08001f7097128805007fdd80042080010111992c802e080b8cd001518801e6ddb5c00260d55600004089d9fd000048800c08117370011408024088605d00007880149bf230004e0803b810061b4802e08000676e38c8807e08027c1000b7c8012080332500d8a8809c080065500840082b209bfc404b60826c810000f080d2038f7c000c08397e100045c80f608004cf0800581005719006e08000950800101090ee5005499e794002a,
  0x801bf7000bb88012080430700900c802a04b780000e080328d006fac8004080610f000aec8036089cde100003080200800e2f004b70803608007d328ef14801e099838000c94ceb0005e080016f065154807e080353300bb08806c255720007a08025b100e6b4803cc9e0b4001c08044f900375c8018ca8d1400306c9c9c005408013f9001434804408149a7000184831e07bac000402ad440006c7819f8000c1ceff000900802543097b908020117790001c0b4a68008408001a307e810800c08003f1081d9880246ca3b000420862267000054802c0800709003e2c80281584e4003c05340c005c08a37c0012c49f1000360800aa90a0954832a081304b00047081b60356240046080004f100e78803660c7bc0092080228710394880284683180108060858000e080035f3797b4800a08001e708002d701e8b9005408008ef03207080e42d4c680012,
  0x316518003e083cb0300026c80dc0801ce101b33c80bc01e644004804ae34014408021c10027dc80180800a7b6d3b04803c080975b0023ec802408015c10315f480a812bfcc001671cda8000e0800d01114c64800a0d4028006e0800463d28924801602526000080a5e50002e42f00c003004da240042b35530001807cf20001e076164002465382c030e0810439000640854a54b7240032846328004608083ff000ccc804406670c001c01a43c001208013ff0032b8804a0800bfb10643c8024080006b08000970263bd000a812028002420dba0005a080050908efd48030080096b40242c800c080060706ef7c800e32271800420801fff00131c803a0985e0002005042000360800ae5c96f5c8018080055d00598c813c080e4b50002c4807802ba4c004a40a8780012080021d0855d4805208001370a4f4081b802fdb006ac,
  0x8039cd0286b080aaa12e340006080074f0025f08058080112d009a808020080026901c6c080360800a8515ccbc808e166db800543bb2f000240ad4a80126080017f15f7bc804a6987980088080f94f00328880a4c1ca9000240640a80076023634004e080007f3933c082b4081d9ff000218812c081f0e700130080de0802795027a7c804c1892640012080011900e1a8803e0e8454005208002a51019e8804408025bd04ef2080c608830e300001c807c723bf4007e08212db00012080c2080081508197c821a080ba550043f8814a08000c7080038f0192e500840813e0d00011480321fbe9800dc08012b5290850805a02de9400380361ac000c080119b001d24804011c91c0030080037100635480126eb770003e7ba9fc00160ec208018e080051102d9f484264e0be000100800b6f2d7080806208e2d400400815659001e848038093d42300001c8060078a1c0022,
  0x8247850002b880260805da9000604803442189c00120801f85018330800e08000c773eadc80220801849006330848008105f5004290804adc894c003a0800d0f007638800c081280b000150801a28850c007c099a41700000c804a01f250004838de2000c008001c1080036d0158e101721d990401a6059090017a08075f5001c4c80a2086484f0002688018080022d0320f8802e08002e300e4b48036080e1f7000300809008022db09162080380896900016080c43700201c80d2080002f08001a5142da1037409e9e7b00000880b803d128000c22f65000141c4fa8000c0800599403e70809c286fd8005e09e2d4003e0800c3130bf8080360e4adc04209375dc0072ad447001180801241001440802c0815ad5002258802e083ab4000c080371b01fbe4802a080004f080006b1705e10002080007130444480460833aa30001b0809c0800293c5992880302a91c800d80e5878034408000950445c08058,
  0x800b7b02dc7880149ca250002a08efe4001635d51000b60801f990008e4802e080009503ed7880320afce400d0ac54d400860216f800480805b2500a73880a608017ff13c02c831e0800fef02a18081ce0800821007ddc81fe0877f8026a370f5c000608015b500aab88008225f280006080016701672c800402a63c000208002bd08006ad005721001808024df004ed08010850cb0002c0899a0100009880520833aff0001a4808c08000e5080036d03163d008e09e6a00032086da1b00002c8016081836500063080ec0800ac10063388270347fa800960fba14008a3f170800a60244a4015e69445001b40804253000a98805656c5ac00a208223cd000188800c0803745003a608004029aa8003c080014b057060810408002b30800815005909009a0800a493b1e1c806207c6a00004080378d033678800608000a301dc7c8032043418004008005bf003018801e06f5640012,
  0x8011830df570816c0801a110197b8810eddcfc400cc080044f00a3bc842e03b068000c08682f100005080180800557107600800a0864b9700009c80060800101018f608062088a401000034801809779c001608000890330c08054,
]

theorem S0 : RSFrame.seg 52999898000000 52999898997404 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010111054111400011410500145441011541110414414110411004501410515541150410445404551400450450405451544551040411551055455440111551514451415555451401451451151451410551440514450054055051514551450455404415550055451454055451050411445551541554415455054501440051451455441115541450411551545441414410451554555045411451451550055555550051455441511550454455451555451110555441411451111454451455541550451411515551554155555555551514555454455555555555555515555554155555555555514555555555555555555555555555555555555515555555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999897991808 0x0 D0 7608 = true := by decide +kernel

theorem F : RSFrame.finOK 52999898000000 52999899000000 52999898997404 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010111054111400011410500145441011541110414414110411004501410515541150410445404551400450450405451544551040411551055455440111551514451415555451401451451151451410551440514450054055051514551450455404415550055451454055451050411445551541554415455054501440051451455441115541450411551545441414410451554555045411451451550055555550051455441511550454455451555451110555441411451111454451455541550451411515551554155555555551514555454455555555555555515555554155555555555514555555555555555555555555555555555555515555555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999898 * 1000000 ≤ n → n < 52999899 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999898000000 52999897991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999898 <= b) (hhi : b < 52999899) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999898 52999899 RSData.cov b hb hlo hhi
