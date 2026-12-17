-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065446
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:37.018485+00:00
-- url     : https://prove2.me/submissions/6f712937-0412-44c7-9251-4109f1e8b190

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065446. Every even n in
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
  0xac20c0042080052700888080e008142db00214081aecc41f40078125cc4000c10008bd0324cc801e347ee000300800d1f01b540805aaadf24001a19c708000c080357d0256c080120419bc00b40800bf513fab480180799fc0096385598000c08008ef01abc080224db17c001446ca9c0046080c0f10004f8803212b99c006a08024a100549080c2366d6c0568080096b14c694804413f9ac001e085a98b000118803c94160002940866c8003c08001073a35e080a88523d0003c282518000a08023d5000c8480780804b6d00305480020800101dc1ef0802a9ddb64002e05c8e0002a0803ba7002db4801e0806db10011d080202c2070002e0800335113004806e100007f0553b8805e34aba4000c01a91c00720815b890002a0805608001a58a0f44801c15dc14002a12c6480008080188f0f71f8807609153c15fa,
  0x4b44401400849b2b00003480fa0fc9d80042081564f002b5c80320801d0900c670801605b2cc000c08221b100027c80260801ea100ba2080702787c0000e0c794c003604c7d8007e5778dc000c08207d100080c801e10a15800400981817000018816208008cb128e74802c08002090e571480480801c0900316c80304ca7ec00a6080058f6dde5084460800c95002e6c80a0024a44001a0e0950002a1ef014004e2e70e003728ef5440016411c3000020804eb3000ea4804c08013ff151224800c086ea6b0000cc80322cc588001c61224000180366300036080405d002bbc802a0812ccb0000f080140da138001839b1c8002203e5a400140e5334008e08022850020d080ea1318ec018e8cfe0000280802b31007230803890a7c0000605b3e40088080089f0ac4f480aa0802fdb00faf08256089d5f70000548090,
  0xf067800180802cb703bbf88008081957900192880340834f870000608056080048b00bf8c802208c354d000090829a080aa3900a7c4816e080059f470ca080689617f0013242e48c004c080127900ad34802a0804285003240807e11eb3c0014080c2ff00118480f65e9870001c2feea8005a082d72d00060c807a08020c30b90b080300ac2d00030080005908000a3057cb10004080048b0800617004399006c1b0930008c081eadb000f08816e10171c001608018ad02af308720080e1cb0027f0801208030e502948480c6080011509e8e0804429cd0800060819dd70002cc8018084065100020c8028c8cbbc000c08009eb1c479c800297aad0000a080032915cef480120802ba90009d88002241d2c002abce660008a2761dc0064081f5cd0009cc80080804e1d01d20480183085ac00c40918fc0062bb6478000a080966500066c83d808031a9001a4c8288080026500f834808003f20c004c,
  0x986e2300002880760801ead01367480a40801c27004084812a025ad0000c0240d8000c15cb40001aa5e4d40070360174001208006550065b88002bc6c6c00b20800529015ea08048082147500111082ea0802b4b00163c800a0496080036080ae13002b148038087d6c30001648070080817d0005648014080015b08001750f231500180801d871b585480a60806781001608819a0d03540016030558003209328c0030260764004e081861f00014880c401f380018e08005db019f9c829208001bb830f40805401de08003822f17800040e77e0000e080d469008324803602ec88001622aa3c0090189b64005608025930d7f20803688acec008e156a08000e071cd4018608070f90016708064080002508002a148c229004e08007cf0292bc8026080035fa6aa408040080263b0ff240808001dd40013612ddac012208538b50000b0809c8fd7580028,
  0x227af4004e08f0d8001643d85c00360263d0001209c83400380801a2d0036ac807c082425d0000e480e602751800c608004431ffc34806482ec54001408001b70d9f1c800a08002cf175908802c08018c1001c9081da0800af300356c8040080077901d004806248aaf8009408580a300003081d00805f3500391080d00dbab00158080015d021ec0801008000e506b760802a080214900579c80061b09c000240818e8300049880bc08012c100520080120833e630000dc80a01b25740072085f737000048807e081b90d0000b4803204c568019c1f98600056823fc4003408006b91452e48020080556700052c80161d0760003608079cf00fe9481fa08754cf0001c0808a0219ec00600800f5900126480062629a000720800161080037301109d0042510ed800100800257007b488036105354008c080023302ed8c81005d89dc003e33ea5803760792e4007a,
  0x802ff9087a08800663447c004e0f5df000600805125001890801809c0600198178950002629054c014a1925f006ba5c3a6400360e3570001c080023b010d58801a0800c2f29ee8c806a0bdd5000541339f8009201fdfc0018080c55100081480160f6888000e0992bc002e080dd7d000c30806c049d58003c08004630058808018080227f001170806ea110040010997134000c30843c003298325800406367380036c70fd4008408054a90010a4801eb547a8005c024f50002e0589740236d66ad80114080001d084d008138080178d007ff0800a08010bb1cbe1c804e08001e7018060800c080103f055ea8807e082110700027c800679134000060800295059de4805408146a10018cc81080e37e400d4080715f01bea48034259ac40092019a0801ea080011503e9dc80961a6d480002,
  0x27b4540054080540d0086dc800c056a84005608023dd002cd88126896524000a08029a10160c8817a1c0d64003808336bb0000a4803408b98eb00003c80440809d0100cd24803401a25c0062d3095801060800b9927e7b48012081a497001998808408000d3024db08014080e3c5000b18801c4354b0001a08005fb137ef4800a08011ab1dd43880420ba14400da080082901cc70800a08073e700081c810e080139d01fb0080c008019490afc8080262938b400340807a11013e8482a208042e304c1c880640800ec32b0a40802602aa0c0012080007f037ff08342b52484000a0804f4901819880063c15cc005a08000530800397048fa901b80801393006b08804008c7e950000188014080eacb0053e080240924091000028801e06bb0c00de084e60001003c1800032080632f0123448028080247f03a80c801a03f3e80010081eb29000078800c080031300c5a0800803197000dcab12d80030,
  0x804bbf000390801a0a2e2400ee0808ac70057c0813e080042708e8b4808c080011901749481660800dff0167a085a60dc4040038080a29b00247c80300670c4002408010a50011b48046080763f000390800e79fdd40036029ff8001e0af7d4001e080154903bc5080120811c3b000adc802a080012500fb08802a1d170c00183e077c000a28bde0001808038210006f0803008005b303db30804e08003df0071f4806e0805aa100186880100e7288000e0800b8900358c8124080038f125034815208007d3002890816208000a304ccdc81b608003a9020a80812c0b2b38004601b86400de0800fad0279608032080018d08003fd016d0d019207d54800063f5b4c00040800c5f01e804803008014bd013a64801a13a350008821cde0013ec58344001235ca00005a0ee0d400085c31740040080021d202b6c806c0800151080020b083f7d0084087eddf000084801242e8980012,
  0x81b1ff00011080400801091006510803c02455800440426d00096082a72500058c816008000c102543483d409af34015417e23c001a1b88a00042466d1400120800e2f00c838803cc7300000fc2a3968000a08032d101029c807208cc1000480801af3191b80804e2ae9f4001e35eba8001a16e0ec002e0af1b80002080896300034480a08c529c006e08000fb460fe8802e0802ba3003a14800c08070190158c4803208000df6801a0801c089498d0000488032026d5c02865a442804520cf8b4023e3020b8008a03d80c000c2e986c001a46cf58000a089dc2500003c8026081cf4b000628806608005ab036e8480dc0b9dfc0008c16d0c00343359dc003c08842350000b4800237cae0006a08001850572948038080125f05561c803c080562f005b0c802e080098902f5f8805a080010d00d674805c0e740c00a6,
  0x8000ad01e6188194080029502dac082b6080048106942c8066086088f00016880ea5121e40008080baaf0013ac80068408f8000408001910238b0800208003e500410c8028ab77c4000e0802d4d00e120805e08001a311d06c806e06d9d8004248186400422339000028080003b051f30806203c92c003407f9d40012113760002a080011b0f0b34801e1ad0f0011c0805afb014408815a08006a1047c4c80808b4614008a080042712205083f00801697283bd081b408e08cd000018809c0cf9900050080444b00aeb080160803eb900a674802a03bbb0000808b56f7000020802a0800355124324802208080bd002a18802408010bb0255c080500803bcb000ee0803a08068d10004d480446248140052d18b0000620801181013574803c57a184006c03248c0040080033d00df2c802a0801df91814e8800e06517c000a080020902de28805c080006b18209080be08003d1004d948152,
  0x8011d1034b78800e0801ec5004ad480480803e0502cb9c805a0800eef015868804c08004810e15a0802c08095b70003f880240add40003408ffa750000188056080178d08f9b480160807000084080266503ab48803201b86c00460800e4b04d56880ba137424003203ac70005e0804553017f4c82e208002f91824f080020800ddb338e0480a80b0194003608081b3001e10805408005ad1964d8802a01ef64002a080010d016160803c1d82e8001c08000a708000fb6171f1012e080c437001714823220bb3000da1972dc0142058c3800180803d1b000408802a0855c1b0000b4801208010e7004d10805009389000426cb404001e044f9000360801343002be48042115700007c080826f0002b8802c080f2410001308052081306d00336c8050c4cc4c00220800a6700adb880380817bcf000218803a0800305037ecc803e066f38004c083b04b0000f080d408036ad000508846608098e30002ac802a,
  0x3b1840024081dff5000a2c801402699c0004122814009608004cd02986881b0080010705e00880380804f810028288028080244104ff38807808002ab010ba880c0080007108000bf02278900120f44ac005c08025bd058274803408006fb00fcfc8030686454001208003cb01b8a080f226243c004837457c001e0804f850372b08022031a94016408002dd080042d00f23d011831c3a402e20800b7b003d5080b40800083511cf880260800b8d03a03480c008008410ff8448132080626500026881241acbb00194022438002208010872d64bc800208044a50028a0801e9eb18c000415faec007822317c006808ac7400720801efd018248802e0259ec001a59fe18001c0800c7700b3d080148da5e80052080a97f00042c806e0801d7b153788842a0802fc301bc24805c080116902aadc803008006650b8c048070080004f080006727648d00c00801c4f01077c8410b09434000a0198d80018,
  0x4b8ef8008a0cd5e400b6082ffe30002a880040823eeb0001b0804e082badb00020480207b9e3c002e08611b9000078800808003d1004738801e0fc08c000c08006f1028a8c801e08002f91362588022080005908003fb02886d007ece272800e002beb80040080003d08000e36c26890066cf489c000e078b3000420e437c009629018001fe08075fb00490c8300033c4c02e85d40c4000a0811f390025e0800c177cd8006208031ff004aa4800a080269f07b03080300eac90005a174fe400720aa7480032080b06900040c80280ecb2c01f86d929c002c0800065080035502f02d00480236fc001c0c1d34001e080139307cd8880260800a1f7aac4c800a0eb0c8002605d134000402a72c002608000e514ebc880ca08000b5025cd48002080ad81003e2084a408005ab0eb1c880240801733005c90801605b91400180955cdd00000c80124abef0005a,
  0x8013d9000fec807002b194000eafd338005e02121c00382407cc002e08002cf327780809c1ea0c800140263e000124153c400880800757006bc48078080079d018f3c80e608347450003d080100803121001b308072195dec0074080345500a8ac81740d85bc00de080365903d2e082b80442f000a2080c85700032c809608002b319f0c0823a01a2c40150085597b0001c48016080004308000a756bf81001808006fd0046b0800614625c003613cae80060d24e480044020cf00006080485b0009dc801c039b1c000201c358003a08002ef0475bc808401d16c015c47bbe4003c080007105a60c8096080010f080011513161100027788ac00c408001c9008dcc82de051418032808038dd00af38801a32aa84002e17488800740f29e0000a08021e900416480f20a5770d000008808a0802a6b03a8f480968d7958008a080003b0b9024808e,
  0x801feb0218a080080834efd000130821c0800b9b42b5888006080630d0007348010080042d00ee8c805008020ff00270480a0a11d74001e616f50006208003a904046c806408187210027fc802008d31c00640802e19004a64801e08016bd019440803c591d080024080004f04bf00800e0ad42c002802016c001808002230186e48054080078d242f1c80600810f37003bdc832631429000f6068e340034080655f000cfc804e08010732862c08008080050903f4f080061a6b94002208000e507c0208024080067906d6f8804e63a53c002a9a78c8002408593db0001e0800e82046c007e08158b10016a880160804e95001fbc800c080153d000e348006080329f0007f880140800d690032f0818a1bf69c02f6661030001c0837e4100016885540800a6f2c39b080400800a9341c7f080320806c670187ac8022080022d080024101d8c9008a213324000c1d361c005c8b45b4001c0800d4f02229c8014,
  0x800509bacbe481a290fc4800089b04380016080055711f5d4801e10602000200801795229960802808017410061b08008080051b0d33c0802eb718540002080c9d90003208028400290003035793000380589c000184c5df0000a084b17f000174800e1d36600076080163d0fa53c802c5d1b0400420c401800f00809095003a48819e02c65c00780800d3f449d44815c5b6b8c000a08002810621c0802a08001e708004690080f500120b45580024080486b0148808086088323700005c805a0800e210022408010080004f08001b7049fe1001e0800fbb4ad3cc803609e9b8017a0766ec00629014c0041e02dd1400080800c3105ddcc800c08076f100031c8016020af000961dbd7c003053f9ac0042343620004a0bc404000c2f1ae400300819cc300013c800a06e880003209fd8400c6080047f006ef0807c0800815017568803c,
  0x80413f018808808e103af400b616624000220812a370000e4800e080003d08000e514ad61006408000f10432188020262418001241d5ec001c080047fc5b05c8020034a9c00240800f0d0055c481c6041e080200080389907250880d00910fc30000188032077aa4000c0807fcf009c648004b614d4002a08101bd001d108030081d279000090806e0801e2b0ccee48046be6728052e3c5994001408000c1080016f0549750040c186b4002420b374004a0829c990003f88048080b5ed008ea880120803ae5003de480902a8554010e08001c1080037703ab990048080004308001fd07ba59001808050030366b880162be60c00860811ef3001160805e08007f70c837c800c081cba7001d4c800c080082100977480385deb6c0016342fd800140663500076271314004a080166f00f0108258076280051c08024cd0010b880220e322c004e0810975000198802a02e71c0096c0670800e6,
  0x8b450c003006ea7c009a08006df116b20801a080109101cd74800a40ba9800901ec25804260800cf700735c801405606c016c03b244010449156c02e60800dd5001338804e0804c8d0177e480141694440072082a41f00007080480801faf001de0801c080044f004068804408000a308000c7040421000c40985800120843efd0003348058080230b000eac8050029d5c001021c2c400800801e9504314480600802fed058f54800608271c9000f58804c0803d330022b0803208c1c75000014801ea941b0005a0818a5d0011bc804e083696500052080ac080025f1676288066888e7c01325ec008040801a748003e320bc40006027e0000160802e3f0007bc80262d7208006633780400183a5ae40004080109d01142480b008011f500349c8154080355100122481f25080f8005c01b1a0001c080cf370071b880266d504c0126350bd00024,
  0x9b7a0003a08139670005dc801853dc9c00e43a3a94003c1f464c006c08017a514184c80da0331f004e418d788004a0508e4002402308c0048066194001c0805d3d0082148072080403100e160805608000b507630480540a748c0024080023300aa14801c080099b1ca9dc802c151cf400166bb698000e086c6df0000ac80460850009000060801e0a38b8f00000c80f6104868003c0800167080033b032941010a080bff300170c80dc3fdeb40012c1bcf0002a08010850202ec801801ed74009e080772d000dd0800ad6abbc008c0831d1b0003f480124b1040014a08001cd032adc803a0509280066067854005008022a3018ed4807c08009e3001b8484f41feddc003c03365c000c080263b08a25c8010ac8b04000e2374a0003608002d708004930095bd003408093d70005dc8012059208000c0861ed90000f0800287cafc006c,
  0x9640000180e92d0000a0801f9702a6cc80f0080b2f900510c85520802141012ca88026080a0c90004b4800608002771407a080160800373722bbc8048bcb80c0056091018005408011630d78f080841000049785f688072080328d07b7fc800c087c44002a0818edb0000b88010038c88000208014e7007f6c801e08001a3037f288040080cd8100079880fe08010af000fec80a0080c8dd0017c480a4a6ba9c00b20811eed00087081ee08034810041bc828e080738101b268821c082598700008082462f6a34004e67926800226ab54c00660e1c180044080205f01244080100802597000ba0803202174c00160ed030002a0800059068244802408217d90009fc8072237690001408003a91efd28803c091d50004808026cb02006080a6085b5a10000b4805a080005303a020801e40cf2c00a20800b230a0c2080a80800137121dd0800c080664d01bd6880080b98e801ce08e40c0096,
  0x80025f682d388022081dda700014481160801c45004048802808010f107e0a880ba700b6c03361901b800fc792120015c148f9800800c33880010a458780008063b6800660801d9f001f648054813124000c08095e900062c8022195a980032d2cbe4006008002d708003df00ec55009a5b62f0009c0800cf10092b880300800b6f1bc348805008006cd0159688006080163901f214801217ba680006080fc6d000b9c808826b884003218a3d800180800b3f0e6218807218580401b0409dbc0028a2348c00c2080042d003ee08022081aec100087c803e088b99700002082fe080038b03e10c812670ca28018e02539c0160080013d00efdc801e0808735000480803c09dd880024080003b363e4080626c7e5c00183828c400060800209063bc080640f1818000ea52bdc0028080386f024024803808005bf009c94807008f7bc100003c809e,
  0x204e4004e0801115009ab080363cc96c02c014b274019c080d55900021c81ac080d261001e4c81c607aa48003808026dd0062d8802e08016e502f31c80061a8dd0000e080401b0021bc801c10c314001e7534e0001482c7f8001e1ed744004e65e96000786a3010003a048d5c000c3eb584008c0a39e4002a086368b000038806c04c220040008016af0bcb2080720803373003e0480020c299800180804f25031228809c0801e0b01a1d0805806f2a000480800a9f0c2f1080de45e94c016e223728017424f090002c7513e800780fbe48004e080091d004a6c80280801a2d00d824803801bc8c000a02d888001a0f465400d8082beb900010480040803a2b003a44800e080637f000490803c158e1800240a92b000c669ab9401920800133080041b031c61008808025f701c11080720cf99c001a,
  0x80c63500279c818e02fcc8001818bc980064024a50001a09a7cfd00001c8066080103f46eb508070080144d0a383080b4a5937800020800fa3024adc809c5feb64000a080370302a918800e08179830017a4802e38bf8000120ab7140014177554001e09c1d800481f1be8002201d00401040802a89001f94824c081df1d000164823802a24c000c0801fbb0009e48012080004708002dd1d1ac9002c0800655004780801006bee00014080038f003ea880580800815372a6880543734a00128080599f00445081aad0a7bc003a6cee380014081564d0002e081d40802f41000cf880dc0808cad0003c0800e038b34000a2620b000e008004eb01dad0807e08029d70042748004080a061007cd4800c08022db13b21c80ccacfdf40038023bf4012a0802fc30031c8804808001b108005810090d9015e05323c001e0801bc50af91080160803f0d05a4bc800c1b4fbc0030,
  0xb257e8016c0800871cfa4d080181081e0004e100002b08000530b250d008a08004c70807308006080b8670045fc801a08006c5002710807c633ac80092080da7d000adc802846bd7402a8599f8400820803eb900285082fc0807039003e38800a084b04300020480605a8afc003e0818e87000db8800a08079af002a3c80080803b53006f0480b80852fc0012080051b026970803e08894c0010062f34003e261e0800420cee240028cf5874000208003cb5b9b4080400801039002c408042063d44003608004bd0de510808008016e5010af0814a08017d515a2dc81ec080111504600c8054080658d002d4480a608004813de090815c080d709004cf880b60b1acc022608005bf015f0081d6080010f080017f09749d001808017cb01b074800a080055d014b50800c023e3800e608054d1000334802804446c001808002c55e656c80366fc5400014083602b0007b8802202abdc018e0ac828000a,
  0x3c76d4003c080253102c9ac800c023f1c00380cff2c00243674e400124c7bc0009c89fed8003c080bdcd001c9080780822a710007a080480803ed70381d0808208026dd01460480c80800443017d7c8076024c9002540800679005b48805a0859acd0001e4803c0839d0d0001c4804e08004d526eea08066080729501d35c8022213930006e27e0440022080018d0105f0801234227c007a08075eb0186b880340803a2706b5b08014764ee8002e01f3ec00020804d8d02f3d881240806e9f0076e0824ec16e94014e4eb028001ec1338c011a08002ab88f3388008727ef8001e102884006a080041b080042700d069001ec0555c003806331c000c0802a550049cc8034b77d7c0024080075700396c8054080283d0112a4804408019ed055e8c812a0800e21093120806e080363505f99c80a8308b84000c88974400ae3781c0010805aa900024,
  0x1384c0004208021f5034694801c1f6a0400560494d800fc08017ff003b6081a8037e90003ca838b80050080abaf00aa98804c08002e701ed208230052d00008e4d3dcc003c0800377034254800808000e3018ac480900542d4002e080042d04f1a08156080010d03fd1483ea0801ead0265e08008080871d014350803429aee8001410ab400010440ca0002c080363b0616b880ae0803865005584800c080010701a2fc804e080a4570001e880c408004eb045ed08050080183b0b71f0802e0800151080049d00b07d002a0e1060002608020e308a41c8052080d9790038d080560e548c041e259f0800080c9a18001c081fa470000c0800208010c1070c24800c1aee8c000c0801ca512d8bc80641df90400620840f85000080803c11dcc8002e080fc37002c7c80d86795fc000808001eb0287fc80a0080305b00060c803808007eb12a7bc80540802c8701f2bc81780800b3f002e5c80fc,
  0x8009713675d4801c0d7b2c00082bf0cc0006080044f010858813c0805f470102c0802c0800269020098807e08003a106e794800c065f5c002e0fd06800360a3af4003c080024b08003f100764503e0120d3400721b1b7002dc080f4030002a880ae0cee6c0078aaf14c000a080524300067880260814b8500055480a00802fe7005904805a4460b8004e080050b4f6b5480020804ecd0007e8802801a268001a6356cc005e0800a9f0f9af8800c201120000608061550003fc803208002ab024ef08180080be9f000fb0815408001070103f8808652a794000a08016f728b8b8800608023ef000b4c805401b78c007208000b501b4b08050080015d0b47f08042051db400be1b789002480846f250000e0800a080111502bf148014080025929195c802e08014e30314588024080006b080018508cc4100120babdc0056c582b001c6080085d00f75c800c0ff06c007e083d37f0000f08008,
  0x840f63000390809002037000746b0b280090046498013608016f919ba8c80780803e2f0014f481d6340540011e080d23500041481fa08001af026770804616a8a4004a04729000a2080833f00024480040857c4006c0822c150004bc807408034130028948114053384002e08053f501e5a0801808037070065d0803208013490026bc806cc6737c001008257630002dc807e080bef30002e8801808019a900cd98806e0810e070000ec804808015370120ac8054054f0400ba082e6190008208064307b18005008010730088b88054080074b2db6b0805e090a81900002482d00804a1d00705c80240800c6141e97485580800df305450480260b7430000a08011d7215dcc80320803463002008807808079070007a8807008024050318188014080602f018d008012056a2c00ae080975b000b80809603179c007e0801aff01065880126fe81c000a0800493048360800208042d30090ec80120261e80036,
  0x800a756b8b9080200811700042023b3400160800067080007f045241002a07986c0014081d82d0005e48048734fd4004c080006d08000bf49e1d5001e43eae0001401dc6800720800d7910172c8012080baf1000d308010082d59500039080ea0800f43036f84806208006fb05efd8804e080786100be94801e101ea00036080a3e100640c801608000b308001fd015d0901b8081a64d0008c8819e080007f0251bc81ba84c0d802de59bd14004e031df000160c97a40008088034700001c80de08107e70000f88006090210d00001480eab678180010080006b0d1268805c066ce0004e08007c315d2a4800a07deb0006608045130240b4801408576b500007c8082081fdb300049880120801b410547a4800e026708007c05df00000c080038f080041b008d1900360953a6700000c802c06c704011e0800287103ed880260810b83002b4c800a0813e97000be8801e0801e011457ac805a0800463004ab8809230aed40082,
  0x47b648009008003fb01b7788042080277f0056a480d2081e4310000a0806601f384024a08012b5001c80802c080e3390006c880ca089dfdb00002481aa035ac0001e08001bb0a73dc805a0287d0030e080044905452c801608005091464d8800e2f4d94002208008f503a78880620804c8d0003348096109b68001e080017f0913fc803c0ebdd4000403f744000808867650000948136080191b007c8080ec0eb268005a115ed4004008006bb003b7c806208004a3080085300389100520800aa9009384802a089bbd500001880a8107b68002609559c003c0831c91000064802a080632f00bb9080125ac634007608001bb02e8c0805c104a28004608015d701bbac82e208125800b608006f1006554804624dec000082d6a70006a08005cb3bfacc802c0233ec0040080094d266064854207de000034080008b1c7b68800e1ba9e400720800a1f021f28800a080326b047dcc802a,
  0x3c6768001e7235f400140b9734007c093dfdd00000c80960805aef010c50820a177a2c0120080004308000ad060955003208007570e4e78801eb0e37c0006080085d06bb108028080d4e7004140803208eb00100002c802a05f9d800180801307087338800666cefc00280581c400140858ad10000dc80ac0c245400c8080158f04711482040813b2500299c80fa019ad0003c080745d010c388096030c9c0038139a74003a0801159008b68816e01b74403c23e1bd800460805d67017afc80a40806ffd00164c803a7a0c40001207065c0008080109d00320c80100800d011a39f480300804f870012548030080010d080024b011b5d00021e6818001c08df90003208000a715e924800a196518000808f978004206dd2c00420804c67030ca0809a02d0cc00320811a3d00126880e208068ef0126248012088c6f3000060802c0800359077548802a0960f40006,
  0x1b14240010080063d08901c8018080e3630002f480120808a230004808024080ebed000288800c09f7e0004a14852c02880c148401ce08051f500412081e63a5e44019808024df005c8481085c1af4006c0800bcf0b3f9c81fe080028358840080340810be50027a880020800853004ce4800a041580001808049b501e8d0800624e13c002408433c0030080f5630016ec800c08009f700963c80080800dc72121dc801608000b3015978801228db1400360f901800ba3640a4001e23a22800740804b250036a080940ab168001e0801c9919fb9c8030080276b08b074812e080132700110081140804d5100195880180806d7f0007e880ac17a7b0006209dd0c02d6a79d200034080d021000168805a0c015c000202edc0002a0b9fde5000004807608000c165328081f40553580030080a7fb0001b880280802e9705a528801208004810d1334804801ca34004e,
  0x8129fb00023c801009369c0086501818000608002d700920c80040800859004a04800208005d50db2e0805a08010e700148c808eb2dcd0000c09e079300001880060e5d1c00b608000d303b200803c0dff5800a83d3ee8000c080b8750002e0806a080040900c0cc8084080028d614784809e08027b3037b3883ea1637bc00761129c800240803941003000800808005b3007250807608007db1e693c80480be05c00bc081325b00044c800a08001b702d52880201b543800520809da50002dc809e08001e7122d3881320800647425f3c8286080161315cee8800e04a83c000a080690d0158e8803c1c81500014080642100023880820c767400200883f7b0000648030279524002808000f1013d6482b408049e1006a7c80460ec220004e0b540401a008001bb0351ac80a640db98001811ea88004a6fd21c00180807741000214800608004430ad4988004074a30003e,
  0x51bdb8007e28fe74000c0b326400280e799c001a0800125073bb0803c0806439000ab8807c0273000002080e4f500040c8018b5f4a400ac0801bd1078b04800e085a565000038804c080011b4716c083323622c404d41040e4000409ce4c00180508a40062080193302573880520835f8d0000548012080008925017080141e5618003c0803071015770801e08070ab00a9c480c61a6978008e0801e0b06f8c4803c08001f705c1fc807a0d1c00002808095810032d080020805d3d00c91c800608150a7000820802269b6dc001808010fd01317c800208073210023c880520800425994c14805a79ddf0001203b754004a03222800760801c810106a480b4080a987000aec828208148f30000c083f008efe000020210dc001e024b6001f0080024b00e4c0805408006a10085f880080258b80060070318004236c63400544e0434003c,
  0x3b2c98008405b9e0000604c34401d6064d080054083339d000100843e166b2c000c0919c4003408d333f00006c80060807b37015ee880480270d8004a080626500d78480820805461001110802c085f5f70000f8807c6e9e80023cbea158011e080d5650066e480b424edfc000e080698300ae08800a16490400320a1d375000010804008000b38aab3080028cc7ec001e0800be13036d08064081e2bf00007880e008027c50dbf288012080079d008bfc8016320b980072080159100e97c803c0802b6900126c809c0800e4b004ecc80600a8714005a080005908001b1089a310002674944000aafb55800e631ecc4003019a38401ce080298f06565081c808005e70d7e4082020e529c00202579b4000a0812e8004e0801ab100b1b4803e0800ffd0133f0802e0800b9900387c80cc0287640036924b700002080751f001cfc8030089bc40042,
  0x8085b70003dc810808005150800683005e65002a08005a70d6280803008016cf002420809681541c00128c2030000a08071ad01aff480e00804c0d000a0c80240800d552e3c548070a391c4003e2214b8008841a618004402ce4000040803bf500607880144d557000060842aab00005c801008155f500063c80440812cd900073c807e080147100b320802e262a1c004e08011f50253f8805a08051d301b9b4806204097000b8080850d00ae0080a408ac1f900003882d0063958033001f58800064ca84c00160809d27000180804208129e30009e4807a080003508000df34bdb9004803246802be08004d51fd6d480461d0070000e087e5d50000348004080074b002ff480120800029074478800c080067f0029d08008080051b005000803c08051cb000c588064199ec0001e08211e10001a4800c09590f100000c8044080044308004a30037dd001e0800bb91ae4d88022085655d00017480540808c6f006b34801e0804f63000480800c,
  0x8000672c3c5080040800925503808800621cbc4006c080280d00348c80080240a4000a08000b313ce00800c564c7800300806fcd001f68800e026974001c08537400420809991002f10802a080092f39fa44802002990c003403f8c4009e04cfa8001c4455c0002c40a7c8002e06912c001892919c001e0800133013320804a080d4e30008cc806a080042500f46882ae080065513570480161532d00006049ca400247b8c04001204f8d800061a9ff4002c0800c8305cad4802808005c9479afc80500802dd3002f5480581584fc000e165538002408022db014ff080480802a5f0038c080100805179004c20806e03b2e400ca08006a10fe010800c028c98001e693ce4001e08011d104eae0806008026d50008a085c4080094d003b2880560800ad946b2fc803006f0640036080509f00076080280800ae5257bb0800c07f0c8004a,
  0x803a1f000b7c800e1fa920005408041b7003ec8801e040f84002808004e100636c803e10b350004640329c004e080618b00073880180a6cc8001208079f70004ec803608a61e1000048811c081e769000c7081e6080f44019e9afc88000650fe0c00280a2c02500000c807e08009eb013fb080180800dd50e400080540800527005e9883b611332400ea0800779031f18802e08173e300233480ea080037308005b30061c9002a081794b0000fc801201e33000440fb8d8003a084559b00006c803208e21090000108040bc09700012080659300030c804a086f5ad00003880101feca80072081413700087c80321bd5b000120c38fa100000480b2224a48015201ec4c00100800493003984803c05f2ec00240e1b040014058534031e08005f3002c0080a20303a4019808009c700642482f41ace0c002e080015d0174a8803c9019b000ae081fe850004a48032,
  0x804bb5001988827a080074b08008c3001f8d00c80801393001a44802e0597480012082d7c002408000ad0e9334801408022e5009af4805e0800481355fc8802a0800da300843c808a4e87f0009c08072f5002d48801408005d57a573080340800b036a687880026925b400b2080007f080008307ff81004808006079c7950816e892974031a080191504c2e0801208018d700611c80300482fc002473d5b4000a08001b7228900803c080017544a798802c0800acf02515080047ee2980048081eab1000be8803008000b50164288008520cd8008408020c514af20802808007db00efd0802408007d313303880201a0c980124386100010408e8e19000058802e08121eb000a5c80d40802e39000d0c8298080283f00096c80b009472a5000014836405f31c017c66af4c000a0df3b000180807eeb0058e0800608007b5002b448032080189d00d91080040807ed3000978803e0803ba7019354801e0801517003c70803a08024410008648120,
  0x81707b00037c800a0800dfd0022f88012091debd00003c804a1079c00054080591b022be880ae080075700a2148028080016703c42c8152487a3800ae08de2c000608007cf2431a0800a02b9bc0012081526300091880ce0801b831cad4c80f65358e001607e2d60009608cd3d50000848048b2cfbc001a11945000360815ee90014d4800a08cf7000360802e79005b5c800c080033b06a5cc802091dc0c002aafbd5800241cdf90003c04bb68020204353c02405e707c0044095154100001c801e0def50009a01e264003215ee58001e080c50900796480a8082126b0005b480f00a346c0324294b3c003602f5b8001008000b309ae18800601db8c00140800d1300599c80782860cc007c08014b7221d3c8030060e04001208003cb258528800c080106908e5c0804e2020ec003608001cd08001eb059ec900e6085828300003480d2,
  0x101c0400428a9cc00006080032b08004490178ed0042080006d07daf080b408001eb4a8f0880140800c0b00802080043ce1a8004a080080f0020ec80040800ed50024848002080139d0df88880ba080032910dc2c808208003f573de8080f20a5d64022e0804a87009c40803607a5b4002e08003733bc1a88078080c9df000168801202c72400246492e40054080047f008874805c3e17b400b80800e5723721c8122062a380028206508008c0800a3da43e60806008000c181a6a0800c080341300056880be1ad0cc003815ba740046069090001e0819f3f00081c80c0056cac013409791c001604ce0001bc08016d9005bf882703f1ae800b40800167080037700f241004a0804ac30056ec80601e61c4000c081aed30001cc802a09838000062821e4004809d80330000148012080095f0313c08054080035f056398810c0800527046500804e0800aab7c06a4804202772003aa,
  0x8018df0fedbc80d0081f3b10007ec801482b394004c4adcb400180800a81023d54803c0804609000354803618a098000c08039dd004c808062abc31c019c1a037c000608031190034f880c608002590f398481740801ff30151bc83d22ff220013297436400560800907018dd0807208010c1000df4803601cf00000a0807d09015ccc800e1daef000427f7a140006034540003608005cbb77e448082080026902d570802c080ef4d000f588052086b2e100009c806008005b30632048078020e2c002a5beb70005c1b1b58010808016eb0c99b884140852e00030348280008e088614006e0809ce30003f88024080003d1082c0834825fe70002e0832953000054801290da7000420800029080c4c80b6080003b05c6c08034080c7a50003a8803ca3b960007e087d297000054800c08031c301728c8036d14ea000380406f0000405c3e80012,
  0xd49cc00040800107233bd4c006165f300008080046902dd40804c080026902e098804e080008908000d302a78d000c03b28c002426d6e40018080088300522c801a942398003caba1300070032b5000260800185012034801ea7a0080054153940002e083843100012c8018240f3c001808c67a300006c826c1ea774054c366434003607c34800163a0c8c000c080124700195c800c080346d002214803615372000068d969c00440917005000034803a08007db0070f880127fe3cc003c08044fb002e44801e0800fd108838080900801a11009960802027c0a00004a600c80066080142f01262480360802b31000ba080240801e3d00f438802a7176e40008239b64005a080059f006b808070670620005a2a5cf400081ffff4001c3a69bc00180b64e400060800da301a598805a0270cc0056a33918007e,
  0x80112d00337c801c817974000c0802417000ce48012370f98003e0801eef076c3c804e080063d5a8e40804608014b1000d74805001f7140004080024b027504807e0805c0b0042f080422854bc020c08a743500004c83d808051470029d480520800049080028d0a52a1001a0a0060500001480340ad5ec006008000b5080026b12711d002a08006f103fcf0805a0800925b61cb4802629ec100178080003d080004f14b50100c80817ea90004d0801c0800617005748800c0805803017a60801a0806b9301d9848070034be400080801a5101a57c80484d8c34014a080094f9950c880a0080006d03802880120464c4004e23338800360e825400749ef06c000608028df01b48880223b2e6c00ec634d5c020262d9d800020800061028a3c806403035400200801ead003bbc8094080201b00ac44809e198a780414834f4001021b04f400460a2f300048080178d1f8360801261a904008c,
  0x80018501b170800abfa5040018080023914441480140aa5cc0022080085d02f9a0800e0801241003b5c808e021d98000e0809c67009314802e0802573007590806e07aa4c000a03c1800026025934002e08003a100d6c8803c0800a97001ce0802a08033c100227480180809631000ffc803c92fa6c00148a0eec0096081fcaf000df08004080012508002d7019b490084028500001e84e25c002a080028700873080060805e85005754802a022650001802b4a0000e4637d4000c082b297000c9480340803cd1030e048066dabfc8003c07f200006c08021fb0d9ea880e608006fb99dbdc81d4080092f7b659c81f80800e9b002ce4807c0806037000864802a056388004e08000a354eea4800608012d1003bd080140392f800820807dad001f5c801408a44b900007c80e208000b5026598805a01d13c00aeb8b3d8026c08003a101a5d0800a0816cc100036c803209f0680006,
  0x2c844002c02842c000a0800167d15f808024080004305bd8880120802eb10016a48006080c905002ce88008984a48001e0814ea50002d4802e8d0420010801b4500030342510006c21e1d80126084114015cb4f83400d45b16bc03783b815c01e435a3e400b008002c502141c802a08007c9149e00810c1e1e78000c083406300015080504f9150000a08035e705f0f48044081943b0000dc80340867840042414e58001408016f700b780802a08018e5001694800408000b30363b4803604cb48002c08000e3121ee0800c1f22d8003a2007fc00080800dc704441c801c0800281024da480a40805897000fd480840800b03039f0480460d869001520801f910d6e74800a276b28002aa5c36c00260800ae5020a68801c08000a705b860817c0805fd5000a2884149f6200027608016a900124c81aa10f7c0005806a5300020,
  0x800bdd004f608408087cc190000b08132088584d00001c800608234c1000ce08088970d10001e0800a990455c4806ebe7eb800340801d7d002a9080240912180024d244400042bf5be400a8092994002c01b46401aa080057700d1c081aa0265cc0022c6ded8007e07c5cc003211d068003008014590012c88058081e7af00061880b601b554000a17a2e8002a0806a2b0007ec8050080534700046480b808549e900024c8002081c2e50007308064080a7290001688018080062f023b9880500e18f8003c080bbf70001c0804c48d938005a0800755d6b03c80300801e7101176c801e0d2a08005a08002c50088ec811c176a1c013208002415c2e8883ae082e28b0000dc817408023d500155c808ecd68a800ce0862969000154802a05277800060843e0100005c80340801a2122185c80c80801ecb007b34801604a388002a0224040018080be8d00015c800c,
  0x8060cd000428804608002a5080034702a2f5002c08009230078d481e00cbfec000a1fd7600026019ba40012080028703d5708004053fb8003076dbf800140e16e000160800e570061d4809e08008ef88bc8880406d1ce8014a18a46402f60b22ebb000008801608015111028ac8006080005308000e553d901002a080826100696c81a0088a3c000c080273700bedc80460800bf51da588801486c4a001d4080154300fef88084080085d018a1080540806fbb00062880c404ca40006c0cae78007a08006bb014b048004080f2bf00207c8006166020001808d2e270000308008150da0000604076c01680bd196f000004807c080927d0009cc800801b4040016146b50004e12e2740078080002b107034800c58896c003e754df0003a0800e59140c7c81160800eb7003a7081a2080211300d3ec812e0803347000eb0805e0805eb70048b48086080f445005e488070080074f02dbb88014,
  0x2cf34c001a0803001004ba0808408002cf0096e8805202ca54006c1637ac01561cf5f002660cfcac001811dc14004608220610000d88026080ab0700049c80400803c530068ac80540802beb004c74810808003fd32edc480bc219b5c00480b90fc0102080055d004768807602463c0048080015d0239c4810e08001df01dc4080200800ceb1e5d808088c6699000321a00b4011408005db00763c81620855aa10001a0801eb3b46c00ca08000490433508120641490000604485c003285f8a000300e1440005208003f10490a48096080037107a7308036080403f01c73480560807b5f00071880184cca7800460800175015fb4807e0a506005220804d33009c84800e08004a907b440803408ea2e900001880720373440014adafdc007e4f3390000608032a7000eec803c289ed40054080286701575480c608016d902db08802a08227d5000ecc8036,
  0xc318b4008a0a68c0002a0805a1300081c8176080260b00148081aa0c9f1c003006543401ae544bf0000601b57c00985bd0ec021618c6c801d4080a72d0001a0807039ee80004226514c00802ae2e4000a097fc800903549a800c00800de500154880fe0d358c000a344c58001e255a2c003201ec98003644ac34001c09548400a401a534014e2a51f0011008057c5014c30804e04396c001008006d30ab384801e1f4718010a0800fb5009c2c803a0fa170012c08003df04bc4880e6024e44002e080246704557080e6d193b4010208001010800133033f2101cc5dc31800c875b468001603cc3c00420801ad5001e788012d62384003c083916d0006b480020817d890027388022080a715004cbc818c0800cfb0016bc815808121db002a0480181155f4000c080013d08001cd0130c50040,
  0x800f07016ee880c408001cf009c00808a081a0c5001a94802608016af0f0aa08016080366b0226bc80240d1214003c0aa1b0700000c800e318518006674b46c006c63abbc00600801d630016dc803608001eb03e428808a08002cf0ae5ec800a08018c7131be0805a0800871003f0c802a0801ab903ddb880badb4fbc007a0809ff500839080ee080025716d07c86905720040140025114000a0a1820002408000132ff71880426fdb3c000208028bb0089908024080327b0008d8800c080178d000eb0800a033fcc00180802ba3001f8c80083ccc0400b40458cc00100806b7500027c80920802ccf03b2f08010807e1000360c7aac004208000c1133da0803c5f5a28002c080015d01331080060843d450000648180045bcc01c20801b250b3c0081780800685003ed080300c1b90002aaf4844000808006a307333c802e0800bcb0201308038080003508002870543810066487e1c0070,
  0x8000a70387fc80120e49c0005414fe98004e0461f4005c063904001608111df0001f880060801e95000e4c809e080363b0030108018080017f080025905bf61005236203400260806cb3005390800a4472ac04801147740054080327704bf0c800e033b18007e0800ae7001ef480de08006fd0181a0823e0aec3c00548a7734001409f83c000a058440006808008bd0475308016080024b0062c480180801079003f6c803ec43c180058412a28007875f2b800180ecb6800240808f9f002100801e04a6f400380849993000044803608007f7002f988018d21a780006abdba4005e080157d2beab0809608282b300009c80660a1868002c08006a1006ee08042080019900fbe481c0080083f00eb44801a0800a7f010c78802e0806c2b00a734809c15ffcc00c6097758003e0803761001054859a080352d0020d880a6080020b53f46c801e08001b154afb08044,
  0x32e3a800b40800053080064102aad103e203659400300800b7b99b814805c592a9c00f008075d1000e5481c60800337088d58808604823c001c6dac0400149d12b40036080020b0ec110805e080005326067c802ca08a94008e08000f116860080ce067bc400840802f4d006e44800624fad000ca0ae4d4000c45c174000c066504001808001bb03f15c80ae88f800002007d840004c0800a610e46d8802063fb18002e080033d0653ac800e0801367056e1080a008007ed0551d0803c2bc7b8000c08002394d7d2080d801fd1000ea08019db00126c83b60520f00012081124f0011a48028069d8c0078085c0410000cc803021cf3c004e091bfff00003080920803ae106c7548060c9566c001e1618900126ae8af4021c0803a5b008fec80e2043ff80068080076d026348801e05bed4006a080020900ceb880aa0800e350036c48028,
  0x80406700280c806c081ea9d000a648084080aae9000f2c808208003fb004d4082a81b7070004808020fb0038608030080092b427f008028100002b11e8f08012280000538502cc00e0337d0013e081224d003c5c8094486354008455d79c00fc02e8e4002c02c80c001e08004ff08005c9007269007e0ddd1c001221b9f8002408339290003b080220800517034374804408adcc00120805c390005e080340801ec704783880c002a25800ba0390fc001808115c002a042300002c080150b0fde6880280804b0d00ffa884b6b99acc0056080c77f0001408118112dd000fc0800083ae859880c808052430005a880300800b3f001e28801e08108a70006048012122d680006080060d00285480720802d07037b88813804ef980040080b827000468806c09c8700020133bb0006c02213800160417b40072910458001e764dcc004801a9dc0032,
  0x357cc00020801e0100110880361cd90c003016bd2400126c536800300802467007e88803603998c00645c064c002a08000650800517032ee100441f5698001208001910185ec8052080d91b0001b0805c0ae748005808048790035b880962b071c006e0805003000c20801e09c4e400760803e2302ec988078080048b031e4880320802b270640b480840803373020354806c0800c5b802e748276029d38005e84cedc0134080759d00022c80fa080454900c48080b60dd81c02860800a7500a848800e0800de7024754801e080283f0049f08058080078b0cde00800c080f8ff0031088024406e60005428bb88000809d8ce10000088006084ee1500003480105a651c011608002f99aac30801c0be758002632b214016c6f2d2400300d1c040246080299b0020888098021038001801a5880034c3e88000e4065988001a653b940030,
  0x84f51d00020c801e08001d30ca7008004080e615000318801208008e9d11f3c803e0800191008f68800ada9afc00560345b8002802278800b450df60003633d5cc00980b76d400d698b6c800188cff880062031f4c00040e2cbc001e0c73200024080051b02c0888008080015b016ac88016080052f08006d9003f8500444dd0ec045c08310090001e4839c0b8f8400de0fee48000c082af770001d0803a080065bd2846c802a0433f800240805789002e80804a08016a928c3f4802e6f27300042036954005007c084002e03d3b00066177c540042b943c00024080003d9cb0b88012080543b01aa3c800c0d233c000824fed4008a031e980094080020b119eb080de04b38400020800c07008e90823848fe40020008003130b26408088b963d0005606e4dc004c0817c570000b480c6080154905376082b2,
  0x8012b90024cc8014050e240016038e68003801cdf80034080050b11dd208032022f4c000408001af213bf48006062688009008004550358c88006080139100c4a480da0807f4b004a688174080116919456083c0043b2003f608007cf17ac2c8072080247d00805080960216d40052bcac00000c0802fcf0009488024100004921a620801808002d70260d0801e29157c005608003130073d8800a080dc3900225c802a08017b91f0fe08032021ee40046080547101f3b0805a1a6ae400b608004a300c430800c08002090476188022080017b01e98480660b01a8008008053fb000388801008007f7134658806c0803b7b000b1080aa03e0b400ac02166c0060080340f000ec4800c3f8b2c00122532a8000808002390404d8802e0872347000054805a4962d800121db3ec00486991440068080d9430001e4848c0321940210322f94014a397588004e,
  0xc9071b000004804008069bb00a7f4802a081e257000078806802d7480022d9404c0042080008908acc0800e0802975011384801e0827adb0000988048087a8c1000028811a3516c4004e080052f0174f88076080079d0667d481f425a30c007c08005093a33d480ec06e9a40022bce56000422cd96c004805904c00080808717008d94800a03f6a800240800ae7011e20808a080032b00c4748002194cf8005402522000280800b2da02ff0801e178df4000208006a1005050803a02c64c011a0805d4700142880960800089022d948062080108712a3d88040106d88036630fbdc00020f4388004608092bf00024c806e0800a1300f380800609964c008a082c6fb0003e0800a080152503ed54807401c6dc021c080351d03e23c82700263e4001e080115f009170801808018a7000da08094064398003008069df0005588020080024b148b388004080038b258db08042,
  0x202f80004e071694003e08003f1008c4880469744b40008080018d07a054806a2a19c8000e5d6ddc0006080d643000e508024080ce93000338801e08002ef01926480040800bdd50b9d4808602bce800120809c2f003bec80544720c40094080015b00d92c824e08319c7000088804e080010108003050172dd001c080f7bb00018c80060807091000e2880241e0780003c080005903c52880860408dc034216833802a40e4d5000ec0381f8001c08002410577208006080044301ccd48018084a243000234802029c14c00122f49800016081d8e500029480b6080023901082880160800ce302334c80080804c7f002af48030080006d08002bd02293500d02079cc019e63aad0012c080eec10004c8814a080033509d374803208003d7041ea0801008000b30dc800800e09b01a300001c804208005ab080067f0030e1000608149b10021a4802405dfac00b23fe4480018265d880354080122b0153f08212,
  0xa797b4004208234c7001260802c0801b650400288066080017500e5dc808a06e0d80006368f3c0024086654033c0803bf500180480240800eb130b04484ce049708021c5e24c00034080095f019ed8801208000f10591848036332ce800de08004cf8d0ccc8024080016f0205bc800e13bbf8001c080a5fb00021080a208131990007148006081295b0005a0803008822890000c08020080b1f10020808004093bb80030154698001e1785fc001a50208800161a1fe4008406ad040050085a76100005c80661bbb280036080cde7004ce48022080007f08001370ead390006080044937db4480241127ac0012b93fa00084026088004ec047f400420b5e4804fa0861a400760801a7b008b38801213940400602e8744001425e23c00820524e80086080215f0014bc802808008bd61053c801e0800511822570804211fe8c0096,
  0x2f184000c08007c3cbd654803c08003a100660c804208deb8001808007510926e880b00804a5d01b158809008dcff7000058802a4fdcbc015a0800119076200c02601cc6c008e787e18000c081c3b50001808008259810000a0801faf114f548012080025f1e1038805cc39880003a080094d01a064804a0803c89014b48801c080003d080040706f54102c408021af0062b8803e080383500085c803408011a706c8c480b601d378001208001c101b52483b206c12002dc02cf88009608000df02dec4800e0344200012080112d003fec801608066c50054f08008081ee57001280800a69c534000c23c58c002c08003130166dc8022080026b10ca5880260804f3f0017d4801e0d1830001eaac83c0096080163d084e688034080281f002d608030080003bb0b80080300801af30420608032a416ec001e08057d100bb0080060801777000cdc804e08418ab000098804c080006d059f40801a080463d000b3c8094,
  0x9a4b5f000018802408000c773e30080126fde9c00080f3494001cccfc24002c08008bd003acc808e080025f022f208014080138b0ab9b8800408006a101d8508042080585b0004a4805a08a9b65000048815e080a0df002704824c392a2c03c0083f44f00018480660800e9b006b98817a0812aaf00050c806412aa64006039c9540018080017b01ffd4802008017e9062dbc8078085ea8f00019c80401302fc00240802ce90013a4803c0800a1306a26c801208008bf04b048800654d68c003ccc7d9400062eb7f8004a08032c9005194806608000358787c88138111e38001c16ddc000120800233080035502a62500360801231365af080560800b3f0b205480c40804a7d0048b480060801b6b019f50804a08e2edd00001c80540b91c40022b57df000240924d8003e08047b10005b486340801a1100402c803c038e44000e9c4d30005206a6a4000608003c70052808020034dc0003a,
  0x80155f00140080c0082cbdf000380800c0800e21002618802213c07400480800251cf6f84813e07b498001a28b3d4009612215804485232a8013871a018009c0427800020367540001e131a140012092aa000421b0d340004949a64000e10511800ba3e4fac006a7065f0010e094f74300000c80540804d51001ca48038ad327c007808022bd0e94ec801e08000e509df70c00408029f3001008805408007e101dfa080380803e81006670801e0b344c000a05e2600098083a7e3000230802a080dc9f00354482a4080654d0051e482b4081eba700107c80183763f4000a021288002c1650100016080894d0043bc803e04a6d80102359864023a64c21000cc11c8d800463bba4c003c080078d05c964805a0801d39007c208008080004906ad30801c08000b3035fe880300800fa30c805880380801931054a788040,
  0x803a79009a5c80b60a7ad0001c0beb7800780bd318002a0b393401266da8980056080009d0208dc82b6080082913fad0801a0d960c00702ce284003e3e0e00002408008a500bab8801c473b8001d00800a310025a081aa0814c81002e4c80b402e66401aa0801c2b0022f08006035c14003a081284d0004508006080159b07ca94806c0801df50087cc801408012d1002344801008003a900bea4801a0818c6b000110804008001379e28f08018081895b00024080081982500016523374000c946adc008c08006490cfe3c80b80807bd300066c815808025d900088c83220800e870a2e1081d008063b300f4d0816c1f6308021e0802ba504d08c802e080040901c020803201f414003c38ec1c00525ed160000c3e5b780056082dbe70003d4803402825400080b930c003a0801de1001f5080381f7b40001208310bb0001ac801002997c003e,
  0x21cc80064037e6000e6080092300260c808206897000e601a98c019e28e2f8001c080138b00111080c85393c00010080040f02e260806610ea8c00680348ec00d6081b39500046881085d9678049e08039a1004a1c802407d49c006e0802a010040d8801e080360700ce54803008016750015d4805a08119050001e880280800397018918802c0801d750018d08010052b90001e2d9e6400b40b1e9400480800977172f8c8030080bd4f000174800208042530067e8801c0800071081f00802a08001cd255e7c801e08005650ec6d0804a45e18c01fe080003b080013d0630214072080088330d81480f09c09c4041408a6f8500009481ec080675b00037c802208056710006488072081c80b0000cc802a020d6000143dc748001030a4580012080035f1397f4800c08022ed0006cc802c08054d10008ec8064b6f3ac00060815ec50002d0800208e6bcf00001c804644efe00042,
  0x800c5f001d34808c2b8074001818adcc002227b568008c3c7e10021408002d7b7dcc8810a235f3c05400df0f4000417349c002008047bf02e1e48058080de5900303c800e0800bfb00142080fc1b71980004b78be0001459181800160861a6b00012c80180801fe70d4ba4803008370df00066c807408200b10000a480220800fa13bb110804801d9400042080062b00f4748020080199300153480067e91300010080012500e9d0805608008219ac7d4c0180986ec003a023400004e080166d07dba480de08003b90776e8821e08850c100001c83e208028d5002bf8801e01cfbc00020800509008d688028080260f00cfa880de08005ad029a6c8012080023b027a3880360804fbb00033c80120800455060fa8806c0802e2500a050800eae4c0c006c080398b00164c82d60804e3500ff708018039700000a0ff8f4001e05b110000c0959ee9000018801a08016db000a64801e,
  0x378e4006e0801d8700f9f8809c080ef45000cb0816203437c001e080e4490065b0806a080009d08001255622fd03c8082c75b0000bc82085b9fbc000608752a5000090804805ab4000083f54b000600a5044100001080dc3764e8005011e9d8002e080032b24eeec800c8bfd64004e08000c7054a3880126880a4003c0803a2704911c8006080016153ece080060801c270d05848014673ff400b408061e100049c8016b05ae80056080206501bca483420814ae90000e880fc04c370006a0caecc009e08018b314c420816e04714c0058080139107d22c801207d1900018080416504e000800601cf5c0036080365301bee8801e0802fd1000ef480aa03ee48003604d704002808143fb00039c802a0806bef0003488030020c280006c1c9a4009c080f13700434480c00f8b44005008152650000ec804e081e61f000118801c2e6230006603a9440018,
  0x8004d50388e080240811f750019c880360805da9018f6c801a0813d8d0001188048080009d0bdd78800a080026508004bd008cf505c00801a3f001c1c801e11bb68005452db10002803b3a00002081e6e30001cc806cc9a73c008208003a92ee84080420800287221274801a0805aa902dcf880120800b9b0345ec800a0333300018be60200008080010d013010800c03e4c8005a1d8f0c001011223c004a019df000ac3dcd8800a8381df8003c08090af00021080de1986cc01a43d2c24015806bbe400a001ca940050080303702018c800c1b1ad4009008006b9040bac81e00ffe54034e080032900624880305548880052080422f003624802a02ead0003e0a5bec001c4bfcfc0042080061f091998802405c37000a8080059f08007790047a10008063bf00034080008b1e41b880608415d8001e03ec64007abb65e8012a,
  0x803a51000b4080500800d8d010ae080220800b11004cd4806208008ad05b0e8804e08006a3269bac813808708ad0001ac80060800d01001a80803401cdb800543f71d000243c9d08000e08006532d39748010080035f0050dc80480b9364001e0e8c20002a0800e4b01bb64804e0e66d00084081a501000a3880500d272801da0414dc004c090954006c0803e4100d88480420d13a000ec08002e312f8d8820208009550144b4803c05615400b0089078500004c80540f25c400520916e00054080c8e70008b880a4080d1590002f08022080cd9300126c800c0801fbb0050f4802421663c001e080475d000a508012144a14017608002f900680080160802b2701bcb480240800251006dec801e0801505000e1080184c0aa000140a2fe8007208e37a700002c805a0800cb545de208006080260f0c9a1c81ae02ab2801be0807d8f0007e4811208053f5006df88006081e58f000a148036,
  0xaa14c000840802513018418801e062bf4009009d8a40574080652101a94c83240863c4007821324c000e080917b0040a08058586bf00008080118322daa0800a08103c30012e4801408009a900187c80404d8644002008079730033dc8018c93bfc00420804fa90076d0806a080023308c58c80087df6fc014201c098000808084f10007b880240800277080051b0067d1002407afa8000a0bfd2400663618d800021e2d1c007c080021d49251c801e3a63b000020801607002e048084080499700263c801e17565800d20800e1d64276c800c082dff1000094839608041b7007820830008310b10006e080160800eb100162c810e080b4bf000888800208d514002808001a30175148012080010f4057208024080926b00c768805418d110001e080644900270c801e0550f8000c081fbd30002a0801a0365ec0124026d0c019a0800581015070803a0814507002724801e,
  0xc1bbec004614cdd8006e080329900205c804e0807019000440800c0801b3b0405c8804c5fe470001808004fd00402080a8081b5e7000db0800808004cd149b00803c080497300e128805e081611d00309c80da0a4a6802a60c11740184080c5090081fc80420801bd706c3c08198082db650003f08044c1da68005208021e500417c805c02f73400060800061092c208030080044f007f40802e1af13c000849eadc002801a73c0012042ea00050080089b001f4080ccc5d7b8001c08000593990f0806008b2a3f00003080e658accc00ca080032b0298b0807a08003d1005fe4812408023a700995482c0081f49900032c80a0080035b03de8480200283fc00041582ec0030034d040006050760002401bbb8008c0809a7f004e4080060800251046a3c803a08000590bf4c08092384af400d208004e14ab6a880b208000c108000e541b92d00420800151080016f1572910060080416b0217b08008,
  0x808eeb0001e0807a080010d03df84801c08002b300a4c480020667d000c409768a90000188024a94760004e044514004250fac0000c080004704378880200814813000298800a3837e4006208009a9069f50800a092d75900003c80140699ec00cc0d1e6c0216927cd000721b994c01f622a7c000860802a9d04b05c81f849e7b4001c080040f036b64806e0838e1b000050804602079c005001a1440034080e6f30002dc80aa5d8188002808029bf003e288096110694001a0b6fc7f000008815a0b7e4c004202b02000c00800b155648a0800808003b31b8a508036129064004e08008212366488046081e13700014481328b1ef80570143c2800aa08077d50058348012271600006004d54000180800755003cb0805a08205090000748024021094005808038e1000f6c8006082c6710003d880500800f470e277880b40804bdd033a708006,
  0x2093b800680800a67003a58806ccc3da00102088d7d30000ec81b00e815c003a0803e33002e3880063ed9e4003201a0d8000409b25000181de4a000260999657000014800a7b1740000c08018d900a7288078043278004408002511227d081ce0e011c013cae516c0032080119b00479880400ed5e8001a0805f3500496c84d416093c003a3df3f8003c02b710012c0832cb1000048802008034c9008cf8801008001610421f8804e0c35ac000252fbe8000a26b2cc003208001390cca60802208674d700011480ba080128f21013880140800d870d87c080400858c0001808085fd01083080141f5f08003608009710158a4806605bdf00072080e80f001bdc808820885402106a5e4c02000802ecd06ace480040a479c00fc11844c00da08b2f800a20811ea300017c81ba3865b0007a0809da900c44c802e,
  0x801c4f0011d48028080007f441c0c804e0800ffb02c2e0802a08037f1001dac8050db5fa4001c0806695004b3c800c08003ad006bf480060821383000990803c080a9870003d8804289109c0032084890003a9902ac010e08084e3006f608014080e969004c28802808000670285d8807a080aceb004abc805408000c76d618480220800ef9001db8800c083b34d00033080a8622f20015608003a90cc0cc813402f5fc02b010908c005408004a31ea34480a408005570052cc8084043fe400d2080ce150052308124085cfa50000d880060801c1902c1e4802c04b13c00de591ad80010081a91b0001688054157fe0006205ce24000608ab1f70000d0803408001bb88222880203b71180016080606b000714803c0800a63001b9c804208028ed000f0081381e3090010a01bfec00be08033790009008032174d0c00c008063410027ec80b80801cc90007d483300438b400c808067e5003c64803a,
  0x11b9cc004c0803cb500fe9480062781c000800904af7000040804603027c0032082748b000d9080281c9500003e080025f029f2c803a08004c100d8f081bc08033350242b8832608008db00697c832e08003f5263f108006ca3ac4000208000ef080015d1ade21000a08037450005648002028718004c01995000200806a9301577080841ac48800421829a400240801345000e3c80e2080071f350ef8800208092ad00108480342e64c4004e080056503ebb080988aeae0004011ad20004a0800f4700104c80a80247840012081a17d000bd8804c33e40000d2413154000608020ed000870803c775d580194080136d051530809c0800ec3001388812c08162d90028a084ce08008cb02c70480e40800d790065d4802e08081310038a0801803dc5000ae0a10dc00240804bb3000594800c08006a3252a74800e0803eff0054f8801ec7db54001c080067f0040a4803c53fb8c0050,
  0x804bf70009d881260b559c001408005db024814812a06c360023a080005308000df06d285015002505c000c0801591003084803e47106800302df938001c05b1a0000c080023b0800371011059002a02133c0014097244004e0814e2d000af0801e080191b02605c80180801ec1000964800408093c7005f0480504c17dc00ca028b18014c01b43004b64f88fc00240806a75004ec480040801ec70053048006080062f0056e88036038c4c000e0aaea000940808e51011aa8811c08006b9153f8081a8081727f000f90805a56163c00022140a80030cc0e3800cc1c26800084082238b00087880180800fb501626880040801445000e40801208002a5006edc800e080037102ff0080100800a4981bfa080480805c2f0003f0802003d61000760807aa5000e948084cab7a400600800425023604802c23a814002e0803ed703cbb88008080029534d3c8802e082353d000c84802c,
  0x80031d02db7880be080004708005d109d11d0098123d4c001e29e7800028195690000208e00c002e08009ad006390803e080085d0086ec8016080006b4a7cd8804408769270000a0807008001c907af4080560657ec002208020110008d0803808031a904672080c008059e9000aa080b2080050945975c80500cb15070000048010c9f5ac00120806ff1013938805a048eac00808f992c023808017330011dc833e0800c11001268801601a78400320afac800ae08071e100028c800a080067910f66880300800185110dd8826008000a701ba5880480800aa9008b58801c1aa270000e080b6a500277c808241d21000620800191018eb4800a2b47780050081d18003c06dd0000122789cc008e0800be14be940800c5d082800d21c6464000e080a493003f68803678c7ac0174080043f04a8cc8040080480b018c9c804218000073cd3b0808a08018b900eebc807e02778001ec,
  0x41c168004809b3180010080065b01cea88002182aec001c02ced40032d08a1800b20800b2900fe7c800c06c534002c080f359002dac807c02fd9c000e2e0ed0001e0800d8b001e948724080037304af4c8018080c83f00204c8030084a0990000e480243ff30c0096377a18000c04d670008006f4d0000a08000bf1a82fc8060080d97900078c808c080138718c68c8004080338300bb14803e080285b000c80809a0ac1f7700000c803c6eadec00140800b15551a8c80940d7e2c002008147a1000124801c080032908d0fc800208045ad00071880a808007370d2ec88030080823300f758801c0b9d600014080e53f000cc880060ae1840040084027d00018c802c238c9c0078080f0e300548c8390149d7c04a208cdc000300800161011460801408233c30000e8802e080047f05e11c800608003f1240f9080140800851148d68800c08147b300029080dc162b880038,
  0x804f3f0003a0841e080051b003774802008032750012dc803a08086d70021908062035174002a80ded8005214f0ac008a111420000c080e43b0001f880800806fe30007e8801008126d70000d88024080d7cb000120800e08195010001e4802acbd130001c08030fd003348800e19e14c002a3c6d48003a359d240044048814000408182ed00033c801e0801b7f0c3be880600fac080018080080f3747488236080074f00260c804608003f5051ae0802630edf40060080098f05f2ac8004022f2c00a202ccb8022808030bf0051d88422080094300b93c805e0337c800080800191019be8801c080016f03ec1080681824e000280804859020f1080500800a7b007930801805c600001808002b30800481005e91001c0801607003048800c080075104ed80800205c08c00184af0cc013cc1e8940074080038f71dacc8102038cd800660801d39067e1c80120803d0301d6188018,
  0x235bc023408003f16a860c805608003132dd47880240800c61001cc08078080157f016b70800c1df7e8000c080e7dd0049a0801e08007bb18cc4c80780806d2b016d44803a0800377005400801a022904002208001af04318880080800649351cb8801c08005650180c080cc06ece8003008132e9001248802c052a9000280832f2f00006080300804465049a40802a081d9b7000bdc8236034a8003362135e403401d09dc00ae0802d1f00b5088042035cac006c488d6c005a1a9bc800020800e7d3ebb44803008032ed00508480106803c4002001bcec006c08391ff0000948028367f44000e08108c7000260801e026a94001009ac5c001a0801aab002c908022101ba4009608001bb60ee208038082f447000310800a092812500000c80c8ab493400120aef4ad000008805a579df4001e23fe180012080032b00995c8034080365300426c812805383c03de,
  0x26ca1c004008398210000548056054d4800040801763013f20807a033d4c000a080033d02dca8800c0809a1b009cc0801e031f5c00020b44000058029d30004208010c952da548006083abd70000c0800e3f107c00907f49cc059ea0543804400a5c133000008800a10fdac00060808b9300022880140816eaf000e80800a08001bb8584bc800e6130d00060083db29000110802201cd64003845427c00060434900066684914004636c7f800243f6270000630d50c00380808411002954800c08067df00fac4800a0802333000c7880b408000710800287046261000808012bf0063b08028039e40006e087b54007824d54c003a02a180003c062c8800500800e9500c83880640800167011e20801402b8980196084a54b0003e4814a0800d2b06bfe8818e03089c007057e2bc00629385b80184080001d18015080ea,
  0x800557cb868c806e5c2610001e4cbe8c003607c888006636ab7c00580801c8b0e6c34805a0805bd50036a880260800ceb006e8c80b80800a8105d0b4801a033ec8008449420000e8356cd000329daf2c01ae080160900aef08152080c43300070c81608fb974000808013910091cc81860e0b10001c0800283026ef880cc28bc600288aa0f70001e2c4d8c004e0800293013a88802608e55c007e022b70001c080166d002688801a084f39700032c804808669610001548054080042d008b0c80544df23c000c08001d33230d480c608001610193008024086af8009a08053ab0256a4809c080026b007a04807208032c903118882ac0800133a69dd0821c03efb80008080080f015658801e08bc0400b808004b17596b4800e05900000a20800fd10024f481d402ec6c011a0816dbd0000a080121bc20c001605f19000980806155001d208066,
  0x6d9514016208000e511ac68801208002950a6f04808e0ef1d80012080010d0c89c4800208038ff000b2080286c159000120c4284021608004cd32da80817a08004930821ac81862ecc8001700802755040f6080781000017374dd0804e0800bb9001bd480ba0800bc300ea208120c582a000b2080100f001f2c80180803037005acc80c65c49c0003e023414007c080033bc145148038080ace1002b5480280800f5302a6e48006080018d0a1400800832f17000700d8270001408024850172288070179178005c460850000609ff637000014809604454800dc080172700b5e081860803095003e1c814a080f3670003c081ec08003a10c9528830e07ad4c0030080116301384c806a0801c8d0203888050524c08004c08000670ed5a0801a35779400400800d81001f74803c08008ef8bb4bc80080800239131a94801c0805dc700038480a80e421c000e080204d001280803008000e3015d60803a,
  0x90b7190000408096080010f01159c80040800b99008b8c802a08001fd09d1e8802c034660001c51a0c80008647738003632171c001e035bf0014a08007c9022fac805853337c0344041c140022040860003c0801b0502245880020800419080044f00e6d5002408001a501339480160242d0004406344800584ac5c8002c08024cb016220800a02ff7c0026080005908000fb0c1e81008208009852d8214803e02a40000d263ec5c035a0808bdb000fc8803c0800067080029308ac51005e3b204400060801c55000bb8800c0474900048307ec001623f335401e242a838012a0800751080078d001ee501be08002ef06774880c4080006508000e90bd7e100440805e31000d88800c080043f190b4080720bf5e070000048012272b18004e0802abb0006a48016090bf3d000030800c080cb35005148802650ba9c00103c90e4000e08005d515c2b0802815f48000080955100012,
  0x8016070bdb0880460800595004d04800c08001a5037adc80020803ed701dfe0803a082819900012c800e080279d004610812c070ee8009098c1b800640800a49071d3080780223e00006031a04001e08135f50000d880603bfbc800320801025001414803427ff0c002408011630051b48006055248001a04153c0016080033b021bb8802008012c1220b98809408bbfa900009081f21197fc006c02a98401444a567405b402f30c00300801ce1006af480520fe400007a081d453000164800608000a319a5008052080044f01b66c8012080013d0165a88036080158300a7f480321677f800540a55c000420811de50006c4802e08202ff0001e0803e4282dc003a080116904ffb080260801bd901166c809008012b30070548154335f1c004e0801ead0245408036081e521000324800e080f35b0004b88066080245f100edc81de080be27000270818c0800c6d012198821cad6ca00050,
  0x80f6610020e0800605b69400c6080a9a3001aa8800c0802f4d000730801c1f8618011c080060d034640801c0807cf70009d880c2044a8c002402cf9c002208020ef00cdf8801a073d84004e0989f8004601974c002c080685700082c8028080010d05072480604e87b400f22b327000820ebc4401c20800f6b001518840a01c04c0136028ae800080800503009e3880460801247001d648050080006508000c7034f3d0024123ee400e808005772a09cc800c05dc9c0024080103d10b83480026ddad0002a08003ad2de534804c543c5400060800265015408803203206c007e01b5f800cc080ab1100016081cc23ef080080c345c800a012aff8005a08056ad027c24806c53eb84004a081c98d00029881e008001f70c2978846e09515c00fcd4a01c00123d1270000a08001df00969c803608006a305ed10805a96a20c001a,
  0x12a53400160adbc800144b00e00024080009d019f488028040368000c080c091003ed0800c080142109b7d8800601c35c002a0800115080020b1346890098081e4a30000b8806408036cd00090080960801bd1050e5c80aa08000e303b78081862a8c0c022608002ef005d18822808015d700c2288306086750b00008480421a02c8002c42de10001e08344c002e08006fb00f108801a08001f70161fc803a0446d00084083145d000168800e3d6dec0012172d68003c080dc510002b08034265488006e02267c0096027e8000040800527077ce8808c14a5e0000408003734e1ab88024080027733a29080729924b4002608018fd008020801e0800c25029d4c80304a836c002a080004705ff50802a0800685004b4c803a1061e8022a2a1d6c047208e9929000030801a068a9400d60800f670085b0800808001a31045008052080107b0026dc803017db94000e,
  0x9d96c000a1911c0002408030230006488056762c1c000c0bc074001e0800347020098806a06717c016208003f10ea2a08006080291101b27c805608300800ae08f736f000034860a918b2800140800a9726a0b0801e02709400d20489b0004e090d340012080a6cf000730805e0aba4400aeb133d800240800107033e70807208022310088d480ba03a518006808013c3001ac880cc178c3000880801e2f147cc080140804f81000db8800a54aa040050083447d000124800c0dc564001e082c7730000508028080010109d4408014033d88000a0233ac0032080079f0092e0800a0800a8b01fa048044080004708000fb093efd00720808329000260809603925401480372e4001e08008e92cbde88032080040f003ee4809a1d799006e0626d70003c0800f4f3b6c1880c4081e107000690801208371e90003b480023d1288003c18a3d0001e,
  0x143048004008001a502d6a880087457680394020640001e0212ac001a0ae0d000068a7c1c014a09925000180802db501880080880802239000a50826c5cf28800040803cf1000510801808019a9001260800c3c9b2800480800cf70087d88012c74cdc00800801b55002264802a08006a110b940807c83a7f8032008032ad005378801c08af30001408001a5015088801e080394d01d554800c080205f002b94802808073c100df2c8006080058f12f4088008089c98009a0800859002f7c802608012b300962880fa039e7c0014042cac0666025700000608446410000448046080026952bfa88008044708000a0f3b94001a050cf0001651e9c4002a089e6b9000030803c826b780042095bbc002044938c006c12ad5c006416aed4019270c290000e08152210015448030039ed4002e080004f0800107243a090032,
  0x800eef0062f48026166ca000460801549011db48086080170f0138288036080e419000c14802a080007f080008302091900162a86ac059c6bc0b400180816da70002ec80100804e0b035e5c8020056edc002808000430887ac803c02f6ac002c08177110006ec80ba084a8f90002808048783490008e0809fe50066b4809008009430063e48024079c2c031208000e3d830d8800e08011d700197c803c03482c00d80800b9b3de44c801208020770511a080040800071080016f0288a90006080014b175c5c803806a7e4000a0bb4e8003c6f0330000808066eb0073c08006080ae610043cc80d608001fd008538801402a6a0002a15c9ec0022080871f00cb5881620800b3f00275481920803749000a2081f26b0754001a0893875000068801e0805e6900793c802e04f1d00014606c980012048284002e3fad88002086cab800a8082443300122880282fa768008cbc4d30000c,
  0x993a98004208035990102fc803c110b5c0030081a8a30019a480d20801459001638802a2012dc00980800049080a8c802808004a300609c801a0801ad7000bb0813c08cc5d700004880260800c95002bdc80660800eb12d3a4080a8080a18d00223080b208016c318c84c82f60800139cbaee080dc046ba800021ddddc000a080586f00c7b0801e08009a90521ac801e103d580044080044f3757f0800437063800d20804f2500330c823c0eaaf4005a0803109007b58803c0800af3920f8080243319b80046080009702c40c80180800acf00a50c8014d3b6dc00760800b890059b88014080317301de4081680809e3b00e93082c808046f900792081020948fc00080801f970a184c803617d32001180800985219a5080aa033efc00d81e701c0052080035506a0388020080013900f8f8802e08000c1080c64801e0831e170002d0805a08002331c45448080080007f08000a30e647d00be01ae80001e0802bfd00848480cc,
  0x3bad80018080534b000fd8802c08008a510fa008010c2cb20004a759bb40016080001f080002f2bb4210086080010708001f706c255009a0851875000120800e551d3405f2111f60010808002a1030f9080c008036530773d0808630001400107eafa4003008004c108005810072fd00020800065054c40808a080221b0007b480061efe20006a080009d05c5bc808088795400280800dbd011d54801a2ce378007208020ab12d02480360a053800b207902c00c03073ec0032037fd0003c080281f0047f88046035814000208201a90007e8807e29dde404c24d0c68000c057e900004080383500a24880140806faf00cc208072b6638c00400f318c001a0800251006da882640812eb30011808096368b84005e019d28005401f71000060815703002394800615be68005408052db021030801408003b919b5c8806c0801ce10031f0807e587074002e,
  0x80067902cf3480240800cb50034d48060bfd1d4004e0807901010008814c0801ae315a42082fe080268f01b15c808c08044a501a5cc80583c3b1c00664d1b100032080410b001e1480660801d7d000d60805a03ba9400e4082e4b300008c801c08000a7016fd48098024a5401020806fe9018788801008049190300a8809e218f0c00169aa0d000440801ab900fbf881000802429000a688018080044904cff880080aa168004037a4a800369f275400780801d89000f54820c7e5d2c04360800d2b023988807a080274d000ff4806008100ab00022c804c080004908000c113f32d00da112ce800be075e3400060800293011f40803e0800fe9040a9c800c03dc6c003c0801b651477f4800a113ca00006081187f00048c801a042a600046720ef4002c080018516243c8006c564b000e4080b807000368800a0800d69237c3c80140803cd1000ebc80060800a39508360802e080010f089034807e,
  0x94014d00001c809a02f748000631599c006e28dce0016008018e50e60a0830209cbafd000014801c0800e872fd3cc8476080001f09a8f8c046bc7294000e21eb100090080fd6d00545080102f28f000080805beb00b980800a6f842400200e326c0046080336700afe0806e07e04c002e0802d650145c8801208001a3077dcc80320aca6000340b5518000e5fdc7c00420800d81002af8800408050fb00c750800e0800fb5004cfc8016627d98000c266af000560802ab90142648052081737d0014a08050080010f00d48081546cfa98062c035980000a080c55f0006cc80082001bc000608000d3031cd08076113acc003c0800529002b7481400801777193064806018e864000a080251302f77880380800493003a1880100801a0300c1988020080150b1f2cf8808a0812947000f14803c08e12db0000648004137f4c000e33ff080048080c56b0007588016,
  0x198b400120814f57000a50800808006c51e05c080661a1b5c001e080006d2cb0788040daf0b800240808a5f001d10802a09b22c00300806c83000294800e080f60d0002208006d2a3ac0064080354100056480d40216ac01e01daddc00ca08003472af8d0807235a4d4001803ce34002a08000f10a18f880381a8fd8001805fd88002e08001cf0404ac81020fc4f800360d035c00da10bc88006408001152bae8082ac0800f25063d38802c30a73000100d36b0002c0af9e390000088006b0be1c003a0865f800e408003b307b93080aa080364f077bdc812408068e10002dc804455571c001e09d210017a05557c020a080e6830011f8817a08052c70106048046080e8a90003a88078088789f0000a8802a08012372e5aa4800e0801e17009878801e110e1c006008068030002bc805e08004698c9c10800608008dd09243c8008080016f08ed0c803c,
  0x458470001608013ff0157d4804809674d7000024801e08008ad04b19880480c69180012029d5400140e9c74006408005d100429c8122bd69d001e0d6ca5001fc0801ac90b7e58800e080087102d1848028ce26d40024080010103a854800e1ef2c8003a6ff51c0006080017f00e2c880600a2168006c080045501f650800602bd1c004226baa00036080aa15000264801e080207d12cc488020160f580040063b8800cc4051e0002a080031d1cc884803e094df0003001b17001020801139002e3c806a0800edb002dd8836205e6b400de0800355005518801038d7f800180802add005508808a08005b308007ed00279d001408077e90021d48064ac2f9c000c0800aed03623480200f1c240024c45c34005808003b302f52c80960800a63c17298806e0800e3b00b61480c40809fb3002f0480ae080139f003c1881fa0804c0100083c822eceb0280262,
  0x800727006d9080240eb5f80058080624b0110e880140800fb3370250807808043f90374e08016141dbc00500800aed06c7e4803064e8a400e40ba11c0198080050b009b9c82820804f25011cd8818416a4f0002408008f902f898801eacea14000e18fd700028080004908002ab043ec1004209608400061c33b000f8080c24b0094408016080461300a974806c080258d0027cc8024080094f9e5704800801a3bc0262080051b187e608156032e8c0018080008b19c98c800603f6780050558b68002808006fd0033d880422bc62c001402257400720f90c8000a08005fb01115480720801093011c4080a40800d2b10b9c881fe080014b00b62c820e6f74a000b6047cd4000c2bc26400ba08013bb014bd8801e0334ac0028081a69b00024c808c080082702bcfc827c0cd5ec018003c944004c0804283003aa4803805896c005e3fdfc8002c,
  0x8001330132cc802a59c73000120800bc303cc6c80c00269dc00d408000a708000ad049f6d0178080017508918480aa0800295058c0081ae50b20c0110080316100809c820e08005fba8b988801a51f47c01484c0b3c002a0804bbb00ebb0807808008e113d8e0802c0883f2d000068800c0800c0b15b3f08094064b48002c4aacb0004e18ee9400720811cf900049080c60800ffb00641c801c06a46400d4080045d018064801608002954606c8806c0800f591edf808092039a7c00180801f1b00316480940800cf100ab54814007033c028c08004cd00890481f208146a500016881560b553c00385418f400c47ff3ec0056080002b0ff0c8803a1030a400ce49c56800100800cc72800c88044081212b00058080360800aab0084148006148b9800821f0c740060080d69d0004a4803281bce0009c081e923000578803c0800923001e5080ee08001f363543c802a08005f302b2008008,
  0x8453ef0003cc806008115390001a480b4080162507ce0c80e60801393003bd8805402c8100018080043f02c6808048085d175000050800408075d100a72880cc99b8b0000608a406b000024800e08009e335b4f8803442fcc0001e0805b9700030c8002081ba130000808024064a38001e5d09c400d202fdb8009001dff8003008003fd009a8884c80800c8300ac48805e01ca6403b00800305080071f009555001608001672f160080181b28b0000e0802047000b6c8016311f58003608002b301c1ac80b0abd62400720808f3f000638802803d78800060277bc001203f3d800300800fe915de48804e0804a4500048c808602cd10001208137b900247c80280800935006b9480202ebee4002e0807dcb001bc08018080085903993080443889e8011220c124004a08001afb7dc108100136bf000622d1a4400120801f0f0024b88064080016f5989e08002162814001c,
  0x1d0c80012080560b006c1c805808000fb6f3b64805a0800bb93a200080300800f290395a080180859693000150824e08031ed0010e48016080008303295880a808a61d100004880201de798012a08001df0089dc809608229810000a880c8028778009c080621d02363080b4080040f0935c880be01a37c001e0800cb3014c10801408022910460d88088080b9ef0018a880126e2104016808049e50003b4809e080004f0800083cc701900046afbc000d80800e6b00933083ea0811c9b0042848020080181d0b425c8030080067f1ee134800620329000e23b610c006e080762d00175080360800a6368a21480180bef8bb000004804e0849745000118801e0800e57045fec80280a21d4007a5afb78010208171b9000e24807c080016f0800241013bfd002608011590052f08010080017f19f3b080380802c87008360802208077a70005348006043b9000320739b4004e08002690b7590811802f520017c0840003000268802e1764540060,
  0x80003d091adc80c008ec5c00bc36b2e4001c089e8cd0000cc8068082484b00014c800a01ab380062413674002811a3b4005c0818b57000094825e08002ef026770831008000a732e9b080080803f3b000c8080345b06c8000c08000670efa0080080830d7f000590803408053ab0015788074080008b01fea0804e08100f100282480828de700003208000bf08001fd0af26503a2416ae8006408c130002a080bd1d0004748018080060d02229c8054579f240002d0d72000460801159000f3c803617aac8009c080145900285080782f274000de08350f50001bc801208000490800647036f61000e080cd93002b6c801e0372980088ae328801ee08023dd00088c81ea08005d500b5f8802654d27c000c0819c450000a4807e08003a100c6e88012084446b0001348010081ad2300186c804e05ff58005c294a90004c0800071d7c05880141612f0022e0f6ebc01b008001330a91148126,
  0x8001a3013e0c802a08030d70086b880489e8db80026604b1400240820e2b0004648028407604005402b83c00960800ad90870c080063d7f94005c5f13ec00160800d87350fd080240583980054080022d0394208006c1d79c002a0800119018d8080546199f8013a03c9dc01ce08000ad025f588058714f48003608004090378e4800c292ddc00060800199361fc8804ea52064000c080068300632480120804f090091b0801a7e6a64002438f28400220836ac3000270805458df28019a08004d5c07d848136080021d013248803e081a501000e74812a0800d690f772882a2080146b00dacc80120806c190086b080ac080004f0800277063dc900120800061080055104185d001408044bd00076c80a00874ec00bc0f13b400f004a284002e6b10d800740800089051590808e02796c00ba0832c3b000120807408018c7000fe880f408091130001b0803c01b9780066,
  0x802b3301150c806c081e1cd00024480960800373006f4081262c717c01260d394801620aae64027c0800ae78343f48004080012508b17c804295e9e000420818ac01021f98a8007e076ac400060276300012080263b0683dc800c08004550076ec80320804c67007db0803008047890045d08012d8eb04000408007ed00222c813e02f1a8023a151a04001e08383710005e8800c080285b001b60804408004a9019c8880300800e2114c1e8800a0800f4f0b9334805a21273000a4750598000a08002ef0d71e4803034692c0042b4363000e0025f900024043348003408003050c37808044080058f037e0880ac082ec3f0001e0802604eddc003408013eb0086c4813e08908090000908038230600042c0800883003148802a0904ed9000034804e080025f0091d880c6429f8c018662f66001208cc06000d87b9c70005e08031910006e4800c,
  0xb8ee7f00000480be0805f65007cf8803808044a1015008816c08002870d434080d28b7ea4003e087e45b00002080720801c99027a0c80107a16b4000e080078d0202008018d539d0007808b3a00094080051b163cf88050085997d000028804608005e7097af480a2083589d000378802a9ef94c000e5782e800161bee140012afd808005c080013721d4f0806608002833fee1c814208007133ff18081e019704003c63b22fc002c8ac764003c08008e9061384808208023090056a08018151a700002c06c14004075bc040012080241704e2b880320aee9c002a0903bf70000108018080025f057020800608011a500a784800a029280004a08031210086cc800c08022730020bc800c048334002e080013701812080365c679c006208027950221f08166080decd00090c810a08084af0010d08022080f8470000e4802c01d2340030c68824002208000ad0cac508026,
  0x36cea0017c7d2aa800540800511002f0082680800f43015810805008045f5002e90824608fc6c01d2080010f0574208042081250900020480240801e0b001be48018284994000e08002f505c94880160805d1900e484800c01baec0042838c800056080295d00484c8046080008306e5f880380714580022245c64003c08000c73288248008084e4610002748016080065b4f9920805a08004cf006c6c813a08067bd0035188180080570100b27883460812815001f2c802003823c00340cd0ec006808d8bc0114086485f0000d48256081b7d9000660800c30c97800740dd360003a0802fa500432c807208010933d7b08803008079ab00025880020ba35c00060802813001588801e0800347151fb48040080544101803c8030080112700cf6c800c8c43fc001a0800371020410804205c9fc002e080004f748bf0801808002b300b1608036310b9c002003f32c03ac3b1a14014c,
  0xb345a0009c044358007e91268400300801bd90283ec80ba10f9380120063be8000c0a02c0000e080096b0027a4801807e724002a1ae7e0002e25fa1c001e080142118904880020857d9d0001c4800c05bdb4001003d194006e08a4f9b00005080a00800c7702373081d00de23000ee0800acf0015b4803edb05a800d008002f501735880200801697055f1880220bc76c00840800fd1000e4c821e08012df00c1d08058080014b0acda080f089cc40029602582c008e0801c3d126f488014a5817000240802b27003db8804e0326b4005e080107b02a81080088049e0003c080079f0ba2488082927354004e08010b1000e2881c2083ec630000548020080098f1bd604802a0801edd0007908148081fdd1000960808008004555bcd20802e080247d003e7c8012080240b096ea080081344d00030080014b0544f0802212534c0032087d8e50000588094,
  0x8020650a3c44802a6db018000e08016b506216480840800a1301106c800401a6ac00420ab2e80054080038b006300804a09431c006416cbe402be40c6f8001808016c30753a8801e0800a85433524801a080002f081268801e080068300e36c80347d38d4003001b42c0014b95fdc001e0801093104960803c0812805000938800c0802a13027b9080b40803481002c6880d24500d4001e080003d080007f0c06f90046080098f05ce7482a801a18c0328024f5400bc1dad04000c093ec6d000014802208030e503fee8801218678c002608011450031d8803c0800241d4986080bec4eec4004403ba4400780815f850001fc8022bbe198006608f6d25000024801e793aa0006008000a70691e0800201b4dc00340800bf500c7d481f4b1025405ee03ca100010080006d0427b0801e08005b3034944800e05b3a8002439cd9000220aafffb00000c8006,
  0x8168ad0006188048080360503df98800c04ff50001e02340c001408018eb11c7c48054562e34002208001370751e0800c0803ff1004818804e1dd00c001e0800d690012f0800c080605300862880060803871007cec80660805245014ac08020036680004608128110000e4807e08000b308001a30c4ba9000204ae0400a09c28ec01701be9140246080d9ff00086880160804ecd000a74803029c0f400d20800049058a5880060801cb7000e948056080086925312080a80804b77001750803008000252c191083820acfa400e00ea904001e08009250b1a7080100ce1f000240800463045738804a0800101017fcc8004080fb7500213c804e0803199000ff080209ee4b000160803edb0302ac803c08003130690548012044928007e0800089080031d04359d002a08018a714cb9880da0802a970015ec8010080076d6491ac80ec7acca400b816bd4401d00806f830027ac806a0820f09000d68811c08009ad1403908022,
  0x8013190010a88016085fd4001e080098f049e30803072b3d0005a08181990002c482e82dddac00981bcc8c0036080038f213410801001e8d0001409d42db000008802e080199700ea9c80301dfcac006608001eb05e92080180c6d5000321aba9c00220800bfb434a48805a0802267102a2c85dc08005770d191c8098080018d02c4d4803608001cd1613c08018116b90004008340d300015080aa08117370000d480120804b1f0004d8802802d8e8000839a3480028080259700c1c8807a0800b6f003c6480222c18100060080028d007e90802c07cd78007e08030910015048030080207d01402c800a0807d8d000b28801a080b91d0008cc802e269238001e08017e105ce2c8062080037700b2d881060e5614009e08005b3007a5084b408001fd0089888008121ee800720802363000a9c8012565670012008003df2c6f50817a5896e4001608021af002fd0804aca5f3400e2,
  0xa4559000aa335944002e08015670c738082d2080d939000fa48376080003551de3080380800ffd00b78080600800557872bc0801c83ecc800248cea4000ae08b307b000084807e0c8928006c0cbc70003c36b5f800440800067080007f07e311015629526400dc081c1390004a4802003fecc00060800a21009560801e546adc00180d5824002e08018670037c8802c05594000580802b4b01f890804e081cd15001554803e08001bb2fa0b880e40801915004f1081720817c590015cc804e08002771193d0813a0801a05000aac8010080174100284480920bfa9800d60801d09041afc821208010f3001a48805a08305510000d480340804297028e9c802a080116f02851880300800f17007a588032087a85100008c80ac080ede30007d482c60e261000603da0f0001603ab9c00540806901007764806e2daa60008808004250c05d0803e02c24c022eaf9bc8001e0856e0d0002448012,
  0x291c8010c080085300e580813223c1b4046a507718002248b5bc000c07a34c00140262fc00ae080038b009898802408150650001a0802e08002a126901c801e08027c1002148808c0800c9d06a8b080460801db301647c805a2265f0006808054410027a0806c08009f5187988802e0802635064284801408043eb000814801e1d56d8000a08009053a29fc8002101170001e08061f10002e4801e097fbdf00002880460323ac000e08040a300d45080c40b77c8003c827c1000147530c8015c09d87002da080008b08000e342858d005c0812bd500337c812a28629001d0080010f0111108138081aff5000160805a081c60f0001ac807c08002dd0116c4804a08087cb009ca08010080006b08002090a0681001808093c700201080b008001c1018c5080f402407800600804fb7003af8800e08003f5009cec800a080716300f5888012028d34002a0800c8908f2e080aa08ff24007e41a3d00010,
  0x6836b4001008cc395000054801e4b786000200801ab1004f60837c080485900838880aa1dbde4002406d55c004c08002f508005bf00c9b5001a029a40001e0800c0b07367c8016be6f38001e71e0ec00a88eff44005a0800bdd002238800e08024cd005704802e4bbd6002d20d10a400d0080015b00c3b480de08000970446a0802a08005cb0029ac80181162d4000e04dc00003a08001cf008f348008080103f04b46c8090050bfc0190080bfa100042c81ce0804e1700f8a08114080121d0010688014080055d003430800c3b8598005201d364004ed546c800200805453016ca88004a8f7b000500801cc900149080520802bf9002814809e0205f000480801069011da08030080258d0289c080240805e69003578805aa6565c005a7c6070001e1d32f4003a081456f0004e0804408015b5012958816808001bb009e98801891ce280046080458f00d404819a,
  0x412a3c006c4efdcc00280800185150b9480725b02d8008c080308500de4080d8082b0c90005f0809608272e3000244817e0804f2d00055880260db39400520802fc30022c8800c08006fddaeb608078080090500beb080242ecbd8000223c014001c080f56b00111c80080ddd14006a066f480186ba53f404e008006b9013e3c806e080ac61001ba0801c08000e50130388002081a4c100172c80d20801613051b00807e080380b0046f4800a2c4ff00020080013908001a5050051001e0817789000e24800a0800dfd0a37a0802608000e5010654809a086ff2300006080381fb050002a080260b000f8c802aa954180052080501d0207e4803c0800ef9007a64804a080085300aef8803679f57400780800aed78ca5480060f0790002810ce6000420800eed062004804a31cd6803d608000590a0f8c803216b908003026ae780036050ee4000c03daec016e1ff65800de,
  0x8003550cb228800a080727f000ec4802608023b10d7678803c729820000c20d93800660800d2105d7c4810c0aa24400720800419005100803c0804c730095288072080148d00195c80020832f11000460803c08048f7006658801c080c29f0005d08024081a93f00022880720f58a4000c1933a40180080205f00d86c81ca5256f80184080382105163080320801633011224800a10ee880062025eec00100800773488f3483020a33f0009a08003710281ac821c080025f09852c80381078b4003a403ce0001e184a4c004465ea1400300805fb301a80480543c84f4008e080275f00898880420802b3102b3a48044080283d00197c800a15949800ce0825183000094801c0802d4d00057c80081e80d400820858bad0000f0804ecc048c011c05e994045c02dfa4001008022ed087bdc801e08006cd29c9288026448dbc00a604e450005a080037304b054802c,
  0x818055000e74802208075fb000318801e73841400120629e800780802c41005d78801a10a69c00540800d3d00343c802e080102b00156080060806dc300750c809c0800c11015d7480120800209060a08800c034260000831b790006a0801a7b010f44801842951c007e52e5d000428398d401e2084745300041880d008017410016f8853c0800aab007030800408000c702e63880060800ec30022ec80140800ac13deeec810e0807a9b0093f8801c0801d4109d6e0801808001c10800337020f71008a04aed4005c08011d7118f4c8006080468000a01ca0400d808e80af000024807e08000171cebe88014083ab25000050801e050014001608024fb01fde880021d3524007808003cb0068cc80123c5b30004608008e97e7dac80c00ba5dc00aa1f0070002206b934007264f068006e688c0403a20801de1010e6883e8022578000c031b60005008057a1018a008024,
  0x17212c02c4080044f00d2c4800439a5b4009c08010210531fc802a080041b2a7fb080180802da101aa6080860830ddf0001848006080076116e9e8801c08012cd00d9508008080af6d000640800489ba58005a0800acf0adc04800839b6b4004c080325d020bec80eac6cee80060080163d1bfc48803e39a60c0046080026b01a7c080500808d5f0012208142071544000c464ff4001e1987f800260fabdc0024082e3f900010c803c3bd82c00220a639800020806c0500675480229005d000860803983000d7c804c021cfc00d445f5240076080290500064881fa0cc8a1300000485820818e03000200802e08566fb00003c8026084b8290001788018080095f00e378803a080003508000673de385000c08037ab00a0d4806e22c3c00012096e74000408016eb0160d48062161d70007608010a501d0c480c808006df46747c8052cd94d00002083b2550000c4803a0803e290007988026,
  0xa2288005a7b0cb400260f7ee80052080d57700279c808094b2d4002203ee80001a07645400100800a3d012bac804241e4e80020026078005ad05824058e0de118005a0802507002984818c0e969c009a0800ddb002178803c40f9e00008a52810002e2df4bc0050080042715641c807008000c5125994802c134d7400040b5a1c001a0803a2700256080240802225024248805e08000e508000e9017f4d005a0801e950010f8805415ce4000140800139012518802a0800d8d0028dc8028bbdc94001202361000900802f050313b08096089fadf000024801404e8ec003a5a949800b6080173300c02c80ac080006710f7c480c68e543800060804bb50216b480060800f17005d00801801e450009c09c4113000018804a274f54001808143c3003844803c080122b000f2c831e0804a5700082080580800071080052905907101c801d9a001fa,
  0x870c610000248024080021d02bfd4802023ed5c002a01fc30001008025cf0ecc70802a109d6400a208010fd023268806016e01800620c960a90000048240083081100040c8108049864004803c76c00a8080010d02363c800c2573e4003a0800f3101e64880200800e8f013538805e082c1350002f480180801e7100591c80ea5b7d48009e080642700dbec801e1da4c0001610bcb4002608000893759388208080575f0025f880189afae80038080264b0021e880ac08001991e0cc08030080044377c22080260806faf000964800a080013901aa0080fc080340f0007f880c6080011b0f9bac805a094a28031a080238f054d7c806005cc84005a0802cdb00d1e0807e509f5401180a9db3500000c810408000f102d83c80b20825ad10000a880260800ef906c76480be0326400014118a780066080214101547c800a080ca09001f088030147cd800268188ac003c023a4c0016,
  0x807dbd009b788016080031300615c800608018a7002520801e08152d7001fd480382344cc0046080042d134e38806c4e7ef0001208000ef08001fd11943d001204d208000c08009251b9f90800c08003fd01d298805602a7ac000a633f78002a294294005a08009a30555f0800e0802e7f002aa4805a08a94bd000040805a0816d27002014801018aa4c00a408a803b00001c84cc080207d0011ac803208009852b6ac8806a082b5b50006b480320806803000c7080220d6be4001249bc18005408005cb00cae0803c08c38b900004880a408007d3004a2081788fb41002163e51f4002a080036d017bb0804493f9980052080766f0086c4800c0800f6b02da4480140825ea300022c802a08018df000dd0803c11f2b80012087340300003480300801169010acc804e070868003c088ef1f0000e08046580b3c0020080074529efdc80ea0740c0006c080058f02a8a8842a08023c911a0cc8002080e951000af08022,
  0x103254005a08023dd11d8e8801e08001e72bfc14803008005bf0b9fac805408090410003cc804208007db017280802a085706100021c80900801d1b013d648008080539900aa0c800c029d2c0042025c60003a74b0d4003e3c1f90005e0834f9f00048c8294080103907f37481800651b4019a08001b744a4d88192080057711ee8c81906ebbe4003208005bf00c17080e4080135d001258829a0804ce1010b7c80540802159000bfc8022b1ff48008c08310df000890803c7cbad80046087c58500018c80060301e000240800a9315ae4880360808df7002874806008006a1003d448018044ab4001e08000650bea40800c722568001e06a20c001e08001a34fd2b0807a0808ed300081481b617dd100382080036d0171e48006080202d0aecc080500804c15000ca080042607d8009c4c3c20010a08003b3011fe482fa06d68800602814980046080004f061aac802a0636780050,
  0x220908004208000ef848ab4801e1ad0d8005a080008b01aff4c0300800a490026dc801e080c3b5000318805408035ef010b0080784f8c900116080089b00f67c844a0801639000a3080422e9c04000a081e2801145d79b00002080080f0b5564800a02278800240b1810003e080550d009fec8012080028100793080041af268001e01fb0c0020516394005808001b777dbf4808409ccd4b00000c80240816f5100083480543403a4007e0800f4f00a758801e019c44007a08061910037e8801008346870000a880420f786c00c613c128026c095d70001207e7ac007c0a5ca8900000c8024081c4b30014dc80c60801c330804c08036043c2c024e0a97d800ee08007eb04f434806e0802921007580819e19df9c00760802d1d001bd880440329b000160800347004cec80500365a4002e080008b0e7fa8805c646630008a0a471c0070,
  0x1aa3c0002189bb000ee79c0bc005c08013af32279c81120802531004818804e032e5c0008080139323830480460b6940002052cf0000101ca820002c08034c90018b8802808655ab000138801208010fd001284804457ad2c005208024df064cf8801405dac000280800f6b00eb50827069ac5004140870d11000048808635e6b4009408107cb0003fc809819d98c000a08013c30f2130803e47b064007e080edf50002f88082083abdf00003c806c0808509005de4803e080327b01e820804008170ff00066080060cee8c003c080f9b900416480802ddc7c00360914b45000010800c083d80d000508803608056f3000e0c8052039558014c08002cf01201080c0146b700234081f6a50015288090080012508003e501299901ec27abd00222779ad4003a01c42800204ee738003008083cb0004a88010021cd8001e065a840036061bf0009c,
  0x2306ec00e4080052705210c803a0800e3b08c478800208007730bcc14800a08000e515afe0803604ae8c000e67a2880028a4b158005408001af08004690098a10078027ff002720f720401620801d7b14703880fa043ac4004e06d6c800080809b9f00a2c8804008001c900e0b880141fb20000162c0904001e8d2478006007cc680258080102b001c9880ea0800d0104a60480f60805437000348800201db94006c0801025002c74807208006b90787d8803c51389000640807271007de8804e65f6ac00381ad2e4001e08312004c00800a210031e0802604d0ec00a00bc61c001a0801169145c60800a081fa03000edc8032082e6630003c88016080334108d504802c10fae4003a08098fb000cf0800858c1e0000a080b281008d548020047eac011410001754203948024d90834028e08000c7027b8081920808eff00152c80580806695009bc4803c,
  0x806a870002ac8032088a08007074005800246e4ab0008608006d31971648010080035f0210fc803c080074f005c94800c0800611049a648024080046989138480720800025080010d0ac3990038080138100321880180802ed30190588042d2673c00de080016f3bc60885dc08001eb3180d08004d89be8000859a6b8001c08002bd411900800801e2b00052080164f25290c806c080b0690006b4800608099490017588036080132d100aac80ea06a1e8003e08009ef00de14803a0800b5d001ed88098500e58003a08091bd00044480606fe46c00660800265458aa8800c0800b6f102a5080aa0801253479084800c08fa52f00001c801c0800d69018e04809609cde002060ebbf4018a08000f107290082a80818af30001d0828e080422900302c801007d814001e0803ad504ec18800603447c00325b5b08000a080017b08002a101fc5d000e08a3080042080184900aab48160080011b0800199014db500066913c8004a,
  0x2d4200042083c8d500006c800e2a4a00001c0801b410340f880a4080e219002380801e08000b508000d304a5e5005e11fda8001e08016970028a4807e0800445027c30803807bb60001203afb4003c379f040088080004933090c801a15e000003a0812f310003e480981f8bb4002a1131e8002a1546c4027c0257740300080443b0011b4807233fe08004c080015b08b8c080c20800a7b3f27f480785ba3d400a20801cb500105880d265adb40040080015d1462bc803205b70000420250cc001c718fd40030caa454004801c9a4002608069b50188a8812a0c09e400422bd1f0005a08020ef1157ac80120800e8700a00880140a09da3000010800c08f731b000038803a080326b00239480de08030fd0094f887380800c61002d48805a08009ebbd945c8020081c579000194800604ec280036516914003601d72000060800ef9041ccc801c,
  0x800089080022308e7ad0060080003d0875f4801e21e178003808012410032c8800c1097b000820ed66c0078453d2c005c087deb100004c802208018df1774e08020026a200034080150b001788800c0800293005d60802c084c4cf000088800c080322901c6108094080026b4f939881227b7e14011808305ef0002f481e2080085d01225082645ea73800100982f80002080eb9d00024480524b2640001a03011c02160801a930203e0802413f8b8006608e0b9d000064804008039250046ec804e080092b0080d0800208030e5000a948058080495502be24804e9232e00048087fe970000308024020b0800020800b9913e8a48040084072f0001448018080cca3000aec80780802c4109a3d4800c08007db002d3c871c0802485000f8c801c06792c0074080b827005f54806401e02400086b9e1c0010080156700993c804216e5e80026083be490000a480163f6900001e080f269004bfc8012,
  0x800025080002b1c68e5002a1ba6f80014080029500934080280817fdd0001b0801a4a2ae4000c08001af6013b4802a0b1610004c0800a21030a08803c01d1c000240890eef00004880fe0786ac00d815f4fc0004080448300186c812ecdd278009008002f53ca408800a6197640054093e1a900000c80c008000590800107915b7d0068080026908002dd00676500220a44780024081b7af0003908146080047f0034e4800c0c383c000a191b680006095425900000c803c35eaac02182dae340096082890d000068810008161a5000708813a3a9aec00c40800a8502664c804805e3d401b8080264b00092c8006080094f10a21080ac08002591641a88050080881b0011a8817e04b60c0078080004f2ec8e480121a81280044080ecdd002500800c08018d70d0048802a089cf5300001c800608008e900867880a2211e34007c04ef3c01523e5448001003e4480398896e780082,
  0x80002f08001bb087a71001e0c2714d000004803a080009706f600803008015b50af32080200801db70ae9e0802804fe3001161f62c4036a06e4f0002c0800757007718805e066c3c006e08009eb043060806408002ef007c0880122f3ba4001408000c539e66c80220800161037098801204ed440032080011902c840808413e8c800760486b403840246fc00c0083aba700008480aa93fc70003608030bf0095e48006080178d000c688072083810500046480701bef04008a82572000e60818ebf00025c833a0801093118c208008080307900b470806a02f124003c080032b11d2f4807a4def90001e081e5b700166c800a08000d312a5c0801e08006cd05de1c8020080ded700506c8046191538001e080d23500117c828a2de8d8031e07b9bc001c08099ad002874804208008f5086d9080420800ab5003d2c80320800b5d00da488004080000d080001352b00100260801afb01606481980831940064,
  0x15a3d000660804205000904805408014990016248046080283d0561f080020800685034c4c801802b7bc00d2031738000a08002dd033b7c802601b4e8002497ac9000700800e8f0606308018080375d07a6a0801e0741b4002c08017c901743480c47aaa8c024c09642c02f40567b4002a080003d0b4e10802c0804aef00fe48806408a1029000090805a08b7b690000248018b1f56400b008051f5000bec801e08214bb0011508012080030105b624804608004e10132608050080062b0b54c0804e086074006408007cf2809748246423210002001c6f0001209b51c000608d512b0000208078022a50000603a5a4002e0801b65001518804a07641400420859ec3000050816c0800f7f003648830808000830482388028080070975cdf8806208003a100b2648054080045d0167bc8010080010f00f114804a080015b0f5c688066082bf69000694807ed2d9d0000a0800cf70035ac8086,
  0x804a0f019a7c80500800db701a08480a0080260507c47c8266497740002e0800bb900350480502f0af4025c0803cd1013ecc80b629bee00016061c14005636f4180010080006b08000ad04ea0901140800167add18080c81f29d00066080b381006944800a0800e1d0c9b708092078db40022080074b007cc8801e037644007a32945802980802cb7002f8880c20679cc00103931d4007208001850587408038080e37500065081420806db101f6bc80260210800022080116f0035dc804406a0cc005a61d00000544c4be801e4270630001e0d359c002008017f5228c4c801e12ecd800b80b13a8004a080560f0006d48010080064d003e7c80540800c9d033e9480361e95a000d408006a381b0f880fa080016f3d44e4839608018fd000e5881020b511c0002080dfb7000170803c06d3d8001e3f10540030080549d00d96c81420335880104,
  0x801cb50032b48030091aa4002a080b705000eb080dc12e5f8001204d33400780800f4f013f5c802417040c00321157680024080092b023f5080222fa354000808086d7000284800608029d700133080ae0802c77016ce4813c08008410d689c80181cb96c03801b84340066067520008408b8b800060800a210083e4801e4623b001da0800b990a964c808e384fc000144dcc38011808011a700bf58803c059e5000748363c800160800737002cf4806c080bd5f005f64809e10000df02af8880f4080127d01212080da08016af0e1014805208012fd325b78808a0800fef02d294819a080035f02d64081420802eeb0008dc801a08003730d71c8801e5db9ec003408025930023dc811c0804b3b024634805a4b83a800280802e8501c758804e0ab4c7d00000c8008b1a79c002802be6c00c20814b7b000248802408018d10cfb2080a039f8a001caac0a840010,
  0x80480b0048d48024080d42700136c8058080003d08000e90e15c50012095f100002080024101933c804e081444f003250800414db580030080244d082998803808ad7dd00006880960800313daf37480a00a97dc004a080010d02e918802451fdd002320800dd5001734853608007eb0052a0807e08029a7009d94801c0804c73000a5c803808016ed0176bc80ee08000650800233063c6100080800985010e5080702a51900024521148001e75882c003c080115f0473f4800e0804d41000f588012a87c94001e9a517800280599e8002c2f38f0001c08014b70af36880385984d8000a0800641007e2480b60800773035728801249bd0c001008423b900006c806808778510000748004a4fe8c000c1f320c003608057010031f8802008007cf16aa5880960813eef00051483880dc1ac03ce089480d000110800408013df014928801a080253d00ce9c8042b806d000dc08000b30196088006080c77f0003848014,
  0x1ca53c0006080025f0131c88034088457700015080020a444c00360be6c0000603386c007e0ca328005208054fd00f41483a406cdc4010c08008bf9fcbac800208890090000b0808a08000ef0246dc802827986400a83622d400da080b61b0055b883e8630dc800060800ddb00962480380800b650443a4800c2b58d4004608005770087488024080004907a3d0802429ac1800060800df301584c805007e96400184f8704007204ed78001808041150136d8801c0e6820042c080124700c0d8804208019fd191c4c805a08bfca500003080540dbf48001a12b21c00460807a27000a38800801e1a8000c08001f3043900802e080083f01539c80661b3af8028a0b260c001c9c8a2400020804e0b000958802408b979d000040804c080052f0451f8801e0800b23023e8c805a31f3c800064d3eec009e0a61b5700001080a257e5f40030,
  0x27c614001e521030007c08d20e90000188182324f9402d408058d3000abc81c80803b5f002afc813e08026f508d240802608051b9037e74803c19434400220e872800263035e4001c08365f30003fc808003d5dc00900801079007afc806c0819f7b00008c804608001750800233015bd100020800a6708029480940800409045aec8134081a0c0078080e963006814801e0355f0002408040a9001228801c044550006c0801105002508802a0844fe70001448012080016101b120800208006a104087c80163e1b70005001e9d0004208067400de0802c090005b083580808a41000f6083740b47e8000cb6ace0000a073e0c000608012cd009240802a08066d1014f34807e6b0d30001a0802a01009fac80101b17dc002a494208008a080b76d00030c802a3421e0004408000c7080015b08dfb900546dc190008a059104008e08004a3307b008030084be05000060803e,
  0x85a7800103596e8002066dd3800460801999056dfc802a82f8d8010a8895dc01440804f070021c4824432880c002c019f8400820802ee701774880b6100003b68f4ac808e044b80003c080688701de0881740a2de0024c05785800380805fd50195f8802808033cb041c88800e083c247000644802408022ed0041ec80062ac758008a080044001c4a732400540d78ec0030080067f48e28c803208005db080074f0048a1002a03dae4008a4d976801ea01bc3c02885bee4c01200804aef0022bc802c08004255accbc801008002bd00de24801a0851c73000148803c0777100072100002b08000710fe05502d411813400c0080013d08005d500d56d000e10508800240801693028b80801c8f1e8800c6337a340014108fc400309f970c003411736c000c05712c003208003556df0f080ee0800065031b3c8008066b24009c,
  0x7dd738000602cae400380facf4003a2d9a98000c0800095030360808a08392090002f4802002f21c00dc1b404401223a2d10012a0800b1500140480560801d870036708010090390004e095599300000c8024080b413003024817406327c0002038da00654080061104e878800c0805fb301bce080100800a1f00438080360358d400080800bfb01e694806c080625101a02c80120739a800e2080045d02b9a480060a9128008008013af0032f8800c1828600004026898005403f2d0001804b540005609bd74100001c807e05acb8004c080002508002e30ea6010050080863f00f82081a2072fcc00200b1b0c010208029e902f0c8808e080f87700567c801e080022313e480803c02acd8006c3a4f10019a02422c00482cb6040112080de5b00742880360800bb7001fec800c0ec7fc0048080034705b25480320800b110019708084,
  0x8005cb0081a88026b2b77c0046263040024c505ea80542080046900f74c8042676f60006c0800ae50136b88004047ac000780523b0000808000e90cddc0802a0807fcd006584803a0800f2522cc9880440801c2d06ded0802401d51800be080085f5ff46c807e042db0002608113cf0031e4805437cfcc00120ff7580012081dda10004dc800a0800ef9186a20808c45d5c80052080059f023e74801208000b30538808050080022353842080040801e13023688803215eecc002a91ab60001e0806d4f0013fc8024949bac00360802f0b006710801c06f3780030080010108001372130190048314e9804260800e6b001f8c827208000ad0795b882466361640076080010f02a4e0804e080c17b0017f48002080f5db0049c0805408060f5004b8880182d63b800708ce218000e08004a90d651480e2023e38001402b700001208009f50044ec803408b350900003c8066,
  0x8056b10005c883640300f0000e080316d048fc4803a080009709f42080120800b99368c3480182c6b440014170324002a08170e700043080063e416c00340800fef0028ec803e080a34900c5e08028080138b045d50800608038d7033cfc800240dd80004214167c00360a93f0001e12f77c00880804847011fdc801e0923aff0000188068080136d3875c880bed3247400a208032f90014888186875acc04be04c970028008001a3009930810a0813c7b0035248006080009504ce508016084fa4b0001d480020bb0a00012044bac0058080033d006e648020080534b0026bc8066048f40002e080005308001af487525005c0563a4003008001cd08001f3029195004870b15400281abee40080080018d08001a5060d250040080023309e964802c034d74003c0807fcf003ecc803c06da840010080d83700282c8024080078b00b0f4807a080099b003ff8806a080048103686480480800059080007f5ac06d0066,
  0x80058f0039fc802008019990536ec802a08c3f000a0080253101b9f0804e0800ddb2ff4cc84823b2b70003c0804bbf0185f88076081fe400d4056164015002bcdc0076080716900247880207bffe800360800abd745e0480280a162b700000c800e080042d0a8dc0807202ee94003a341a48008a0410ac000208000f15b74d080342565a80014081190b0005c0811a027ddc0046080931f0018008182bc9fe401380802263017524800a02db58003008003b902c718807a090b38f00001c8042080043f0068e0800a08015430170f4800c080018d576d2c804808155f3000144801a080052701907080280388e000d40801307006d8880a831ca08001e74f08c006a08224e90000a880060c5c4c00c208060cd01ad58801e080227f00155c802e0ad9d002e801c32000fe48a4ec00280d6d7c003c08066410056dc800c0800955010824801e080092b0dc2a882a8,
  0x95f3d4002203a0e0000211712400240800481007f6c8018081330f0008e4801c080a29500249c80022db2b8001c8d99300020591df00108094ea000480828e3b000410803408000ad04c668804808002cf039228804405c39000600242f000e208011ef00a1dc807e08164f50002d08120099ab0012e6afd2401600800115080023b027fe502ae083456d00053881500860173000248803a080487900faa480502650dc00345ea4cc000608003a901b990801208013eb056c648054080014b08002c50380ad00060964f800f01f2ca800a40803fbf01d3f0816e0807d0900eaac800429b02c0024080071f0038ac802c0823bd500028c8024080123700523c8138080260f003494801616bac8001a04e8fc0016772ab8009e080147503cd1c823208000c7014988800c4faaf00056080029300ae2c81001adf6c001808095810006b48018084dab900006c801e0ea3d80042,
  0x802e8500b52c80140802f4d00076c80820f8868006608009c70078548026080006b08000ad08ab61000c08005770614d88082525924008049316c021c0800b51005b54800c080594d002d5c80243c46040004080099b0608ac8138025cbc013a95ca80008244f25c000e0677e000a003ada0001e08041ab000b3480620800641018a6084ba0560f400080403dc0034080074500468c801e08014a10068888036a0dcac00442e96c400c608002ef014fc880de04fc1c0006081354d000c50807e33d99c004608117d1000408802608cef4100001c801c081672f000834800c0ebecc0048080258110d49c801e080036d29304080a850547000080357a0000a043e5400080816b1700028480ac08058bd00378c80a401fe7402200802f0b00105c82940762fc005a0b958000b4082793d000ee882beb7267c003e0800745044ba080460a033bf00000c8038,
  0x732744008c9861dc005e081061f000c90802a9e4cfc00180800bdd0018e4809002a75c003860ea2c002a468868005e024b4c00f0080191b17c61c809631a3a001b256ff44006408626bd00018c801e0800511022f98808c5570e001360395f4005c08000fb01ff54803a080052fab205880201cca78001808039ef01b958808802dd98008c0a46f001ba0807759002c9482302b5d6c007e0881ca70001608028080142f02fcd0801e08002e708002f90139bd001a0801f0f0013a0801008001b713650081100800bb700b62080823ac4ac00c60823987000c3080680800f5b0ab08080461eed3c000846976c000c18703400c6080378d00a040809408002c5035958800c6f7800002408017e90091388056080112700115c818608128e100040080a80805e39000430819c08289cf000c1880689fd9a802c80aa028001205b6d400180802cef0444fc8030,
  0x5cbe9c00e60836d5b000568811a080aa950001548280cfb994006664bdc8006203b45c0016376998000806b0f80054080368f032200806a85d1e40438080022d080026501be05001e080008b0800557025081000e118e04003602e5980024080287501a0b080300816b3b0005908028033300003839df10002808075a700324080320846d41000074800a08eab8001a01bd0c016e0817fd10012e880580398e8008c0801efd003050801808004c702f8c0810c074bf80062082fb8d00052c81aa0800b3f0dc150804608001cd1dc5148134080268100090481f0080007f080009d0b1a75002008002c502388480660848c4f0000d0804e089cec001c0846c4f000174802a08001151c42388036080050900df8c801a08003d139a5f881fe08023a701499c808a053ca800220f1e2400121a1210006c0801139004e7880b0084661b000158822c080002508001072b52a1004a080028300c52480f008000d30800265010cc50004,
  0x8026ad0074ac80c001e47400309a12d400384e4a8c004e0802b7b001178800a0afa94000c08b59fd00005480620241b8001e03452c00be08222cd00024080329836e400340802e5703e1e4801202c91000260800d850b417c803653da58002404b5f0001c08043e1006d08800c0800233080028d040b010002caa6ec004c2af57c00144f78dc0052080018d893118829c0807361009520814a0ebdec0060081768900185c803008007cd01fb34803a08000c10e1bb880680805347000328801008006a320a0a8803c08008f500d6b0804e08006fd013b24807a05924000820443f4005008004ffd9e91480b402083c031008003730eb7c4815e04a8e800400806343009ca8801437c5500006b449cc0028895e9c0054080cfcd0026dc807a70ee78003a080a0bd001fd48038019ea4003a0804eb30146a080509106c0006408005d1047d188042,
  0x6c6ec0004083f6d900018c80540ae51c001ec085e0000e01a944001e080016f4fc418808e0804dcf02e7f4806002bfd400180807f1500027c807e080002f4e1b0080f80809a75004f70804008000a3b9b6b0802a0800359c25d348036080c5fb006030809208a7c8100002c80100c626400260801a7d00094080fc08003370347d880ac0802513000810817a080010f02cc04842c04d004021c02f15400020800fa301be68800c1234d0000c0276080024080015d080040900d07100661b9364001c08000610256d4800e08019a9000d9080060802ccf0235b480220800f4700228080aa0b6284006c066f8c002a0801021003500802208001330369e4803608018eb0011108006081ef6b000bdc800602791800aa08043f902df1c80e208029690010e080c80800ddb03e5308036040c6c00301b8c8c001208006230038e080700800029080002f3b9dc100980801085047c5086b20800443016ac4800208001f3080025f018359012a,
  0x80340100127c800a0265e0000e0801273000cd4804609a878002a0800ae505b6bc801e01f8d80012080047f128b5c8018067404002a0806e2901f74080447ad1a8002e08000fb080010d2624050054080005337bbdc8006081e3b50000d880c0080d211000528802a02004c032c03a004004e197d20003a028c44001e0800335107bb0812c0800fa1008b388348080043f01a65880260807a050027dc800a08039eb004c08802008002c5005348809608001cd01dd1c801c3cb01c00020724c00048082e2370004f0804676d274000c080015b0800755010045008002da7c00a60804613000fc080c80804bb50009d080060929240006080b111000898802808001b7011d78803e0800b6f001744805808002e30093e480208be80c008208001df0b50c880b02b854801380800bb902de38853e08022910f372c8026080af270080c0817a080a9b10004dc802e660ab00012080076d00816c8062080386500d2c8801e,
  0xe136000262ff984002404843400040800b9b0273cc80140fb87c001e101d2000300800b15424dc0802205741400680807ed300e3b4814e081916b0003f0802ad6b72c086c307a3c002a08000ad037cf0800c06699800060802851000ab480362b8380005e080027704c9bc8006080092f0027a8805a0b8e54001e052ae8000e080028103a60480246da2fc00040363b4000245e9a8003611ca1c005e8909700038060c400006147b84001608024430c27d88026100002508000530d5495000424474c00420835ec90000f0802c47fd68002208023f30c9f24807e080306700406881140f6db000860862e4f0002148132081666d001b8081b00332e0043e43e0640132af07c0008211d60c00060812c01000ff080840878f0100004880027fcfb40018080068300677c80048084ac00060800287028b608056,
  0x8c6c9d000090809e082216b00018481200c865403360848a9d00021882a008058a901dea88006080011508002d702464500d6188cd000140801ebb001fa88126027fa400f6081e731000170809401cc0800420466d400240910d490000248006080127d0101d0802a098c07f00000c80060805713002130800c5caeb8000c1479c0002a082f1eb0008f48006130ce0000e080189d230eb4801e10a008000a0393e4001805be0c003605d9d8008006b00800220801b5914a81c80783ecc1c001e02c41800742b5e80006c0862a9b000038830401d2e00192082ab8d000504803e8b8500008a080057700459481f2080079d49554882620803a6300f564800e0824f290002788094080263b018c0080aa08f52b100001c800608000a3080014b0258e1000a0811603000eac8042712878004ac259f40028080122b31ff2c80021a0360000408005990029288036116a540006,
  0x515e80038350c0800541c7c5000360841ef9000494804e080d855007328807c0800649005f10801a0801f6700ce2c80180855c3700007c8088067d0400260806065001690808e08012b5016ecc805c0844fdd0000ac806008042190359b4801658f4d0001416406800402fdf1800920802197016c9c80ac08030d101ab8c8050080ce7b00515c8042116af801e4654720006c0800a933c949884b008003d702f0588102062a6c003e08043250069288040023b08002c080006b100007f0251b1005a080c99700014c80042a0f8400202a19b4002e9de1f80068172a68007e39798400900801675001d6c801c080154327f354805601b99800b87831680002770414008ad23be000520ad0c4007401a75c0022025b30005608823400480805a1301400c8016043e480026081966f00028c805a08246290003f88006080759100145480a6,
  0x8be86d000030815003b610006009b19000680713200078099e9c10000108040080215f0017d080069eb11c00d8080b131000a14806e01d0d8005418f0700058080152b07a0408026080033d17e814805808002a105c064801405c3fc002201c6f8002a0800ad90064ec801e217e4800cc08028510051f08032080402500046c84d4d39c4c01d45e7c8c010e08012b30a1e60802808003b3080044f005e51001a0800be9028fcc802813c4ac0054080154900584480060800371080046900d3c9001808133c300238880561b3cec002a2000005558c88807c08007f709c930801802628000021023a4001c0800449003b6480c0db9bc401e06f183c003e02b0780052035a54001408c900d000034805e08002952eb00080f608000fb025434801e14a6d805d69ea7d4002a081c055000528801420c150001808000712cf780800609902b300001480520800265183e108024,
  0x8014b7066cd880f8050a68003c080eadf0002c08024069b08002401b2b0000c0800cf1250f78800c08007510cc680801c03e3b8000c11e5f0000608000b5426d8c8012080144515ff00804280f36400506a41140010c15bc4005a215b380048080008b4093f880141859300048019840007e080119b05146480f408bc35d0000848074085a4e5000154801601e13800120800065060e648026040f180034d5093000ea08000f16063e482cc07501c01ce055678001015a818023a080083376ab148024080f23300699c808008000f10776fc8066114140001e119c6c00be0801df9025a28801e08116e7002514803808001b70440d4802818ad9400080800d8512ef14803c19041400040800bcf00a0748042162618003e03bca4001c08026cb00225c801808001eb040b24801a1025600100080041b5a82e080120806719001d9480f6,
  0x814fab00068c8004080baa1000b1c802633ba80000a1068b4006e45ea700034080c109000228810a080013904ccdc82a00847a610003ac81cc32d804000e1c54a0000602d6040070019bb40012a7c790000e0800425057fc4800a08125e70020a0804a08368cf0000c480047a031c001a08eec33000010806602e39c000a0672f0002a0cb3dc0066639bd0002408181d50009d880d40800e1d017360828250a9ac03c43265140200080036d3222c4808a080d3b1000680800c037e88000a01a874000e080179b153e688028801918001e0896ceb000024802c690674001008014990015e4804e04b4c8000631a19c000c0787bc0050c89d4400168f37a800a8370b18006e0969537000014805208010250a0a8880480804291003558800808029ab0382a880889207d8037a0802507008cfc804208014590013d08484,
  0x68398800180b5c3803fc08006471f665080420800095c01a64811608000e3100a80805a080085304c92480ca0b4648012c0800283023520808608872ff00009481300a286b900000c8008080032b00cf44800a0ff2d00020080035b06e3908030107a7000180801d3901318080b40800119080013906cc9900300800af10424e8800c080295d072c2080403f0960006676be34000820368400f4080234500069c803236bf98017a080c8110001cc82980ebee40024080005908007790324250002031298002a09832400586c12fc001e8708880030080011503e41881203b6e6800e60805dad00c57482e6081cf690000f0814408004fd182178800607ce8400320802a2f001748801608017331540748006277e600002080006708001610922fd000c0802db301ba8480660801615002348802e080634f00c6fc80260a5430002451ee48010c08032c905b5f080aa05604403b808076690017f4802c,
  0x6338ac01ee08061c700031080340800fb5001428803238291c00180814155000e5480060ccc6800400c81d800060803d79000e4c8008080132d0067cc802a081f7ab000118801cb50080001a0becd4d0000048028080ab4d0043d4800e08005030357e080100800067a2b4c080740e50d80034080da09000d50800c,
]

theorem S0 : RSFrame.seg 52065446000000 52065446998090 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104504110100144154455110455454504515105505105555555555515545145515545555555555545155515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554545555515555555555555555555555555555555555555555555555555555555555555555555555555555555555155545555555555555555515555555555555555155555555155555555555555555555555544555555555555555555555555545555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065445991808 0x0 D0 7515 = true := by decide +kernel

theorem F : RSFrame.finOK 52065446000000 52065447000000 52065446998090 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104504110100144154455110455454504515105505105555555555515545145515545555555555545155515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554545555515555555555555555555555555555555555555555555555555555555555555555555555555555555555155545555555555555555515555555555555555155555555155555555555555555555555544555555555555555555555555545555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065446 * 1000000 ≤ n → n < 52065447 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065446000000 52065445991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065446 <= b) (hhi : b < 52065447) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065446 52065447 RSData.cov b hb hlo hhi
