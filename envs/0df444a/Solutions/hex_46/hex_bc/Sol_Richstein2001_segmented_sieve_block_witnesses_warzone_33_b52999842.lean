-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999842
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:54.362645+00:00
-- url     : https://prove2.me/submissions/53f289ff-46fb-4e3b-830e-afcb5f163f4c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999842. Every even n in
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
  0x9e5f801560810127004914812085e99c03e60f8a7000820800b99636dd4801408586130001cc802208000970d9b00806e38b3e4000412aac40006875e50002c08001e70371c8800408004ff0b46f080080800b5d00ad20801e0800b9b00c454800c0800529a14bb4800c080b8f70006c4802208004eb02c4f0809808000a75279c0801808201670001f0801c080122b02f568805a08023c500600c80120819d0500168080120801ad50013d480680804c93003e84838208040a9026fe88002049a9c0042081272100080080c001f18003780801877011ed0826e8133b4002c12ae7c0010080189b0e5fec802c0ac7fc0024080416b013024801e22d9e000460800f950d3b6c804808096fb003b64800208007450397c0801c08502a500031880420d94dc003e1be3d80034080042703996080200802a2501ce208028080c5ef0039f0800843060000161718f40018080030106fc9c803e03a7c81618,
  0x384000008080e22d000ef08004067488003c080240504b33080240801b65003918800e082641f00016c80a6080015d00dec081ce08000d30800337057d15012c086bab300012c808a08000430db9a8800208004630dfebc801808008dd4ec674802208031730333c0804a080042719af6c804c2712b4002c1230c40006080307d0314f0801e08068590015948010cd2b4c006c0800869033ef4810e080041b0e8ce0801403a8f800840802209000970801e08a0d3f00001c80120801b83096c5084300a9cb000122219ac000c03705c000e1f6d6800701515a8002c0801ba7002b6082160c9e540180328edc0102086e5f3000050800c08015370dc1a8812a080031d080051100657d001ebe3ea8000c08004c102c6d0801e081f8b9000114804401ff04000a080017b1b2268806c0824a5b0009c0803808001912bc630802e01bc9c006208267d1000850816008005290269d0811c081cafb0010e880c4080015b04a5b08084,
  0x83c7510000b8800accd41c01149eb2e400e608535e500004081365cc67c0134080061705255c801ca17c3c0012065eb0001468a548002408010c11c81a0801008002dd1f1d00804a08132e90008e48042096a7800121384c40082d41b4000920816cf3000994819e0d8fa0024a0888d770000e4802c02cee40028048fb4006e080975b00038880dc0801d5302b410809c08005937b1488826c82ec80018602d8bc009408079f3000624803204ecf8002a46a95400360800409b79f988082081689d0001d4802408005295203bc800e03e3c000040800293018cd8801a5ecd44007008118bb0048e4802a0800f2900f1508020240a10007808002ef7dace08004080006b080035f03b569002408004a30061b08030384db00038080093571d20080d20af1bc0426085c0db0000508112080079f48eb74804a0936ddd0000388034143d90001e08026ad013e84805a,
  0x33558000c080b9830012c0806c195be8005609a464700001c801e080152935800080420804eaf000424801c0329dc0032938c60012c080d7bd0003f8802e080058fc48c0c804e02fbb00020080026b08002c5015d91000a08087400060ecc7000180800a57002700804a0802d1d0070f4805e08002a100e490805ac6d17c000c08008bd039a748024a300d400300802287005fc480a20f9b28004801a2c800a80801bd9001c988012080175d094224801e01b04800d20807a57000a5c8050080011500fa9481243078fc0332033908000a087b87b000054801e58e318002c080009706646080a80805227031d30803a03c09c006e04e0800084182d380030125cd8000c0800407025300801c08019990691f8800e19b56c00b208001c9039918812007c81801da04c884003c0809a4b0008f480260351b00082080035f05724c800824826c005a,
  0x8c115700002480480801e2f01c14c806e08012230444808102080e92d000fac806408012af0196d480323c1ff00010080107900651080300801e13002430801aad69ec005e0800aab0017a0803803cbb0019c0800b3f02cbc88036080d5370001d48024080847700b1e4815851417403a003cc5400661125a80014345ca00022080060d1f09ec802a08bdead000078806e0801c45008aac805a02f0a802aa04050c00320812445000ac08006a5868400160801993053ef8805404fc20002440c428002608250e70001fc8018324b2c0084081374b0001ac80460813cdf00019880061eac44001408002f9be39e480221d29b00024128388002a080d03d00014481980bd27c00020812c0000a0805d4100b13c8012080169f27bf28801208fb440302080021d01fee0832404926801f2d76f2c006408000b5210714803c0924fbd00003c802c15a36c0022,
  0x80337900edc8800c080123100a4608004321c7800120c58ec000c080d68700219c80300806cf500027c80da1fb508004e2365dc005208004490226c880c808046a9000578807c08037ab06840082a61edf2c00060800115017ce883600802e2d04b3a8807a080d51f001364805808003050f938480261f2b3800b46c38b0000a08072ef006e6480260800b110f8c3080b41804a800ca0800a39009eac809e04ce08002e092f4c00322956280022080424300abe4802c0a2c5c002a08007b50038788054ac5a6000540710a80070073638007408013670121108004080144d0ae46880440e05a0000c0804cf3015088800408006fb070380802c081d06b0003688010080f937000378801808265d500073880f827779800825d36e400200765c4058c0802ec102fafc80200802e7f04a53c801801d73400226b227800080ecc4800a2274fcc004c,
  0x2516a800547117d0005a0bbef45000004802a0801499001d08826a08007c300ee4c800a08086f50006008002080004708005110393f500a061d04c001e40818000080808ff9000290802e3d93bc002a08017e10012c08048095eb000560800db704807c800608048a100035880280800709002208804208003590132cc80960b335800e00806e7500b52884d80805449018e28810a0616fc0034080023312a53c800608000710800509041581000608112b7000c0c804e08075a70006788020080284903aeb8802e08005d5352f8c804a0805fbd0037e8804211dd84002808044530005dc8008025334005a0c18b00054b75ee800640800985067da0805094790003d608024df017ea481500e022c012e080ad53005ae8813201a26c000a18e2e000180806439017d30803c0800599060828803c08010af128dc08062119d4c002a08003d7141c588240021a880016080013db9aa8c80506401cc0012,
  0x8007271aff90802a081b973000d9c80a2080425b01757880060800851083dec806c080035b018cec8052080040f03813080aa0805e7500132482340800359a7546c83fc084d98f0002d4800a0803e0f001a288012029dcc006c10a43c000805f05c009021e5ac00be0803c4f000480802a17baf400c2085a4090001288088080adc300442880c2075cbc00161b208800302a68e8007e080d27f000cfc800e0804f250003d080182ed2c00028080a229000390801e0800d2104c26c8006037f08005c08000e9080019909cb31003c080149f0269a880040801139001e3080ea07b54c006802f5f4008e373050000ea42dbc0462080247900f1908028080001718c1808008080215f0891d0805208019b50f5c1c802c0ba9caf000004802e08009ad06ae788018033fd80036068c34007e57ee800042c7499400a8082455100032480cc08001c9013a04803e08027a70317c8807c1150200104,
  0x80064903eab0801c409c6800080801a8902cd0880043c4140000e080312100278c80520806fcb0069008152080b3270045f480720807faf0139188030080403f00c00880581fc398003e080085d3137ec8070082634d0009b4818e104a50004808004ff54f260804608001eb0188c4801e6b7b580012080065301046480187ad27c00120800287098ca080b43fbb98009c0aa5800342080047f00636c800208043ed004918803a05ff9400020801dd705d580810e084b679000044805e022608002a0801ab1040fec819ea7a0d80042080263b0005dc80200802f6f00124480300800c6d07385c806602fe78004e080116f00233c809608342130004608030080142100f20082f2080242900bdb480440804b49006acc801208038c90006108028104a60001a080a64b0018a4807c080224b002514801e0800233014838800208023d502290c800a61dfa00062081e8ad0001dc802a24d768003a0800df30067bc8002,
  0x8013bb0015b88052080c3e900309c802a1c0ce002480805ed90017b0805202457c0008066b3c0024083ce4004215ae50003606ef44004c0b2aac01b0c5cd24005c312b0c00e423f8f401900a0f5c00f82b57dc0102763178018c53c5c0004e0cbe215000004800a0800b290029d0800c080014b027b58805403b6d0001e714e64002412b5a4009c0804067000d5c81b2080044f02cf508028080004303cde08038080285b013d308022080fa4300578480383584b400de053f0000be26025c00aa303110006608083510004f480229829e000145c6c980046080017513526480600f483c003c0275dc051213343000460800e3510d88c8026080d62d0001b88012080883d001ebc8022081aa110001b0800619acdc008c0816abd0002ec803c08004a912620c80480dc294001c080ff070005c482ae,
  0x80220f000f1c8090089e07d0000a482ca0f4528001610c0a4000ec8e5d00010080031d0051f0807208000e9080040f05eaf5000608000490d710080180805da90013508036080138b0e3c7c8006080030124d2a88054080010d02db7080146e198800160801fb50028ec80440e59c40256080015b1ee088805a8167bc0032081d869000af08070080577d00f8108042080037101c0a480f6d035c0024e02207c0082024f60003c08062fb001848800608008f92575ec8032080d0e700011880280700f8000c08018710058b080020875e390000bc801e380cb00010080017f5b68f080cc080a03900358880080880b690000888016038cc4003808002e3017764803a08005a7007ab882d009c6a87000018800e23498c0024d344140006028288003c080222b0f80f080c6080031335307481008f8f8c01ec7cc46401b085d514010e1f953000260826b3f000e24807c29bc14001a,
  0xae4fbc001a0800283b4ed8080d01aa8a0039c080636d0070c8802008005ad196c18852e08007d3a89db4803c0800aed290fcc80a2080f95f001030801c08085a5000348802c08004eb0083c080360f0eb4004608011d7001458802a0801db70a97f48036a6870800144ea5a0003a080048100dc4480240800ce512bc34802c0800337171c64800a09f9e3b00001880320800b23194a1c80e8075b1c0026080030508ade8801c0474000002080266f0010b4802e080158f001da08218090bbad0000108004080961f0043688006080a4d500390c80180808c1d004e9c804a634bc80048087cc250000e880b208001611cb84c80b621aaf801860800e35001264842096eca4006c080c7e10048f4804208018fd00cdd0801002ab70000c0cd4580014023c90001c080059f006d3880264c30b4000408480a7000114800208005e70427a0800a2ad98c004a0813a410004588072421a8c00160801fd30201d8806e,
  0x8001c908001f7035f19000a0aca7c001e06a5780038080571300b738801e0c7a5400182b8314002ac3e7b8000c086ac27000040803c7a3d88002e0808d01001e54800e0800a21014a70804c0260b8005c0800abd3ccd00805408001610800199020f19005e083d95d0001ec80f008000a704f4f48024080013706942c81da080015b01df40803c080008908007cf0292390002084b3f50000dc803413e2ac00145f912c004208001c1047030800c08018c10030e880164281e400e608004a3005ea081de03bc7c029c7f7cec03160803a79036f008002080c5fb004c5480180804d95035fbc80580801a3500a83c8060083152500026480240801607000c3c800e080266505ae9880180e83d801ea0392ac0092080121f15ca30800608017b304baf480181881a4000408000ef08000f10cb065004887decc00060800029080026546f411005a044034000c08025e10029648066bb612800320ca1e400461716d8005a,
  0x117c48004808008410161e881400801529004fd8808208001c9302dfc80321bd370001c02f3b8005408008f5010410800c08001850800277041869007408001d329a3b08046039bac01b065667c0218080048b0680fc811404a24c020e08177d30002d080c202485400760803bf5000e40803808001af08006d300c43100185259a0002a080b1b300ae2c800a0802773016cf88062080051b4311f480100ba7ec00360484c80008080085305c0a880400800305172878800e4398040022041b38004802ec08001a080015b055ba480122a6c10015646eb8c00400651fc045c08002c50418d480901a7c0c006808009250023d481121c7508035407fef0001408001fd17fff88022080daf50009b4802c080058122037c800c0800de732805480220804d29005850800e080070900525480160800373032da880320801b2f0906f4805a04d4500040080637d001230807a080ab07007f6c8012,
  0x80144d003660808408013eb004e78808a08044fb02eaf48054081f10900104480060807c1b0101d080080803d8504f28080185596d0021c96fb9801cc0800137552180801298ff94004e08003f1007ec0801e28ef84000e082644d00012882820802911002ad4802208008150dd760804875021000262500340070028b540018080074511ecbc80380803e870006a480180800e950171a48040044f7c0056153c08010014fa780036034b54000608000df080055d02dc31005a0806085005dfc802c082711f0004cc80a0be8bf4001e0800905005238802c08002a507b13080660805c0f002954807606a938012608006f1014994829c08017b90d2c1c8090106c3c002e08009230e4408801210224c00ae15b20800620802905002e0481ae0dd0b8004a14291c00900724dc00520803feb000960819808006171f8690806808003b9025e2080b4080565f02084880600a1d8490000088028,
  0x3d332400046ed4a4001208004494b30c08108080112d07653080a80881ee700012080a23219fc018e083a8d70001008058080c0370002d0806c0800bb70049f88140087fe80250085d71b0000788192081297300207c80960806bff00046880420800ac106ab54806e08014d50018088072080017f215ca48060035e3c000c1555f40040080574d01c6a4802408005b302dbf480980801b3b000cec8012080059f098d508018081806700052080584ba830014608004192f701c80f683b3a80120272f4800ac080d355000120809c080013708001b1027679007204c31400780800e750058ec806e0210880030080050906bf68809c0808477010820802e02f6dc002c052ce40252080015d00bed8811ad6a324002249c1100072080005306f4bc8002226c8800102cd4680096daa53400962922f0001e759fcc0030bd39840084080011b01584c804a1528e8004c,
  0x80004308001010a40e9000602d9e4004e7bc8d0002a4bebec0054080163904008c801e08029690086588020080c9af0002a8800403ec70003696455400420800053063ea08074080166f00683880301dc438000ad2fc0c00060804b3b0029e8803c11028000360ebdc4000e155a5800640800fb5008a3082900872ceb000070857008017a5000b9080180858acb0002008078045fd000220808f59000354803208001b7008a6880220808d9b00141c80c8081d8bd00011c8012041690005e0b4f24004e08003730490c880a8080027701f60880c00800de503e92880080d3a68001c08021c70a1a00800cd868280012081db2100090c800608017b9000eb8804a0d9fcc001008003a9007af4801edb7c3800420dd004001208239a500012080060294e4003c0802cdb031a04804e080002bb2b300804e081a5af00030c802c0808af5003a6480400c129c000e05edb00042,
  0x8001bb02a694805208007eb005910800e0806109001d0c80181430e40028080eedf0023ac803c080015b08001c112a3450006080109d15519080300ff45000da08004c100ee0c8012311c180018097ca8006c080acf9000410800a0273e4006808006bb3d9fe480184237b40042537f08003c080094d001b2080300800161080038f023c0100240805d1700956880340804831007170800e799934003a0507c0006e08022b701f6c480300808d8500080c80365218d8005e9ca854010a15ae6801f209a58c036c3008fc0354080179511e5f480161cab08000c08003fd0800511008821001a08000d30d550c80460801b47000d2080201f6d600024af1468003c35fce0002e0330e400240800425012264805410b7bc000608007790fc558802a080015b023b8c80842e752c003c33eed4000e025df800acdd07c0006c080529d0323588042499d940036,
  0x76a28000c08000df0a1400803008006fd00fde0801e02f61c000271872000361de2f4003a080016708001750bda8100600800c1105acc0800608035dd0363cc802c0802c23005044806a08002ef00f76880c80804c210005988028082c999000be8801aa492b40508080679100b184800608175e10003a8811c01b16003d80805261001730808a583f7c0012021fc800160801b05006b1c8012080c64f0033d880140800a6700664080045f9388002408002cf010e308048082cb130001e0801408363370003e8802a04763c001c020f94002a0800b030023b8804e08029ab000e4c80080fa64c00ae02d110002484020800de2b38c4003602f3600082106c440096080a3e100273084ec08005810046f88396d4e71c00240a97340032089dbd30000808060171140009c08003fd025328801c6ff930001a0203d4003669eff000182676800006,
  0x6ddf4001215ae780020081dc1b0000b8802e080735b00078c800214ee98002808000c7013e4880443e31a0002e26c844001a75c650013819a3e0008a0800ce3036de4803c0803b530040c480280800971bc21f4806e075d780262080cff100821481d431eabc00f610fbf000c608000ad01860c80020801e01035ec0802203d4f4008405b464000c0814d550004d481c808043e7000774817c0805aef000c4c80de01b968001c08018fd056b208014082c43100009880348a5f70001408009430e76f8802a0290fc00160824781000e2880440803299009c20804238215c002209f4f8003c0807741009de080320805da30161cc804e0800d2102dfa080280800d010011d0800218ac3400d81eb18c0064080c25d0040bc804a177700007072252003920702140036080121d00305080640868e3f0001f8800208026d50019ac806c044f6c006a,
  0xc0e70009208001370449e480be0244500032080ad450008d482a608058df0136c0812c080083f3050088004080003512cba0801e047ab4006c080f9a300012c801e0b8290000c08034970059b880b0022f48001813c85801984f5628022e59cccc007238f4f8001c02b5c0001401e578003a0237b4001e31a598009c08005c908008cb002bb100541ce258004253de4c001e080e767001848803c47c0d0000808043c7014440804831c2b00042c12cbc001c083c7c002410000df04472480960a2c00052208017c906d314806004d2d400140800db700980c802e080177b2a9888801408040bd00041080040d8b88003c3d1d90004a080b8f900265480420803f0b03920880300a1019d000008809c084f13b0000e083ba5f2ab4006a8cc1a8002007bcc8000a08029230289ec802008001a5305464800c3525940058,
  0x802597054f34811e0800fa101c530849208000c101b4bc826c30ca0400220bead0002604dd8c0022080043f00b58080086e1cd00066a5254c009a08004b1013350806608001af00e75480480800a7f4a7d2c80260802f41004a38801e080051102fbfc805208ce2e1000018800811609800220802851004b6c800e080060d0e29a8803c329e000004080008945889880262e6b5c00d6080033d009000805004d9200064080015108001e702dee9003808d2c43000028804e080ceb70013e4818cd1733402c445d7bc003408027ef0087cc80060800cb3349608800c0ca0e000f60245dc010426a1ac016e080351d001730815c08000e52f4538809c0ca820002e080010100ee448072021ae0000e0eb39400160813205000dc8805a0801d87007764809608011c34a1768801802371800203948880064024900005a01b1d4005c080036db05e04804c373b0c00f6,
  0x246a40004080152b016524801a082e74b0001108024080591700e308806c521090000c028a7800be0843163000294803008eabcf000024809612375001f4080a17d006c3882aa080071316892481a433e8d401f20340c80072849fe4000c138f8400623bf2d8001e0d727c003444508c001208003cb0a8f6080620a2736b000014801808000ef077534800608091330006e08016080121f02d05480320803c010021d080240a578800180811c77004258813e085305f00017c80a008012471704e483aa0807d8d00105880b8080094313ea68806608384c5000264802c0800185033c04808257ef7000900815d1b00015080021b96c400420ba658000c3352100078085100002a50717c000a080958f00d938800e025354003c196d44005e0b833800980a7b22d000008802217ba1c001808f23b70000548056080341b0072b8802e0948b050000248008,
  0x53d67c028805c68c003406bbec041080143c00040daa5400067e6948007eddda74006808008ad00ba348010080007107128c8018b1bdb4004e080001d174480803c05155800063336cc000e01ad20001c080025f1876f88036798a14001e081333900030080080800e2f006190802e3c5b8c000c18d38c000c8ab2140062080011b080033d01dce101a209653400140853b4004208005b301beb08012080baf10026cc804808065ff00203c812c0856f21000124801c0801a210e98748008080101f0207ec805401e56c0022b7a83000fe29e25c0226caa20800b620fb24027608004ff004d50822c080055100a75880300801df9000918803608e4ac004e08000df08002390159f1002c080201b00168880d60804e4f0154d480844b099c0032081b01f0000a08034026ad8000c0801eef06b160801a0465640022080010708002330701b9006e,
  0x8000f10b1cf8810006cfa80080080199700300880eebb7ed400a2080047f36d8d8803808016070349d88010081248b000558801ecb931c003c080c9890070a4830c036c6c003c08016bd00183c843e080158309b2088062080037301b52480243c916c00060800a496cc820803008000c7040b808034d8e208011c0803e1d02fea08006034f94002a080092f01648080e4695668001c248b800060082f26d0009c0801e054f6c002c517f54001624720000260818b6500136480281b1d1c008c08024f504429c800a04e768000e0f33ac00480800ddb00136c8018080169f1676e480062b955000221f52f400e60804423025640806613982c008a08075fb000560800a06d5e400b40800805025b548020029374001c06873c000e080203302b8b08204080bae3006548802a0800083041a8c800421cf84001a0621380046080009504dbd480a4,
  0x805cc300a8e8800a08007cf00c9cc807a1d6d40006a0802593002de480a409bb3c01c01410cc006e09105f90000288550027948003608000830e31b480c60801e3d009c30801e0261e40020038bc4000608010a500e1c8800c07e050000a0801697002994800608000b57c34108032080730d00041c80364438a0004c0803ba50009a881d6080057700622480161b30f000440ab69db0000088034080010f02ea40809064a8e00102080128f0032c480620800133080072701164900520800bc303cb948006085ec2500022880149f0280008451b55803de05a104023a080b56f0031d8800a083ba2500065480080805ad3005a74805a275630002808ec200018080811d002370801416034800a2090cf8100001c803a080019907f770802408099470005b88032554a94000a9ed150007e0800c950dd37c807208006c533375080560c57f8d000004801e08510bf0000b880420801fff14369c804e,
  0x800c2f026b148032080085f0cf3d08006b5fc5400042d98dc007e08014cb004140809c2be468006808069430006888072152c0c0360080078b040a6c801007c97400387e7b3400bed4e93800120a2d44000c080078d791304803601aee000540800bdd8582b8801a043f9c000a0569d000202f0d50001c08004c10091f8801808017f3003948802008012cd000bd8807859a958006a0805b2b0004748054087462f000084801206667800f808010f352f73880b808001a500f0d88026d88c84010002355c00500805d0b0007348034173a5400b4100001708000df30cb0501f40800043080025908314500b80804a5d000804802c04431400405d6924005c16339400360802b9900f4a8800a2ab2d40060d4ac84001a0800167020f80808e08092c300036c8014021b2c00d0080b46500021c8080755e2400160c7a1000026f668c0012,
  0x808e0100377480300802479002d24802a080013d00c7088006044b74001e08000bf080016107b751008c0801279054f8881083b4ba800100803347002aa881ee083a55f0004ac800608000590292c080481c2fd0004603813c01461f7528007822a7f802c2505704009c16e3240050080293f02cbdc80544c4d2c004208003cb08003fd0132e10070082201b000240801e08051490052ec8056080204d003de880040800c6d00f450805608034450207f4800a08003b9b6f2508020081c4dd000550801c08011831acf88800e081180d000614802a20e588003c08025b1035030806c714bf80094080692f0013b080f028203002be0800c73721fa48128173974000a1753b00032080021d138fa4802a590e4801560804c7f00082482c4080210d091eec80cc1172b4009a17abb80060c34008001e08007bb70d6dc80140b8541d000004806406a854001e0807a6900a17080360801a7b0183fc8078,
  0xf20d800340800e1714ebf080080e4e00004c0a51c8001a40aca400ee080004f08002832d6c19002c0855b65000100813e08bcaa3000064803a080017508002c50642910042084603300008480240800cf71748dc8108088d96d0000e48050080d855005914804c082eb790000b480aa081e1490011f88172149a24026008000950cd62482aa0933f0006c1924c800560801ac90a20a48004978cb4001e08001c10b6388801a02d6ac005410d974001e080157f013c7080180800607017920800a0807cf70009fc8104085a1ab00002c8024ab1d5c00544b2704003c0874753000034807042a6a4001a059128001e3c733c000c0801c2b019d54802801f14c002a0800da3005df0803058aa3000300806b270022b081b6a7d06c0330080673101ebc48054199a9400de08001250800191012a21000e08000a7350b5480360bfb880054496630002e0800ef91e11f480fe072e680016,
  0x80d4a50004ac8034080048b1a3d2480240800623a365248014408cc4003008040f90085dc8136a6c4b8004a04ff1c003c03048400760802627009150867a01d32c002a080059901dd5880640800b1500834080200823f59000e808010080036d0b39a08060080580d0151e0801808293210003f080187d5440001e09070630000248014080006d084e6c802aafdd88006a08029d50161348072080041b00b67081281f0180000a0826a2300030c80024726a8009c09ac1c10000108018080008322fd00801c0801b230053e8806608005db53928c8008082b0f10001548018038164005a3f927807920b8567f000004809c0814cdd0004fc801618d0800018085d9310002708018080001f08000b52c00a10068858250004c01f57800cc024ba000b008024d709dc408054178b98002808001990572b8801a081dc5100022c808838d1d4001a08087770023508046080015b0cf0e48012b5caa00014,
  0x1a150003602185c006612c328005413e130009a0efd2400da113b1800361df3b40040166dc4007a08b4ce5000028808e06306c002608004eb053200803c080246b005bb8812661daf400940809f5300069c835408003df0099cc806208023350040e8802acc064c004295a65000668ca044000a080008b080062f026131000c0200e80092080b8270001548018056d34000603c2a80004080b687002970801e14d2040054080125f000f54802a7fd9880014655c70005a08009430963d4800a0802881002328828a15c12400c65627a80034c4374000260d364c001e180003510caa8807c083dc000f008022a3003720833250d23c01cc020904001808020fb004f14808a087a2000780814dcd000b70801a09b6d40006097fafb000010809a0801723004af480380801c8b00457c802e0e1ff00002,
  0x80259301015c80b2d45da001bc0806b5900b4188258342c48003608002831ebea4800e080e1890004f0804249371400de08003012c76d083f007505000460800ed10064a4802c0813b7900068c800c08016d9019ffc800a137ac000146789380040080037101267880506a4218001008004eb013c988006080169f0f2db4803e7e09d0006008d8f000229c795c003e0801e4f00b9b080241fa6a800340800d2d003f60809608003d16125f480062bed680018080ddbf000738803c080011b01bfc0807a080329903a664807c0809da900020482ca1335c0003c22b0d8001a091e82f00001c801e08000ef08005930332a9017806cd08033e080041b3d9d44801008003f100c8dc803c03b48400c8080019104f54c805208049970092a0806029b560003e080146b00bc5c80d20800aa90cb0c080120812e470002d48046061230000c0deaf8002c0d16e00030109f4000d8,
  0x56ec800bc0800755050c0080224e7ecc01400d676c00fa035508055a657c4c00060805419010be88034080014b0c7ce0801e0801079002c4c801206c24000560834e1f00004c802408016930047a48082030c78001846ac28006808bd68003604d9fc00100800bfb23718c80ec0800d870c2f2c80220806d7b01e4e0803e080fbb7005dd480482c4cd4002808097870072b4804808002cfad7b94801408005e70cae8c80d608003fd049aa08330069c00002c042c88002401f1e00058646cb00098074a80030c080add10001d88226080006503141c800808104bd002bcc80300a52bc0064b163cc009608007370037c880020800f4f0c84ac801e0802da9000868806a08001e708002bd0639cd00200800101080022d00e5c500281276a40026080030500e758802e50958c002601d3e0002e02b554004a47db30003a094aac004a0470a80012,
  0x84db0018c4d0ce8031214f37c01dcacbb2401241c847401e090114c003e0806faf007898806a08012b30031748044080ca73008abc801608011d109b190801e080010101890c801408daf990000148028080143b0014dc803c080010725cd94800808353e300013480340824b0f00021c802c08020ed0010fc80580244bc0002d75fc000220804f6700320480020ceab800121909fc003c0822140016080147100b130808c03fea800049e3490009c1430e8019a0976f03000014860c61a03c0060086054000408000b30ce76c80a2080006d0a7580800c038f58000c080035f0043b0803008000899fa59080241fdbf80048485c88002c040dc0009c2cd96800647d85c0007209e244001a18aad8005e0b17440026080089f00416080120817cdd0002bc800a0c541800021bb71c002e08058f9004b188048,
  0x2348c0082080582d008da8800e0819d270001948028080265305793c80a4bbdb34003a080010104da30804808003a90cdfe08048080026b08002b302f611004a01af9c00660801885044c50801227f01c02d06e6f4404a208026d5006c18804230ff0c000e0800fb5002ae8801c0813927000c90801e7833fc00060f6cd8003c01a2b000200329b0004018ce10008c0d1378001e080082923163481d44da1dc00960800d03002438807e0ee0b4000c0803d750003d4800a0804847000b40801e080128f00263480682112bc009a080f3af003180800603f2c400908342f40048080029504e80480d20800277016da0804e0801ab1057f0c8032080052f006ee0801e02e84400420800167080017f013ca1001cbe7658001e01e45c000602262000240635e8001e0800185c570e4801a8b1ca8005208016751c545c80d404e61c006408009a900fa2c8012,
  0x403b400ca0800a8b015d38808a08506690002648036080ab010001f8801e19cdf4000c08071d1003abc8030562bb400140801cf3000f04854c05e41401140805897001c04810804680400401cc734001e080417b03f15080020800313026f9c80582e3f2c00260d38b0000c49bec8001c073aa00018080009d05e3b080541f19e800661455b4008c080273504df6c802208063f5000ba080181271d000360596f40030093f2d900003c80300802195000f9c804a08000ad080025f03a3f10034081548b00283883080802bfd005168850e55166400060800ed1003750803202de9c003408005772398a4803e0801f39000868801c341970001e1125fc004212d1100042ad6c94000805638c00420805eb70028a88100080040744f4788006088857900003c800e08002a5006e30803c084443d0000e8804208000d31e553c809a4e672000da080013710de048048,
  0x80953500137c8102080008903ba1082be08004e100437c8312ac7ef000c04b3bb0005a17d16c001817d50c00040800bc32a3a2c803603d4e80080031088006ca8e000002e0803a1300114c8024049c8c0012031698003c080032901e9c0800e09dec400882ad68c0032063df00064063af8005409a140001e0801d9f010434800c0d656c00062461200050090ec0006408000c114011880fc0a3800001e0800e0900450c806208017bf26390080e8190a70033ecb84fc003a08000531abbc081942d161800cc08019fd008a80800a134a5400140e44c40090227024001c081bdc004e19d67000060b9c04001208b0e0003008033ad006540802c4dc6d80030158f7801926cdfe400d2080041b00c74080c6081d341000094800a081016b0002a0800c08183a9002478800e,
  0x8000b50fb4b480129304f8001496ae8000a608006f112ff6c805a086d2dd0001808042080025fd34b2c800c8c2f140066080013911ea888072099415300002480a20800025080013307daf1029654fddc0046b9428801fa4e1e14000a050970003208804dd00002c802e080061700621080268acf7400300802a2f000b2c80c60800cb30ac7f8800a080158f0035048024087573100002480320831693000808816c080048b00c0608374071ca8001c0800047137b808012125d2400420845af90000a880420800c89023d0c8026041ab8000c1d24f001ae08005cb05256c82be056e080026507bd400300800f0b01139c8034080027700e0c480c0c21f0c00300825c63000474800208051070003a08042500dec0022038628006606dcd4001202a348002008002a100cbf88042080153702420c801808023c9027cc480c60828d95000068805a349e74001684a42800da,
  0x614ac0014067d3c005e08024f500219080b6237db400160845d5b0001f880aa0354dc00ee0801a2f1694288374082d4bb000a408094409a58028a152abc001608008f90dada8800eb4cd2400a614d690013a0c7354001640000035b1170802008008ef070930802e082a1e5000114800e6eb2f80048062eb8005a2272c4001e080c46f000b98801c0808803014d60806c0801e070a7e68803c118230006c08001cf0122e880a496e870001c08067c1005d48802008097cd0001788024240dd0004608325a900006c810a0df3d0003a087bb3f00006c80ec08dfaf900003481c60807cd500037880780803c1f016d5880aa080075501bdc4820e0803fcd031c088096088152d0000248002019f2800be0382d400e6a12160027008018490207808024080227f0755f88004081c70b000210801a080103923e7a48028242a0c000e0800059080025903c2f100c6532ebc001c,
  0x868bf300002c8034091254300003c805470b36c003c080b2d3000174803c080158300bc948024080018500f12c801808012470027fc80785f9724019e0f36c000900ae2a002ee1faa6c006608ad93b0000a88018080017b907bd8802c080026920d1f0801c0806b050007f880440805a670040d08024082c4d1000058800a080022dc76ca48014082242d00013c8040080092b026fc4800206795800180bb1380006063fec010cb6e7f4003808aa4c044a5daeb000e46880a8000a080011903690c805c065114000a08018d102b33880020dc53400c40802ba5000f3c8096080074b0020d081c40800a4941c34881b008020270051e880360451e400340801393029d9c801e08014e302e158801e212a3c000c080029502a0b4804408001af00cf1c800a08010bb0233e8801208067790003cc809c080046300df8c804e082e64b0000908078147f600002054a3c005808013eb0aa8bc800c,
  0x28e3c042c080028d08008f900627d00a843f56c000c09541ad00000c80320347a80028054ca8005c265690003a0615240012a9ee5800aa08011d147e334801e0801f97003c28802a3b791c002a08051230093e0800a0f1ca400806e4af4001208003130f0118806c0800d3d2c3c5080226568d40008100038f0047cc803c167e34003c07b6740120792cd4012c0887cc000c4f4804006c0800be1067c6c801eae9518004608208d9000114805c08023530562348094081e5570000cc813a08018c70018e882dc46d7b000d8123e00025214e65400240808a5b0014b4800a08008692049008018212df00024081075100052880201cf798000a080327705d5048042050d90000c080cfef0016f8802608000e9089b3c8040080036d00555c806c31b30c012c080ed8b0005dc81ac08002ab245524803c086107900004c8096080018d022660801e,
  0x224c002280610f0000c4ebb18002e199d1c000e0800ffd007960802e10253400720803611000c60806008013570169e080620804de100e5dc80040800017080012537f59d002021484c003606d4c8005208452470001a4800c48327c00240b201400e0371684017e08000d322d0b881f80fee08003c0801ca50771c081620286ec00de080010105874081080721b002d608001150135848032080443b00086080240801ba7002648802808064db000ca8803207ecac000a0800c6102d6908002243734004808015c528592c80588cfc340002080e243000418801278f8ec00600802755015efc802aa732d0001c080452b0063188020080576d00f758801c08007f7792960800e0806a3701838c8060256d9c017404c9b400900800841004ff480060803a130018b080580800095023040802008000df157700807c0836c0b00010881442d7c8000d2080042d0648248240,
  0x26c9d8001c080266500aa40800609dc14001e0ea9a8011c0805b01000f40806408f399700004880d40800f4f0072b080360804681003a24802808004e1b177948042080305b000ff0801e0cc27c002c1bb72c00b208005f3054cd8801a0802da9003044803cb38afc00f00803c710130ac813008025810011c48206080101f01e6e080402584200014080051700867880f4027e1000a401db5802580549b802c403d31000164a934c00142ae6a4000a02a94800601f24c800420800e5d0059f480541514c4003c0217d400060803bf500394880061bf7ec001403749c000c0804f8500034c822e36a510016cd30488004a0cd1ec006408007e103558c80c2080ceed0007e8804808007bb0029f8803c0601f0002e0800371014d0c800c0800c6d00192c803c08115f1000abc801208001070846c0812e0803b3901704482680213e4016a,
  0xa4c1c0014bd6b3c00be7433a000147fcfb80048bd4688001609586f300000c800608003050088b0801408016a90026a88042086e1c000a01d670007e0803445000e4c81920801d1b0043b0815008000ef37be7086420800407013c2c802aa1aaf8002a08313c900006c800801b0f4008a230960001e19e2cc001680c8f800080800b29009c6880a8080a35100018880100801d9f061d58802c0804ec102a820802a08035d5000eec8018d17994005ea9f32000380801a2d002870806408017f5001d288014041c0000360b38ac00240800a7b5c72448046080259d011340801e0d31c40086080218502ab68800c08004cd0033e08064080092f008868806c0db3c000020b0914005e080021d0c3900801e0807217000414800e6e5b08003601c39c01feaca840006606abec04060905e8000608008db002364800e080238f0391408024,
  0x80003d2669b08066082b549000aac807e72a808015608004c1004a8480a87dffb400f408492b300014482c0147644003608016d3007438803a49587c001805b40400180803ae100e0dc80480801a7d0053ac802608314db0000e880e2274adc00120b34000020080036d007040807c127cc8002a087300100003c801e0803217029568800808083d5000268801e0809e1700d4cc808e23e830009808000e50800259065ce1001003df80007e7643340054080010120b6448056240190005a05133401783470c4021e0802e0700107080460996bb500002481c4080144500c8e484020886351000118802808003a166db188048080036d00b5c8803008001512e4a78804a0806c83000484802e0800ac11f77788012080a6c100054c801e084af570001088086080232901612c80280314c4007408002cf027794806a0800679003ff080680801c2d000940800c08001910a7008803404ecc000780802b55003a508006,
  0x80429d004730810665685c00fea69828008e0800607178eb480780805761007bfc80260817cb30001108006080675b000e2c8006706048003a0800ed500372c80ce6b7428008a0f20a403700800419021c9c800808006b900c83c805a08014d50041f0801e080597b0002bc80341738d40002080041b0355788022081fddb0007d480060800065080009d0bdca9004e123c24000c082e59d0005c4801e877ab80050080020b1b3d1880b408019150acd2081f808020110ae910811207779c00b601d5a000d805ed300094082ace5000138802a080cc4100378c800c08007ed0944f4803e0800fa70277a08004085abf30000a8804a0800cf1001f1c80c4074f6400b416f4ac013202c37000120801ac906a08c81dc0801c4500c22c80060b6c680006080028d01408c803c046a8c0070080e74900077480de08042b500166880d808281e1000078803003dff8002005dea800223219840152,
  0x80458f003b28802c08004b1a37f808030080084100cb20800c0d2ae8000c0800a9951dbd080223dd88c007811904c01760a585005c408006fd004bf8800421e04000120801d8907e7d48048054d5c002a08005cf0f12788036080018d0ef7e4800e08007cd01fcf0802e0830553000984800203abb0000c692b88003a081cd9900012c8044080059f2a514481423e4108018e2070a4003408001df1ecabc8002024d90001e080119b1ab31c80580b22b4000e0990580042080094f30e92c8090081ee53000a0c801c8bad84000623acc0004208000353ce2d480e6021cd00010170610012c085bde3000168801e08180670001a4821e641c0000a008029750267c082a00802629008280801208001bb0ae6fc801a15b5b80018084e84b000038800c254620001e044294000404ab44000e059f80001c05539800aa0800c7704e3048192,
  0x800aa9014190801e08366f7000294804808004fd03101480260800f0b056798817a0800e750659a4861808026ef0027f48150081d00f00089c801c10c464000608d8949000030805408000531ce61880061ed6bc00060812ef50001b0801428dc08002e08002e308e314804e1ce69000480800d3f004380806e080860901421c802208002570afda0801a0802a890011e480400805527007e6c80360800b8d073bc0802a28e45c005a080bcff000e88802a19b3cc00260805f330022d8803a01e3540066b51328003008000c70800481037969003808001cd526b688004100005335b080801a447c8c0022298ff8000631920c001e0800a9f7c1c4080747ccd38002843d7a8002a0800b230ff624802a080094f004c20803c08004550fdc08802608f6ae700001c803a057a08000e31093c004011823c00fe080314b04b2f0805808136f100096080aa082282900079481f2080056501b8988016092672500003c8012,
  0xa8264000208000df05c1b0803c5e538800640330f00014080ea8900158880240832ca50002e080100800329008880802c08005cf040e88800c37bd10002803a5c0001409760db00002880b20804997023214807208006d30175508060044d300068080011508001f3023441000c0aa31f30000088018064cd800d20800a81314a7c8010080088303198c817605adb8011209e1fc01641281ec053208001250141488038080018d08001d300fe490010080014b042a688026030a6400160800713027330802608114d3004504802a0800f4d0d79b08018cf58600046ba74f400061054c8002603b17c001e0823153000380801e08002dd4cb1dc80360800a613816f8800a4840440074080ae670025f4804208001bb080032b055da9004c0806cfd0003c0805408066730231a88044087cf73000070800a063174005c04ea9c005a4cc2d0000a1000067080009d024e7d003608001df08004eb00d771006033ea900060,
  0x807cd80024038e8000140648f800702aa0f8004803ec2800320824d6d0009148034030324004a07eb98000c0803c6505e150804e486f4c001608006ad074b0880f20804d9501004c808421bc6c036416cdf4029c110b0c0028080032900e1b4805c04f6ac00ee0800a8102bcc880080226e8002809766800321e487c0046080224b006eb881260802a1d02fd6c80a80859ca500003c805c04285c004c0539ac001e08000e90b8e60800c0804c0d023c58801208001fd0117b48002762aa0002a15b00c0060101d94009008338cf00007c80a22dca280042d90b340040db9a1402520802669050700801e081e31d0002c48002089440002a136e44001c08001a3080042700882d0072083730001808d74a900006085c00c86e0005a02c4d40028080156502ec5c800208045ad0023488168054688003a,
  0x800c5f00535c800a1073b8000e0815c950000ac802e08052090023a080440e523800240800f5900e2f080060921bc005a088ec0f000050822605e70400a45f842c006c08e30c0012080120d19f3c0800a07731c003e57d1b000240804b43000e0882a00985a8046c29535001320772ec000c4827cc000c08018d91ab4dc803208008a566a2f8803062e0580054080159b031cf080042f470800421b174c00120802285000ba081140881887000048800e2ed5b4001e0ff3a0000660409c00360a11df900000880100807a6500e7d8800e087fd53000074807808047ed0004b4801e850940004e088efab000064808e0801fa5040758802a02c814000e081673f0000b8807208043cf000bb482080204fc03c60244380162080a03f0012e480986d142c001e07c568001808046010010e880646b92b0000608742510001d4804e,
  0x8177350009f080200bc570005a080748d00a24480520806d2b01b07880122ee4ec008a0802d4d001140804a1d845c03ae272ff0023a082bd401e0080147108d14c8144081ef6b00031c801e0801e2501415880100805917000918803c081b3fb0014408042163cbc000e09c82000120807d1b003d6c804e080110b007ee0803a05d8ac000209f5380030442a4800100801391067158805457da4000241d01a8003008012792daea880660809cfd006dbc8018081b34000c8399c4001e373278003e08006d304b96480a0083010700023480c0b61024057c080073700284481ce041a78008c080074b0037a080120455d4002a08084050019288022080359b0433a48008091ad8d00001c803405255400080800ce50094b4802873589400440800fe90062fc8028080091d05d084802c08023ef001e4c806c0bb69f90000048016080184d013338802c08004091b37c0802a,
  0x80014b019108806c0811603002620800a1b46bc001e080018527669080300801eef0021f0806602c844001202370000060800557165f0c803c0805b3d0033b48006080139f024bd080260800bb962833c82fa4a245001ce0800a97001ad48412080099b0ad490802408263d7000708800e104824001008003c70aa58c804a0e0f4800220805fa1014b5c801e08041bf0013988072080006d032274804e0802aeb0009d8802c01bb0000400803cd1000480805a134784007a3a9a0800520da76c00066e87e8000e10c684000a0800a3900b0e880140804429000350811405b8f800640b26200074151f2801d402aa70001e94fbd4001e139df800100965505000018801e081adeb0000e480980217dc001c33878400a2080002b080006b0f6091000c088b0750000d88062066274004008035ef0028ec804208004250447f0800e01d0bc000a08016bd1076408018,
  0x813ccd0002c48006080b40b00031880182fca7800bc3a1420002808022b7031bf0803008f4f1b0000308006827d0c0008029714005808002a10d320c81bc13bf9c002408002b301ded4830e080207d00cc2880125c4eb40078080011908002810231a500ac0805cbd0084fc805c0620ec00064d10e800540801f9d004db0807e0859c21000154805208062530034b0803c2828e800740231d00022080257300f2dc813e05e470000c0813c15000108802008006cdba49e8806408017091521f0800e0800fa101be44800c02e61c007c032b8c01d008000f1080031d029d4501d80800097080021d047d9d0012040b90005008004c13fb8908024085f7890001e8804643c88400ea08008054ad348809612270c00140210dc007008009a30effc4804a08015c1001a6081fe48edf4026a085740d000070806c0cf4b800040b853000300800eb100d47080080800aab12ef8080220823edb00045c8062,
  0x80364d01c65c82e24f732802880801e2b0017e8805c9fa550001e080b5ed004a0c801008003df026f94806e0800a85040fb88130084ac801b6080098504c98c8048095cbf9000024805008047e10230d480160dac10009e0c41240006b6943800660812db700035c8030309fc4002e07f9200026dbab94003cdae16c00420802ff5056408809c080c71b000b60801808000890a33d0803c0804e4f0032f880180fb438004e0ec84c0018080a1530063a4804604a910020403a63801203c4728002008019330041c88414080028110150080ae8b0c8400340801537002814802a080246b01252880420803a4b02f034801e080022302356880600800611004728801a08092d5007d3c8052354ff0005a08030ef0004a48042080156508f0588002080098fafbf2c802a81e500003c04692803cc082455100053080a0022cb0001801c380001a074f0c001c,
  0x25fc70001808013ff0191c080040800a49003f78800c238860003001f5c0001e080049301b09c80b008032990015d48024a5aff40012080e4170001a8815008001e70b3de8827001c19800a06ad95800060803cf1001f148002080ae800580801aab0b4d388024080027755d2b0805a080e1d1000bac80080800dcd018d4c80a0445344001e0394500024084367300004880d205ad7400c2080691701c24080640801ee30dbd988006080457f0006848050080732b0009f4811e5f03d0015e1afccc01e64d0d28014a37c9cc00ca0809743006060803c08007ed01a9888008080002f08000b306cc29006ca2ce800010080e4e90004e08030080002b0eb200802608006a10103c4808408014cb0016cc80a60800509012720803e08000fb014014c046a7aaf800620808411000ddc800640509800100802a5f009d0880180800b6500b71880620203ec0012081a10006c080023b1989c8802e,
  0x80253d063160800a08032170573fc8084140184000e0800a210017a8800c40457000340800dd3024498801408004ff007780801c0802e190008e880840800527015b40806208127fd000d3480182472340030080013300d2ac80120800409031718806474d600002c0801cf300c29880e4080033502b46086780802bfd03869080de0805f35007ae4819c10000c50151ec80244b13a400600800c831c8e94801e07ffc8008608760e500013c8006a17aa000060894a400406108540060080296f0007bc8018b5eeac0024ba44c400186e4624001208001e7037a88803804d34800540801f9905653080420478dc02b80551ec01c0080041b012fb4808a0a4268003008004ff0980888158205358006408003b90044d0831808004cd08fe20800e0813f40028093b7db00000c807e144a0800323902fc001c08005ab015e4c803e08327050005208028064ad00050,
  0x58cbc0104080e219001b4c8028081a8570000cc81ac408b54001c080013700c594804a8b1338000a08030fb01518c800e0852681000068805a0801ee30010b4817208000650bbf208174080f503000618837802a4f800ea30a4340026373318000c080151f032030808a080363703217c8076080017b012990805a08063c100a41c810a080ff71000cb8801e08017cb1673cc80400589a4003808086870010e48042087648d0000288034048330007e508794003e08055ed005528805230ad4c001a9c34600036083a2e30002b4802e08fa78000c08012971f2c00804a0bc8357000004805a08025cf0e2738806a01b3b4012e080032b007b0881aa6ece34012408387404b2a3f438003a08024af00fc6c8012080013d080022d00fed1002016f3f000900e9c30001c08030d700d93880060811261000ef4806808152a500338c80a60c61500018080e507002400804e75597c0002,
  0x80405d005a0c810e1266c004e2080166d0a142c80404cc644000608019cf129630805413ed38000612246c00120837421000048803e033b54001c08091bb0029c4800808030a300e614800a15edc0000c08016a901813880120806b230003fc802c028184001c66b52c00200a43b4004c0800ffb006d748020028d3c002e22ae8000020801b4f00157c808e01e06000f80800fad002350808201faf4002608e0f930000208018024070001c0800dab2b9f0880c06373680038080026b017398800492dfc0005c0cf088025208018c701b614831008d78e1000084808a0801de1001b30805c57f838013c0800b47001b0080d8260730003202a644004008009c7a0c8fc800212b6c800de21c6dc003c08023c50ff8cc800a08004a9006ba0803e0820db500023c8004095b2c00020804c5501b418803a0803979000e1c80180800b0314c7b48048,
  0x43eba000861ba9fc000a080165500e28080661c8a2c008408008e9046434800c08003b3009924803cd49484006e25a240017a087ef5f000034801e0802875085af0806408005d10131e8806c0805999018510806e022eac001808005771b7cac8024a06ff400d218945800040807a9b000ab080240809e0b0028c8802a0800d1f00458480600825b7d0001ec80ae0772c801ca0800199080062b018c0500040800827006dd4808c51a15401980bcef40030100006504991c805ed4206800b0081c439000118801c4a05e0005a09b743300000c810a23382802c2046adc0012080524b00a350801e0801df905bb3c8006080108501129880060e478c001208083d70004c8800c24d1a0004429b9e800b89a9758003208008bf1221bc819c030c8400260810363000c408058249690003e0803ba5013744803a1c3c20002c50bad80114080009d13f6a08022,
  0x8018a7000b34800e0e1070001e2a859c00c60800427d955f880700802fc30050b8815c356f100002141e240006080170901262080340605b800263696ac00780806b870002cc80280d1d3c00aa0d697800060809073003574802408003d7136d0c80160801867000c788050081039f000158802ab5b94400120800065427900803a675d2c0044084f645000214808402876c02440ff8ac03000801885002acc8024020ba4017a08000650800a13026149005c04eb80001008006bb0268e0800e080015d080017b012b5d003a0c55b000020f01ac000604b1400018d9ed3000421c2c44004e08161000780800883231080802a080267b00a47480365a2d4000120855d0f00029c8012080075103ba88800a080011501be7c806e049a98002208008230197ac803820ea2c0048273874004c08008dd0c44f480aaad3d6804020800ceb0057ec82da,
  0x652778008218522c002a4ff9b0002620b264004e4c238800180800d8700d8c8807005920800560802f270012d4803608024190a17e0806408000974ae8a8807e080040f01d2a4800e080493d00068080780ca310001e01d734003c159164003a08023dd00d51882e41e1ba0004e114c5c00700806ebd000264805c4ae3c40130080051500fef48092022438004603a6bc0036090870028a0811fa50009ac81060804393006bd0800e08022ed008b84804c08a36cf00003c80140804ea1013de480aec47ed8001c080bc33000c60801e0800c9500ce348006a01ad800060807e550029dc802c02844400820e70300114080391d0014e88008088948900006881c01579f8019e080128f019d1c8056081e2bd0005f0821408002690d168882be080d06f00114c805608011634252c0800407180800080801565002638804c080102b001bf080b093e2f00022,
  0x4c9f800bc0839847000050816c08002cf080062b0055990080119c380028080191b00418880ec37fab0008e0804c1b03942c8296a9bd88001275c5ec00180804ce1007bdc80180800a9700fe6c807004d814009e080612d00077881d208041b701e6e4801807c854003608001399054d8803c080939700603080086a90000028080335b001b30804a02d6940256030e70008c0f3628002a080040700802c803a0802cad000ed0800c0800925060078801808006f70f4668808c080018d012a30802e08006c504d39480860d6fa800240800b8d00928080b40802c81002f6880880828309000bb8815c08055a900c6908158080133700232080a29f4e2c00400806745018ffc803e1711a00004080139f008ad8821c0803745045ea081f21dee3c003e01ea4001300800d3d59e56080360804aed002fc480200800f291f135c801c0801e3d00176480020b2bb4f000008804e022a8c000c0800cf700196c807e,
  0x53328400160806dc3001da080060fd2fc005c0803bc303cf8c800a08349e10000788030081045d000408800c080181d0d2c30801e0f6dec005a08028f7000960803e2d12a40012213040003c08089db0011a880de083b62700011c801e080118300c1f0800a081289b0002f4806c080033700d50c80c808032ed0031c480dc05c904006c081ac0b000d2c81100801c09055064809a080005908000b505577102c05be0100066081e5bf00010480040805dfd00d8fc804e92ee00000802b250005808014a100204080205e970000be0804cf100675c802a08007eb4f3f5080f20eb5a401980c017c018608191b90008f0807ea90144000c0801639014a8c804e0800d5501582080220ee35c00421a347800b0080b8af000358805808050e301ad1880e4080314b00ec40806c0800fa702a3d8809008010a300256880308b24c800de27cef400aa0948e8001c0b72a000c2080154311c354803a,
  0xc1b450003e088cb39000044801e2cb0b800400806a930061c8812808016090950a8804208017bf001d74812a6f09900360080051b099030818808000a79e18e082440948780006020724001208000e908001cf026ec90014088cc0b00004080180800e7d00559080240240e8004804dcd8005808a058f0000488002080008908000b50a7c2500f40edb940012080033700dd288150592128003e01c8f4000a875208000e081b91900073c80128b47b8000c0802bf30b48f080360b24a4000a6ff570000c2efe78000e07af840004055f2c00ae3ca3c8006e080157f03966480d09d928400620420e800640804e9101c590800c08017e10066a8806274f954007008032c9000a14817008001af00d6cc80ba0802e01049c4082880800b57001f1084201e9590007c70f398000808001df0a9e98801c0802e0300291080b60899a400160285a80026,
  0x740a30003207ae3c010c07e684001a08001012b5e008532080f8f90045e4806e3b3ec000a6050f7c000e08009a948e7c880221201440012022a10003208000c10426948048c5382400ba08029bf005a88809601ce4c00be05ce2000860526c40016080116f006f78804e52d3dc0024080069d016d34801e080c133006dc8805608001194d0e3481da0802405001ef8806608a3ec7000064800a080775900b298803c080150b102750805a0804903049fd4801408005fb01122482f2627db001160803b2d00104c82940264340060105ac40046103f50000cb661d800126ff09c002c174484011e08888d7000060801e236eec001a0801b4f002cf080060800463017e1c8004081b86500009c80300802a65041d6c803c02a47400209e423c00304c296400100803f4104a18480420800a138ff100804e9c5634003e06e068010c,
  0x1bb88003608745030000fc801208001df4d3d48803001e858004a02f614003a08002bd005190800c080025108ac18801a2ddba4009a0800c9100ac5080240807685000e288036080540d00bf94805cc80abc003a080001708004cf29ca31026c043498000a79d9dc00fc082a8390000fc81760806139019400801608001371d0b8c802a08000b308001a5064081002a080260f00150c80360800eb700d8c08032081626b0000bc8048080048100b20c802208c54070000188348056da800a4148eb000480804531031f60801e080033d01ec94800c270dac00102274cc0054080155f0074dc801a080009762fc90806092eb70006408049970015d88080087836d00012881968137a400b67d3cf000760d560c001e080296f006ca880b408001c1080063d009721010408031190698c880845f8f70000a0800469006504803e08009a302708080100821a630007e08054080004f080006d2ac6d900120801d5300d9bc802a0801af3117b408048,
  0x801997009ed48064239a24014a080060701ace8803c3c54600032155cd400cc32b10c008a0811179000c1080e808002f53a74c08062d0315c002e025e6000f0080006b412a40806e0800853001d6c8004080085f25764c801408021e9000764801e08048ef00bb28804e02b64c0102022208006a0802b4f006eac801213d2e0007808003470887d08140063f50004608018550104ac804e4db9f80048080ac39000a08803c0800da3004a40810a1b483400ea08044f901aa888468080004f080016f22eea9005a087ef3500017c8016778e480030080006108000fb0e1259003e1c37b400a20a5f9800223e5614001805f8bc002a2a2f40001e0d07340042083b80005408276ad0006a8801a0800209047af481800801a3500439c81266404a80004080098f67f1d080200803cb5000a3080464d6d24001208002a10ab1e0800601ec3c000c082278f00012c808a,
  0x802da1003d3c8006688b10003608032f901b844802e7d7ac800740800313078800800671ad04003ab09580000210c3540046083630500069080020800e7500304c80480815cc00721a9d58002a03c6f4004e020398002808003a100820880ba21345c001a0424f000b80801feb088da08056080749b001f5480fa52d280015c08006cd002bf8842827fdb801f035e368000e08003970c0104802a080609d000f98802e082f95f0000b480480d5d440024080098504ffd4803ebc1218001c08000e500f9c08014080092500d94880240801d7d01fd90801208243af00009480460631200026080009701bf1c80727a1a100132037c6c00160801d890065a0808a0800c1122ac7c80f80c0f8c010601f59001ca4bc7b400dc781614000e080243d002b288028b224c8000c08002391e5b80805a08026f500df2c80ce09a5b0001e,
  0x803925003ab8800608000e90139ac801c03a7c4002a16eea0001208000290dd9f480ba0801df5001128801e15114c00b408003fd00b6048018080041b006a74801a084834f000080826a970ab400ee0800277052cb081080800125080026b06d2c101b821655003fa0805c470003b4802a080492b005928804a10c04c00100805b870009fc808cd83cd4001e0807ced000e0080040800557090c48804808001cd05a258803ebad10c000608000ef06c820801811e190000a080020959e35c803c0d6fbc0042213de00024dbdb1800d837d59800780801bc5159ac880022a4e04005a05c0000024080099b022688802e0c97bc007208119a500283880ae080110b008e5c81749800dc00b001ea3c024408003130085d4840a0800c91169348803c94bac00004671778002c080023b1350e080700800b9302a780800e0800ffd00163c802e33ca08000608023530037148020,
  0x981e7000440800115089be88004a62ba0000e1adb84002a0800eed00b950804e598f6400600813649002e1c800608f125b000028801e1dd4cc000c080018d102a94801e08039fb0006e880a8080675b007a08805a23b41401e0276c940516080169300c518815c6f39700022b318040030194e4400fc07a22c00126ff7b00014080dc7500012880300800b9b0552f880120818dcf0003bc80181c1974002e0815f9b00031880480bfb0800860801bd1000cdc801008000ad131dfc80302ae73c003e1df240004e0800cf100d51c80060806ebd01bd8880220800a9f00f87c802a0b928003202dadc000a00800bcb804300813a2e10fc01a2117bb8031403e2600040080affd001ce0805016c400002ed1084400360802a1303244880140815043000470808ab116040066082f9e90000b0800602b1240030081893d00281c8006,
  0x8000c13d04f080280e51a0003c0801115070d28802aa00824000c080142f0119dc8102081018100163880ec0803701001a6080dc08004cd02c568831a080626500157480c042d39c020208001f30a4550806e08014a107f82c807c0855f6100027c803208006071f94f8800a08014cb00849c801e0801229001188801a03b2fc007c81f0fc0006118bf000d80804dc90306c0806e0c518c0058404334000c0801727009da48024080028356b65c806e05ec18001cbf4e40005006bae0007e083bc8900021480765d23b80014dcb37000820cd32c00b40806a3d005b8c806ed0fcb8006441fe8003200800a810023c0810c08000ad0fbfb88072090ffc03f00822fe100066c8006081692b0004688066086e0f900003c80082e98bc000a09bda800680801181002ee880120800a39093b5c80460aea380086086476f00007c8022130638002a08000a3024504802a,
  0x1bec4004a0804b2500270880422a4f3c001c080319900b94c80080800c410a738c80220813811001d58808c0802f270054a0841e08018d7000f9c80fe08006cd4d1a8880100800c910c0a38802a0800bfb4950fc80260801d89016f78802a0801fe700251c800a080035b497dc0802a0805e49001d7c803e08002ef004f9083420801e2f069434806a6bfef8015c17eaa000bc08014e30078c88016080074b002d848048080260b004224800e0834dfb0000d080240959c8000a0806ae101506c809008070750127a4804a164f00000608627bb00005c809a08008691efe40807e080101f0cc35480a2080163d03048082b408003f1006e1880780257a8033c081ed8d0011308054080021d00ba5880460802d430005ac804410ce64000c0bfda41000004800a0804dd701a9b88024083923b000780800e0830c9700009480364c710800160b31b400840803e770007d4801a78de5000f6083e5ed00007480780801931002c0c80220801393400e308020,
  0x8488770000d482e20699680378b49998001602efbc00600defcc0068080732100288480be05958000120d7c94000e0407c000400800823001bc0801e1ad4740036080bfdd0003d880200801ca503d89880280801025127338801208154fd00017480385c02fc001808001b700fe0c801e080095fd805f8801c08003977c5ab0811a9dd5d4001ea471e0000209ac0c000a01fb18005629ba44005408ad9c0064080018d3d81a4803c082d66700020480181be27400840254f4001208021d7002f8880fc0800b5d02f76084ec080a603000168804a0894ccf000034808a08003fd01f0608034080bbdb003fa882f4080008b01df1080500800679007030801208003a90701a480060803be3025b408022082dabd00008480b41c52ac0002b00810001e08adf4001812b78c0006081342d001658801e08009ad001f04802a0829c9f000088801008002ab5094188006,
  0x1f7f8c01960803a03035ac082a6080275308c28c812202c6b00016080094d01f464800e6b3ea80064080074f011460806c08082070032b8808a08000c708000e302bc1500260800971001aa880ae3674a40016080281f02fa60803810000250800043162011007c0832255000108808c42d1e000060804717000ba4801e0f57580004080010701a5b080360814ffb00270c80ba622b30032608031d500076c802a0542b0043e0612440034080061f01f3ec800e0801fb503f350807c0802a250013088074108f7000220801357004c14805407ac94003e3e4e68001008004931ae668803608000490613bc80120844035000048806002a708002c06ad00000a080103915072c80b00802849003ae48042325eb8006a08010af0e112c80a802c7b400aaa08fd000520800cb5003ffc8012102fa8001e080032b01224c803608580bd00006080bc080443b00eb7880ca080655f01bcb48050080161b1ca8ac8084,
  0x1b31800072080609d005f1c80020807d8f00930880221d1e94005408014b10017c480660800269136e60803c0801ecb063c18801808004493f69a8801a0800e9b00170c806408003d720e89c802a7a7af800060804f2d005dcc812e10bf80005808035a10006f0800ca636c8001e0d4bd400084c84cc001008021f500584480149f9a1c00a80f5b34009408009a900675c81440802e1f00516c811c03f4cc025e03427003303d9e1000b833cc60006c17d6d80020097d68003a0bfcdc00080d834c001608f945b000018803208016d905a3a480280800e6b007af4802a21d830003008137e10009f0801e08012d1320c648062081c8430007308070080001f69549080e4027858005a08056f300ce7c8026066b3800280f5058003803647800a85f15c800c0080020b00b28880469847a4001a6af56800162506bc0110,
  0x86278b00002c8078080509f00037c80460803c6b0144f0801e025ee4005a085a56500030080061bdf440092080149f1d3750810cab2b6800329bfa740118080001785614c8032084094f0001c0842a080e7d70040448038088e525000034805408059b30003ec80040814f5d000774801408002390d85448064080002b40c47c80440800923006b6c8016076c980024081480f0002a0801e081f4ed0006b480660800223075288803004366800b61f0cac000c4cdc8c000a0800a851d84a08026461e3c003a0800b8900af20802c08098e300b9a8824c0b8f10005a0800151080043f016f1d022808017bf004714809408001198a2b2c800c20c61c0012080038f076bd88026084aad10000748004a6ef54000c6ea204000608002b3009150800c081c1390000d8800c07356000720b6304015e0800293082c00820a2df42401f27dfc4800188d8ab800120800fd90054c480580804a810077948042,
  0x772cd4005422f5cc00c66acff8011603936406e423c36c00ae186bf80016034224004e03aef00006080015d08003590360b50032439a600018dd75b000480800be10013608034080059327d818801a2d766400046326dc004e3791a0005c0802e97000908801008005cb0251288054080e2430008a0803c0801ac909dcc8803c08057230102908012080006b0d3eb4803008448c002a081e6610019c88020160e28002a081861f00032c811e08156d70026e8803201fd24000c0800ddb026b6c80a80800abd05099c85a40802b310038c4815e378938001208035170018ac805a1be960000a09c491b00000c802a084c3390003d880060800b9302ad8c802a0801999001f9880080a8fe8001808199030000b8803c0ceda0002e080017f00fc6c806c080016100aecc80780800f1704e8648188080cf7d001324803408006ad02121c800608001af00eb38802a08001010816b4805c,
  0x8091130001d0807809387fd000020802e081f5110002048122080009d08000adc1f901011a762604023208006df008ad88002081165f00140c80281e620400380e9d0400160800713010788823608007cd4aa08c800a453d38001a3a4bdc00420800b65026840803c0804159000ed88058081ebe90000a880140da3f0001808e44310000408070080031300642080441acc38001c080007f0234608026082a8fb0003f4819010000350fa92c846e08000b3080017513add9015008002a11c77d88042080075100e3648026081895b000ef880482d2c180036087c6fd00003480342c066400140800167066a94804e0801cb5002cc0802408001c91f01c8806008fcbcb0000288004080064d12a710801a080010d7e9ba48022085bd230002e88024080197901b7b080180810bb300234080383141b0001205b2bc001e625cd0000c3a77f800360803acd00353c80be77ed100140080202d00107080460820f5700008480080804fff00790c801c,
  0x801a511b1368802608163f9002bb4812408600a700012c80300bcde4003c08032d1014b8c803c2fddbc025a0802d3b000be0810c09e538005607bbcc0022080268300c2b880384c0ca800a608013df000bf480e0080424303d904804c08e256b00003c800808052c30024d48070080758b00927c802a080118d0ab3c080c64bcb34013e0bbc68000c3000003cf2e2080e08871200030253d80003c080297500add8803c0207500006080056500e74c817e0804459037848805c080049300a3f0802a080445100048480b2102ee80050080763d014b78808208000490800071166e85018808bd97100001c80c47d382c003c2d9bdc023003576400302103c40022161be000200813967000da080040886eff000048805a75e3640020080083301e76c806685ba48004e08010b1285dfc807c0510e401e07b3c6c02760293e80012080079f00216c80060803e3300a308802c,
  0x27c8c4007808058ff0003fc800c02a384001e08000e329d52880a81df8f8000e1fd11c00cc01c6e407840a2a37700000c816a0817207000248800a080ad6500381c8018886eb400060824bfb000198801e08039bf00fc8480300610ec0030080015100dfd480180801a6900f48c80142f48cc000601be18002202142c000e08012cd209f988004082773f0004508066080acbd0001d480b037ede40028080055102171480120250500014364b5800040411000038080059f144bb0802a0800cf70e4764803c080330700913c80660fc1d802643f6f5000c408001f73b887880320801faf002044808a08047c30004f0820a08013ed340ea48036058e50005e163134001e31bf48000e08009ef007f7c80ac28269c0012080042d0035a08008081ba510002308018100006b613a60807e080480100053c80e80800cc70038ac816a04b7c0002e08002095964248096,
  0x80642b004110801e0295740030031af4007883c49c00120804a8f019320801808232bd000cf0803008014bd0113d080027b3d1c000608002d7072c408030074a2000641bdb780074083d9e70002b0801c083c655000108808c2dcb6000282d47d000260801bd900e7048090080a9d90025cc80420812be300032080220802ba901056c8056082252b0005f08082080044f5ec554800812e5b400f07b86fc04aa0802f450632d8837210bd4c002226f640001e080158300312c805a08c1a47000030807e072f0c0096152f5800120825b0100006c803e080006b08004d5068639002e08001bb08003f503780d00302830a4000608310df0006c080784a2e3000080800e6b289dc08028080606b0005d0800252da44003c080060d0dbff4803c0e64bc00100801c4b03be5c8002080224f015c28804c08011ef0368408020080004308001192a6201002a08002d71ccb8c803c14179c002a0779e0006a,
  0x80092b032b10802e09f0b4002a0800053119d60804a08096ef00290c800408002ef1471ec80980813f990005b48054080db250010248058782994000c9bc8a400060a39080018080010f302478803608001bb0abeac809608027e3003630805c1776b8001e03d9dc003604abd000460acbae300000c82e27c692000d4493a08038e08010f1018e9480ec0a067c000ccd96fc006423cd840038089dc400100800d8d00f204808a0801c8b1bf3c080a8080023b00d8908054028518009205da34001214fa80001633ec94000e08002950f63288018058948007073ce18000c0800c2f1aa210801e80991c006c08007c925605c801e080103f0099c08002633ca4003c080074500386c802414ee0400520893e71000078801e0f639c003e08056f30016608024af5c38003c2d7fa006ba14c83c01f208016eb2aef38813c,
  0xbfa64800f85cfd58005a0800d7900956c8328080c6910004ec803c081efcb0006cc802622af800240bb5a00010006cc00008a0823a430000848078080092b1b1344801408002e739ceec800a0231c00042a6e984005408004a302fdfc800208784ff00019080041b061800180801e2b00d78880c20800335011c6c8012080029300857080d0080062b028d10800e0802a6b01cd14803008041b704829c802a635e40000a0800b8d0227948080647f6c009608004d502c600810e08036f7004484817a03aa90008e06714c01343e38b4055e10691000340813153000798802c0529d0001008033c102b77080440e1e08001608000df080016f022b6d0024088be400e4080295d0008948048080006103564c803608080e700201080062e622400d40e2e34007e0cb920002408bad4300009880220809a9d00428480780808ecf0026dc801a084c979000170800408004cf00d938802c,
  0x8000c536c39c819e391410002c0800c07006f8881441ba610005a12236c029205f89801980211c8001408004e100a1c0801608004bd005244800808001610800409021965003c08025f900834480420def680012080025708002ef0180a5002a080628d0003508040081093d0016b0802c08001f708002e30089d9002808004ff008a1882000971780004206e20003c08006d39f0cd8805a080085900bcdc824008007579e7ef480120802bfd0981f0800608006f112e694805006ff1c0042083301f0001608012080011902699c80060d15900046798a2c00200819f150001cc811808005cf002814807a080c2ff0002c08120080154100730082146724c8003008007bb058278805c08164a10019c0808408009a90ed5c8807804124800880821fc100007882be1af67c00920801105003d2880247514900040081f7c900033080602619f000920a715c0034222f0c00480800511087204800e0801ad70078f88010,
  0x800293008b14803c0801c731339ec8008046294000a3e61d800842945d0002a0801acf002bbc8012080d7db004de880081be1080030082e0ed0000f88072435c340028080ad5f000d44803c20b02c0012080068500e808800e1bf95c000608040430142d08004080039708004c1006af9000e08098c300067480220804eaf0043c8803c0800d13556cb0802413b198002c0808ab300d1f0803c21e7b8003408171310001b0807821e8e0035c2213c800e40808baf0012a080a0081a33b0001208204080074f141318801802629800500805281012218803c099e900006044b9400a23efbc0001e080107900175c80ae137a28000608016150d9cc4803a0805cc30002888078046098005a080275f000684800c0808e510005648090083da2900005480140800aed06635c80f60846175000118802a1f736c00100800c2f02ea1c8056267cc800640317d000a447fc38017e,
  0x191f64002c080058101da34804670164000740832d010000f882200805197000f18800607449c003612b76000543efd1800146f37d0004c08019c702a85880600acb78002c025e20001e098c840106186ac800c60d953c00b60ef56002ce080030100690c8122080d8cd001f00800c08111df00057880181a5828010c65e560004411eb08012a08026f501d2ec81320800a3962aea080360afa4c007e04af280090080029305cbc88038087ebc300003880a008a13990000188014080a26b00530080460800493023cf480080800be9298154806a08000fb0353d0802c0802329000cb880244b1ab000480b19e000160a7dd2900000c800c1aa1a40032081eef90001d8804e08000530416248028080032b0273cc803e080028d20269081ae13506c00da5b94c00276080692f001bac80de04cd6801860800f0702318c841420135c00b8,
  0x69ff0043808000b308003cb07a581002c3be1c800460816e2b0017f4801a76bb78005a72c5a400160421c80006271be4004802a42c004e086edaf00015080a40215a800120800b110f47cc801e0900873000028801208073bd0028548018089153500010c809608003137a9a28835e35178c008c1a821c002e08023030540d8803208009c70020e4801c0806ebf01fd1c808c1705f4002a0807091004b50805265eca400ec061d0c00d2088cd004000800b2316e4b0804e81c39c00140b83940018082ede900082c8004080ce930062dc804a1daa4000121104040016096bd0003008003130078f0803c080005908000ad43d119005433a230004439a498040e08390f100008c802a08007db04809880580800bfb013a88806c081f0bb000150802008044bf015c70804008051a1001170806e0801e2f0042c480040c7af4000c080762d00173480540cde8400b4,
  0x80351d0022b08032081176700010480660a7ba0008a1383640016865f200020abd8a00076080017b00cb94806c0802f290502bc802004f32400165d9ed000b00a86b00030080024b00b8f080700d9170002c68dbd800600884c800ac0801c8d00eee0821005424000e40802acd03961884b6080259d00642c801e0344700024d3e0780008085378000c0fdde0003a08032c905c964802402dffc00620800551aab960806008038050038208010080005902958080120237b4002a0801529005478807e541adc000e03a8500054549b7800840844e8d00014080540802681007fb8800419d31000382b6960001808016ed00e3b082c2080019109ee2c804a0800bc300ebb8800c085b37500014080720802c3900aa24800a0f05e800440800989587a40804c14bf38005c3498100048105520013c0805e1300055880fc,
  0x89e8010000a080360807d030003c4813c0802c8702108480f20817ea900026880280804819001e48800c080051100beb080d8080006b98cc40828208007b500231c800caddc6c0078070d7c0008080007f0375d48048080005308001f70a5c8d000a080040f03cc00806e08037750045148090080051500388c8060081198d00045481780800f4336da94823a216ba0003c08000c508003d70592690014710fc0005e03e3f4005a0359700014a28f48004e083e240030080033d3a96ac80ae1a7e5000280800a7b011100802608056170002d4801e78df780016080e717003d14803208001bb05537880304e1478004e080063d99e56c802a0a5248004c080037709360080503875e0019236fde40070080036d0072e480020723380054081be110012d08004080007101ff9881640797e004d40804f7b000f8880d808048b90011a8800a08001d3035214801237c4d00018084a50900006080240ee3080084,
  0x80bde3001750802e453624000c080089b002c4c804a08022a3000e08802208010030018e4800e080078d05cc0881180d741800080803b890118288016020c6400aadbfc88000a01c1940062080312d046910800408007f700dd288006080775d0009248012084edc100004880f20adbc4007008094090068ac80c60801c810019c88108022bd8047a2c6334002c0804f8100104c801808013bb119104800a08ae6f700001880866d98c400ba1ef608009a0807b010059ac808008007eb001fcc8046a8ef58001808021b300b9e8807205ea94001a2f59c00018080034701b5b08060080f155000110813c08002812c71f880e00824971000388801cb696a00008080259f07391080ae08004190b4b3c8028083029f000084801a7ffa3000180803e5701424080ba080c4d3001cfc82d0080152900431c807808000fb0273448048c82754002e802530003808028bb0081a080401411200020,
  0x806f8300cd88802401cfc0000c0276680010082fc5d0000a8800c08018d9000ff08030083794f00009080020609140022081c001000558801203d1c400ce0805989001b88801e0a6dbc002a6fd94800c6080069d00925c802a0b2a98002a0221a4003405682c041056f2b402b60800043079b9080b648704c001208000490800059031541004808004490084d0804e080a7e300049480220a245000422044ec003209147800161fe21c001208013eb003d38805408000ad080038f0ac4d100080800b2d00afa08028083bc110004b0800805f18000161edc8c00fe077c7800602c12f8004608006c5185b8c805a0811c0f000528802608e0cfb00001c802208004a902ffb88020080738500fe18803c0800d3d4d707080283e1cc0002c080146f020b78805a0801afb1b3b8483a80801609000d1c82400c93c400cc08001a301276c81d408017e9001e7c801c01ad24003e,
  0x800119312688801819eae80006b3cb7c000a0807d4d000228801a08023dd00094c800c0800137022e2c802408037c9016ffc804208001a300aa808004a2f40800360804aef0162e4805a029c280006080676f015f24801e0804d9501ad90812e080391d000f64804e26ee9801f6bca264022a080008336b00880b40803551011890802e08015410084e4848808002cf00f604804699dab80012171954001809583b900000c8056080035b49ee08800a5ec044003208002d7054d0080549ada38006405b5f0000c09bba0b00001880180818e7d0001f8803670a19c000611577000380944e0001e08005d112955480120804c9301de00805808002e30d9cb0811c0802d610115b880060811e2b0037dc80ee080020b4d3e50805016a59002680800779a191c0822e0800679618624804408074b700d64c803c080a187007954822008009498871cc82160be908001808013431d58d8801a0801a3501d0148006,
  0x4835dc00360cfca8005477bfe000421ccf440074a9cc0c00a80800ce55460ac802408042610087ec8024534ea4001c080052f029e4480240800ec300414c801e294b280018081006f000a3880840801e170934e0805a03cb04043209355d7000018803802d208035408000950b453080840801115005368804c0800679332d90801208013d5016a4c80ba100006d04e4688050101108002e080b28100021c804e02cb20000c08001df1a67d880980800565003608802e081f43500018c8018144dd40038031444000a080af7f007548800e080538301057480300800e8f0039bc801208000670795588024081a70d0000e0811808004b1d6359080ae0a16c401c8080023b08103c8132082d6650005a080de0800e7d03693c8078080e54b000b6482be1c5fd803620800f07026a5c800c080dc390003f480420800a6708ead88024403910004e098c5a700001c800c080802300cbe4801c49d22c003e,
  0x8003c70678d080a608020c3008b2c80e00804bbb00fdc480fa3020d0026405dd68001808029c3000558800808000951d98588030080175d0416188034746dc000a808011ab00b8b085c0054af000ba083e2a30005bc800608037ab001870800408012230434e8801eaeff84007a080229d0219f880400800e27004f088014080307d001cd080ae085830300005c804003abe40002022c100022081b7c700015c801401aa5c005408010870010ac8016080580f0060f0803c0804f2d001278809c08028bd073140805c0618f800120800883094cdc81d808169c048e0801541000dd882220977cc002408000df0bdfc4800a08016450037c880180867f97000228800ec289b4003c080416b005bc4800664f0e8004c08095f9005eb0801208000a30480548056272bc0009a38b94400500da51c006608005db02eae0805ebef11c001e4fc1b80086080033506d084802a08003fd37c238800a,
  0x8006550f62b080be096068d00002480362f51280002057e54001208011270027e080240805dc7001168801045b9880044080982f0010f0800a08002f90a7334800208021e5007d7880b208001d30131f4801a020380001804991000accbd97800500800641011558802a0802333020c1480061f61c8006a075b7c00141bf99400a8041f6c00be083ad390002108030a5c21000440b4e9800c034dbb8003604806400ee02a7800042b2377c03b00833bb100022c82fe01b9600032080a6cf0005d48016080186705feb080c0196f50005602672c00460800c4100136880020800ae57c5e5c805408003fb01b0f4805e0802a65015e70802a080006b080051502466d000203eea8007e0459ec00100800fd114679c804e59dba0001208e239f00003c803c0800097437844800e080c92f0002c880460800ed1001764803c08003df1805f480380800a7f004a9c8012,
  0x801e49000cd0800c080485500b4888034081ef1f000e70804208007b50a6c5c80f21c9a3800ac0801b3103fe10807208871f100008480240800fd3044e2c802c080024b1be50c8024088739100005c80040811db50014ac802a08001610c163881340800305009220870008006b90961e0800e08552f50000c480360837a21000098800408009050695d080121fc944007ac71b88004808031910041988010080a373000e8880120803199005274803886a32c004e08000d30153c8802a03e96c00764e11e800060809e870003e48038021bcc004e08001014b1c00800a080030100ab3c801245cc4800ae04065c002608027d1002f6081024cd72c000a08001b109ce28800c08007cd931290801e08018d7091f44812203ae10001208008410585ac80760837fdf00012080660803cc7009d448012080ad0500309080540800aed023b98808a080002506edfc83900800a13010974800c05f93400680330dc0034928f74040a,
  0x50f28002c0801c2d04fee0802408016f7017ea8800c0800d01316940801e080097714a92c80d2c02aa001066acac400120549f0001a08064c1011f3c80360815f000880928800038050530001008007090dc410802c080128f02711880120800a210988cc80ba08517bd000100807201d02c000601b4100036083d78d00004480600800161011c0c81143a0cf400a8080512500c19c8076080a7d7001680842810807000100800acf002490802c6a91380018152438000c080003b17c7d0805208086a5000414801a221ff8000603dcc40010083f1d90005dc80181c0b0c003c19764c0014080136900a8dc807e080013d080a20812c08005091784c880a80801f0d000da880b405b3f001ae318edc02485de6ec002e22d538002408002ab13f5008008080061f37ff10801001c770003c08011d7009318803808002b3007e288096082a4fd00055c8006,
  0x800a1f3dbd5080140820659000208807808010b10200a8804650e524003e0db430001003e7f00042048dec001808003a106bed4806e03128000780801d690010d0801e6b4de40016080006b080010f1eccd900a445c920002403db08004e080e449001db480641530e404380d69a4003208ec41d00002080dc08060ad022c0880664b8a84005a0800029080007f108679001e080100301db8c80500806227018fc4806608000e308001070107810010080040701b2a0802a080094f00e9ac802a0800d69001ea8804ed4f454001e0801529079fe080d40815695000e788084195fd0001e0b23ac003c4918f4008a0918247000038800caf86700064080026b01ea38808c0863089000070807c08013bb29c14882f4080050900aad0800e080079f05b93480600813e370004dc802e925c98032408011ef0027f080d2874b2400060802683001c2080300801795047d0080020803a03004b64804e080032b4979e08034,
  0x106b6c019a08002656645e88138167eb8006008000bf547b5881080800b234c14288438080010fd0754880180800035080033d134dc9006408084cd0005108024080007f0762488072531c84004840356c002608005ab00c088802e080015b0778a480188b78bc00022f84d8001c0ffcc0000c0806c97014898801204e9b4002a0800013080013d0cb071001e0800aab01926c800c08001f704ad54801e080009d037c20801a0aab6c0006133a60000a074484003c0800191c457ec80180800e2f0f66fc80667df2f800200806085000c9880ca04e6fc005408008bf2052b4801e0804261000360802a0b3ed4000c08001e7018714806e0800f4d00f92881ae0804b650229ec809622ec30027e0a6b1c0208081bc7700012c80a4080020900fea480120adb3ff000008800c0800bcf04cac08090080089f0caea0802808003130086d0804808018130477c0800882727000460d7ebc0020185f9c000a,
  0x21fffc0014cc967400fa026958004e088c8e5000084802409cbac003849c2940012080269b05da1080663c139c00cc085ccc04fe0800455306c5083e408163990010e880220800af1004adc801a080637f0099508016115a1c0048a1f73c00120800049031470805a0ad55c00181a22fc003c0803a6305c85c8060080a1e3000834801217e3b00006080a7b10006248006dd1dc8008c7baa20001e0800b470d9684800a0800bdd0013b0800cbcf268000808002231c2c08801c0914da5000030805a0842d370000e4802c026314013611d6780254080009758f4b0806608004094da9a480042e18ec00360801c4f001a10804808021f51002c0804e0802345001254804a0923300016080076d00b7cc801e0803749015678802c06c4f0000a0817f4b00081c8020080023300736481ae03b2e000180800f53005e50807e0801565001644806c08071cb0039fc8018,
  0x28c4400862213f0003c084481500003880c4080045d174d5080140801795000d48821c115670037208009c7001e4c834e01cab0009a4636140026031ab00016080015b00c66c802408499af000144800c08022730040ec8020081b1210005e4802e0392e800062d642c00269221900094080008304fd58802a08002a1077ff480840800599003a8c80a8ca674c001273f2a800261506f4002a080016f1653c88004059490004a08248f5000a54808441882c003c0837c6d00017c802a27fa18015a06f90c05f408002ef08005810107dd00485f2dc4005608042550050f0801279441c00540815d31001a9c80783aab1c0024080023900e1ac80060805ed9000400801e2b2b5c004c02e11c00080800925248ee4802208003f500dba880422484cc00b00800b9b002b248010080214f012d2c80200801ff300217c802401ee8c002a081032b003868800a,
  0x60ce4001e054468004408064c90069d0806008042970010308006080151f15d88c801c0825c91000bc48132a0c3f8030c0800b8d01eed08176080159105da6c801c02e194001e07b57001da08007e105a5c4807e060ae0011023eb4000121329640058917cac0050080a45700be4c800c08030b9000ba48016080997d0035888056080332b001244801e0808641000fe0805e080113900ec1c803c1197e4001a4ccad8000608d7b4008208035990310c88006080036d23913c82e20bde2801be110194038a20901800ac080013309c3f08026081112b000c4480300800a5700a214801e970148001e4b12bc002e0800e7517ebf08006085b0cd00003c803c0800a3d306d44800c081e12100078c800cae4ddc00720d6a280014082326d0013f0800408013d9058f38802003b9f800280808ee7009f1880080817e4f0000b880f6080038f6fc11c809a08152ff00073880c6,
  0x804a23002a1880f208d359700001480040800bcf09ec1c801808038d50028d480cc08001f3473e2c807e08004ff584dd8800c08001f7080067f010771003c080033d7001e8800e0802a6b003e5c801011970c008408001b700f7d48008955114004608003df66c588800208033730042dc80780ce0e401141453dc0016080010d4040708134b6f2e800e24894a4001a056770019e11458c00760800481007ae8800229b39c013c087072d0001a482f08254b400dc0800b29aa0f34802608093ef0012e88004080013318930080300807a9f0008a0800c08080a50006d88054b31de00020080009502fda08004081d5db0003a8806c08000c502a540807e0800277008cc4805408003730eb0a4804408015cd2a2dbc8022080c3b500045080e64e87140120025964004c08003b969abfc80240800bb70aa2d480a810000e903063c805a1049a0005a080285b003a7480260757600078080044302a2b0805a0801ab90097f48004,
  0x80434f000f18801e033e4c00360801d9506675080de080e6f30005ac8006084b679000168802608004eb0113848136080029304cd7080323c1c3c002e42d9b000500280300018725c00000a087d6e1000024802404deec001208003b303d08080a8080005936baf0814002b6100406abaa7c02d2023e0000060901863000044800a0ab960000c08015912adfc88020911bd8004808011811e7d08806a099174000c08043eb0040bc804428738c001c0800ffb0612b4805a111468001a081123f0022ac802e25ce480084080006b0a7100802a38e1ac001e08007c302f130806e0800ef900c77c801e0800da300680880780813f2b00201880602b8f68014408ac0f900002081180800dab03465082a6084f78d0001d48032080136d0464c082f40803bd7000bc880241a431000f00800f0700683080100800259102ed080500819ec5000af08004529698007e0800925210da4808a,
  0x568458003210002e3031b94801e081b3dd000628802a2e4b7c0028024b9400720801c09002c70803809a2e00076093fc6900000c80666c7758003202d44c00400a53c1f00000c859609fe88300000883343c3c90000608232e700102c8008081f90d000134803cc1f1a400220806e7701a718809608050ef001c4480c00862ba50000cc801a080008312180880280800167029838803208097a500409c801605ac4800f00800101054a0880080802921000c58803c081411f000230801e08000598045e48036080031318c7888022080d721000804801a0803c1f005590806a080b8c7000dd4800c081451f00018c802008033b90007fc80540f639404441ad0ec005e089b1ad00001884c4080023b0592f0802e02b6ec00081fa4f4001e03f12800726f4afc0048080326b000fec80100800e270357b48002020930003c04cb3800100bb60800bad4981400240803139049d048012,
  0x8000df07eb50806a0800a7b337344805a080020b07d718805a0801ee303bf64817c0800ffd002f5c8048080040f01e6f4801e86dc10001622b114000608001d30f3b2880561e5644007608002e7004fe0812e080008308005db0466fd0460ac611c00360803517011a18803e080075700795480041ac2ec001e02284800264f7404003008003ad003fd4800a3596e800aa05c7c400fa080002b1b74708084080b647002f288024080026bcf8f4080fc9c41b800020b943910000048010573aec000c08007dba381bc802013bee40066080098f002780801e080e0d500130480a6143778002001c498006408029e30006f083140b32180052179214010208002e3025da081ca57b0bc007c18606c00ce086b62d0000388046082342b0000fc80ceda7a10003c080003b20b828802e080106901110c802a08623f3000108802a079bcc0072080137b083250801a0801091029da48022,
  0x800dc70114cc807213f3b0005a05ab94004e0fbee0000827c6d0008a0c075cd000004801008029a7012654804a080043f08004b100a6d90006491abc00101a2b9c002a08005951fee58801a35536400348f81940012082022b000af8801e0800f290010ec818c7551cc00a8080021d016704801e08003290384a8802408018c7000ae0801a01fb14001c16cc4400ce080aa810012b881da27844402100800a8501d27c8432732e6001544d64d800260aa50400122b04f8001e0814543000974802869f7bc002a08182330000a880060800409003c548060080078b0879848024080076d4c3efc8020060364000a10008000069a54740024080608500258c8072080005308001e749f6c90018080157f000fa8801e05c694002a0925080012072bc4001a080490d004130800a095aaab00000c80488a10ec00ae085308f00021080560808f230046dc802a,
  0xea6dc00161368300026080085f17230c800a080371b07bb1080620805da30041e48028080260b00e94c80d208008db340938803c080007f08003e50c82e1005aab8e2c0068058024000a082dcf5000768804408000953d2700800408001bbb309288014080401b003350804c06f4c8003c15c0c000de07269c005a2134b0006c080d98b000ac880da8ea254032267f9800374080009d020528809a08111df000a74800208011a1008a2080700a9980001e03d7940006080006d31735880842197b0000c0802b4b015d9880020800509003514801c11b2e4004806548400387b571400223e1948004408059030002b08058080120d000d2080200800c0b002720802a08012d10017a4800608001f309b140804e080277700464c80960607b80048080016f05a7a8837e071bac03660806857002f6081c80d9a30000a080e621005e74803008000c70465fc801a01d2d8006a,
  0x80010f478b1c803c047f8c002e1555f80026052f640024081f6750000bc80a2080058f00415084ce0c637c0012065870044408028bb0de5f8803c11fe9000283af3e0001e080005321852c80c008004c1046284801e080823f001cf88024080089b0198608032ab91b4000a0801ef700b5c8801abcb054001018315c002c26167c005e0805f3500f900806803481000340800f310015a8801208009c7005f34802a20edd0002c08001c1086d6880220806fd3000d8c80a8080d48d005eec8068080018d00925c8072080017b01501080044226280030080031300acf880440541c000820801e8f004a648014080f60d000b1480700801c8d035afc802616f478007808032090024f8838401f1f004a20ac73400060822b1f000960805401f578000edd545c000457642c002a080037171f400801405dad80010080023b03b8f8805a053afc0014,
  0x3b6b80014080125f073450802a08009c706331c8090c60614007808861d30000c48058097dcf500000c807e502c2005724bedf4006a8e846800240823e210002a080e020afa0001e0805147000a84800408000650911dc8006041f1000020800f170183bc808e037c50009e08001f366c40c8070094a12d00000c801447db9c0012081c70b000b18805803dd5800ce0800a99001a9c800a2caa08008a080a0df00c6b4803e0800cb301eff8801808010c92163e880cc03f710012a080028d16c7f48122080118d0a57a882d4080856f00477081f8080013d08002230728a10162094a2e300000c80320c65d80006080092f0586e4802401a1ec005a08020e701df30802e0807bf100198c8012087439b00015080560813843001a14804608014e73249188050156b7800580800be910d56880420813ed3000f0c8068080028d06718c80060801091076da8800408023330fea00804408aea8004608012370063248008,
  0x812ff5000a28803408000a309d860800207bb5c0022080013701e558804a080213501573c8016303918012030dde800f6063b3401b00800b99018aec80bc504db405280802ff500628c8064db2ed40024027b1c003054f0e4002a01e2400008080019900c4f0800614e5040042080006d080022d03212100d8080438b0072b0801808005cb0c64c0806c11e34800300801615089198801c08148f3000c90800e0819b9700106c805808009ad00e7cc805a080010f0800209043e9100ae0800d2b006eac807808001c90d662c80143143e4004e0800bb9020fc0801c08000e9143958804808006df007ea88006035d9c0236080485b001300851408001cf04fcf880780807dbd00334880c60807169002a3c813e037e60009e0800493062fec801801f034002a080cf3b003ce0801e06e24c000a18e970009c0800851002c8880440802f830044b0802a0802add001cfc80960800e8f3132b080040835ae90001f88018,
  0x80007108001190b6dc100240800d036dd50880c6038afc0042581658000608135b300198c807259e51800cc080040f0446a083e4080801d000d688306074fac014005316400340a17fc001408020a115313c80661a771000100802615000b108092080cf5f0025fc801086e3a4000c0375e4001a080016100a58080160b124c002008b04670000c480120841a7f000050803a0251dc005008051f50060c4803402ce5c00320800a612009908036081de87001654801c08009a908bb5480141860340030271834003c0802905003b2480de08001b700d99080a25bd0b400120ff56805080800061031f38806c0805921002a608090080055d00504080f08ce02001d4080035f05ea8880d202e20c000209ce90000c047d9800540c55f0001e40343c000414c214000208009fd5ef688804208014b10048bc800a0a3e30000e0728740006,
  0x9fff00644a3f83800400813b61001578801e0f0f6c006e377d70015a08850ff0000548038721454001e0283f0001ea5a1fc00220802aeb006930800208001b708004a300c3dd003a16a0b80048080326f0038b88002040b1c00428c516000d202b7bc00062f911001320893179000064801e0801d21005b9080408f3370008a4be0f400020dc3d8004c0800ce5098760806870b3b001aa0387340522106408007871b2f8000408000a33846008054077ce80012094b9c000824148c001e080067900a598805e0810e89000ffc801e08003cb026730800606dc5c001e951fd8005c080017504f6f080180800ffb0131c080042a3288003e88205c005802f43c001809f24c900000c806c9ef4e4002a0800727040a7080240318d8003275b9740060141c8c004e081077d0056f88034,
  0x80602f0003908008080089b002bc080040c31980018437928004208039af068c1c804201d100000e080539f0003ec803c08032e90096ac8042080157d0384c88012081d77100025c80fc04db3400e8080094d005acc815c080024109405c800e0434a8006407bae0001e08005997cbb64801a01e1900030080f5c90007908088080009d284b80803204d5cc00061a7610001c08005510f625880e609f4cc00be0818bcb000570800601bd2c043e0800a93719238808c0843bb3000050807001e3300024080006d080009d2c3a49008c0800c310781f080480801ef7004e20801227e6140016dca370004a0809409003f948022673218016e08001d3080074b008ff500920b3e48003008061ff000418801608037a90024cc8002080029521d1c8803c77f0f0000648a91c0046080037700ba788020080d96f001838800c06550000760828c7f00021c81442c9c9400e408005811333ec802a,
  0x803941000eb08016022e24003e080bc8300044880fa966bf4000e0d66b8046607782c02a60ebb60003c0802a6502be7880080803983027718802a080157f005e648030d7378c001c084a21f00009c80681cc51c0006081028f0003b0800c02ebf8000a1668cc003e0800cc700170880be682a4c003e0800fe9014f30801e0800125a0c4248042080094d00f370801e424c1c001612ef8800a8080003d3c43f8804a08593c004208008ef0811a0805a0800b57065dc4803008029bf0024c4800ab85f18003e04b3d4000403b37c001a080008b028780804608000b311a15c803e637a98004e1dda940210080062b01611481ec2b01740012cbf240001e7a6a8c000a080ce510028b080060b40fc00b469870c001e131340006c33cbe801464c3d24029e082b04900012081da1de9a4007e0879300090,
  0x125c700002080425500fd1c801c08096fd007bcc8038080222b02758c80160807d75005208800c1a3160005c08032c906f12880880800af308c5c8801240b06c006e05e3e8000a9d584c00ae08820e500010880144b074000064e7c5400240bf9f13000004809cb7230c0022080006b04a0d08006661df40090082fd490003b4807e2703a8006e080158f099c648004052d1c00d20805213000e40802c05f858007e050324022e02a4f0043e0802a83044b648010160c14005408003a100d59c801e080f02b0007b080c208075d9002204815c0806bbf005104803a371820005a5d6a8c000e8cb7b00030b6b25000125e2bcc001608082fd0023a0801808000c108001370df471008a0801a9300255c800c080025f03f74480562745e80070080010f0184c8805a16a13c0048080f5830004bc80780800c830164c4804a081dd3d0001f080ac7137480014,
  0x8e6c3c004e0e10b0006a08000a70c0b1c8006cdeab000a4080386f0006e8805808046d3024f78802408004071302308018080106918ffc08014084b781000338801636d5840012084768000806ae2800361bc1cc0006042f40004e080326f0091f4811e0801ead0019f880600804679001d88800cb328f000241000035645dc8806023389802483b1ff8028e0a8a3c043009d761f00000c8032063db80064080422f000e70804a080074f0d79a4800a1232b80018149478000208006ad0035cc801c027a8c001e08142b5001f80800205f3a4001cd5368400020800089080010f044bc1005a08057130003ec802412122c00d00292bc003c0a77b4000e021590002ea9ac1c0048363b34000839e36c0022d8393000480802d4900054080920be0dc000c952f34001c1074e400c208055b7028b28879c,
  0x4c195400040800829170e748036cff7c80038286538006a082a6ef00065480a408055ed00bc6c8162080be7f002e88820a08001e70162ec855e0a37d800c601a24c000a249fd800120801d3500936c804e24610800240802ce1002d9080ae50e7c4001a080002908005ab0653c1001008010a531e660803008157670000c0800684951c0030080346d034bcc8024446d540020020d8c00965ef2e000040800fbb029b6880380800233009c68800a077e5c00680e8d9c00280806c8f0115ec80684e277c00a058d39400367bc6d800620800d030c457c800a0800737002b20800810bf10003447317800960419c4002a080090551a1e8801208002ab1bd71c80660800c890d9ab881880806403015a48848c0805f27007c70800a0800bb9007e6c8066080005908000e9072e71000c0801c810e956880660811d770037d480b00802065079ff48016194dc001340807cd5001a188096,
  0x109758002c0822895001370807808000e5080017f022461000415cb58008c08002dd02110080280264f00164a2927802bc0801f910c93f0819e796af4010e08027550006488032084efdd00004c80ae081e671000088802822b7380026080e5370021ac80b409d6ac00840808843008a74800c054134001c03ba84000c080119b003ef48038080042512a5d4802a01c4e000fc0809f53005218808a080bb9700014c80beae0018001e0c93fc000c080075704272c8092b22be0001c080361101417880320385b401e40800af30020ac8006083aea90001b0805c08052430015b8840608097d9007fbc813a03ef38009a0807b1d000b4c803e08006bb042158803002c51800040800257007b608002082fd350004f4808808008f5269c4c801e0802c690062708048080060d10d280810408001c947bdd880a00847ef1000138802a080146f03cf0c801208009550042c0803e9be30c0060081564d0018ec803c,
  0x4c7c0001c080011b0fed78801e080199700590480240800dbd6a488c800e081b395000278800c082a8390007308016080316700213c814a080166f0f3ab0801401bcc80010046ff8001a080135d025fb48036051818000a080012543c4c4800c65f3c4002608051e30101b0802a08002dd03b4d4804808009770160fc802e0800e9526f9708014084e6df000068807208032770007fc80de08082150009e880e408026f50711a0803a0802947005424801408047b100139c80180201a400580800067052c2cc14c30a84c007e0800283014ff08120b9cd7004b0035cb000a20aec7c000a080015d041028803e08034c9011434800ad47f48004e1aa84c0012082351b000498805a13ab2c005a0ae8a00048080016100cb70802a34babc003008ba6bb00003c8084080075100c984800609ea7800500215f8000a1ef7ec0074080021d25bbe4801e0800d8d63a5d080b20800b4700faec8012,
  0x2010340106080187d19c84880260350d40046080006b04fec0809813ddb00034080035f01e1388024080004308000a34ee7610012044d3c0086081610b000130803008004a9383fb08028080003d32640083aa0af19c002408027b30032ec809008000c50e882c800a2b20300050080025f018c50825e01e2ec01fc0822741000e1c80481d69f4003608002c50310e080d241cba4000e5ed860000a08000c10223d4803c085befd00005480140801f9d003524805209153ed000018804e080298300081c80a24b3888001a02d79400940930c6100000c800208009eb7662b8801e049084002a20e528004e080075101195480220804831000978803251ffec013004d78400240803bb704001480140803209000a248024080024b10ebcc80b20817f5f000858834206cb7c004e35a6d803c00800fad1ec288803e02393c009c115cac00724b5b0000fc0802ec10095088024,
  0x86db4900003c80900f1a64003c06c114003855ffdc000a03130800660806251000b64805a02ebd800022a94e400462bc5d8009c08019810198c08266128f3c024005828c0012082d7ab0001d08004c1e618000c1523100006115b0c00540c7dc4001a152228001c084ed4b00003080a2087535b00003c80a40800347348d94806a08001f74364d081b208a6e8300001c80060800a3d2667408052080142100ae0c800208059ff0028d880180201b8006a0809c4001808024170db774802008002b300c29c8016a9ef1800fc080004308005090b430101bc494838009617db04050c080c51d000a648058173f64001a0805c89008c2080181056b0000c0aa578001e034d8c00120413d800040fced0001203771c003e08535d3000290801e0801b6b04ea1c80c608041f90015b880300805453000d18806a22e9b40038,
  0x8090070005d4801c080f89f00074481ee0360a00102080143b003adc806c0800407a1ea3c80d608df06900001880ce0568c4003a08011ef002958809c08003470075f0801e753894002c0802fd10010c480280abfe4005ca73bcc00300570c400c002c77c00de0859acd000068802e5227ec01b008240730001a4833608025190157b0801e08000e5084234800608002653604388018083456d000738819a0802197018014801e155318001c0803b590103b0800e20fce400040800fa300b28c80560e41400010069d20005008018c7010400801e2f7484036a0801c3d0019b08024afe1c8002c08cf0b300007080181cde6000e8a5b130006cb97ee8001a0805083000afc804e08d038007e02189c00180801d4102e844804e0c4ea00058080184300111080480801b310203a0808616384c005a0806fe900572084501f18c00084080586f000a78800a,
  0x800c8300a050806e0808acb005bcc8004080253d01518c800e08027af0019708004170838003096caf8008a082320100024c804a080127905ce608016a6e324001e0856d8b0000a8801e08001a399b06481b201ebc8000c0803cb501810082983c9b7001ca080160f001ec4803a0c0af8000e10642400a608160570023a0813e08020fb00090c81dc02e1540010080023308005db009f25000c080f56b002f7c8012048d50004803654000500762e000ba127e4400de0800101c39d30803a080259d0023ac800208080c9001c4880a0080392f04ff3880080803925000718803426034000260800dfd04c85c801e430928000a1a3784006608007790044e8805010000a304adf8801c08001f76b5500801e4517c40068436f7c008e149e08010408006c5006430827a08000670561b480fc0800a8b0120fc8122080005908001070717a100f48438580012080061f01a22c803e01c0780012,
  0x802f8309e4c08024080050317d978801e760a34008c0801cb517e634803601c3d80028080273500c888803c0804859000c90806c080bdeb002388807e0781bc00ce080018d017800806a080011902bb24802a04b138001a0809f8900b60c8010c9d74c003004308c0014087b0c001e080275500094080760800d0f028adc858408003d1004d2c811e08000d3080010d11bb9100720802ccf0b7b3480c008083a700fda4801401f90c00220456c00014080327b00ca88803408000fb02f2b0802640e134005a081e007000490804808001e7c553a080786a2610003a08013c3000f6c804a08016eb00a198806408213cb0008a0805c054968003c08128bf000470801003c69000a209046c5000054809808086f5000304810e080006108f60080b4080026b02b61887444fec10004e080a98b0091c480460801231006528802a3fdee40036080cef5000678801e080031db09b7480320801b2501f7c880906f8138001c,
  0x80015b0167ec80043d697400120800bfb00af808050080007f14f9e08042080052f00a9e48180080028302ab6c800c0804fbb00326c801e082c06b000068803a0801ec701767c86c854bf2c0010080172724300c809e26b9780010090dc71000048800c0801e2b030ed080122ecf7400140255d4001808016d30278fc8042080f071000c10807008004a363d530801e0800d3f00e0c4813e0c8238002c0608800016086e2e700002480ea0801a2f106680800c08000c1094ae880300801c33018f48803694d37c00300301ec0026080c5ef000470802a01c91c002a26b5c80070036a680026adb3dc001208009855f3548800a2687ac001e04f7b8000808004250a9b3880a208005a700364c80280800a3d19305c800c0c25d4004408000a701a3748072080484700f58086040800107017a18815e03f70c001221e09800062a52e400480805c4b006cd4801c04218c0042,
  0x83e02f0004d8850828a8f800aea9bcfc0020655f4c00100800a390105cc804404dbb4000a080088300b250800e08022e100e1ac805a11faa000240805341000bf8800a03a614000e08347530001a880120e6a8c003408000d30256a480304ccb24005aa9c518000c0f153000745e46980022080021d051c54807805f13c00380803517000434805e67309802c60824583000644800c08036e9004d3c845a08001f38f49f0800c084490b0000788026080658f001c9480a608e1ebd0000608050080474b00c4c0806a080004f88fc5c800c0803ec503291c804807a6940012080c92f001f2080264abfb4003404187400027b849800304dfa38001607134c0008080e1d10008148012a4e688005a0801fb5065c5c80cc0805d5b00088c81ae0d398000780801f490507908012113a2401ca08006850426088028080091d00f168804e15cc240020,
  0x592b4056a0804be900719880b44db570001606396c002403eebc000e0902c000c408003d1c5f4a8800e7f859c00940973ec006212d93001f0080b21f004cb080240800185080033700fca900204c5a7800480802ea5044c38800a08016a90009fc80444a8894001ed96d20001c0804cfd0017e880186ac7580006080080f24947480540800239080085100870d00ae08006f7a776188188081bf29000d4880d2080197902ac4c827a080010729334081dc31440801da49d794007608016ed00112880440804ac30029e0810609cefe500000c8020088c78b00007c80041fb5c400ce392f90002408b49bb000028801608032d1003504801419768c005808016f90670d4800e08b3617000038805a020b04004008730d5000054801e01e0180024080033b0800653004d11000808043a9053a408028024b7000600804fcf011790800c07834800080c684800e808000a70f1c988410,
  0x8003370066bc80fa123360005a41f51400360811923001140802c0801607003f58804617d87c003c0af98c003208002e3187300804208001617cb754813206fba800220812faf0000cc802c33583c00060595f0003a0800a5701785c80e4080002b0d1394803008a75c004a3fa9c000ba0800f31004b4c804264c3a800360800287078f448052086efe300007880784a5c68021e1d188c000a080280d0017888566081a14700039480400800745005f7c80de209a900012cd4c94005408a886900002480b408007eb47f88c802a0800017080085f0c5299001213cca4000c0801c1300096c8024080130d06cc3c802601bba8001808014cb013b08801601d604001871f43c003c90681c00320801e070008b080220800827041a9c80501d3194001c20126400140800283071ffc80be08013370215708026161c5400161dff8800b6ce1e1400c0,
  0x80007f245efc80de195880007eb2078c00fa2ab9d000321c8fa4000a080011508c7a8805a08e47c004408086ef003ac480960802395000770800a08021e5001fec803204c538000c080034700dca0801232e814003445cb94006608003a928a448803e0812e870029b48036080157f000ce0807ec4a86c00a00a9af4009001aab4047490d8cc01640800745b7a1148046240468000e1f49bc0028027b04002c59d44c014208001c94c8f0080185339d0009808003b3012ca0800408022e1001d28800e0806917001a8c803c080fb7d00064c80d608001c10d2a0880c6080075545d044809099a13400440804031000fa4801208001a3015400801c38311800500829d41000188800a03f45c007e08004e101ad78803801c4a80012080546d01d5fc8054080009d0d0ae4800c0808b0d0001ac803c0800eb95077fc81ae02efb002180957400276,
  0x17e0000010088c96900012080081f8230004c29c8f80020080483d026278803008a73e7000098803c082a91f000160800a0803b5f00a344800c0edfe4001202d3900002080106902257480181938d400580800175137994805a0801afb12ceb8812c14d4e000080801021058ed0802208007c3404d6c801808226f100098480b64debd0003c084ad470002f8801c08000350afd4082fc3b03c80058080007108001cf0cf919001e07a97c005c080836500169c809c061334024a086ea4d00010883bc10eaa0000a0802af100704480482a9e7c0002080023b41e838802e08000e502ad8c800c08011d100f024801a249a10002408043e100306880420805c0b008df4803601af38002808002234d73d880240800d1f0021c0803e08003fb00b51c80d0080006508001b702f10d010266a7a00254081c62d00065882560a29b7f00000c8020080fc43000a9c800608116170002808022a1e0bc002c080d8ad000bb48054,
  0xaf87000180801d5d00196080760d761c002a0811a73000f6080500802987001e4080781055f000400802a8300903080ce080048100331480760800b5d16d358806c10e0f0002abc619c004205ef6800ec06c7c005a60800ef9558a84803a08010e700318080547dc7a800120801a2f05db4c80187ef63c00c60802285001758801a10e824000a0800e9b045ed080060813bbf000d2c8038080457f00382c80dc54969c005008001610316dc8004080080f10eedc80301682f4003c12e34c00120809d310003488014080ee63000b90804e08000fb50f1dc800a080011589f700805c0279e8000a080056536bc94802a0db5a000063e856c000c080c77500029480780803091001a04804a01b638007208004c70bc57c82145ac59400360814b87000240816e083a6a900012c80bc4e1d0c002e08041f9048c30835c075b68022c08003352cd300802a044db40056,
  0x687980006080040f97bdcc800c054efc00360826e730001288028188b6800560942655000014804e7a3e00006008032b30010c0809a0802f29005afc8140106e1c0066080010708003a1032b410016080569b0236ac803c082a755000144800808043c700035c801c0801c4f0185f480240f5db4000608000650800067149881004a0338fc0060080438d00ae74801c0800283369c6c801a080189d0749c0808237eaa400860948a23000010818027edb006ae080ac8b000c74800c080055700b2e480040804109009c9c800c0821f470005dc8018080092f21da1c806e0462b0003c0806493011078801e04729400880356c40044d0d704008e2f90b8002c032630001ea42d2c00400800827041cac800c0303cc000808005ab06c97c800a05a858000c080001d08001fd0c15c140480807e29000bd0803ea92fac00180a6fac0040704ae400060bfe3800ba080022d063d5c801a,
  0x804c9300030c80120216300002085dcc006c0800b03103abc808e04ada8000e0801b6b02ad0480c408006d9112164811c69af7c03d20806731000bc8806008070330006c882400b63c9d00000880f008042970266c8801e053d6400288fb134002c080417b04a42c80040214140048084bd6300015c803020d084000608002a10dbdb0801e08df735000024806e081852700015880dc080142f008460800c08007db88cea8806c0281d0003808ef40003656d814000c0800d2b00d8f480160816c490025b080781e6f60004801a2b000060800071074acc801208004c70034e0805438863800481e8bc80078cf7cf80024081143d00069080de080083f002844811a022c80003008006555359e08062080d159000244800468e53c0008c2674c004e08002bd13cdd8802801e708002a04dcac0048080269f04d82c808008004ff04be2c8070080033700786c86b6,
  0x38fe40006028318006008044ad016f18800a08042f1004be4808a104070004208002e355f9a4800ccb2884003c76f6740032085a54d0001b881a8643c08001a09eb9c0036080052f0406a8801082ab6800200842a250001a8801008030ef000cd8800e128524007e36f1d0005208001fd00b9dc800c0800305009fcc800c08006bb0048b481b6109710075010af7000063479ac00081a5c9c001e08008690a5e18802a72dabc00346d2ec4003802e2a4002e080134f0bee30802c08016d901dc98800c0801169008c00803c1d5ee8003a0abd48500000c800c08002a10420cc802c082e61f0001fc80cc12fa1c002e0800259378c30806c080024b3ed018802008036bb000c2880060800e5701cdcc801e0800dc7006c70803a08001d3009354802009518c000c0800f592f5b1480160800b2312cf4880a8447828005c0a0030004e04026400d0,
  0x8005cf00c69c80300800a7b271cd48006080040700cd80801a23e0fc007e060a9000a808000611d5000800681f974001c08001df0092c4807e0800c830627c0803c081e2c90002e883440800da30686c081c0080015100fe40806c080944b000f78801230f0b4004a0801d1b000c70804202f70400180802d9d000ae480524d75e8001842d0c800140801b2f000b008024080048b953c9881c8080025701ec088126080a4e1007bdc809a3133f8000e6b4ca4002a5d4948013608781c00060802b13000b40806283c77c0004a0fe54015e8648f8009608000ad017ec483e402a8a400a647dc48000601cc140008081a07d000094801608588f70002d0804a03944c006423e6a4001e02a1f8001e0800647021abc80120800e7100148880ba08014bd05bac4825a118ff00148080003508000b304da010060080017501944080261e2a4c004e0a4128011a,
  0x5df280000608005510370848036054898002a08287c50005ec80241011d4001c01eda4002a080008b035ca0803209f8e4000408010af37c3d4801a080002f286f408096082b853000244806448f06c000201ce38004208072c70058f48072a6d4a0008a358004009a09748802cc09c400003a0813ab7002afc80b639bf2000280800233350d908270092550003808003df005c8080180ee6f003520a33f0900000c800e08006b90c7990802a078c4400303666ec002825b42c001aa3af1800060801f91007bac805209ef5fb0000188032579ecc0052080e2030022e080060801b3b01babc800e0805b7901410880187e3a48005a04bc04003418000131541f4804802058c00440800c95056fcc80fc752fb402f808b224013e0800fb5003b10809e0822a2700082c800a08020330012608038064b5000721141b40010,
  0x8000c108000c70755e1001013c680000e081c9f9000164803008665d10000ac801e0800295009db8801c08209a500069080260c2dd77000004801e08001df00b648807c04e09004ac081f26d000418807008000430ec83880080a1235900000880660800047080009d038285004608012b516afd0808c4721d800180cbbb8000a080028300b13c80080802f7d003074803a04e1b0000804dd8000f601d0a400d808282b3000bcc805e080149900118880140800d79041600802e080654d005f64807808005dbce4564803c083059f000834800c08008adc7071c80563b47580034080001708000495fac3100081e3b000064934bd8000c0832b7f0001e08054049128004e17dbdc003e3871a00064080a243000a3882ca08033b904d3ac8402080009d01e60080120374f4006e080283d000d0080120d9f94001817f60c006a080044f0fd818804e0867607000054803c082c3c90001d4823a0800cc710f9b0805401b0780014,
  0x80ab9d0035ac801401c5d401300810dd100027c80aa84be6000880801c330cf030802a05eb8400d216fea800120803ad5064cbc800c0891907000114801e08000b3025e60800208a61b900004c80c408001a5419754802008003ad39193c804221ee1000644a9388000254d364006c08235c700070c80c015c854037e08199cf000490821a2d7b24000c08033cb002e448050086914005a0800e4b002830830022a570007e2a1d6c000a03bf40002a08008f9007c74801e08049e50163508062080116900202c80400801f0d0048cc8012080038b00e358800801ca380036163a540010176094000e080a28900ed7080340801d3502dfa8802c1a249000820800313030684819e0800427056370833238638c0030080119b38dd3c80100800c8901ee7c80540fe46c0528898efc007208007eb00a2f0801a0801c3d052a2c801008032f3000fe480068ea6700068,
  0x800dff00aa5880e408021350090608066080007f080052f06384d001e0818a4900010880a80813a2d000168801204ae44000e080061f002fd8803a080574d024c8480e6089b4801ba1aa4ec006202f5d0001e0850b6f00008c802a40d180001008053ab008fa0803c0800925949d88803c080067f110a908078081f2f500048083860b005400ac08005290e1c54800c3ae03c00b4086fdeb00009c80860588d00178088d58f00006080fe3b76dc0022080118101dca08008716290003a048564000e08022a3005a408024b6aad8002e080823f0013a48056080181d01c750800a6fd3bc003c0800bcb00198c80080806ae100f394804208f64df000010801208b4bc00c4080000d080006762cae50048080568d000c6c80120aa6d0006e08bc3b100007c814208001af080052700f0f10002080028d01b50c80660801b31001940816608096a9007b9c8122080032922ae30814867aca0009808015c5196f10819808002950321408082,
  0x80009d04536c806c100000d59f4e4801e05dd20000e55a28400280803c0100762c80140924340058082b37500012c803030a4dc000e3650e0003a081037f00155480fc05054400060398e800242fffa0003008010c101c2c0802a0800557072a448006100000b97ad60802c082d94100026880880d25280512a29fdc00160800517029a18800c01c5f0000602c3f40002080033701108080160800821005ed480b4080101f004374807816a8d401a4098afc01040800373287ee480580800455d9a5bc8032a19ed80048080026b009fe88028022ff800300800e95061f088018080d7bd002d48801a0800b931c1ac480c6049678007208009e302917c80120c116000120c4ea2f00000481fe1f9cc0029a080120d00370c801e08009d9aeacd080221030bc00de08001f70cb610801808000bf0343208038080ac6300bbd080a222ac44001608000efae75c0806c,
  0x806f5300068080180559900054080060d006a28802e47363401880800853199de480360800aa90075b0815c080277f04bd588046080004316599c801204ea980008143b28005408053e90015b0815418a1e8003808004e1009bf8803c096de2b000020804008000c733e7608032166f94046852fa4400900304fc005a0ac66050000088040086a7bd0000488002024b6c00120507700016081ebe10008ac801e5683080030080013d03592880c2412ebc00061be3a8005e080009501ddfc801e178320000c1ba2180008083597d0000688016080020b00fef48096d36020003c080060701891880720d0bb401d608038dd00c24880ea390214031e0800209041de8803417b62000b40801e2f03f738804808038ff0037388266080001d11672c815003c22c001e080dd890002008028080186705cc708012084a3bf00006c80140806629017bf4802a0800e9b3c23b0802e,
  0x80107b00f4508036a3c4dc004a081604b000c7080949f382800300801a350033a8801a1e20d400360c6bf80006765b8400040800b8d00186c800208c97c100005080ae080028d560974803008085510007cc806c06ab4400220800d3d39c228808c080697100076082c40802e5b018508813c0800f53010e608194080035b01c8c880d8080079f0033e8809c02d31000c446d688000e9725e4005e8a7590009004179000120802527012084801809671400120f9108000614a8dc00380802717063b2c804208037f3007a088012080102100271c8004084415300008481b015963c022e0801e6d003ff08008080009712cfa0803c228238013008000ef0846a880cc08123fb0006f081e608047a5000e1c80620801b4f09aee080060801b0501fe4c805486ae140012388da8010e080029511f134805808001af1b04d4805a3cf3d8010e08013370226ec800c08002f50af9ec804a,
  0x4a1718024408030b901d28080680238f0002808b642300006080380378b0004602049c002c09898c009c0c5384004c0803d970537b4805c0ba5adb00000482ee080e027000818821a026c640032187270000ab0f52c00125cef08002c08001bb51ad80800c0696c8001808014330019488082ae6b9400188c9ff4002a080009708000bf0270f100f829bfc0008208087a9007eb48066080086999a8f080fe0801e2f000fd4813c080460102b53c80380354bc000a080411500e538800808745b70000388042063f04006a0802363002fd0802c032798001c0800209083a0085ba239adc003608003ad1a9a208052080bd5f001104806e086aa03000160803094334000665ddad40022100b90004a50360c002a08019c7004d188024080016100be0080dc04fe480036080122b04788c800e16d4400016929ab4003c08031090182f48126,
  0x8001fd0800883007525004408104cb000e9c802a0800b1b013888801001de68000c250260002c191cd8008874b1e800f08b7fb8011a0800a3d0017f48056202b38001e0c256ff000004803401d394000e0565d8001c0804a89000540800c087f65b000048802408007d30097e0804e139614000e08009d9415aa8803c08018d700353085640809a1300095881560800eed001afc801c058f2c000cc1851c00320ec7380042080fc010016948168082405b000104803c19d14c005a084fa090002a880640806cb3001a408012460fd4000c08b519b00003c804e2758980024084c619000060804e0807e9d00590480302da4c4021208001f3137e0080580363f0005a173cdc000c01cb9c0066aa0da8003c08009e300234080560305bc0084080246700206c80720803e11035d38800405df60001eb19ef400540800aab025764805a080413f000a388200,
  0x34010002e0e64e40078080013301a0648006a34e08006e0801f39000a84801008119530006cc800c080178d0053648030080ed4100030c8012d1f8200006092274000604d058002046bf38001c08000ad78fff0803c080016f0f98588020080856300686880340800cbb83547083920802947000734818c080ed3d001f9c801808000fb08003fb01027d00420801f99125f80822c080011508004090384790098342068001008001b110d898802c0829807000080801608022750016d4801e1b62b800540800ae5346470803c0800517005ad8805a08048cd000a4480480800527039c9c8014080336b036d6c80163e2e6000600a2720002c02e9a8008208000299e3124800887116c0070080013d0136a48042927870000e0bb46c000a080009703972080620800185032b7c8436304e3001c20800829004b0c813a080013909aaa8802a2703140010080375d0079a48008080016f2f03e4803c080115f0048d48004,
  0x800d21008bcc804004346400480260ac002a080009702e788806c080042d0a1a90800808004cf051f808028d8435000420edd2c008083cc54000a0e74080024080201115e3d080540818e830002e880600800a317963f88036824064031402bf0c001c086db9d000024808c022694001e46e6980060060968000a080033b07d09480ae08089630014888006165114002c08000f1080011b00f6dd00460f7c680066080050900dc8c801e080e1830005a0803208005b3004aec80183723940004080139d00564c80140ef1040028038c640068080006d914e4c8042563fa8009008005570034d8865a054be400462e366801da0931f9f00000c80240800bfb003ef48006084f21700009080141bf65800a8025858006608004eb00a72c805a0802ba3000aa88046d68c5400060800b5705b2c0802608053db00426480100928b4500000c8038086314500026c802a,
  0x80207d051e94821209ba88019808047a5012838810241e31c001e8743a8000a12adf4003ca3c71c00140803eff00076c802207c8c000800802c4100c1408088080205100bb50802c080121d00dfd88046057ad400da17a6880066080064900787480be080058f003bd080620806d730005b4806413ee1c04140c3d14011c086a8c005e08001010c4488815607a8d400380801dc511fbfc808a0800083080072702e209004008000c708002a1013009000808004fd10b3c8800408000e5080020902dde1000e0805d65010f348070080017f0bc55c804e1bc018006808028bb02b16881ea29f79c00a20801ce1006d20803808003b3bd7f9080300800fad00e530800a0800581011ed48038080702700077c80ba0806f1f0025a884c20800095080013d17aa4d020a8b2b800036080bbdb0093d48024083271f000064800408064ab00333c8060293d6c00624e0f40002208184670005ac800605bbf00056a7c6cc003c,
  0x81f205001634800cbb2034004608000ef0ca020803c59011800320b1b2c0276068f980040295398061a5487ec0048080a8c1001394802a0800281040180801208082450003f4800a0800c250098e8809285774c0042080050b23c4a080280802f41010a708012080955f00027c800815519400640801af30ae9fc8080080e68d001aec800a08006cd00a440800c0800b47328cc8803c0800a7f5dbf108012130404005a0801c131f39f88006080128f1ff1f4800802113c002a08029e90137f881aa080092fa8a994800a080007f053700802024e2c000460908f0d000024802a09f120002c60fc080060047db800780803c970247a8804688e26401d6080bfa100aa20822c0802b31005f288080080017f194a28808808011fb0158e8801e08003734c431c8056329290001631ff440012080006708001157ff80100660c55d4007e8c164800680824b8d0000b8800a08136790007748084,
  0x57418000408067310006008024080010d0316c88014a19050000c0b0de800a20808a23006044805a08646d3000080817a080321d01531c829a0800d21059b888070020058000207656400ee0b443800bc31d1e0012408003d10c7a888008080047f00459880be0801de100735c82e4080fc7900113c8046125dd8001e08074b100054c801855716c00080a25127000014801608002ab1966b080020803be100073c8006d09e400004048a68007808018fd042438805a1e2a0c002408011631f03748020216d9c00c40be16402720801c090094a08238080021d08002bd0603f100f8262dc0001205f18c048c0a100c005801ee4c00080272fc001022e90c00060800d8b001428800e08f328f00003480241324dc0022084dcbd000390803c080f8b3000d68807e084336d00003c8008060814009c0809d1500102480100b4294010e080009d08000df029569007a,
  0x92dc4003608003d10053c880d8080722500840880340480f00048066540001e08008150093cc80121d3ca0001204c98c006211d748001008022630038588026090e2c0052d9351800426307a40096dbfee800440800cb501e0d081f0080010114d810801408001e70f125880d8137e78010208208c7000724802a0801a23003160803c0800095133468801212670c0052080004308000c72cb6e10018080061f004b9080240800ae53c53e8804e080112d007fa4803c0800acf09e75480323c3af0016c08001bb00dde88006342624002408015cd02cf1c82fc49eb2c011e0faa70000608003c70061bc800208001cd084400801608a6295000054806c06038402ee0805cbf003ba080d80805585000ab0801e0880201000084800e02ec8800ee100001dd0fa34803608001d301b930801408004cd2cebc88060080728f0012988004080011500cea08056080008304ce14804608018d90025f88050,
  0x5f1928001e08000ad08bb148034080475d00053480120800be1124da08002cac814004808041f3002a7c80600800ab54c124c8004080118109e8448042b30100004e02c10c000208c55250000a0804e490f4c003607545804420808447002bec821e02b8c8009a4a9f6400b0080010701dc44802810ee940044080078b00872c808ec2ba7000624ab1fc00ca0800e590036a8804a60eb9c001eca53f8001e028324002218a788014a0800af10024e4801e080080505c9e88042c315e4001a159ca00006080185502240c80303bdba4001e08008f50045c8801008035a1005e9880180800f6b002ef88074086cf55000100824a080a3b700227481b8080010f07c024801803d5c400407c2e4c005a440c88005008011ef3cbb48827a3d893c01b676dbf800200809cd9001d78803c080006108002d70b822100a0479ca000065d86340020,
  0x800c0b361a20804613235400c80802ab906064c81c203454000460801c2d00156c801e0804e4f0003a8805608062510022248040059f7c002c08066c500074c800c0385cc00047dfcdc0042080003b2580f080020c4bd65000004802e0800175100bf0806608038cf01a2d4814c71a13401140d840c02620807255000720818c166998002c03c6b0007e0808f530050a480d008097a5003774801e08161a50027a88020255598008811bae8004808003b900d0c8803008000b520c1788002029ec4001078035400022d9790000c06c1a800122119fc00ae01e508002e0808f590004ec842652fbf0001e034af400300a9434001408117df00265c802a084654d00027881660821049000294804a0c540801021449c402a403d6a400b008a7da100001c8006ba400000340934380078080006b0284b880380801b73000d288048,
  0x1dc424006208010c1001fd883660808f1500025c814a0800529007268800a080059f0d038c802408208b70016ec8002080062b002d28808208000e50197948032073b4000160687b4000c09440f5000024806cb43f24001208000111ed980806208006234ad6a4809a456b58002a2e482c003c080018d00a9a4800608008cb0121b0805a02cc7c001208000c501d05880021dcf2c001608ecf4d0000188056080005302ffec81ce08000470438a0818407fcc801b81eb8e800b80800b7b002298814c08003a102ce6080a614e704002a0ce4c0000842f3b001080809589006620804201de84002801a3c4001e0296d000186f70e000ce08010510bf554801c08475f700018c800e18eff0002808001c916c6e08008c822b000700805abb001fb08134029ab800700807969003ac8809204313c00e82a2c7c02820800ce30061b0804e08007cd004b3c813a,
  0x8003c7007c3885840801445008ce080b41388a8014208006df15461480c208037a30004308006213d94004e082f9d5000698801008006fb174408801445d9c0000a08242bd000594806608016cf2cb32080800825ef10001a0802a080045d0cdc6c803c08020630703dc8070193e540006676d88001e26dcb400686e00bc003a1b92e8010e080cd3f00012c800c08000c1147dbc8060190614003e029c9802700804b6d002b2881da0801d7b016b64800a29e8f000202b0070000a0812f9b00030c804e080064902cca0802a0801537016ddc806208a208002e,
]

theorem S0 : RSFrame.seg 52999842000000 52999842998104 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014504104501115011540105141414004154504154105045154000111115155150041545405144554104155101145444140505100051510141544515045544110555511104554145515114555014515555515515544144555505104541145545155145555551555155555555555555155555545555555555555555515555145555145555555515555555555555544555155555555155155555545545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999841991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52999842000000 52999843000000 52999842998104 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014504104501115011540105141414004154504154105045154000111115155150041545405144554104155101145444140505100051510141544515045544110555511104554145515114555014515555515515544144555505104541145545155145555551555155555555555555155555545555555555555555515555145555145555555515555555555555544555155555555155155555545545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999842 * 1000000 ≤ n → n < 52999843 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999842000000 52999841991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999842 <= b) (hhi : b < 52999843) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999842 52999843 RSData.cov b hb hlo hhi
