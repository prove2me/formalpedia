-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999854
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:56.99114+00:00
-- url     : https://prove2.me/submissions/70aceb2d-93a0-484c-b925-e553243d6fcc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999854. Every even n in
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
  0x8003c7009b00801e969074001c08006f7005d548014080c4f7002d1c8048082da4300094c80f008235610005b4800c5d068c00100aeb94001e0802bbd00be80804808006650d557080a8c799e000680800cf761fe70802430e9c8002408028c100d04080040800fd1049338805408028bb0013508030080103f002fd080f20e0c5c079c080531d0047f48104080307d001c0c80400a8076300000c800803c5840028a40d54002a080a5dd000a08800603b1b4001e204db00030d0f710002a0589bc004a01d618003a080074b4ac4548020080fe6900012480280936c1f00002480141187cc0040081e2c90005ac8002088afaf000028800c0800fb3003580801c0700f80044080052f002ec080b86cc33000aa02eef400060810c4b003f10802e01e5ac00780d83cc00ae0513780024080017b00b7008054080806500d5d88056082c0ef00010c8054031cfc1606,
  0x80b005000e588018080312d053418802a08021a10c4f2c805c0809d9700025c80060800449013210802e062514001a0800305cbcc8080160801b6b033d5c80120801e8f0377d0800c080132d17dd08807a062d34003a02ea7000302e0d10008a0801625030054806e081a93f00062080607163e0001e02332c001c086ebc009608082fd00db00821c0804cf30144788500082589d000278817e080008b02784c801417e3f4008a084fc750000b08088080082139f4808020056a40001608126590003cc802008003ad3dc4cc80180cbb17f0000048016272a18003208a0b2300008c806c03b8ac001005d23400140801a69000a7c801e11ce28005a080b141000d7c80a6080071f0390a880501c2f28000a89cf4c000e0802a6d005468801c0419d0002403df38005007e6e803b20802f7502ceec82e8080154300260481460895180154081ca5100072080068a6ccc00aa,
  0x80147100f510807e0800b1b03902480200806b9f013bdc801c1bf09c000e9feec0001c4e6858010e080121d00d6ec81760800bc31af50080f0080207d021c2080224314cc068008001a3080045d00884d00a208034d3000ae880420802fa509c4648058080059506876c800e0829d4d000aa8801c0800af3082b9080080808df7003d00800a028374000e51d31000d0080006b0fda70802a02a0cc000613749000240801709017448807e12fad4008a08000e9138048802c080c04700016080b40a5518001008010e7003198800c080420500e880806c080031d04cff880200801c3301dfd880044baf20006033d920003c08008bf011508807208000ad08004a302633500140800ec30e45a480220824dcf0002b8801a02d1fc002e080065b674e68808c08000e9943c7084684c17e003ba08024c503b2dc801c9ac374003c080004f08003ad145a65000808010a30085dc801e08053f50017308022097362f00000c80200235ac000a,
  0x3750000500804cf1015d6080520803067000594800685ee10007401b3b800e40800269041300801e32b0dc002408028bb001d8c803c01d2b400ca0826f510004b0832a080035900c4a483c27a6ac8002864fe78001e30d92c002a0804505007c08805408013d503afb08002080009701994c801208aab97000058802e080141b001ee4802608009a901a3c0800a0804fd900cd2c8026080063d004ba0801c4b50b8001e080003d514bfc807a080004f0800065056609003c0800089038e008048080399502081081382b910000180801f1b0089f08036a9e194013623b3f807e21c8dc40064831bac0030afa04c001438c894003422dea4003c08000a7049c8c80140807faf0001f480160803749000b70802608000a301c78c800c083241700005c803001bcc400180800097b2c26480060835a01000190800a080007f080037302e465001e08010910014a0802608035d5055a24800a08001151fb0008018,
  0x80a079001a588138143b380066080159111d72c8014080ca73005b4c800a08005a7018960802a063ffc0024080151101692c801e080009702a3788014080010708002230cd1e100300aa08000720803b21000614803c1e704c003a01fd100002163874003402867400545bb09c000cd67e14004808002e7cab5648026379628003604156c004c01b68400440821e8d0007c48010081ef1f000324806e737f20011827933000ce82a47403f408077410015fc8260100005327d06c80ee0806fbb003030810a08002e7006c4480244298d40028080b2bd001dc4805408002e30665f4800e0800fad001060803c0800dd3020938800408063430016e0803008000c5a1dd80800808013ff003dd080520801cf3035c64809607206000300800199024840804a08013df001d1480c01d40140036080629f0007c0809601c1a40028123ec400140692d40052084eac3000258803c,
  0x47cec004c2fdbf401160801aa7097210806008031910251f0820808002650643e0818c08040910283988302080020b00a0dc802a0805c1d0092508028337920002608008bf15e014809a0833ab7000060800e080317300674c80be0800bcf002c28800c08004ff05ea1080aeb2ab5c0056084db190001b880540803b11014080803a0809f0500285c801e0800d8d0b811080380802405003fa0801e2bec34005e100001d27c9a880140800b8d03f9408012269e54001e0d282000a20e81a4001c0ef8bc033202f500013c02f6880272471ecc01a2080025700e4608018080148d007a7080200800dcd0e7cb0801e42b84c00240c83d400341804740008537d840046040998003c08060530022b080141a4d48007008000a32c2098812862d418005a0800851010a84802838fe2c006008033cb0109748062038cb0011e08018c1003474805008014b100302c856e,
  0x6acd9c006a04daa8011608005bf080071300310d00722ce6180034080083f0e2830803808019fd09a2e08034080115f06f138803008008c3039cd880140800883016f308066080f743000284801c0802b6d0053ac803e08000710800239027071001612f2ac001808013190133d48254a331ec00220855c6f0000d8803c080bb2d004050814008a370001e886b8c02040801367000e3c802e08001d32c21d081d6080fee90037b4810602f1a801d60826c93000de4800a084a4230003d88002080060d43946c801e08452e9000188806478f8100036085c063000054800208000e90ee8e080d008002ef08006fb00540100e02e8f40017e08166a30003cc80382cbce4013694c0c8002ab7f48c01b82edbac003008002ef080031300727501180800e4b17549480142f533c0004080009703912c801428d2f400e463944c010c094df4006e08034c9000500805e10d3ac00360801b830067f8801a56b7d40078,
  0x80028d04487482580801aa700aca48026080006d89d8c08064080024b00c0a8801808111710030788060085b25b0000788062073a5400180800b11048884813211a07001c20801381278c54800408086cf000b34814a0800ae500a83080144381280064072c600012080017f04716c804408051f501d864800a03c660004a084504f00052480b2080006588e528811086fe1800f60beed40106080038b255f30826c0851d450002a8801e08000e903ab74803c0b25ac002808004490adcdc80448ad294001e036550000c08009c7006d88802208014b706f30c803008000c5080024b037a7d00c0048b0400ba0809085000f00800295471c005208001cd0d24f8803c0800e5700612081aa080094300ef4c8044024cbc007208a3b1d00002080a80800287023e108004080411105a1f88050080467f00c098814e614d5402d20812c13000208800408146e900042080441453d8000605220400700808945000c6c8068,
  0x800d0f22f4b88224080042712f70080340df008001a0821bc30000ac80220804f870020a080248014f80024080285d04a7f080063ffbc400200c36dff000004813c493aac01c808039a7005004805a0801c8d06e688802408000290891c08018080170f0018f0801e08029470054cc805608084650133a88018080033d022318800408005cf08a3f0805a09bdc4b00000c80fe1a77c0001e07083400420836f8b000080802a0803ba7020b0c813008005d103b43c822a0804c150024f880060800d3f29e70c80a008000fb08001510196450030080006102ef748002089c7800941864e0006208025bd00373c81380815fa1002a2c81c80801f99000a8480240802329001bdc802426d25c00222a9a0801028377d4001a080094d00509081bc080125f02d18880b20803a2703c21c8018041e2c00320800b930090e080040801b6b04d6b88054072f90001e26870400020801a230026f08058080009d0bb7408078080141b001350814a,
  0x8001d3080024105511100720540840002080a715004448800a08195e9000834807a080de29006440805a348d6c001e08070190022f0810c080468b02776881e00802a5f0045d88228262ab80048083d93f00010880080e4e48000601fe34002408045af000c74809a0802ce1091380801a0d48f40268083051500047482beb0a600002a08016e100150c80380406b4002208030cb0a01888024080019101a6d080300800f4f002190803e080033d0b0a7c803c07efa4000c36feec001e0803bd7000ab880ba0e6554001608000671146a8800e0802f290259b480060803afd000dc0801e39e0cc001c08009232b09ec804a3c7ad8001e952ea40066088bf3f0000b0803c13833802f42e38d000cc02954800c603304c003a080120d14485880b6081574f000f4480460801d390087c0800c117eb800180800a81255df8802c172ba0003a08052930005dc815215f6980220,
  0x7c48a800060804177003dc48006033b30003a080351d00a05c80a293ca38002004cbb800241284b002d001ba70007808001a51788e08252080801d006f448016080132d060b1080180809d550002a0806e03cebc00641032840066081dba3000e108032080041908005db0038a500041151c4003c08012710021b480540846cc00c2d4fb60003014b7c00004132eb8010208168ef000c848008080394d00166c800a08000ad08000fb0451510080487490017e44d144001e0818445000438802a08001850156cc80080477ac00540802e2d00098c80041903bc02c6081f68010e06edec018a04c18801ca080028708006fb0089450048ccf20c0010023afc005a08003b900d59080203af3900034559488000808009237aa0f8801680238c001e0800ef909ee50803e13409c00f60815d490021e880d20803a2b055e4c808e51a1b8000c,
  0x8b7fd0018608973c004808016250335f480500801ab10021d4805a060d6003ac081dda7000078800e183b3c0036080468100178080520800d870b357480140800eb132ef9c80400dba8c0044081d58100095c80ba3b1da8016e080187d00126481120dc6380128080026903ae9880a60804e05002ae4800c08007c908628c801ed748b8001208006472a3dd480802ca634000a8d84f000ae08322d900066c80ba0800139080033b00e341000607e7a40090053eec000ed79638005a080074b01ca14804e0808f83000d48800a0802f5100065480f8313afc00ba080bd5f000c5084248f7d3800aa0800e3507151c80ae080f04700092880040800ce367965081f20227f4000c0807211017964809c83193c000e08499930001608060098ba5b000020802e0ca7dc0116c356480114080152513d6f0800401d208004808000e308001bb0653290032080203300dfe4800a034920002c,
  0x1d68800980801ddb045a4880e2080002b08001f7103efd005011114c0018dbf6ec061651118801b80801163018fe8801c03dfe0000208007c300e1ac80302d4484005808094690016a4800e0803383000d9080280801c131c27e080620890e400520802185001cf8818c318ea000060803d21002cac800608105bb001608805a080035f080047f004525003001dbd4007404636400a0080305b00360c805001c50400367fe140003608e78c00760801ab9005988802c07a450004e21e234001e0809e27002f1880460800119015354819a08002bd01bd888228040f18022236c11c003008011d104526c8010161f04007e214c380014080f0d90001408084765f8801fe0cad5c017208b2d800082dc96800040800209127a40803047b0200020087d9e1000020805e080085913bc3c800c05afb4002a08008290554e880fc0673800018,
  0x4c89840062080058f00a418802a056d4c01e4081d8910002f4801e0a7310001a12d39c00360800a63009b90804c08036350318a881160831fcf0000ac803608001d34b5c0080c00837b730000808148184530006c0830ce50002588116080215f007c0480100800eed048f9c801208003b30042a8801a0805e85002434809cb563840094080b6a500042c800603a2d80038217ee8002e080078d3bed04802a0803c4f00046880b60801a030084dc805e7131c00018080110b019290800c08027950618a880142ae7d0009a0b28e40042080509f0013c880cc17d30001040800b7b0032f881ec11bca0028e080003d0800107069855008a0e5070014a08035dd002da4817a0800d2b0024b8801601e4bc001208266f9000168800c08014993639008030080024b06d92080260800f5902471c800a08004631cadc08006083951d0004bc80929080300004080004f436ab8803603072c0048080143300120c802a,
  0x27d9cc00a25092e80088080fbb10001088024080020b04908081b2081ad890020fc81ae0809809007ec080200817861000c8081de0800bb98adf4480d4084ef7100008c818a082a34d0005b88134064ea0001cb8e04800080ab128004208221b100046c802801bce40044382bf4003ad3f518001e0802e330a896c8026080055d72ac0080460800773034c8c816202e290009608000c7016764808a08003cb00b130800e0807f3d00040c8012080062f00a6d080846c83a8003c01b97001860807d0300e21c8234084682300030480f62108f00010080012502fa30804e096e8b900000c80e6070d4800100802ee7028ba8809e59cfec033c08090310015a4800a08001010800119010fe100180886f0500003080320c9b947000004801c02abdc008411eca4001e080033700c8d08044080103d3b97e88046092574007814298c003e055b50007609b2a400e6057da80256,
  0x312430001664508400300244bc0014081746b000434802a0ceed800785e898800ba0853c150002bc805211fac0001e08002e30075cc80bc0bb60c002801d4fc00aa508048003c08001af00a55080cc080650b017288800a01a3ac01142a60840152a5f3280006203194005408002330075dc80220803d7b00300083660bba34032a083ac63000120804218be44002a2b82e8004a0821ca30001e48004082599100063c801a240c5800280803cd10003a8803808035e700084880660800071031ec4803c7a76a4002a08010c900e860801e04cf94002e0800665065bf881e04f8198007a03a5ec0066080202702fcf880120812c6b0002fc8060081cba700011c8034080684b0007bc805a080008908002c501f339003208335e10001f4801271e9c00066d397e4000c08016690322ac804c02da5c003208006a3279860809608066e30011d4800c,
  0x81a66b00048c809e08002830085c08022088d59b000024803608001c1033390801e088124d000084802a080098fb91900803008056890006608264080201b0116e8803e7dc53c01ae080625100240083260804d05000c2c823e080008b051eb880120fd5fc003008003d12ee0248006080c3470033a8801a080121d00643c804e08019a9065db880360cd2b0d000004800a12b3280002188984003aabcea0002605396c00a2738010001607e24c007208002330447c08036085ad510000fc800208076f100e450806092509000de392b6c00582fae04007a08029230280d0802808003a1833b2081b6080037113effc80d2080378d01347081b60800577008f4c84980801f49004b6c803004c8b400c84a8d9c0048087a06b000074801208153af000530800a08b5fc007476de940054080094f0af31c801c26d5f40026081a8a5000cb8806608d4ca5000014801610935000388e79800018,
  0x902b8001e084a9050000b480660804ab10081308006059f9400aa0287f000901051f000f608002770382c480f06f99bc00222463c0005c08046b104e308808808002a501a1a880a408004ff0268d0809408042c50255d8808a08009ef063b64803608004811e0b588042078ec40008722174001835fc0c00ac08000b51a054480540804f4900039c800608010fd0b818880240800067080032b059d31000202ecdc001c0d46ac00a404cffc002eca73d0006c1731d8005656cfcc00640811ddd000aec8038080199900f26c803a286620057808027d100f6d0807e080904300106c82ca0803b1b0659e0800c0802cff05d3b8800a08036070006cc80200ff01c005803e10c003e81e878008e02a4ec00560800ffb00fa008018031b10001008002e70447f08026038584006a8e0fb0005609159f30000148022686160000801c670000a,
  0x72d6c0004b4432c00b451c3840032021ce8004003fdc8002c080340100b62080d0080011508003b3013b0100145480f80046142f44000c08006a30357e4802a0800067073f20803007cc80003c0815911000dc8801e0803aa501d79c8042080c4c9000198816ec85f7400564a36c005fe08006230a5054800e03f718002408005a73efa208076080013d04394480120802f6f02625080020800e59180bcc80120859e91000028804e51e7140028081ca210005f48110082296f000b54800a8422680062033d64000c7873dc0094080cf790002c480fc0286a40012095faa30000188038080b8c70072b880061290bc003a1761180036299db4002a080007114d378804a02ea5c00420f2060001204ce4c005208008ad0024d880c20803daf007a3c8024bbd64403a20aaf98001808082810068a8800c08003b90f410080c0080010f013a808094,
  0x8031a9000e3080060800edb06449c80480828849000d548030080051b003124803c080020b00cf44800a0810bd7001ab88062174fec007208008bf9252408010080041905a660800e0a1ad4007e0243e80082187c8c002c5ee5cc006002f984022808041210136dc81ce08043690006808034080cb530047e8806008002390c0be880085657a8000c188170001e375974001ca95fb400361b48f000060824cef000b94802a0a02300044032df800c4081e26f0002a080180801ce1005bb0803e44f1ec00360801159062c0880ba1b32e400fa031ce0011a08005d1165b1c801a080045539650882e60801a4d08792481ac0806e93008e3c803408000d321ba2480300ec5ec00d4080351d00215c808a0381b00132080010d1e38448004851e1400020841f4d0000a080280800f53111930802a0808cdd00039c8014080d3430002a4801208003e50048d080c009044410000108012,
  0x821cd1000104803036b7a40024080e003001a6c80f608012710168c8801c080801d012870800608a4c0f00009c801e0f286800382623e8000a218a54006608027530c982880202f615800220802fed000894802c080b62900347c801e0800a57009f40804c36c8e800d8080014b072048800e080019104562c805a74e978008e0b7ffc00a817f85c005c080002b0b1d64873c0801e4f00147c8026813bc00048632ed0000c1e0f68006c0805e0d00b2408016081ad4300015c800608003d7039dc8807856eed800860806c77008074800601bf80005e083e59700039c80260c3538007608001610800397027f25000808007c90c7c6c806650cf3000a008001f7080025f033271000e080017f15b85480940494640038438a54005a04e0b80006176cfc00282cabf4003c0a5504004204f830004e0800905002d6c8042081e353000930800601d7cc004a,
  0xade35000140800b8d0025a88012080040f08005930074b500340800c7301110c805a0819489001ba8801e3036e4002a01d1d80008080184326fd6880280800a67b6c718803216482400be08003770cae18800c02c1c0003809edd000163163d4004802058c000608003f104306880a20d4a6c0066083d66300046881fe036da40222a00c68008c0be8a001cc0800515103ab88038c4fdf80042080139f0454ac801239b5f0009c20aa88008a0800a21198cf480340805df1023db480960807591002250801a080fadf0001f480700808d85005cc480320345e8012cc1c840003a0813c4300047480320817ffb000118803a080be0900048c8002080082901bfd0804008002690800805006c9100060800065080035b0a6eb5005c0801b5509c86c801216082802f808004935f980882e239137400180804897002d2480a811018400120800407054090802a3ff4bc001817abac0038,
  0x800b9b0ed174843a08025f9000d4080100c79200314056e180048082ad9f0001b8801c080d537000c90803808031c7043dc0801e0251cc00280800049080011908751d00362f0a180066080026b0b69f48054080009d053db4804a12ba400096080368b001394804808075d10007e4802a08005e70d7170802e080838f00d4ac805a0802291006c60801ea70c34009208000c50455c0801c0800acf60d39880320809da900086c804208101f9000160800a0f2f7c00900802905044184804208013bb001398805408104ed0006c0800808000b5167290809a08002e708003fb0141e500560ca5d0041808001d300a5608050080103d046c0080160805347000474802a080611300d380802a081911100090c802408018c71f4c94800c082dd1500033c80140800cb900121c80100807cc001843fb6c002608013070428d881d401fbe0010e08194c3000734822808055fd009ed4802208006b9a3b3f0802c080010f08a2a880a208002571d69ec806408001b706de84801e,
  0x33813c004a080044900cf9881aa081245b0000dc8094080665b001fd482be10002090072608360088484d00006080360800449008bd480180800a97347a3c800c08057a900a05c80062477a000204fd56000f00da5400042107a4c005a081485b000218805a26c1ac00226fa71000a22415fc004a535fa8000c0817b930000a080900803517001480812a08025ab004d04807a9686f801e408014d501daf08014089d8710000e8800c0801a7d00ea1080640800359055938800e0802b9900340480120f582803b203e52c000e0a5b08000a6451d4007a08002ab1d0120819e0500e4002e6aabc801640800481077240804609728400082b84c4006008032b302bfcc8058080042700504c80140800eef00117480d0058aac00c00c19740008071da4001c0840f7f0000548144178164000c0801583081c0c805001bb44003c09998c001c,
  0x252e400020805f090018e08036226c04004c0800713002d8480600800097080017b0219e500a40800bf54dc924800608000e30ac288805a1d554c00300ad50400b8080311903b85c802025df74002408000e9080042503c67d00540822f2500059c800a100002b4bf0c0804a0c4ebc00360800427882ec0801ccd5168006608002dd09edb480840957b55000024808013f4cc00e4080bc4100484486ac6f6b7c002c1f439c001608006a16ed6f080cec9322c002208035e7007d10804a2d3af400287aae3400065c9ac0006834001000287f3da000a408006f102d748802e01b21c003e08001af080044f02e181000a08002b301118480186c2d9c00088100dc000601b920002e02e62c000e08007270079788016084a3c30003fc804ec406e0008c7b3628010808000a30abae8809605bbc4002a0204f8001c0801a69058b00803008004b100c8a0805a,
  0xcd2650009002a250010c13ae9800b64d4f440318111f4401c62a5610024008011f50229508008020c2000126f8c54008edc1ca00024080078b11c47880200823d3d000d488016315c3c009804b484000608016d9004d3080487d6a200034080af09004f6880264c7bb40048080a41d00023c804c082be430006cc80c00801eef0029ac8050086043300005c814211262002d008b33ff0000c080cc081e60d0000d880e6046504016008006d38a29c4802c0801163234514804e08023a704569880605258680016092286f00003c80188189340018080013d00e154804a5d21e8006c08001510183d0803c036ad8002a080894d00e3a4800c1886e4007e16c5b000587c64a0005408004a3003078809c022980000e06487c000670173800c4080020b8d741085b8033960003e080018d00bf54808e081d27b0000a880d2,
  0x803b8100136c8006082d7750000d0804e084541500003483ca080d7a7004980809c03c22800240800dcd00120080242026c80050ae5678000c0800665677300800608a0a4000c08009e30056a4800c0274cc001e1e9cc8001c08008ef00b6d080320ee99400306ae89c00a60808a7700054080380800fa10c5030801c6fd638007a080cf6500015480a20800a75040d608246081d42900074c82080800a57009744801808098a7000354800698a13800240806863003840802a2d25ec048626dae0005a0802d0706822c801409d3101000014801c0805d3d00aa1c802c2aa09c0030080a59d0039bc807c080032b0828548054bb673400140806f6100f9a480ea03eca8000c0800df300dd208004080048b21c0d88006022a04001a950128006cb53340002a085c74300008c806c080014b20dbe480a00800a85034884802008e0617000014803c08320c00700802069010bb48056,
  0x8550e50000788048080017501b5b88014080115918b2608028604a70002a33f384008c2bd4d4001819a92c000a08003e51828208032081ef1300087480360814a13002390803c0800185cb8288802e0a5f4c500000c8066080c547000690805a099cb4000cad6154007e063a68002c08469670001f081a208001c9036bdc815208001b1022438816c54657001a008022a300bf508016b2742400120801e4f0c7d40802a0800097116994802a8a760800380571a8000c4c4f5000f01b9310004804f120008ead36ac00380891b7d000064825c7985940086080011b08003b300e691000a088848f0000e4802ca44cc4004602cdd800d4d894d00046bc4d2c00440832d550000ac803002d4c4000a468228003654990c0060080119b393ec4806828b85c0418080af43002ba4806c0808fe100029480188c79e4004208088ed00825080da,
  0x804bad0002f4803c080ac1b0003248026080480b00046080180adb90000a080a6ab002964808a240dc800b00a62a4d00000880068ca64400280571ec001204fcc8003211cce40064301dac007808005d50049ec807a2286c8000401ec90000e045244004c08045ef011484801e080019113572080c20baac40334a6a06402d80809e5f00600480ee3818e800320816e2b0000a480a008000fb10c02c80740804b1f0291748004138744000c08053ef004e0c806e08006cd0099208012080023910b9ac80060825ef10008b0800408021e9002fe8801a07750c0040141f9c00507195dc003492ae64002c08015911c318c8046080035b009e2880143af2e00028080b23f002430814439b1a8012e080004908002650326a5016c03075c01020800cf10026d0800808000715d3e0080307068a003e828f4d0002c0878ba100003880600806e810007e88070,
  0x8130e1000d2480340814c6f00020480122e85e80066047b5c004e08008f53c4b3080fc07963804880f3c080220080088301d298801e2b9614007808001510365f4806844bbbc001c08012bf0010a4802a08006f1003600808a3d845c000e0800b650f9ad0802215addc005c080f2b9000a64805408002578ff52480545c3e6400c008049550279ac80b8082d08f0008648012a0ddf00008080016108001a505cc610064124878005c104620000c0d9708000a55173c00540837e11000054801e080086905355080660801337001a04801808001012503a4808c0f6ab400420907c5d000028805808fd52b000018807410366001c8080028301bc1084c808009e315c380800ac3188400082af7cc00640800083080024b0b079d0116045b7800be085b4f90000b480b6080122b01958080b4d19b48003408aae390000908060080020b049110802a08006c50b073c8024056b5c0018,
  0x1b1a4006e0843333000058802e03d02c00ae080038b04284080c808004e10cda90806c080051b0680c8806c01e2800210080013903d060847e080033b00d2fc820a0804f85023cd0803608002cf0380dc803c019ecc00143f8fec00300800ddb015574800a0281d00012081f741000a8c80e667e26000300800bfb012c80803c081edbd00009880220dfa1c003c0bf3dc002a0269b800180809cf10064988002084d38d0002bc801808070ab00120480760816ae30028f880f6082c017000174821c082f06500009c80380800713008cec806002cefc007c08000ef0800119020035002c53df64000c0b831c000c0871a3700002c8012085bce70000508028080258101e5a0802c0805b250009c88018080bc99000d2882502f3d4800080da008001e5e14f402e808010b1046ad48006217df0002a080061f0051f4808402ce3c00285b905c0024080296f06d854800208017c90248d8802a,
  0x204fcc002a08022210eca3080660a9f14001e08036ad02692881620963b9b000024802c08003358b4be4801e266350000c080bb5b0081288030080048b0839d880781891a8044e2e5d44007202e2a8000205f35c001c6b2ddc000e4b5450008a08039cd0057bc804e080028308ab2080ae080134f082c248106300e88000608005fb00b70c802c02e49c0012173c500024080046900897880220802a97023acc804208001a508001af03a86100320954dc00180802b7b002a7c804e7dd9d0001e85bd940058080755f018aa4818005cfac06d4080096b00215c800456453400240800425018024803008000e508000ef17790d0032080b95100351880160854c410000b4803208007b5001fb8802a083a36700040c80fc080142104345c807e080028710919080340802b33051f78802608398e70000648016080c93d00015080021a37340054083d9a30001648016080055d012228804a08037010425ec8028,
  0x7e18c000c5ae9ac0008126c64000408011e705646c801a080025f0095e0804008ac66f00006080266d063c0028080c3010001a480120801b65000ae0800cb14f68000e0801d8900e884811208006d9009e88802a3ffd2c002008009c7032bac80121957d0003408009fd0cc378808408007e102bc208068047c5000c408a50bf00001881e00800dab06b59882400206e80026080064db161fc8006080017f0198d0802826dd20008a0802513001ee4802a0800a7f3a52888132080094f044cdc81ce0eb0f8029c83af400048080195b000bf0803c0801e4f0039e8800a3425dc0012583680002c135f0800b4235540002e165a4400440803cf100296c805a207a58002a081dc2100044c80b2095217d000030807a024e3c005408559eb000304802402e66c001c081848d0004d480a208003ad0ec3108014c976d800840805f650022a081140800be104f46881ba,
  0x80e045007d108062080677900169480840826f8f00005c800c08174c00120bd8180046080069d1d9424802a0843f310001f880300800445037218807e02922c00f208005fb038518805e2606940050080848300b44c8046025fe000500800779005440803008004eb04846080de08016ed0043fc828e317a9801080d9bc803ae0802db300104c80223e64d8005a08045c7001434805408071f500033c8006080151f018690800e08104bd00178c800608108f50001a88064080179503a8008006044c9400300803c7103ca2c80120800b47019d70805a023e74016298f928003c080003b0ee38080300800d851dd7208026081450300026c800c06ee640012080022d028c58804e083aa9b00004c80040803bc300869480121c9e9000300800c31032670802a080018d00e1b4803205e8f80124083632500009080b60826a5f00007c8486056f78016805a18802be09ff8c004c0d12a400a8,
  0x80143b00152c801c0a778df00000c80aa05dfb000180801d3500b5a0800a30b72400bc080477100b2fc808e080021d00703880500801c130026d880a001a958003c08155c300042082180800611180ad085ac0802a2f012e0880160295d4007460482c0022182d00004e0800a61681384802a08048f7001fb0805008001f35b35d0803c0defc8003a22ee1c00200b9fcc006a080fe030034508048080361103fa20803c3aad18002602408c007c080074b02bb6c8014080dc9d0003dc804808008bf28db548040647c1c000e08166a30000b0806c50c5a800c024eba8002e13e984000e0800313026500803c027728001641e7dc00060829c29000c30802a85074c00980802bf300639480280bc1b4045c253bcc02961b7378000c0c358000101aa720002c0b496800c40800053057a80800e6127940006080064d00c9b88034,
  0x80064100ff54803e030050004e128bac000c0c294400ba08006650101f8800408118e5000ba081ac08000650800151023a09004e0804369005f1480305d2d1400400362c400b008131a10019f4804002f8ec000208001150203f880240806295013a6080300801b59011200800408005d50b33e88012080877f001194802c080101f017b3c8040096c240006080dcb70016b0800e08017e100677c8060081141f0003f4803c0800b9b58559c80040d7cc400560817c75000158804e08097c30007c480a0080010105f99480b60836b650004a080040812173000fd88050082ef970002388118082feeb000768806e08c4f406d608018f5005ac08002094a961000014804e42a06000100801ab1000d80803208019b100225480181e078400180800c6d003514801e080079f03fc80806c08000b31396d8800c10e2b000060800d2b001d848040080a85f0014c4802a5652f0003c20ffb8008c08011810497e0800a080013702499c8038,
  0x8075070033f4805227c9c000440882e80018080c4f1005018800a2f382c00082a0f7c001c09038f500003c80540805a670221f481820805e9f02738080303de6a001ae0800209008ea4802a080545500267080c09905d0006c0802a6b000618811c096160018c10af680016080690b00843c8002066bc80042b1f4f4005a08008bf027920833c0804b590007188106082090300030c802a3ef1a8000c080227312e9d080060807af9006054800806f1ac0036080158f00338880a036e71800420807415003e04817c082136b0008bc800a064ae80056080a8d7000284803a0779b80008080033d1f376880340bc280003204a494003008010731bfd3c80700815ba50016d4817408013d500708c801ac5cec0005803d170007203765c00600c864c006e08037ab0007708042080759d00149c800614870000a2083e4790001e4811e123d8003ba,
  0x80048b00407480020827f310001008052162d5c0008080249b00bb64802e01d4f00024080276d01990881040811e870021a080cc0800905023d08824a7546a4000e06f2f8017e080a3090001a48248080223106242c813608032b7000ae0801a0207c40048032e04005208ef980114080002f202fb0806e08012411acaac80160800e755c69e88032080abfd00089c800a08005f30068d0800c08000df08c268801a0800b150014b48048080e37500200c8052081bd5d00009080a8086616d000180803e080826100d7a4805a049850002408003011a367880280801ad50069788020080727700da78802e0ef274000608099bf000ed08056080328d053b24804608000bf8fc7a883aa08073c10017e481f605cd78006eaaca1c003a08f840b00001880ba0803d1902357480868a71a8025c083f2b7000090800c080138115f768805608003d70343dc800401b2340032080b435008420801e085a7ab00029c804009344e300000c8020,
  0x8282d9000084807803894c00a40332ec00480a3f6400280800a6700183c8056080017f1f24a8806402b110002a021d14001408263cb000314804c0800377174b9480f60803ee101c59081d6080bdc01b43ecde400a2081963d000768827808055d900201880780d58c8004e11bfc400a614a6f0004a13d834001e02e6a0001c10cbd800720564fc006808122b300019c802806447c0048080841100c06c800211f230004c0d4268000c10000252c33a0803e01b58400f608572690001a8809a410ed4004e031e48001e08039010060cc803004c35c0020082414b0001f4828e08013490062f0817a0807d8f00194c8094081e7ed00120c80c8028c9400ae066808001e13769c003a068388001208021c101d664801808014d50337448054080020b0bbb54806608440e10000f0818008066070088b080ea01acc4000c,
  0x160d8c001201dc60004601fbfc00426004b000500802e9d016090803a0a3f3a100000c831208048e5005628815008005b30cb5c8804223e3440008080258d06d07c801808aeec00240806ff70012ec801e082f4050005908042086846d00005c803c7c27e4005e035f88000208000c70dbcf480040218940042080524b008d18807a0800ef9001ec4801608189f500010880b008000f103cb188048081b775000a4880d214b46c00483dd864001e5199b8006c507eb0000a01de8c00025bce38003658a62c016008001eb013c2c800e0800577011510806a163c44023c3a5b5402fa01df50001c041cb8002a0824f890003b480681307ec002a7b2c800036080061161ba54801c0802681049c44815c08015d70048e4808408009d9002ab4808c08010a5477fc4807835d5b4004608018d7109c38800208201a10005cc80ae09ddd80046,
  0x1d7488001c08018430f61808066097a12b00000c802a08019cf0e7660801a165db4001601ec0000380634d0001008012fd000d5080e42e5348036c079bf00086080065b0985b483de08024a10149a8801008054190009788060080359b000498801808001bb00a99880560802d71094bbc801c13c8cc0078088bd690000248044093c8a70000148018c2600c003608014cb02020080660b68640004080006d5462f480d206e658004a05caec0016547248003e0f801400700800e9500b3648006c2c9a0000c08011630506e88006ceb4c400060800641011970803007551000628df0a400a0080069d09a7f480780807db7002db4806209bdc8003408015910020d0801e08006490a2e7c80660802441000be88008080d36900845880540801e8f0f8090800a16bb0400ae0ce280016a0800cb918e4bc826e080021d02a5108192081b8db000b1c803608004070df740803e,
  0x8e9588000408069df0029d080860802d49000bb480b2080022d22efc080120800eb13fd59c823c286a2c000c08005cb061ba481fc0801cb702952c8002083bc4d0000b0802e09336c002a18000057108e0806c43a3e800566fb564000a4a8b18001294ba5c005a20bdd0014c0817cb70000b882b245b9140006080146b01f5b882144e6e40004e01be7c000808002c51dc30c80289c4344005c25c9fc001c080dded0046ec820a080210d0ea9c080840392b800b040fa6800340800071062250804e0d0eb400420802a2f003870809e08064c900f2d4804208002936ce27081aa23417c00780800e8700349c836608000e3043900802803eeb0014018bfb00060441010005a0800a1f0098e4801699a71000140800e4b22bfb88048080606b008de880b8080024117fa18806008007cf00bd788024080007f08001a306f36100b608fc61f00003480161e30780008,
  0x86e3680030080521f00109880240800293022c50803859ec0000541fc9180006080039701aa7c803a08053870002e8801808001cf166fc8802408f2cc5000060805008002516e2540800a0803a3100384c8060019e6c005401aed40014069d7c000a30d878006e0e29ac002a08011e7000e38827a08bbfa90000248072137d00002440a8980056080062fa778e4806c080015ba43374802e0800b9900a78880ce080011505d85480302916dc005e100003b10b4208060080118340c920800e4f8ff400640803c89000d7480e608424d500011080ca080220f00741c824208021e500086880240818f000040800133019b78801e48fdec003c05c42400140801d1b034fdc804c0f2c6400920808e510012b081e00800089024b90828e08081af000bbc8156080194903da68801c379b300098080099b00c94080700cee20002a05e50c00420800f3104b9d8801208baa930000548056,
  0x807c8b007098800c08005d51b0ea0802646282400b224a3b00002080035b005554802a08022a3067a18801008003a9012a9880260806d5d007e4c802e080148d03b4f080443dbda8000c080065503e47080221dbe84005408c4a7b00006c8078091f7402ea080020b444c40806006ca0000060800b9300b0cc804e080b393000928804c080010f080065301a3410092085dd7f0001cc8064080036d475a7c81ce08042f10006a8802a06117c03a808006f746538480141e049c000c4c2e8c001c737a6c003c1cc71c000e080003b0c4588c0960819b0d000bb4804208011c3003908809abad85400149cc53c0004b0d414001808000a308005ab032d25001a01f5d0007c080120d001a2880440800971025a30807208008050111a4812a0804c3301075881be08029bf030f0483300800b651a788481786ddea4004a080098f022688805e7599fc00cc0804133008bbc802008c522700001c809aac3ad0000c,
  0x801633050118804e584dcc0020710b9c003413389c001208000e30929a0801207dc3400180808fab00027c805c080543b0018dc8012080023b08002bd04b711002e0871ebb000024800e045418000a038604005a86ecb0001208037d504ceb4800e061c30007608036ad042924801a08006650383f08028081151900018080baad4dbc00ba087e30d0001688266080cabb0013048256080015d14b920827c08021850006d880320801849093754802812711c00200800d7900440c80340800fb50328a481ce081b2ed00009080bc080413f04c258808a8e033c002a08000710cfa70800c476ca8000a08026690013a4806c5a723c00121e4a8800f8046ef800180820af10014d880fc080074b0069b080dc0812271000288806257e4c40066103408003a0801d870137ac804481a13c001e08000a704939080166a506c0384cbe43400b60802a01002c90817a36dfc40082,
  0xad2e804661fe33c0126080028d2983e0803e29a964010204ee2000280818e1d000630801a0802923001c5480060800e6b071ed080280800e350021c080020804c99000f94804c0806f79018d14800c08005a723ca6c803c080010f00da34804a02428000220800c61004ddc80501760cc004c08139d500069c801208000950ff060808a31c374003c379d9401a6080008304b23880e415f04004086e7a700154aa599800060aebac000c080577d01818c8012031d40000c0800355008b38807208038dd001aac800e096a880034080006d08ebc0802c080275f0c6de8808208009773c4e6c801a68c270009642124c008a02ae30005a5412ac000601abf0005e089a70f00008480780803f0b01038c80686c36ec0124080044300597c830802105c008e08509b70000c083f204dccc00dcaab80c0014100002fdb0644801608018eb2375108024,
  0x46b5c40038b5654c007804daec013293a828022608020e300a80c803e08003fb053530802a080071332390c80060804ac3002170807c0805123004ba8801e1135d4000e5aa4e0001e0801813032af4802a0800269188f3080168154cc006c080155f04ebc4804e031530000c08000593c48a880081e8398001001b048009c076890000c08002e302d88880f60800af17133dc8036067c8003c6c31d3405460801537020748804a16325c000a080046334cd408006187bfc001a08003b90065808012080083f00e8fc8010080069d00543c807e04aac0001a06e47400180805a7f001a5c801002fcc4003c2cc16c00360800cf12daea880684b82a8001008018490922c8800808000c7080018d06e8d90012128c0c002a047c6000061e25ac00100800ffb004974800808007eb3a5554807e080006157972880783aa0080252390f74016e,
  0x800d0f004030800a01b0b400600800493029f04801201b498001808001c14870f8801a084ae5d00007c80660802263022fd88046080018d01190480261905d000400802ed3000b108024080010d0bffe88038080052900e428805a084f0b70000748088080b11f0031ec801e0809469002d78806e7966fc001e03f7a0001c0800907acc4888060576e88008008022bd00839880fa08012290157748150080083f00e79c807a080038f0bc3e080400800ce31fafa0857c080269f0021d8804808097c3003a98802c0df90000041c01e80002080396b0045ec802208004bd0053d08056103a9c003a04809000200806a9300109080283ae300000c1ba398000c7315b0001a083119f00006480cc0c2fce500000480ea08007dbb8efd080105dcdb000360c348c000ed66748001e0804b49000ecc80420866f8003608009ebb0512481d40201d4028e0d37680004080102b02f310805a,
  0x84c0000042daa42c002ab6dca8000e01a884001c0235d4003c47a45c006c08000951a11d4805008030ef004484809408924400d408004eb0044fc8012286430001016aeb00024080a53b0017e880080b73add000008804608100c003608011a109408080240807de9004bd880ec08077d50095208064080018501309880cc080006512e40080361a4f5400086a974400301477b4005e080749b00d938805608b46f500004c80fc79f66c010c080148d00471c80cc08008bd4bf0e4838c080059f75e7d4804608575230002d080c6080014b0800305016e0d00362bab6800c6080021d019f8c800e0814aad000130802e086b47d00003c800e08042e303ec1880121e7e8c000c0800cbb001b64801806b69c000c080011b080062b017e6d00720800329007d90800408005d10566288038755d08008808030370044e8804a06535c004608621c50000d883380800c5f001dc882dc080042700e06081f8,
  0x5e4180010080018d08001df020f59004406da00005208000675a099c802a089aaff000018802a08005d100543c8038080222502851480280bb8b4000c1c17fc00060f29700038080006b08000fb04e761000a08083b9002e44800e080121f16ae1080660800ae50057448040080aa47000c3c80780af85402060800fe900ee5880de081ed63000f94804c080356505cdb4801208003f15c8bf0800208004810ca9cc80049516fc0026080a3a90023688028453768007408001cd0081a0804208010f12e265c83600801183001d2c82340800949205dec8240ccf5cc000a0800d8b5de2e080324b8774002808023e3026f94800608000c708001e712e6a10042037e9c0018cfbf640060083df5b0001a48048080a35500093c803c66f504000cadfc34001a0800f0b00110881180801d89001428800c0802f8100a17080300801b5500d4d0806661554c00264e5b8800400800745008fb880300aed6800260800e570031248016,
  0x80010f0ad91c814c0800d7912e4bc8688080007f0dc554800e4fcbe000180814c1d001570803a230334002a0a0458002608724210000dc802a127238007e050954001e080198100c550803c08276bf000278806408001c108001cf053f11003e0208dc0082080220f0615308044135148009c08000c7080013912e9b100540805fa10003c8800a5b623c000c080060704f704800808053f300088c80360800827147340800c1592c800540804c5500c400805e5458a400307f6e6c00120800d2100bc40802408008e903e4d88044023dd000240888b8002a08021e50007e480701b140400061ab2a8007408007cd00878080ea080111500c5d4800408091c9001bcc801a08006ad2a4f30801e63faac003c08006172b9154857001f144004808001f73960f4801c08025130049d4800e3d0fa8042a0800a7f083b4480361c1fb80030273b58003c0810181000a20805007bc40000c,
  0x54630001a0801b91001c24800c080158f0048bc806c0802cef00f664813c080156b031e9c803202f9f00022080467901e0fc80360800841028c2080800803c2905cda080160800347091b6c804808000298e6a4c8012081f6930006c080780854e53000030800201d474004cc0015c00444c96dc00720800e8700171881480800427669f18806e081510f0000dc8004026c7c003808094e100698c807208085cd000400856a081be15000eec800420f304006c0800139024b4c800808260ef0002e48012080d6bd0034b88006ba182c001ccad5bc00ba08008a5009c60802025c060001e3377140058781a34001ad88300004208007d323ab2c806408ceec001e5221c8004e08a30c007e63ac20007e0806c5900470480cc08001d3c784bc80180801807011034802a080017b014a78801e093136500003c803205a578003608004930082fc80302e0934001007a8bc000c,
  0x872dab000028801e08005d501462c807c19d0f4004e08fffc500001880249a0140002c0868f030000388010080060d24eb38807a13450c004e2a7238000c0802b1302f8a0807c08025f900a6988152085524300007c801008008e904740c804a2c61d0007e08950ef000034808408000a302623c80fa080cf9d0037c8808c0800d8d01cfc08234080021d00c0c8827c0800257545ba0823404a248001c080015b01ddc08020137f80000a1c091400560b6440001c0800833057d38801e40f62c003208014a10071c8805214b2fc0068080452b000bd48088193df400080b013400280803c0102157c80180800f59010f5c802a080155f001f80801409d22130000088046d81d1c004a080023900ba5880460802db502c76c80200800287b8abb4805208075a100e058800608613cf0000cc80b60801acf16ffd081300c939000a8bb6e6003cc08008bf2cdc48808a08011d10034a4808c08145450007b48046,
  0x41d040000a08050470066b48126420ba00026080099b0100cc801c08032ed002bec80208fdd4c0004080401b0180fc8018080327701b0248072080bcab0001808038080020b080f90801034191000260800c07041bdc80820800a57017a608042144b3400660800371015f90801408009230b0c48801603fd44006e0727a0004ed2ebdc00d2080f200016b754cc0030081c5c70007448032084211b00005080c00805da3001ff081d4057ff8000a080081506e51480cc080020908003470277ed00060802a8301059080181e17a0003604569c000668932800721059fc00180803c65003f548030080154100e5ec805c080039700499c801e02780001840801345012f4881d00802351003de88168080028d03357882440805c5100060080242f2c68003006dd88007a0803ad500a94c805208007790c69c0800803d270001c077e08002c141320007606e244006e,
  0x1929f401080e4c1c0030473c8c000a1860c0002a03da64001e080094900777080060497dc005a080017b0a65908084080132700460880565e869400fa04e9180068081f4770000f8801e06d4ec002e0800281239b2080200802275023320800c064b58007806d4c80064083a1b10001508020ba0d90008816f800000c026da8000c0800de5005970807e080195b00092480a205a1b000ce081177d0001dc80221890f001380291c0042008009e302c10081040804969005708803c0800c9d019280807004cf2000f00800bf5018b40801a080036d0b7634805a08010f3071d9880a60801159494b8c806c0800c830038c4800c08001df27f60c8014d2fe54005a04e7c0002e022f74003608001b70644e88008059ab80060033268007e04e4c400180822b1f00013480340e15dc006808745f3000194823a0887a9d0000b084c8,
  0x8a515c0006080010173a500800a032eec004e01afd0002c07fd6801d8ba892800c608138470000fc801217653800020806b5f0038e48016081c8df0007388068395998000c56a68000280801f0106f450800e360994001008005e7003e1c800c081e44f0005ac80080d53a400127beae8002e0dd91c01766e16e003c609523c0240043cc400e808028c101959c80060300a80024150b1000560222f4011808003b91b885c800c04c164002a1faf28003201ca8c013002283c001a0814a95000350801208006d90101a48028154d1c001408187ed0001b480060800859012ab880100805e57000dc8803608000b31096bc805608052450106f080040948d8002a30ae6c001801c86c0092080534700622080d208005a704cacc80ac0398f4003808010a5298ff480e2080e65300045081b25f0b640444,
  0x17799000da42f874000a155b08003601e45c000824a834000674aac0002208000f1061e6c80424fad48006eb26a84000609c07810000108040084ca69000210801e0814ae90000cc828a05ccc001260801c4b011fcc8058080044f00873c803c08086d700e04c801808014b7003bac805016418c004601e3f0016208004ff1eb5bc8138080074f0040ec80620800c0707ce8880060802d9d0017b480360898dc100008080d20800a13a67c6c8054449be4004ec760780172080009d080016102d745003c08000ad1b3e4c80020845f91000308802801b1c8004808017cb001de8804a080340100046481140801849199954804001c4dc01620800aed3d93c880f009520800c629cafc00b66a0780002402199800460801529004e24803204424800820810cd300420c83ce21eea8010204031c003c0dc03c0046080006b0800593051361000e2edd04003c,
  0x800815013700819e08007ed02590c808e08001990db1c8803208281c3000334800a0802011039f3080020a045400300800e9b0016e4803408000e9080021d0471cd0006082bafb00085880ae2908d4002a0801fa5002bc880bc06097000783b8ac001960ba36c024608004b1202e48802a0809023000864800c0800af100588c801405561c000a3821a0005a660c0c0026080686b00dba0800c01ff28004c8713b0000e08002570144a4801c08018c70db26480240765e4002403ecdc0060351a7400ea080ca9d001308806808001fd01e15880ae0805abb000a54821c081cb490000ac80160490c800740809b51000640809608004d500652c8258b9d9bc002a077ef0004608054a901c20c8060063a8c00a4080bbed0033d482d00892fb7000044801c0991ec0030c082a40036080440b0006a8801e25ddb4000608016d3028a70805008003df01f3d0806abe0e0c00c6,
  0xec248008e080019100a344806208f256f0000288016b24cdc002a05c3b800240801b3b064e6080c008013df008e2080b0909ec00028625b90000e4b7b7c015408005f30a70ac807e080222b0bc13080ea0802f09000b34845210479800a6080024b0bdec480260a3960004e080029500f62c800c081af7b000c748046afa2e0012818efb00106080043f01188c8036100001d08000253afff9004e083160300009c80a224ae48000608d5ea100003c80300929f4005c080546b009f4c802a0811c3b0025c0800a09c174006c9f17940014080080f0ac24c806c09c77c003608270eb000068809c080074b0060b082ca080099b188ad4817a080050b05f168803a0554340048080004f26e22480180800185024e4c803005c1e4003e080010f02574882920800d030f95648012080085f047310800c082df9d0000a880140820603000130804c08003a95b3d888066c82224002608039950016a08330,
  0x213200082a77b4c0024080010108002cf05a69d002c06f91c01ec0b31ec0046080017f00cbb880442decf000b20801fe700099c8096080026b230a00803c08013bb00fe8880d24e1bb4008401e66c003c0446dc003208017d5000e0082b00f14a00186882da400ae080ff5b000a088018080165500a098800c08001c9018330800e03266c00540828e1300016c802a083aebf0001188072035894000408131e70024fc803208039230068c88072b745a40096252cc800a801a10800a2080395b002d9481ce0800df30018988046925e9c003608006d33e77b0800613f64400080802b3d028eac826a080051501e46082fa0493240102022678001e0800745518dbc8004140afc002cb6b42c00103d3ecc003808000fb06109480048e5714004269b130001e04115401580821385000dcc805ebc8e48000c08015b50019508014,
  0x85bc68000c10e940001003e22000480827e530000f0803e080110b512c24810c0484a400e693f350003608064a301bdfc85be08002590800265006ae9003a08019c700a98c80620800d790027b0802a083b89700023c800a392778000c0800065522b70803604191c00560802681007c78802e08005032d61bc807a080002b052dd88046021144002601d150000a080141b0086c4804a0817f09000248800a0bd3840038080041b00c63480409ca1dc00ce080017b0c7b28801208027c500091480220800089080009d01a82100502f6a80000a0805f11004a64801e08005650331b0817a08005090c9e6480200c600401f008036e3001a4c8548080015b01000480160803a6300f720800c08062dd01ccf880080800c5b9e5d488064455eb000623c5fb4008208010af002f58808c315bf0001243ab24007e08001f7013fd0803a976cbc00380800d0320b22c80240801cc901c5ec8010082693900030c8002,
  0x80159b023500806604ce7c000a0869c370000608012086111700012c800c1144d400066f1ed8003c77052000020817b67000424807833ac8400160801db3005940800601b3cc007a080016702f440802a0806a7500061c80b208000c702d70880547f8ba000241933680026078284015008120770009dc800a08029d7003fd8801ad0b1640004080268305c0f48018342abc006608000b508001990ab721005408011a7011838808a2a05f4018e02ad28043c02ab1000780296a00006260cdc00300800f7f0361d480420875b330000308054080280d005fb8805aa68aa4003e080d58b006518802208008e9642aec80260b7801f000008801c08000590800283043e91008a1ae254000208002e7023fc8801e0801a4d00166c801e080c15b004100803c01a608002a1a684c006a080003b08000430ecbe100682638f000580776a000c8081cd2d001810803a0801a170049448002,
  0x80d09f00044c80ca028ce0004808007cda26870804a1b2b6c007823abb40046100001f93a680800609668d900000c80240805387000474800e08341510000b0804012b910001a0801a3f005b3c80060800241080042d025d51005e52da9c008c080501d0230d4804008026690006fc828ad152e800ae0ac4bc0102080b8550002a884bc23989000786ab1a00060226c60006614e1b4000a115080001202730c001a09d65800ee08006470ccd2c801e08002f500d3508012080e9170033cc801e7244d0009822c2800010095ee0007a091566d000014805e080078d678b70804e40745400080835c0300008c801e1549880046080068373152c801808017e103312c8012080348b0012d8813208000e334cc748072080006b080049d040aa100b0080027700cc4080c4a4ce08009e494c0c000a04a38802186d24b803c662ca040288613c34004e,
  0x800233008aa8805002cfc80024080092b63a180801008001e702b0208002080b34500b5e4801285eaa8001e58c5dc00a00803229000654805a8499780032083ca7f00017c803602fe780064a34a9000740586880040027f180030080062b4539d8809608144770029dc8008080401b037424814ed02450002cb25f0800dc0824f85000240836c0eb3c800800800e3b5c3f1880a008005d500c10881dc0800503004570811216fca400240800de702bfa4801468fb940006cc68b000363f178c00180d74a40006080139f000bd8805e080078b033f24800603df20001a0812e400a0380fac003c08007c326d684817c0801de1000a84818cb6f29c02f808000df0800557020bd5001808185f5000504803608005f30055088032080033704d414806a0d97a00092844784001c0800905089c6480de080020b0e6e3880180803b8904381880503f17c80042,
  0x808491000b2c830a0684f0015008d3c0f00003080080800517003b20801c0868ce3000078802c638b10001e080394d00cc2c802e08032a70307c8806e03014c00a00806f9b0002948012071bc80050080013300e31880ca080205100210c80f808726a70001b480f40800161080067900ba250032355f2800284d326800a81514b8003c08002dd014eb080143cc1e8000c0802bcd000890804808000e50800335032c6100cc16dae8035808011d107858881be0800bf500f9ec800a08010f1102d68801208000ef264f54802008090850008fc80360602a8009c0f5140001c082207b0000d8805a03b55c01dc1753940010081b6a100198c8008080008910a96c80047169dc00bc080f3c10008d48070080563f0002c4801e0661b00024080121f148668800c2f6d9000b629d20c052808010211e8c6c812408005e7125ba4801e0209100014081bbef0003888096066af400b808003b3006eac81c2,
  0x7b2dcc004208009f50e8c9880080832b0d0000e8802808021f514fbc88008086b273000028803c2898d00028102a20020607b4ac018a0800f472841c08014060638000c263c000024085d3f70000288082080041900eed4800e08004e1c4e518807c080051b0800709003721007405316800640668d00092080b2fd000f64815c0805297002bb480180802923001c04806c08009a30018c48108168bd4006c08006cd30892480a0637adc006c1d4bc400120346380074080152b05770080544649a8006005a508003a080250701017c8042080008301fce0801e19f29c0024058284001a08000df080010701722902d4080080f16e9c08012022134000605ab7000a2080721100371480800804603005c2c811808004b1021ef4802a080090707843880480869cd10000a88002081aaad001e3480d608001b14b19988084029400000e13b5440004bcde04002a0800dd351be688032,
  0x80188502e92c80b4080064901233c803608007bb0647a0843a1be80c006c5b08f4003a023fa000080fee90020e51548402ae0cd028005e3ae5c4003086802c00080800bcb0189d4801c0800d69344604804a068f200012080562f005bcc800c14abec001e080358f0039e8805a5a7514004c7b93cc005c082b6af000064812c0800d850066bc80c608035d500d600805211e914001211137802dc080004f253c8081ec0fe688001a08fedc001603d33800443a57c0000c034fa80082396b4c0008083fb69000044800608016db0014f8801e08129d9003b84805e08f55001580750a0001008000c1407c4080140809af3006028805408ebbf5000010800608021130187b4806a08010730cb19080080c7c00001c0800773040f3880620c060400c40833391000714815811c9bc00340800e7101c1c481a41ad2f40300,
  0x90c240018080463d00827480322c6ea0000a080019903212480020801381009208801e025fb400040801de100801c809006f2c40080305aac0004536bec003206be280036021c9400720801843002a38802e06d41c009608001b7024420800c056928003c0801d1b000a50801e07cc2c003608000fb08001f70253f9006e0806e3b00d874806c08001390572cc804608012b500ec88807a03ed94002408018771f25fc80ac0814c8d00195c800208008290277d0828e08026830005e481bc0cbcec0198032e4c025225583800ea1c6f94002808000e5640344801a6f1ed0001c02017800063dfa1c000608001eb01368080140800fef1b46e8804610c7ac008a6833e8003015f108003cd21c2000200802e250ac52080100802ccf001c8080420a93740006080002f08000f16dc1d1006808066b90014e0801808037f30301f08040408db0007e,
  0x1e290003602da54003ad5f930000c05b638001a0271cc00a20802065035c008048778f7000660b3fa4000a0745b00014669d580100977ef8010808002e3015dc88252080011b03750c812208685730000d080661f291c004608001cd008a488110080143b00159882e008004190b5ae8805408006d9010d70809e08001850365ec805a414e2000280800469868170805408000ad07360880bc082b2a70003b0801209bc6c003a314e68006e8f47dc006608006bb009fb0803602a2d40010083a63f0004ec8062080055700a72080480802acd0032f080700805fe700ae30807a08542ad0001e480280800515011c94801e08018df003b70807e0800dab0033cc806e08004cd070fa88120080022308002f500a4a900460b54040084c42c3c01b20c7d200090141c80005e0f68ac068c083dd40088080ed59000174802636ae50001c0448680012,
  0x8002590247988020082dde500018880dc080082900306082f6024d24003022efdc000a801cc0005408001bb080023302605900120801df50044348002092ca6d00001080242a98080018080385300b7c880e808003b3012bb880f80485d8001c080065533e280806c08087dd00f55880062424fc04b6268d10008a0800a3118a314800e08000677ff00080121bd1cc003608209000960e59240010080049d005c9480da09bd1e700001080f60440cc00180802dd3008bac800a0800049080020b2382c1001e0801c8d004c148078023004002008004c10059ec809a06c36000500d0100014e613134006801f0dc001208001c1046af080280243600048080122900f810835c4f5388049008001850362b8800806cbc8002e083d54300036c80060800095092f4080021015cc0064080003d08003a90f282d004e08008e18c2878800c1deec0002a0812175000f9c801a080d6870002a880e4,
  0x355d4001e31ae2000c22a947c06ac3f312c01b80214dc004e03621800522bed5c00082314dc000c27c47c000a0800d0f1d9178803c08009a3ad7de080080f81b0000a08001371c85f480780b45dc0018080067902b2e4801e0808e75001020804e0804561019914803808020b9002a6480c4080079d0101c480061665c0005a09081c000e0806c91006010801c0816a33000108805601aa1c00280802d9d00f264801408001c10e8414801608009fd076908807a17130401b0082a20900007c81cc08066c5001a648086b0c5900444811f7801300872ad50000a880360801e9516809c800c12e4cc0050080134904f844800a080396b002fd0801e08baf3500003c802a20244000325e6544002808017e9001974801ea6f0b00002080074b009cbc802e01d97000180800df30063c0801e02b3ec0050080128f011e9c809c080031d08003fd008715000a,
  0x800233080036d0073c900082d7178011404901000720801871094a7480be080032b00615080fe04877c001228a7d0014e080335b020934805601cb88000c04abd000be080014b08001b102202d00120800d856ec490803c0800b3f330f188026080490d00484c8004171f84005634449800b4080009d03c0708054711f5800460816c4f000ef4802a1517280498080160f000d98800808030d7091b088004080169f079ec0802a081cf3d00087c804402c044000c0801021069704801e1f1230007208277c100091c80f610954001e00801e0b002680826a0802a6d0132ec803a0800c891a551880140802c5703eb70806442c13800020804a3900055c80120830fd1000320801606204c00300801f9d113424803e080149f026128802408000f102ed90801008137d5000390802401c188002a080009d0800101027edd00020822c2d00029080401cc1100078080035b08004a3011d61002a0224ac000c6933e4006c,
  0x8000130dd6e880060e0a5400200801dd708e68480b20813b25000798802406d20000320804bbb000754800601f13000342f24b8002a06c66c006202e850000a08000a7022b6c8044133364001606a96800300800f4700df98834a0801b410040548232080002f2af5708132c0f4a4003e4296b0001c0807c670017e88008b27ff80028080c221000138803c08000351c8c008110030ca0005a0804d950008d480041eb6040024080136d0251ac800e08167690009408024082449f0003988054b1af700046080135d004d4c802408038dd0170ac8108080003b080008303e19d0006080332b02dd20808c1fb8c800900800f0d003428803c0802fd1002a10824408007c3020fe883bc261650001808000f17fa200801c080b2c3003a38804408003c756b6c080280629d0001e0994bc00120800949002550805419cf3800843d60200030080078b00c4808020029440004c,
  0x29930000c08001fd4c2b088060069b68001249952c007e01e6f8004c080013900d020801403e96800401e5d18003c04c14000da0dd5fc015a08003e5016278802a0800989166ee4804a04d870016e2aa90404c801f714000613d918002201b99c00081c52ec000616062800885a508801dc0816793001a90804e08336d300030480400b06340020087b0c000a073fe0001808004cd013410802a0800b4709a77c801208028db001998807e15194400c20817f9f0022b8807c0804e67006fc0802408003a10800481005e09003e036b14005e089fd930000c0809605facc00440809b590001dc802a081acad0001888058388e1800aa080e4470007dc80d20806fe9001210852e02c9bc02d65fae180058c08bc80032080085f1965dc80280e1dbc001408038b70014ec801c08009430c7f74801e1527780048,
  0x81e83f00177c8038082e337000064802a08009077bf0508028080096b0379808066080af75000984805008147b3000304800a0801127021900807e261024003e70bed801000e21280024051fc000128f6c34000208322d9000068806c15ee4000d0c202e0004a7d2ccc004608079ff000a808042080f1e7003264804e0803cb5000720800e0ab1cc02583c4ab4006a0800119060840804208002ab6297fc805408f44ad00002480540800665015cb480240c057c0114080a561006c24803c0b0d6c05a601b198000c0818d6d001b60801e0591cc0044d3fa540036088573500007080066248b4001808011050011a4804e08337e1000178801c08019b50c7ce0802c08000bf080049d033d79003c94ded000d0080232701d73083a8084cd03000060802a042d7400082e16b40034081cba900012c8012990030007a056464002a0800265176f68801e08002ef046124801e,
  0x8003df01185081200801543021d5080420290c400c608012b91daea0808c0851a9700035880c00817cdd0013e8809a08167230015fc80d8080011b0253a4801808001d300b1b4801e08004cf0033a88024080051716c710819408001fd00a498809c09835870000108078071620038a091ccc3000014825812bca400584cf9d4000e08003c7273950801008002a104fcb08014080179f0924e8807808096d30001a8805e094b32100000c8066080a3e50001b0802408003ad080078b0044e900480803ffd00dc38801208007cd23328c8012080046301d25080062c261400b066c68c012a0df5f000c212abd4006a084ccb50003d8804a46fc4c001c080055d026e448048080280302931c8014257ad4001e08012bf0326a8801c21a7a000a8aeb310008c0800c7700540887e6080471700035c80660833de50001a0800c0308c8003a038904004e08115cf0005288026088f4910000a480041c73f400301a17740018,
  0x10085c001215c5c000349fb08800c0240eb8000e081dd3700013c8330080060700f7c481aa08001bb08001d301ad39003c0810cd30004108070080146b1a8b9080300c1110003008001b1c3d8f0801e080152b03af2c803608e0c8001e0817e870004bc800608008cb0b4900803607f1dc007408001cf0146ec80ca0800287a7ec9882a617d5ac007e563df000140803bd1002cc8800602060c001e1e4f60004854d6d0001c0808771003138814ca0a800001c080020902bdb88012c79014001482a7c40028080115f0576b4812c08004a3d78074810a080a3fd004cc0832e0895d430000248098080483d03aa84805808000e96e5b3c80140802fe7022c3c80a20800b8d02f1988102083e51b0000f481aa163c400004279e88002c080077900a4e08016445b6c00082a035c00160801a87002568801e0a27db300000c80c608001fd083250804e083dbd10000b48080081ad59001f9c8052,
  0x80046308008bd0039d1008a08013ed3588a480340ceff401445f58e400bc4004cc01a208035ef053250801e21c29400143188b4002a08331750000888066033c7c0046200000b22dc4081320487ec00f208003b34ab7788336080060d006c2c80043778bc003e5a3ef80076080094d004a64800c12dfa40066507b28001a080029501da8c803c05a0ec011408029d700085480b245210002900605200042080692f007c7c8042035048001608003a901c25480240800665037ac4803e3604e800048bef6000b40de8e8001e080d7bd0048848026080ef9b0006d08070080980b0001b080804373f000ee21cc6c004a080281b0d3de081da3d40fc0252031258004c080006708000832c69d1006e0807a1b01580c802208000fb080044902bfb1002608026ef000dfc8004093846900000c801a08015971f245880828abcf4001e0803d370173b880a8374298004a,
  0x8002832fbd4c80442b20dc005e04b40800f8254788001604f2e4005408010c1001d34809208001e70734c0804e075d4c0192022a000526027444001a08041110006808064106f68002a08237290000b48012080076d00c3c0801a0800347219d848054080038f04528c800a0801e0705b89080384b5360001e08015651083f48054086cc61000074809002aeb400ee08007090e79008012292be4006004212c00180808c89006d44800c0800c9d01ec6c801e0806ffd0037c8804a0811cb30009dc810c080f5db000e94803c081172f0001bc81ac0801945006a7c804e08438000540800ed50087b88076080c93d00102c8008080587b000bd480280800ceb001b5485ac01cd7c0012b82c900056080029342eb1c8004080296900726c803290a41800884daf18004a7b508c000602291800180803f5f000f38800408024f50167d08026275a7400303ccb8c002a,
  0x27e5400006bd364c002e080001d08df18802a4cca0400120800053144f6080980811bc3001b7080065efd8c00960805fb301e14880040808d5b0010b080620a1644001e080025f8509d0805203e3040042cb893800a4055300002807e690003e06b84c009a08000473cf9008066083f7010000b480025dbb300006080457700034480180887edb00001c81d408001f70535ac80e808073f3000c24800c189f6c062008002510352e4801e08168cb002b88800c0800e8f088b7080bec9e874006e0a052e300000880600898843000028800a08d44a700003c800e0800fbb04c11880040818ebf000180801e080034701cd64801e081d4cb000468801a4b98d400886136a40020081fe3d00010c800c080d4690001e4801008003a131590c800208034970009288028080091d001f08805c3afe4000308540600028b54c100002081cc8100083c805a0816a77001448801c08077590034e0805a,
  0x9e4ba0000c0849c5d000198802408045af03e1c0803eae7bdc003408003a92338bc8018845ebc001e08000111b3b1080380801ef7003c8080180800cb30e8ab08084080428900e3a8800c0800cfb0adab0803008003970e96b080e4080045508005b3005f99005e03b4cc01a03c0ff4016201f3a8006c1850b0021008007c35ac1f0804808ee400232080478300591c80740811f39001e1c80e80810f75000ce4801808151630000fc800608002a50142f8800808001af04bba8804808044c90087c88034d72c2000120800d2d010af480360802653037350801e080246702cd3c803c080020b0ceeec80143c0614009c08005cf0c0f1c81ea080002f053778808ad28d84007eaad018001e08081b30002f4805a0800101054b5880a408001eb00ff20800a5c7ec400329fef6800362f8364003a080642b0007f8817408013450700e0803e08001c901675c8546865528005a02717c000a1ad4500068,
  0x1d90c0004580914001808000a308000df0bce5d00600801ab9031794801402396c0010080f47500021c80660815b15002ad8801e020664003208000b5080010d049a09001204289c00300800eed0ff91480521718d000e408010e7004de880140800f53032300800a0c65040014077a9400540d97bc001c08033c100bd24800e3e760803c408012d10ed540828a01e0740048a1154400220847b550002b880420800d4f0624e4802a028980001a080268f02ac7c805269ccd8002a08039ef000bdc801208002d7080f7081920800e2f0f08c480560800af3001fa0801605e4340032adbc90004e1546c40036025e8800940801073100860801808016750432308072b904e4007a022cb80046080006116c524808c13d04400ae0802d4d00725880f40803ee701a910814608150f70029b482681d24dc021e6c332800d01f4c58017408053b90003908078,
  0x91859800161d03dc0024079e24001408056ad0036ac803c0800727008c44802a08003b30c53508028080006b05be0080f2351aac006a080033d0300d884380802e19000738800e04cf3c000a0801127046b7880140a0880001208030d70680ec802a01bfb8000608001c10430ac805201a83801921b1bcc01a408008f5001bfc814c05ae2c00120821f190000b080284343a000449796b8009608130cf002abc80cc08157670001e4803c08020ef0709ac800608000c52e4230806c080275f00a1f8801e08099c7002e0c802e080220f07bd2080240805c29000f7880da0800d2d001ccc80524f3800012e080b39b00871c801e0401480034080037102c70080120aa9ac001a22c1d8007e01d53400240801b4f009de4800a08086750002d08018080011542d260801a080b56900a58c80180803445064b14812a09fe58000830bd580450081a8850015f8805e01b984041c,
  0xa10e0000c01ed2800160800cb97963748032080065b77dfc8804208023c900f94c80220800f0d00e9d0807808016db1233c0801297797c008a080009503c438809e0800a85955dec80422f3e1800c4065f4000020806f4d00326c803cc7a5dc000a08092a1003330803c26ecc80002125f24001c0801feb00dc5c806c0801eef0319d4800c65327400d808000710b8ecc801416fa7400482b7a8c049e11a8f800780d686801b6ab5c8400300809cfd00154c8082080279b02365880140800469022b80800a08006df0b5d64801e0326d0002a0801795001464802608006411d657080340802c87000708801e01c1c4005c080a75900056c805a039e80009401b28800542d873000ae0800c25014cac806e080083f003e68803c0809fe5001c0080ca36720c03424ccb4801680802f4d02e848800e177ed40072084de800105568480020,
  0xae133400360f396800060800e35254c8480b208021e5002568800e6b11b4001e0805c2f00068086b408003a10121a88006080a331008a8c801c0cb10c001e161e98003008002dd0a95d880720801b47001674810a0800f0b0035c08052087435d0000cc8020080ae4f001244819808001c1009e3c80460800fef2cbfe08080089d7570000a0800a080025f006aa480180801d0915ae0c802440824c00320800745009830801c08039a1005b98800208006cda537dc80300801003000f94800a0801933033f00803c07db38000c345b70002a0828e050001d4805a08022db040e18802a6abccc0014080c919002e34801008013ed036eac802c080031300677c801c08017e1046dc48084080142f1f03bc801e08addad0000a8803c0809d5b000180809c28a5c800540810c4b000ea0803c2bf03800802f0998001e01a87c01981071ec02e80800cb514a23c81966a02c0002608023a7036a3c8004080189b01a37c8026,
  0x80020b184820801c080a29b0013c8802608012714488c4803608001af08001f30b02d100e449b9580010080007f34aa48804208052db00144c803c04721400360800a610676e0802a157944005a08896b700007883aa08018d91b0f148078039f1402f40800ae505156c8136080013d080018d01f4410006108b640032080739f00ce908066058d44006a3e0c70006e08047cb00ea1c802a0801709018b008028080050b019050806e080f7e700017c8004086f9df000024801e080082100fb10806202093c000a4c5e58000c080a033000660803008001af08002cf01f5c100980801c9901493080723f49fc0022080025908004bd0114a9016e080716900026480f276a81802e80807ce50006e881c003166801b01d3ef800ba080ad5d002db4803e0800419027fc880460801b5900402c80020853cf9000038800408000ef061830800e080d2bf000124800a0806409000fc080260808ab50001f4808e081be2900187880de08006850028bc802c2350cc0048,
  0x801e9505a6f88070041fb8008c11515000a60801cb5026214803004fa34002c34e764006a0c15d8001a08108ad002984805454c8840024082ef750003148024bda27c00360802c9f0005c08022058a4c005c147d64002a0800407471af08024080368b000878804808003d708a958801208004090cd2dc82ca08003b3871ca0803a08017f3025fbc8048167514000c08004bd5f2eb4800ebee4d800280800b03001f088050085121d0001288004080010f022c508012062bec0014080102b002bfc801c2faf240006427560001a083654500024482a61314e00280107d60001408052eb013778800c08006110f0fa0800a082a271000384800c01e72c0006080160731a2088054252a8000440801d4b000e3881da080030101238c812a03ae90009c022a5800d408005954c51308120082b319000cb0807c0800335158c888008080856d002288801608006f7080074b002cf5003e,
  0xa9158005c3cebf0010608015490031bc802a1a9490000e17e34c002432ec8400463c38a001620801e170013bc81d60800397467b308004080139f000eb88044080028d080040900f0a1007008000491a7f0081460800a8101c1548232080003b3fc69080c2083578b000094800a053a18001853a91800201255480004080028715e4008042cc6b04006e5e98e00090080010d08001c101868100360805dc7010f248036070cb8004808001070132e8800a08002390e6ea48062368fc0003003f3e000584078500342080155f0038c480620800bcf001fb88090084273f000298802808003b300b68880240802773000870801203a62c01b09263dc03f608263cb0000c080240800eb104bca8802a458c94002a08007c98495d08044080409100086880060803c850625dc807808002570800265065fed0006080d867000a40801e4ae15c002408064f10008d4801602ac9000081f8380000c,
  0x357924000c0993cd500000c8032080490d000608833ac4f884005c08000b305e75480540f32bc003a0805ffb00f180807a01c1bc01e608003b91543c0805835a330002008000530f1090800c083c4210000f881020800e715b2a0c800a10001c11e8160802a080024b18470480068a03c0000606ae0c00380802cb302777c81f64347a80020058328000602bc64007c025c2c004e14aa68004e7bde3c0078080871f00cd14800e37ba70005e08002ab01c3ec802c291a6400469fd0500008ad822002ca7ad73c036c04c874004657a878003c0240900018080047f33060080180b8b90003c080092b0101e8804a0b7c7c001c72ab3c00fe053650003008009890020b0804e023104000408cc09b000024804a01cf18002e01e60c007e2fc6a00078080023906261080ae0806b9300045c8036,
  0x1d3b1400f00303b400140880f2700002c80060420e800240800599774ce0804006cd20002a031d1c008c4cbb8400d60800101188298800e068bac004c080afab00036c8056073118001c07fb30001a0463cc009a0800593073f08811406cea0006e0b50c4002e0800fe90037c880c204ca9c003a08001b133e3d081700800fef0037f0832a106ef4019e08744d1000100805a087bddf000074800408002c50216b480366b3b38002402e41001a604234c0156082e6630001e88028136f98004893e98800140c6c10000403d6c8004208021dd024d5c803c0804c2d00437480360801cb7025920801a08002390276ac80100800c2512fd2c8030080112d00ac5c80386303dc008a2f61280076a803cc023a08000612a6d68c0c00800a3900a00881be08000a722cdcc80644986240048080017f06363c803206fd100046,
  0x35274002a0800a61003348800608040450012fc802ab03fe8002416317000a262d2ac002a0804f09020b38845e08000d308001eb085cb50048080010d00e03c800ac448c800d41061f0001e0980cc01c00801a2105a90c80380801115015cec80d60854d930001388038040d98002e2b284c003601f62000fe082b69f000134801c0322440026080016701592080043fa60800124c6d64015e5ffe880022082b12100066c801208004ff2d5670800208102370000ec8090080747b000694802e0801a23001ad080140281a80046080170f000c9c800e080008b286580801e0802291001bf4801e080033b01e4e8802a0ec75c004008002d7051f8481b691a92800de0814ddd00033c808c0830e5100004c8360081257d0000ec8022095efc900003080800800355d8ed70809608018eb00404c808208027ef0029408030080e071003ba08038080d23b001a50803a0800269005cdc804406ea14019c,
  0x65f9c0016080031d05fe80802427346800721d8b5400180808777002fc4809608c635500004880d4080358f012bb08162ae931402a608000b30272c080a808083530009b08064044778004a0803df3000d64803a69dda000080801ead008b108004080079f0c4a58801208085a5003474800c158e7400260800bc3021080801c08029ab086538808a0a3a040066080346d00214880540390c000120800e87031adc80c00800397c91284801208430390002888024125970009808043eb001b80831808024790190d081025df7b4004e2cbdf000220802b55002b74800c01ba5c0068080067f003dc480669ac79801740813991001490800a0801bef1af634801e08003ada33f80808a0801f510038048008082804004857718c0016080040f0629a080f8084742500005080e4080017b08002e70101790006678334002e080d811002580803c0803a6d001d88805aabbae4000e08009490211a88076,
  0x379d8c0012024ab8000c0839e93000070800c0801a21001e98805463b3b00046080003b106adc8006080356f029bc88014372bb0000608010af0017fc800a08490b70000f08068080035f061ea0800661c11401e00800371009434846e092df01000038800a0ef25c002c03673400160800a57233ca0801808004e1a6f170801e08208a30005048026744748003003db5803cc09c1e7300001080106044d0001a082094b001154806a0800f5b062ef88078b36118000e086cd850001dc800408005b3132ec480540aac91700000c807e04bf30000e0802d4d00638c80162e4e980024037140007a08009e3001cf4804608a0f630000c08038dceef0002e133e3c0012046350002407e828000608250550000e480cc080038b015654807208ce800116081345d00051481b00802cff07ba6c801612d8a8004e0800c8949c38c803e1831d000883df0e0007a,
  0x58bdb0002a0801645001b5480123bae280066080080f02a9e480d20801ebb0017b880960db354001e080015d08094080380806e3b000550803c4535f800780800ad903bf38808a02345c0040080007f080027704f495005a080006b08001b7187021008a02628c00a2371c28000608078610175ec800e08003c7050120801c080329900052880f86c6aa8004602b6d4010e080025908385083f617d71400081d4afc00540890f2b00002c803c08021fb001a5c801e134128009a5a3aec002a080001f1ade70804414384800040800e9b004860801a08004eb00872c80280345b400c224e78800160803edb01068c80089d7cd400061a5a30004c080187121a0c880800b66c8007008008bf0042488044036f70004e1ac69c006608012970069f8808202133c00fc77e86c00a4ba8a04000a1d7e7000ea08006c54db464835a262488003e,
  0x801709251994803c0fd50c018825a764010601c0e0006c070458002605b52c00160803cf1018b10800608aae1b00009c810a0299b00030080308500c6b0804c057ac800140803bc30017b0802209951c009e0af4b00148080019910f380826cb63d2800e20807525001254803823b52c002a38ce60013608000bf3ec36480e40870d1700003c82420801db30096b8815408000c52e71c0800e0801d530ece94806c028d84003a0800c070014b88024411570002602c5e400a0082c48b00009c80200807b3b0004f48010031ac4001408003cb003d04801e08030cb00244080220801a4d0266ac80b4084490b0001d480560804bb3010dd880302f5cb80042080c473000bd4827c01a0a4033c0801eef00182c802a08073e70008c0801c0800329007578803eae473c004e0826fd5000cb080040803307002898804208009e303aa1c80380802fab01dda4803a68e5000078,
  0x8001a5050994801439f8cc00360ee888001e080b687003d1c801c0974dc000e08447d9000518803a08012371811c480141a90540078032eac0028a71144000809d292b0000148120080287500a6c4854a080862100130880560358c4000c080144d2b012480361888b8001c0800bcb351780801e0800f530992c480840bd12c003009671e500000c800235fe28003c08051df0017608018150cb0002814b9e000f0080cea5001500804202d75c00d805706c0072080bb2d0012a8801808018e5007428800c0b36a00110081c4bd00008080420801d7d002fcc803608f3cfb000010815c080059f00827882280254a8000c08000e918b950802e020ae4004e080526d003be8802a08090fd006d7480360800089026118804e080a039002bec802a08002b34991588018080035b08006b9005749003c0c74a000600a49a0023008003350335008072a6dc9c0016080028701e4b0801e,
  0x800133042eb8800c03bd300018075900006208002dd024a4c801621ad10006e0851079000034807208045f50006508036080015d02927c805a08002bd27ad90803c08000ad084a18804608085a90047348300056874008a5c842800d2219edc003808009d968d10480062c4188004e51073c00787eb69c0190080085d0048248002080079d002878801808010c15208b88030367eb8007ecd8acc02d40c9d8c0012080166f033630802001d230003c078058004c080023b02766080de080033d067aac80a45996b400b207e318000c080a321003d20805008000fb5385808100bb008000ea080501b0004448312cfd84800de0b5794001a08187af0001d8806401b27000021f9424005455f00c0012080247f0ac70080302a18e000760623940056088378008a080bac100457c81ba05628000ec0801ef7015ba880ee,
  0x2e0e38006c38eca0001c080288100601880780800d3d297d68800c7b816000560691dc000a08022030044a0804a0800259009274801e08020ab0017f080108f66d004b2080001308001b720092d000c087a1490000c480420802159000a908034080e84f000618803c08004eb04cd108012080011b032634801a081a94d001cd8801c080013701a28080bc09288800ca05619c02a01f5abc003209619d1000010801850a3e0000a08010030012cc804a0800fef572ae8802e08005ad0194f4801e14ca60003e01bd6400120800dc7012140803c2548e80040086e4c70000a880d808082bd0041b8849407963000a808002d70087208016080010d012534802003da7400661e8c68001e080121f002d9480240f3cdc0004081e71500090c80ec080028d0089bc80121681a00036080594d000f5c80100800b15001b0c808605568800b4080226300a7e0800c03f6f8000408004250318c0803c,
  0x8002f90191d8800a37b03c005c0819025000434801e08fe70002e0c0c240014220e5c00822abb38003e03ee1c00be2507d001c82c39a0005408567190001f88014081b4af00115082f801ab20013e080308502f54480080800097222f3480463a3ea8003e0aa4ec00040800e870041ac803208005cf008f60803008004ff00878080843148e8008208005bf0038ac81fe0801ab1023328800808004695411a8808208003cb0b44a480620805227000be080540804bd9005c6880120e2744000c0b224c001e0ad080004c080184303b628800e0832b4007c080063d072414801808018d110c38c809803a4ec0112391cb001aa08facc001a08004434433d8809608001c900b914804e080052f02ed0081aa7c9c0c002246de38000e080009505df448006057ec0005e0803e33000ccc83c808004fd410cbc811808002f50070bc801e0802135007a588068,
  0x190368007439d10000240b0f167000008804e0800af301376c814a083078007607e0cc007a613bc8003008064ab0183f8801204256c01ae08001250e5b4880ea2b0dac01d602d27800fc01bc70028001e27000240fd458000c080028105c6d0801a0801ce1005e1c8024c3ff94001e310238000408fe79b000030803c68cd78001e0fa1ac002c0836479000254802409c53c002a39357800d0080b73500505880240800de7001020810a333b14010c14679c00140802fb304d53c802203b3e8004203b3f400920295a000421bf10c0034968f9400b60840b8300006880220820e0d0001ec8050081823900055c800c0802f4503855480e43949cc04da0800097048850809a080050b0040d4804a08012cd000ec880048f3ac0003008038ff0010e0801e40b5640048278a3c0012502710005c,
  0x800a6f02ee9c809c19835400e6ab90c803de9208c40046080035501617080c05c94900062080085f666c14800408002950065ac80ea08023b1009e108056080742d00cfec81627f1c8001d83d8c900002087a5c700002c802e080b6b1001230802a0515f400180bf03400183e8764005a29b2180018083111b0000a8806623d8940008080b0cf000cec807001f59c000e028700002a4cd63c001c13b1bc00208d780400ea229f60059223beb400200805ddd0058b4801e08005510115c0801e08004630135d4802408c8d0b00002c80520802fed06b058806c08002330c32408006080619d005bec80541d16fc00060800517004200806e080157d01629480c402439c02a01c44b4007e2f35e000364adad40026a10c98001e083460d000514801c08000ad080094d016765000208001510292708022081bb8300015c80ea0801c09179b088018,
  0x28e63c002a080db730006008024a07598000608041cb001b8480500911ec002e080006708005b30476d1008001feb0000a6301a4003608006170240308074080130d261028800609fd64009c08020b9003f5c80700800f4d47e68c80de08006df52e4388056080329f001144810e106b200070080112d0027c08002080a5e300090480281d82b4000e08ef4d300001080107fc11000087760200052a6e93c004e8a666000480e3d3000900800cc71758f0802a08942f70000b483661b4ef0008608147e3002e3c818009348401440804adb00659c806603ca3000a0cf6870002c068248002804258800180c16c8005008116f5001da8807056fd4802840821a310000b080049b170800061a4b34002a080021d27fc18800e08030fb003ba4802808053b900045c8008084d340088080008308004eb06201d00500235fc00060854bb10000d0800a,
  0x803607032b54803408005271e96fc80140820c3f000b8c802e01df28000e4f751c00100801525000d4480d809f06d300000c8068080199900376c8046076830004a08007eb23de0c815a08004a938b488800c1374f00012080d727000264801e43d9d0011c080cf890029a881724abd94000803922400220800d2d007200807803e3100062bfab3c00421644e8013c0800b7b2d95708132080049d2f6c6480303150b4017c70d0440024c088dc003a080038f661cf880268f3fa4021608018c7000b60801008082b1005640802a0a0ea4100000c800c1b684c00540800529080064d0043ed000205e538000a08057d3026afc803617c928007401e140000a080010709df44803008010e70020f480380359ec025e056c2001200801b230010a0840008001396076e0801e2028cc000c5598b4004208025cd0047b8800e08384470000ac803c08001cf08004190199ad0010,
  0x292d8000c1c29100036189344004008018d71a220c803e0b6378005e0802ea300f8f48006080cca70001e080180801f0d0307b0801808019310009c0802a080050b00ed6c803c08001d300a26c805a0486c000300801af3000ae080aa080179f000d3c80ae08080e7000df08046c46e6c0012046c80006c1199b80092080016101a3d48004080204703ee74809008006f11194fc80b00815f7900139480d211015800c40b6070001a0fa1cc001e2450e0005a113d340514080aa1700047480cc080091d0942cc803008013450187d4801a080011b080013901610900880803ae5000648806808007c900362880f40226b0002008642e3000070803008013070017b08012042c5c00acdde55400c00a2d7400123bde10000602cd0c000e080023b023e48801c026070000e080bdb3004d748042080052f6919f080d6027f5400500800d0304924c850a035cb00006,
  0x80187112e0d0802c4825180010426828000e0caaa4001e08179b90002c08010b2bba0008a01ce84001a0430180030187538000602b36c00a2a79c980004080136d01a520803c0800bc3003528801808041590167e880020804c550434a4802a08010af098060802a0fea1400460ba9c0006e0800b3f001bc480a0166524000e08001af352cd88178081ca7d0000a88140099178010002e4280144080db11000210829c069f880010080026b02899880025a36c400ea7007e0003a080305b0248dc8066080051baa9ee080ea0819309000504804a0804bdf00e9a8802e0806443001d7c803c086f187000054800c08062ff0014dc806e08000ef04c310803c0681c800280807381002e6880204c997800e4082f32f0000a080e4c8f58800c00a0ca80030041678009a08004c10395dc80120e59200062098674030c285b0c02ee,
  0x39e3e00006033af4001c08006c5004464805001af7400040800d2b21362480260804ee9000d48805e08011450112d4804408002d727278c80102c9de401ee0803b2d0022a88034505d4000aa0800841131e3480dc01e75c029a022b00037808000c149a13080c80800745024880800408b156300004880b00802069000da8800c080032900550080045fca18001e01a58c005009299ad00002c8030691c24000a08006850c8ef8801e0802ce1003204813208002b31de338803e3adcd4000a06a608002c5b9660005402f6a8004606db9c005001f62400060800119080016103bcc10030080083334a36080460800bfb24cf2480200800239106f04801e16664800fa08044f901080c81e8d3d554059208000bf08e950800c6d7dd8002c082a5db0008808028027d500012096abc0066b01cc0007e0800a57008034802c0800283080035f0095450012080051500d208801c,
  0xc109b000e008e8a1b000010805408088670032a8803008000bf025c88800a0800fa1005b2c80fc0c774c000c080ef950002c480e635ab48031e0ed91404180800277031efc8018c9440400120805f350015a8800602fe14004a0804ecd0007b8801208011c321dfcc805e08000b3080037302d649002610b824004ebf17100058687660004804fa100012080083f87278480020579b80070080119b04eaf8804478de8000120cb284004212ea38001008c74bd00007880140801a8900109080d00800f531a4f3080aa080c1db00433480b8080028703e0f480d209196801389d7b38020610627c03a209fac5f000008802a0c853f90000048004080055d002cdc80500e3cd4007ea62370008206f0e4004a080102156af088004080a45700a9508042099c2a700000c805acc93a8001a7c5cc4001e080015b0800265025c590040840d08003c0d60500038,
  0xced18001e7024a4003e02af70001842f34000be0671dc003c01d97c00185720dc009e051c20003408004813c07388006089fdeb00008480201e5bf40052a48368002a0800a3d00a5cc8080081186d00039480e40af244004e080c0370006d0804008041f3035eb08024080363b01bb58801808001990ddfe880f02f7f1800e60803805013c9c81ea04fe18004e080061f00288c800c247dc403f204514001248948e80050080bd71005a688010080024108002e300e26900440801d3f01a2308016080004708000650344050014080551b000c1c8058080008b47f13c802c0803263006b8c8076081ed97000708802601df14001608001cd0a54b0801e039e040026038a28003c079d5000041d33b8002a06522c01220812721003d708018080032b01616080700817e250003c0800211912c004201cec8008e080101f003534801e18000078624a08018,
  0x57ef400120801237011f70801a401b1c00e423a46c0012080064d061fd0807c285a9800440ac370009c2b9fb800220a0bfc00141b99d4002a0800b570291b8801c083cfe300006080420804ed700033c801a8212a800060800c25015ff480cc087b85d00004480240801eef009394802a3fee78000a0800af3011694800605929800ba7250ac01020b4bd0007a1e72ac04c816e49c01ce093c10000c087fb170000e881b008018770135f880063c904c000c17e0c4004c6df20c0048c7077c00aa080060d00494880040800d8d0320708030080570b00afb080140852e8000a10fd940012105db0004e02c874002402e9ec00560801ca5002800800a0242ac01a6080052f0fb060801c08004cf003408809608005030056f4804a0597e80190080a3e1002da8810a0800c413be3f482c404f6c40022,
  0x8016130e256c803802a8b4001c0843240002080017f080026901c77900160743dc00121407a8009810000951ee8d880708f674800a8080037303c94885700800fa70347e8811c08020b9020290802433c0c8007208001bb220f3c80466b8a88006e0804c330057a4809c0fd2bc00b401a15c00220a5af80090080085f057138801208019c705ac6c80ea0ea720004a06740c002a088a18001608011c328feb480086932b40046080041908004a9008251001208009a9861b1c80140804d95006434804208026cb0017608030b275400084081aa110018e8801808009c74c5f98800a0800f0d00bed480360405a8009809e348002e08001cd00e8bc800e937220004204f81c00363d309000d603d224001a23275000060840775000334809408021b50f123c809c080005355ca64805a13c05000cc27967803a808001af080025f00aa890470080290301f3d8800a,
  0x1ff7ac00082deeb400241b938c001008000650800125151405002606726800781e76180070080a8a9002d788014038fe00040032d60018601c17c004e08430f70004c880620831ec70001cc80be9ca33800ae080e6810002c4810a0ac6e800ac08013432f14b0801408008530088e88184103ec0004a060b3c0094080013701c3d482ea0800c31002c508006080195b0b7f4c80102c496c00120592200038608390004e02b4fc002a08005ad74c500801021eee00036080051b0296ac80742dbc0c00340809caf0001748470080786d000494819c1485fc006c08001cd00ce64805a080092b20e98080780800a3d0d62f0806008010930194d0800e081f74100010c80240a8404000a5f2c68002406a590000e041c5c004608002932454488080183fb800f60c28adf00000481ce1b98600040043c2000060206340018,
  0x4e851c007221c1700088081539b0004e0803c055e78003608002c50f5304804824a4ac00080d89c4005a238898002408000492a25a080420801d75033ae4802e080008b08000c10434410026083790d00052c80183300ac002a0806d3f010fd0805808001c90c4d4081640e3e2801e008011830a52c880161800007d9b26480b607f420020a08060bb01c1fc824408001df080030501161d009208003e508eb2080b4b8a6c8004612b1b400360800101080011b011401004408204370011388048080067f0b5bc88058080c8e7000318803c0800a9783274080320811ef3000134803a0819501000e88806210514c0010080121f002c1c80240841e4900003c802c080010d00fa9480220800161614ee080240802fa50050b88102286f7404b8080655f023974828e080009708004cf020819003c080083f00277080583f76200074084e5410003c880060800e090086448022080035b02bab8806608a80400620b418800a608005fb67764c80d8,
  0x2729dc009e08005ad0bb02881440801b2f00ad30802e1a4d1403f6233208001a0ba18400060803001002a988012081a281000ac480121d9de00082080009d096a8c801476de6400040265440038080033b0099ac800a5435580014080014bbb5800801e0977f8f000014806408000c108003fb064add00304d981401a4433164020a5ad5c0024608009550051e48012080013701df1080200410b0009c0800bf50029a88034021cf0001808017cb067c8080440800d5513998880d2275dd4000608010c1028ad880540808f4500fc208028080011507e150801a05e714001e0594e0001e084665d00046c800c080145910edfc803c082f3990001048120cf26d4007e0d2c68029e02214c00125cdb580006080019159c75480240802717000ccc80d20800a570b8680824e080250705c76481a238c6a000ba080a55b0001d48006d46be000180802027016590806e,
  0xc09520002208049d301aa2480660800b994244108066139f8c02b40804ded000cd481265732b000040801241003d08806008006c5003cd8800209928c003c0800727014f8c805408104290004548028083dfc015013293c00b62c1448003a08096ef00477c80a20b7f3000b0080096b0030d080b40802ccb000fe8800a0800ddb04fcbc80d8082f8d30001d4800608003054bfac88102100045508d38480380800065080006712c0a5004208000a33c884080e409fcaf50000088142aa10cc013a07ee800030080685d0008e080a60800b6f00194480181e2d2401520ef6000294086eea9000118808ab6d65c0100080045d00c0848024080003d0ffb7c800e023f20001ebf4de4002e664158001e081723d001dc4803008015bb079a94802c0801ce10c183480280800c8300725480060800c73001788804235c9dc008c7ccfc4013c086ca2700003c801250d6c0004a05176c001c,
  0x80baa10036c0801e0896b4d0000248020080021d0422e48004080035b018f3c800e361120002a0800a93001afc801c08356390002c480083f51ec0036084e4930000b8802808007cf00277880620591a4003c08006412871c48046046e000030081f00d0001e08008081b3a10003108042150a3c011eda9c1005d680cfac01dac04d7000860803b890032bc803a0800025106530800e028804006003fdcc004808021b50073e48042080062f0e140080be923c34001808da135000084803e08002690406a880240800ce52e1b70801208115f9002e24800a1fde68000c080ba53000b40806e0800e5d1608dc8036085b41100003880a6024a2c00303f8fdc000c08000530d5804802036fc14004263a67000f60880e1900013c801208097430079a080520803a7905066480144f4a4c00600cbf5c00e40800527292a24800c1c244c02a60a8a7cd000008801808013eb001078800c,
  0x830ebd00026c80720875e2d0000b0817808022310438008014080001d08001eb0a0989004009f2f47000018801e080485b00870c800e8e8d0000ba081c53b00031c80181fe2a40034046c44002c02eebc0030d75bd4000608001f31f5c508046124e0c0056356108000608000df15340c823e0801c8105d6908092da7d3400e808011a7446c1c826448000034d730cc090691d94014401ea5c001408005c9413c748016080077304efd8808c08039eb000fe0803c08008418d417880ee0806179002b14800208013910012b8802201ad3c003e080dcf90002f8800c0a5130002a095572900001c803a081c1db000be8803802d338011a7cf13c018003094c004e080050b0fd1f88034080018d1afd00801218b70c0030080045d006c84824e08652990000a084900c78c00084081e2bd0005288014abb530001c02a858000208002c5005f3c80160800761183e888056080023302014c805e,
  0x80024b0c67748002033e780018080bc0300095880580808b93001b1880208d15b8002408000499ee5d0818a05fb44058208011690019388080065038000c172b80003a08021e90007ec801e08003d70fddd0800818fc40007c0801cc90077e8801a0800b5746328c805860600c0090888edc00020801a930010c0807c16552800560807219001544801813cd5c004638a0600036080017b03840c803809c38c01f09e0814008c08498a30003948042080029506b5588016080f50b0001d4812201d5e8003c1c73e00114060f0800660801f0f0fc724801c0810061000264803c08009eb85052480540801a2f0a940483de07315801e6080201b005004802408002bd037ecc80060809521000618801417b6f0001e09b4740058022e6c00560801bf700216880580265080020080001f080033d14a45900063bd9f400220910b67000018803c7c78800056,
  0x7d262c001a08000fb01b0f8803a08017cb059f1c805001e364003408017ff01c854820c080092b0191e483661a6ac8002e08004ff08819480120801093002d48801a9488d40292080a59d00024080560b1b6c000a0800c9d41928080249d351800086e498802d606d924002a080aceb000208801e14be14000408010bb002e14801a080065305fd708070080bf930003f08084082ccb70002e8801208013c312660c801204b78000f008081890014a080620842e2f00016481120800a13014e98803c0800061080075502ba41000c0806fcb0004688014645700003a1779fc00c0586e9c01ac01e724008e52bc18012808016af0fb15880ae01da440046080244300132080cc2be25800020805c7d003aac802852ef54008408484190001d4814c0813e9700056c801c087bc71000024803c08017270014c4801403cdcc003a08000a312acc8808a1235c400e60d5f580046,
  0xa5b6000400801d4b011e20801e987f0c000e15ae38008e6d9fa4000eb4e5f0002209792a500000c80140802c0f015d6481542f1d5c000808b48400120800b15023c6880060800425030374807e080077907aa8080180800067089f9080400b1ed0001a080083308995c80648e89cc01760640e8001e08033350059e4804c02bfa4005423082c003608001c14b0300801e081058300041480320800a571d9260801608002830d3434805a08016932ca18080e6062ac400361ce608006008002f94c52f8804c08000a3080058f0361510302080fb470022c481d8429ccc00ba0686880038119b8800b4080019900c230819808374001f22c879c00d6080c2030009908018080002b08000490eee01005a2f189400140807f39016e74802e10001cd1802288038080122901fe2880160800191101ba4800808000e302df14803606a0f00018082255300148080161cb09c0054,
  0x82474b00051c807803957c009e0800709007f18808208000490c5a9c80800a179a300001480940800551337d1c81921aa888000e0b9dc4001e08093550004c0803c043888008808001cd009588810e0795cc019a084388f0003988172080c39d0048e480080800a4906d7448082080132d0a731080a4075c28012a08037ab05f3ac805402253c007418617c00120801297008fe081780802975008e50801a7ab73c002a09f3c80006080c2cf0031e4803c08b269900007480d208002590b390080cc5e7a380028138d08001a02f92400226a362000240a96f8001405f170004008000b3080016f144c31000c081f9b10006d8802c08008e9651c40802a5832d401240800b8d3c94a480600800115013b0c81740800a9908c8d485700812ccb000b4c80248c6c7c0032092770f0000108010080017b00ce108044083d8af000368802e0fa5e40036080003d08001cd135c0100980a45f00078,
  0xa46b00036504d5401f63578e8005c9ecc20004203656c00282f6acc0066080139d003fc080a808016f700417080020803325000e9c83a6afc860000e090ab40064132774002c0800935023b84808408006df02e00c8030081f8a30009a4801e0800f1740b9408070080871f003ea080540b5b48000e080df850004ac803a0811509000168800e02a874000408acf0900006c8066946998006208007b50378048534076d54006608d75430000408016080028d01d784806810781c002e01c4e80024080227f073320800c0802af1004f9880127ed2cc0062767fe0009a031aac0030d16e74004a080293f0028b88046081b5e7000e04818208104bf0001b881200316d800483490b800180a5b1bb00000880a808006494c40a8802e08232e70000e4803608007c31760d080080611c00058080850001e08a24c00420800407131670801e,
  0xf38d800ca9dd16c0018080013d020424810a0800c31008ce0803a0811baf0004d480620859eeb000028803a08006c5013e3c837a2263400060044d80006a08000f102e7ac803205af280046082e64b00056480981dc3b400300800fd3016814817a0800b03228638806a08040450116f48216080007f0265f8805a0b658c0002080263f010180800430a7e80078080016708003fd039139008c0d4e70003685841c000a0821905000330800605178c00440cbe1d3000004802408a616500005c80240802d61021fa48018080003b08000f10f4db500520803995025a5880f0080011b0a2a08828a0cd99c00f404ef5402b2041ec8000e9b52ec000c080025900c224801208028bd000fe0800a151c8c00020800f4713995880360808a8500c25c80220800f43529d58803812089800460800e4b00a68c80ce08002b38e9400801289e1b4000a0800b1b05e9c8808c080023b008090803609b3cc002a,
  0x2df10001208003350095a4804c031adc001a15eba0001211ca4400342253cc0032082022b0016f080b8080048b255cc08122080013d08003cb034a5500de10000251f9dc080340519a8005a0800c311eea6c801e080094f021fa88032080014b04f18480600800a7f005404808205454001080801d1b00c33080d402bdf8005a08011a10a069c804012f89400060808d5f00d0c880680bded800c408009ad00b73081500aaaf0015808014bd002ce080d610a094008c081b1cd001d84805e0805135003960823c0802cad0010e880d80e50d8000a0a332c0012080739f000cc08002083dd590002e48072080077901f7c881021a13f4015c02e75c001e163820005a08036e9019bf480040b2fec001e5309280006080b1a900380480a81e45e4002c083f03d00004c80160800305492f188062023eb4030c17581c01ae052290004e0802e9305b824803e,
  0x57efd0006608016930e714480020812faf0003a0806a0884bdb00009c8036080081500c360802a080033b005904801206be98000c0470700072044f7c007e1222500012086d9e10000248024130fd40038080aa35004c8480120826ddf0000d080dc09b35802460810c4f0001bc8006080160f014be0802c08010a3029d988042bc8b44002a146a10000664b65c005208003e508004d5010681002c01af0800640818a4300282083de08029f3002cf481f4086028100005c8004080221b00aaf4808c02497c00460803f79000bd080020801d8702867c8012080101f000f388016080001dbc5ee480660fb9d000b00814491000290809a64c4940008997d0c000408ac65d00006c804a080160901dff0804204745c0012080305b0424488030084b7130002088004080118d0a85a08018080166901803080980800709275ec0803401d9280206034abc05440801813022cbc800608002c501e9488014,
  0x2807c8004c53bf50006c0acdb8000808020b10013d8803c08004cd8b1a50801e08019b500213480287b4bfc0170235f6c001001bedc00960800493022b18802608003b900f28480be1b5370015c0800b65006e2885840411d0001e2f4ab4003005ef4c0048ac62c400160803847006c188038080071f010018804613c6bc000c2180ac00423af8600060158820001a1da8e400160803c6503690080140800c07047d08806a2048f400c0080017f176c7c80260828487000148803c0800241007540802a1be02c00ac2b5c840002025af002101bd07000a888b9e001f20ce22910000048078041fa401800809715000f5c802a0808e7f004e5881620802983003d24818006262c00460817ad30021a8806008009f7053f888054082096900084080840800e210ce5088024080366b00087080320800a85370e4c800408000951e572480ea,
  0x2c3e4001608000a706b6d080e408001010144d880de08041bd0057fc819806183c0554080adc00360818527000128802429afa0001c080fa7b00010880a808a1aeb000078803208032cf001b94802a08048130006a080060805d5500ce44801002f8ec0056080035b2a488880360802c2f06319c8012086140500005880421b7f7c0060080368b000784805a0f6700006401c8d8005a0800bcf1e6fb4803003e06400380800869002f1480640802ed3003ccc802a0800e6b21b35880268e44d4007c0846e8f0002f480060834f090001c880685356a8006012041800100800dc706bef8807e221c94013a9a0d18065e080019910e6b480060800cb3001fe080500ea74000640d1628000c15b2e000121446b4001e080000b239880802a0800a210616a48002118bc80012a5272c0046081059d000108801208004271331ac805a0efe2000862ebaac0126,
  0x365a5400c8722654000a08024d9007050800208015bb003dcc80ca0800a5700ae48806e080023b73487c80162415f0001e08002f901563c8018095e123000024804208000a71b6000806203062c003c0ab21404c2080010f06b6c08058080623b023310809808002cf0145a08028034ad0003007059000603f9450003642a854000208143950011808058080006b3d3770800e0800cb500d57c8010356dcc005a209fa0003c08039b30030788002085e42d0001f4805e20722800180749e8002a08007ebde150c828a0800347586b50808a089310900001c800a080024100db18804824e5c800ae5a87e400180801d23032a2480140e5b7400160801021569b68800202237c003c08022210011748076080004f0800065084211000e080023907dd4c802204b45000420803ee7000e1c803808001673be4bc805e080004708000712f2e0100060551040020be74d4005a088212f0001008012,
  0xe84c8001208b791d000014802212f510000809b2a0001e627a84004e081caa50007a88012dabd840010080c61300563480180801ef7108ec480b6080332f02cc1880120892a0100002c804c08053f50073ec8012080064d068958800c08164fb000150801a1a85ec00300807825000224800c080692f01598c803a022e300038049f6000180aec10004c623f5801802639b8009c100000b080002f8f226101225ba9d400d8081589300044c8540588aac00b808151db0022bc807810baa4001e5f16f000200802af1032870803a0800ef962ccc4800eac2200003c080096b067ad8803c080139d1850508012bfc1ec001605f3400030080033700d3e0800805afd0001604ff740066080121d10a6e880c00c601800440807bf1005b30806a263b74003c0700140018027a1400a20644d00092080042d00b7d4801601d7c00006,
  0x528cc00d4b4c89c000a08005c904144880261053340028080c6a1009714806e08001bb080048b010281003a08003010597548026279640000c0814f9500156880580810337002658807a2fd4c40102604400004c0cc648005a0900cc00380805387000e24800c0806887000bec8006080503500f560803c083733300012887c0080107942c918802408010913a40a0809601d7b4002a080281b0097e0802c080e6ab000bf880220242dc00680800617015fac80103b64840014021dac0054042d0c001001a9c4011408be8eb00006c80260290300048080060d0261e08018c5ced00034072ee8009008188c3002478801208000c108002e70b226d006e04ceb8000c01c13000581f09e0001e080405d000a74806c0800aa90c6ffc81521157180496040f4401c21caec8015608011d100d7f4806009dfbc002a08000b3032568801e0801ecb0046bc8032,
  0x8d9c8004096088800ce08019c70073dc813695e7a000300800b4700dec0801447073800160918fe500003c802002b12c001c0800d7963f81c803006908400200800f590089bc8624080065500be3480060805cdd000580804c080138113bd388008d618a800060802e93008aa4802201b408001a9336c400040804969023cdc8042066498003c0852b2b000390800c0800265017778802608000ad080015b41e035010e023750007e6df63400548b76cc00d20801a931ae5e88016d05264000c0802fdd002754805a081081700021080500762d00010080c6b9000150801e021c840050138874004c0802a250234e4808a0801633003c18803801d638000c038540010e0800b9b00332c84ea677f10016e0c8d9c001a0b4dc000406daf40001208038c500d64480120802bfd0019c8805408001150c2f708024080085901c54880120800e2f5cc85c8018,
  0x8001070c88b0801e0abd8c00141c528400e208003a90147a880f00807ebb0010688002081da0700007c8012462b20000c0800b6f063518814a059f6c004c4cf34400248eea14009208051e3002cb0813e26a3c4005eaa7108003008031ed001c98801802449800120803173006b34801a080b5730004d080720802a8900b014800a080a10b0008288012081ee1d000654801e08019a9033018806c154c20001409d16cd00000880345a6f90001e080b9830039e4808087a68403420449b0005808159970001e0804408f004f00006880484f2ab80022080358d003834801808000950271d48006080357d00c5b880ae080033b168e1c8194080025f01933c80fc215bb4023474dbfc0040080010d297a74803e0dbf280004b43d2000a211e55400a20569e800121db1f4002c0803dc1001294801c108e7c003e09e15fb000008802e08001250807b48212,
  0xc67684000608067ab0159c8801c08002411b0de08002491984002808006b903861c806e0806b05018fb0804e089d7c0072080078b655e70803c64e658002e08004a302cc4c802008311bf00035c800a081d08000e081948f001bac809a03dcf8004abc2394018408006c500362480b627bc50007e08738c700013481fe0ce5d8021c08810002863e4984004e08029ab00394880120800c110cf6fc80a89538a400020800151080035f01f361004e4d026400468f692800180847b75000108807e346404002a080021d0dea08803cdcdac0000e1a66a4005a0800d01002e70809401eaf8005a080f31900015c80561e1a4800ca080086900fa14801408bd601000014803608001b1068e40812624325c00344af844002a08149db00094880200b88e8006c080b2c7001ba080be08091d900750c847c08021e509eaac80640803ebf054e3480cc04b1ec001e,
  0x76d93400380805903001b2c800a178380006008001eb0a26c0801207ef9c00060800bc31647f0802408d101100007880861d25c4000408000e9080055102472d004a080351d001be08166080399b0184d4812c4933ec032a0800cf10053e8800c90c1b000240ea2e8002008002810067e880a8085f2cf000038800c0800ddb00afa080307276c0002808b7bf300009080600810e7100015080e408be207000048832a8b107c0038080b25b00b9cc800408003e592891480500800e17470d7c800c040e14005a08006c5002d7080220800b2325dd3c800208002410df0e880185514e8000608003d10109b4801e08031db000eb0801837db40000a08009710074348014080b0fb005264809c08013d9012944801812bf0c002808011f5077bbc80440807e41003d1c82440802185148c5c842608001250336f08012080164f016dc4801a0b8f5800103ab70800369f55bc0002d96fe800360800eed02c284803c,
  0xd6159c004208031610008f0803cc2f4c8002408045ef01b6b0805a040a44004e08003e5005800804c084ce85000228803c08006cd704bb08750080010108005ab01437100260800a7b01925c8006429658003c224f8000101260600026094697b00001c80ca08000c74cba80804401f618001003d72800149b6170007c191598002c020ea0008a97c6c4005a30df18004e082914d00037c800414c34c00420800139080018503c6f100680aec20003a080009d18b1cc802a08000ad080059503c679007a080003d771be480f0947f2c0036080199902858881da3ccaac0204080f7cf00615480b80a5bac0008728c74001608005030065108014206158006c0809c2b000cd080463683640096959d1800322342a4031e1e68980022083e0ff000174805603e70800700800b5d03fc78807a080264b0026b4801c080040f061b0c80480344dc0024,
  0x8024cd0006788012080a72d0095c4801808e734012208003a976a12082043fb6c800f0742d1800300802267084308800a858ef4001e03ceb8001e08000b5085c2c8024080051b651cb4800819231c008212b730005c08000e5080047f01f94900f409f3f00018080214f01b1e0823c0809da9002c4881860800ce31a5e74801c080048101b3548062022420007c14c5980006080069d03b6648008180001d59bd74812403e9f4003208001b10086608022080033500c41482d0030abc02660498100018342ac0005801f770001231a97c0050483224002450406400101b4464002008012730015dc8028080055d067fec8012cd2f30037e0800c730067ec806e08004cf039ed8806c0807d8d00608080100e66a000540803775000588806e35449c001204f178001c08001f7545e8080200876ea100014080b8093de3f0000308042080009708000bf01836d005c,
  0xbae59800ce0920277000044801c630ffc001408002b313277c804608d3a93000030804408c361f000028801c39b0d000380800d1f0070c080f6083a46f00033480d002898c02cc0c263a3000004809608067190021b08006080493d00139c8016080012504f7288056399a94002e96111000300c0e10003096573000806d4150002408017770a86c88004087a2f7000060807e08d186f000084808003b8dc022808038dd01bee4823e3128580002084844b00008c802801d4840048080094dd67ebc802a08005cf08d4208074080092f012db8807001f038028a50f5e400d8427aec007008032b3000a8c80360808f450005e8804401c9400076080a6b5000dd4800e080295d089d9880420b066c001263e21000288355c002121b557c03cc08003fb03992c801c03b51400380dc79c000a0f38e80012021fe40060b24acc0036,
  0x35c91c033008004a908006fb004efd03240964ce700000c819a032c00001c08003e5080089b004399003011758800080801279009418808e082a5b900012c8002026248000a065e7400c8261c4c000c080d62d00038c81120800059080018d040d29001e0800cf700d824800e0807a0500220080240811aa10000f88046080228504fbfc804a52242800104f942800020812671001cfc81c605a82800440292a0002413665800cc08000d308001250cae81005a08a7ad100002c807008013af000c0c80141101c400c60802527001e98815408036370842d08030145b90003602244c049a0837b670003b080240808021000dd88016b51ae400b40841a1100003c804a0800c5b01456080128066bc000a0805ba301b258800608012cd0057cc8002080f4ed000118801e0af334001c065ae402940842e3300017480149959cc00b802070c0186098a6fd000018809e11f7c40004083b5430004d480ae,
  0x751e800580cfd680038080044502ae9880060801a89002ef480280803c1f004a4c807802e89c00e025aaec006abfa4c800120802e19020064800c08002e74c002c80180804be50385ec801404843c002808085fd0010148012256b30001a080015101a5b4807207bc380052a717bc0042080267b000a508012081157f0001748074140dc402380804a1d0017f4802008006f1871ad4804c080038b01caac801808001cf080041b022eb500740800043080011b0ac9cd01300837ccf0000848036080363102af48804808006bb020d78813808003f1009a08826a080006b080009510e385000808006ad003014802a08c274d0000a080a24fd81c004cb0fea4001a0800b0303c3b080a625ec84002c0806c19002c5483421bd77800f40801391022500801e21f7bc004208001a3011340802c114ae8002a081e0790000ec80100800e5d0041648012080044f0065d0804a080013d016a2480063e13b00024c765f80046,
  0x8008ad006cb880340800abd06b1f08042090dbc00ea447c180326080867d0044fc809a082774b0000d88176087e8230000a4800a0800ac1d20d38804a080033b005b34802a1b1150000a07113c00240995ac008434b54c001a080d5ef001bc8800c08015c10042408030080181d064a20803633473c003c08c58400460812bed0007b08026971fe400343d57ec004e08028ed0497a08098080125f00169087d2878b2c00c630fcc000c808000e5080018d07727100489d85e0002e2da4c4000808016cf0177a4800a08008f9868f20800c1a5428004429d58000460387e400542cbd04001a178208002808107ab004b18800e0800287080029303ce0d0028080044343e24c803c08144e900039c80420800a8500882080200800dd5007ee080340802db30a1d488030047dd8006e0800257651134803a08070ff0015788032086806900007c811a0800469038090851c71a93801b0,
  0xd8584c0064080042d1d6424806866df4c001203c0f800a008ab4ab00001881c41c505001aa0363bc0016080fb750006f0800202587c004c44f82c002a084ba5b00006080a2080d9b500090c801208000610b8c98804408006552b01b0805a0800eb701705c805a0807063000b18801e17440400900806ef300592c804608002b311d72080aa0802c0f0561ac805808e6e7b0000248008daa05c001c0800e095f4ffc80508de58400a6080006d08000ef054c4901520804417026eac81cc080080f0e712c804e0804de10004b0801849326000a408000e508004e10153e9046cd6074000023d3c94002e08025ab0006608060724ce0006e0643cc002201c0800002c5a314012409744c0098080204700542c801e615f9800969cdffc002e0801e0100654080260800679009ba4802808166af000cb4803e0ca288002a080611b0002fc804e089919d00002882920805999000d1480fe,
  0x800751a42440801202408400300792fc005a034878003605b17c01b608253570001508386080139d002a64800a23acf0004e13ccec02d20807051008cb08024087307900002880041ba68000620833d0300010c801209024db000028800a0801f0f001fa480089739b4002a080075700226080dc06b508001236c81c0032145d60006408016090113b8800c080001308006fd11940100d4bf8c5800840800a7b0035f0812c92f948014a080526d0065bc830008282d900007480060800f5900d528803408000431185f0803c08d0180002060184004c0800b6f002f3480183ec6340062080732b00dfe8800a080035f0de0e48044080010702280480b80ae15c019208003fdacb2b882f60856ac00462895c0006630adc400360e5c38007a08001b12878b4802808016750d9a94805409bea9d00000c804a08229f300042880ba0811da700470c80400515940020,
  0x80359b004d58800208092a10011ec801047fa8400720802d3b008c40803c1f82e80008279598002a0804eb300086c806c08004931212f4801e08d686b0000508012020ca4001e080055d003d10809608bbbc036a0809cbf006d50800656f7e4002008002870ce504801c083138b0006b482ea080264b000e088330080050322f58880540801e3d00899080184cde6000285676900006080009dd50f5480060800eb90066a8806e08000711f74bc807c1088f4006208000950dcb208012080146f03bf9c803c033bbc000a0800a97001d10800c0c0138004204c95c001408004bd0c584c800c080d3c9004114803a081a1d1000420801ea4b0d400240c573c012c452ebc0006080312d049188809602e82400620f036800240806251001dc0808208020e7004cbc80060800d130788708026080c8ed000734808808007d306495c801e0b2ff800a8080011b080035f051b29002a07eef4005a,
  0x800c250034648028300b7c000808002931386d4808a08046270182a88042080136d00127c803008009a35a0574802e08f62800201f6eb8000c080efe10003e080160801b4f074eec80142ebd0400d208001b10088e880d001fc3800505928c80376048edc02520802b55072ca8813e080108757e6948014080044904a95c803a08002bd005ac0805c08017c90976a880280814363002e688012080006d08003b305a9b5003801f20400d208000ad0440008040341280002c2750c8009c08001993149f080340800653004998801408002f908005cf00bfe100281ac9d0002613abe4005a387a30002a080c7bb004894801825393c00300800ad906302c803a2b2f78000c080064d008a60812e0610dc03160800a8b00181884fa0354c400400ca0d4003c2d4c7400129571f8003605ab34002408035ef000b04805c086168100004c803c427d74003a0809d3100087080b4,
  0x80118d0014c4801a6a0658009608016af0a049c80400a8ec400a8d0f9d4045208020e70f1fa88370179e3800321631d4001863a66c002808eef6d00005480440845db100010480220818413000a38801a24d0c4003c4850e4003c080663b01ed0c800a080006702de1080320822bf70003d480c64fcfa000160804b3b002814805c6ed1f4004201a19800ac044ca000141dda5800120803f59009b6c803c024cf4000608011a1017a10805408023c9110c088010bac8e8001e4a9f1c00540fcad4004808017f30ac38c81262455980306039b4c0180036a2c019815767400ea0807f630007c880568ee194014e089a81900003081145ae2680044082c11f000100800c080cd93002918800c01f330002a713a7400060801a030016308018080009708001011d15c1000a0805123000b4c801a3751b8005808003c76e6958800e,
  0x80028100792c80f008006a10bf07c802608003a1080063d006261025213e5740264085f411000094800608041f90203c880b8075108002401d1f0000c08019790013c8801408075a100151080781c2200001c0507a8003655a8bc003c0805cc30010bc8006080089b03ee68800808000f108002bd0135f9023e08f408b0000548044060cac0028791b5c001e05b8d800080811abf00146880220800607435f248024080046900348c804a166a3801ba0953040302144ad00298081c9e7001320811c28b9680012125f5c001c0800f6b002484804208000c12aa8a8803c08007f7037d1080180801c190118e0800c0864711000078804406cd00002e0f6bac00bcd8026c006a080098501e6488018da23c8003c07d6d00044080121f005c08802808000a3080020904f21900ae1075ec009e08006d9005540802a10630c00120804f3f002708803c08015c5004f30800602764c004c,
  0x80029508bc2c802c08705c70000ac80fa03c7500012080c17b000714804e08002dd0800737006811002c0853ff5000188801c6a8f00001202ba34000c28a6dc004430f5d400ac08000a3033c6c813e080076d004b788026082c0f90000f4813008001bb10a2ec80b6d0ad100018057c20005403ad98002e4663bc023a3a2f4800f0080027708242882f40b3d60000808005651ed2d0801e0802ccb0010848046084f0850000a8802608308cb0000dc8018080346d003b54801c2563d4002608065930002a8805802f65800060806dcf000cfc804a335318008e08006bb03ca8c8050080010f01c8a4800c080132d0011a4800c06626c00042af3cc003808010030572a480100800af18bd9f480c886011401864d744802c4024830001e35521c0022029550003c08320e700010880206dfbf800121682ec000a08000950191a0802a1756d40060,
  0x21464400f8084cecb000044800c1d9774003c561304001c080158f08b3a4817cbadf040034080092bd99a34820c02eafc00248c8bdc001e607fa8008a0f676402be01a588005a01b9ac008208025130683a0801808007db00c450800e6bca04001608004930248b8801808143800380819213001fe8802e02a24c0018cdf8cc000804f78400e208000e508005cb012529001408f03e500004080be080194500330c8036080006d43bd988048080742d000a6880320cd35400c44e348c00fc0f222c01a407cd4c0014080258d0577b481ea0802e85009d2080a2080855d001944806041cbd40008578dec00183e3414004ece3ec0000a08be43f00003c8030080074f039e94806e086c7bd0000b08018082fac70005c080d20800e950295c482580826fe9000454821c0804d8101ed9480302b22e4000a01be400096081f25f00021c803c,
  0x8239e90000d0801c0800a6f012318802a05e32c00320803ec9000b8080580991b0002a08001b10558e4802a5b48f8004408469e50000e080420805bc9000b8c802a0800883001a68826a03b51c000408001cf3e568c806008004d5233f1c800cb3f13c00020800067025ed0c04c14c1780006080669700095480c218776800180836b710007e880120804df90080d4808208000079bbb30802a080518f000444805a0e3bf800740800b03009b6082a4ae5c2800300800cb901fcc8804261749c014a08008e9100da08188080025f1a6e9080220808a6d0010ec8012061de80014023ec000240805e2d0011d880600808f8300f0f88046080044908760c80727b42a803d4080052f006da0802208000b5927d8c80302b70dc0026083c48b00007080100d10d0008c0802335046328801e08006a106e25480220803bcb0010388068817b3800100800d03002868805c901eb0008206e33401f8,
  0x808bd500022480482694040198080011b08001a507fd850372080a3f10023f0803a1573440014060adc002ed0f248001808000670afc3880720801345018414800610e6d800060800f472454cc8008080343705b60c80949401c4000e2020b8031208000471f81dc807071793c00ec0248e40052080002b14f20880720815a5b001a648086188488000a03992400361f930800266634c400760805047017970801e080587b002fc48092082d8d70000b080120aec64006601c40000c4124b4800180b3ef800aa083c2a70001848132020ad000fa0801af300fc6c82a8080100f11ea54801c75c6e4000c082a83900021c8002a47c08002e09048c000208000a3080015b0a0259003008002950c6a58805e0898711000054805606d2b0053208017d500321c801a0812e41001538801c080074f9daa008042080059f02ee84801e08003d10a5240800c0800b5714e8a8805c,
  0x121b68000c0801543002cc080420801645102a34803650aad0005a0854bf90000948388080097174a4ec814404074c0038cf016400c00801d390035fc804808069e5008c4480660801c7301a5e880420b70ac0294111214004608000c5875a0080120800511260a2481be08008f900d0a08024080055d1e30e880309b48d8002e0800269007a34800601bd50003c97678800260807fed0006dc8010264234004a080013903a19880709dbc7800020805e1b01127c8046085161d00004881ce0807c3100156c809e08001a500b87080481c2100004c9b7a080008080149f000bc8805208fde9500003c82ee0805f5d011e6881f2086b35d000024802a08011a10857a0800c061c980014080103f014020806c0800af30324888012096b3fb00002c801608000e5011b98802011a1780006af8884001804642c008a080283f023348801c08005e7362010803c0803325002088800e113c740024,
  0x8005ad023ebc80920834baf000058801e0801169351bfc804208000f1080013303d2e900220451a4005408008e100bfac804a4fe33800160b184c00540413040042080031d00c240847408007eb3ddc58806208035b70037fc8012080decd00037080180802267003dc080220800be903cad4804a08018d900c868802ecf179400c008002f9010be48066080545f002340828a080010d08002e306f2bd008208cd53d000048801a08259f1000214802a08019a900302080187628b000060800925017ad4800c080327b09109c819808078fb00b9b4804808603ef0000ac80de0c845000040c0228007812205800d20803fdd025ac4812880089c00e244ade0014a0800443003e94800e080be790074f08010d73430015c08008ddb00d788020d3e39801420802ab9094eb480a208210f10012f0818c0ba018006c6d7760000e080ad5f001424801c08086d1014f64805408004d50ea834800604f8a8000210b73c001e,
  0x8080f500632880900c9fe800480803571004e98800c08002ab14891080240a6618004208007cd0030048018300f2c000a0eb2c0002a085f29f0000b480120801ebb11e788802424e10000260801ecb0ccc1c803008030cb00062c804e0800ddb006548804608000e990918c80064205a000744ca10800ac0800425015d20801a0d151c009a0bd228001a0958cfb000034814208001dfbb1ac0807807611000c60802e0706564c80a457457402a402b56c0090b71bcc0026074978001671456400121e3138001408011d12f8af080960df3f400ea168b3000180800fa7228e60800c080c34f0008988034080795d017be0801254d224005408000e90192b4826c082664b00040c8108080094d06dffc814208012530018d880da0800d6916bde4804c08023e3000a5c810a0acb9801a4198d40002808003710040b080840848ca9000138809c08001bb5cce50805a,
  0x1b8a001cac2bebc005e08028070065d080b0080166f0c2750802e08024d9000e94804208ddb000440831985000158802a098c2400181e037c0036088aeab0000b8802e01e1ec0060080003b08000b304fe0d006e0998e0007608039a100b304803609f3d8001e0801f1b0cba3c81ac26852c006408030df003624804a424978004e08003a915848c840e13916002d0097b800016080026555ed2c800c20ab1c001258771800121800011663564802a2431e00012755db4002c7635d400581928f4002a84a1a0003c4e81180006021d2c00aa080059508005c9007b99003c179170005298dc24000276a128001e12895c00220804faf027cd8805a8e45140192046230000208216070000f480340800dd57c5bf4808008394fd000364804c08001c10c4e0c80380dbbd4004c082d70100012c849e02d6a80278,
  0xbfcc10025803c480006c3ed438006e08060cd0011e48018080a5c1001ef48022640ba8003807a3980012cc6724003a58b1500098053060004e08004430f204480280800b4703062480184760dc00080390dc00d208028df000590804e08bb1400a8027ab4001e0805dd7000458813008001af0147d880020805189010cf4806c08017f501d28480160800e2724c3c080cc080c0b50010c8803c274cb0005c07e068016c080134504dd60841608002bd2a10ac8016080008b08001f70566b900481c9e78006008012b315da8880a40800463c83b908088,
]

theorem S0 : RSFrame.seg 52999854000000 52999854996892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510500514004114100410414410114510514514114110114514514154554555544055554555555514515515155555455555455555554515555515155155555515154555555145555555155555555455555554555554555555555545555555555555555555555555555545555555555555555555155555555155555555555555555555555545555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999853991808 0x0 D0 7529 = true := by decide +kernel

theorem F : RSFrame.finOK 52999854000000 52999855000000 52999854996892 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510500514004114100410414410114510514514114110114514514154554555544055554555555514515515155555455555455555554515555515155155555515154555555145555555155555555455555554555554555555555545555555555555555555555555555545555555555555555555155555555155555555555555555555555545555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999854 * 1000000 ≤ n → n < 52999855 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999854000000 52999853991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999854 <= b) (hhi : b < 52999855) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999854 52999855 RSData.cov b hb hlo hhi
