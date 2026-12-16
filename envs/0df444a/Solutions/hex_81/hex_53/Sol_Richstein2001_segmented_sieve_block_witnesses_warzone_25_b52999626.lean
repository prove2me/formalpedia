-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999626
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:10.405619+00:00
-- url     : https://prove2.me/submissions/87d8ca84-018b-4724-9cf0-a4440898ed0b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999626. Every even n in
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
  0x802c41004494801a080be5d002750800c080003d08000b3295799008208009350a044c80120802849015330802c24824800600b2c22b00000880404eeb68005c0909c1f000020803025e800007608004ff05a3fc81340800cbb006afc801008050450103448050046eac0024088353f0000648030080030101ca7480480809751007814805208001f32ab01080080801e4f006e00800a0213540036080a06100018086a40806c91000bd8802201c8fc000e0b4b6e9000008800c08000f1016340802e1d130c001e126fd8003c01eff000140807877006568805e080788301b144809208079ff0198e8800a08000892912c48014080244d0021d480300809e23000c7c818a08004b101ff388002080f7b10049dc80100675fc003208027ef008c508030aa5c700006081c343000f5c800a1c87b0000e080bb5b00a1bc8018080037700c58c8016064e18004a080022314ca14804c0816bd30000e48042080011b044d188032a1f1bc1636,
  0x1a8bc00240802b33073734802a080110519dfe880300800035087b58801e0800757008574c00c080040f0b04b4804808005ab01551c8012085c4a70000f0801808190f30018c0803208007cda2364c80fa08002bd0197e8807e0809b9f00f654801e08001bb010d1080c0b43e700114080013d6d1f88806e34864c00fa05ab5802485cb01800ac080080577ee9081bcc0598800547cb450017a217e2400020800aab0028e880065e84c400784a55640034080b8f9006234804a0835ed90001c080424772b4000a08824800c27ee6fc005e08027af0015a8802008120370006b8807c08002e700a77080c809f22000d00f7b00000808000f10886d080540800281037b9882a68b78dc00160822e65000330803c546d08002c08001750116008052b87f7c00aa080281f0b2ef882740800823010aa0818206e0cc018a5cc1d8000e0850fb100005c803c1066540028,
  0x80abd30024fc801e080017f226ad08084128fb800148b31c00036335ce402c43c1b2c008e080041b0299d080140801093008948805408405610005208040086200900006080120800ae506b81480720803b590052688006080052700369c80de931dd000240803805005a1882a2188f5c010208059db000280814802a090001808008590180c0803c2237e800300808c17000438800207ef7400300806fd700141480400821097000c54804208003d10e2680803608470bf0002ac801e083e8b50000a8805408000f107b210802c01ff780094a700d0004874b4a0003e080546d000304801e0852187000068800a0a0b03f00000c81dc01da74020a42807805520801349038c54803c925dcc00127cd6a80052080021d6fe07c8008080760f001ec480420e2510001608001b702bfd4802a22d3d00020080023b081070805a0961e4000408039fb00135c804a0805bf3002c008046,
  0x802d710127cc80064699480004080103f012c30801a0b09b40066024850001e0808e6900056c804205c4d0000a8435f4000c080032b03a674804a08003fd0759b08030694cd005b608002ab00764480b410001010912b4806c7de9140006acee880060083fc970003d880ea0e3cf401fecbbb480128080108505798880126b4a6c0010b157e4000c02b8cc000813a20c000608b4941000080801802b2d0000c0f98a800404d002800440818341000790800a080607900ec94804803414c0032092128005e08077d50169bc805a0807e73006918800e043aa400d80345d4008e06d0b000440806409005ea881b008001bb02811883fc0800af10050f0800c0346a80028cb110800ce080d2bf0002cc80162e0a400026167f8400040846b0700039c80060800337004da080143651f8003608e6540010,
  0x347ca80052082b82f00012c80d208098a700087080020804ccd0223c4804c080098523b22480fc2dd9bc00540800d2100cc5480b008260290000648180080eacb002efc80220847e4f000090800e01dc84004c1bcedc002406fb7c0032080011902d830804008003e5009210808408264a900007880721000035423cb48024033fcc00480801d3f00447c800204ab48001c0eb5300030081e5b10000f08012080429d0005948038216c4c009c080095f0782e480ea0e84f000a60800f6b40239c824c09a854038606c5200016080628d00930c80baae7080000e02c8cc0030026da40040080012502fa3c802c080094f4b529c80421a1f98004c06f450003608016f9004c5c80420803f5f00b22080483ad25001a008024d70031f0809c085a22700005880100800b510210488036080bd4003208011ef0718e8805e081c3c001a8715880036080042d163a248024,
  0x87be690000548072080163d1fbd8080900800151019020803e01d4dc00c6036278012c08001370c6500804c08148d300055880027849fc0028080c383002e2c80482e70f401f4081bd7b0002b4808e08000c15d5b80805acac3ec01080802c590083dc80de08000b50ec4008020120f4000dc080023380f5f88026080664d00571c801e129580003604916c0006092ab8009a08f51400500b96fc002401e8fc001807cb3400241b6124002208cc70024c97e5580062080cb710021ac814a01e8c002e8080260f03fc70806a0800f471229c480c2080405d0020c8805e080563f00bdfc800e080e1d10001c0800aa075ec00666ccde0007e0800043042c0c801208004cd20b4408014193a68005407d1100016a466ac0026034448003408004810054f080541d07d8001408001eb0800277034c4102dc0803c1f009ad883720800d1301d9248006,
  0xdc5330006edbc6c401c80e068c010c037b6c00f60868fe9000060804a1f5e24004c2207dc0042150db00014080294705c698850e0ad67c007e0800e35001770802a3e5eb400123ff228004404531000060800071d84db4804c0801835128874801822623c00262ea4d0004213f24400060802e5b0079008072104fcc00461dc67000ea080bc2300a584801a2e4a58003c08020c305fd108006080bd95006884808208036d101260080f8084671b0003d0805a01e3ec01de0800b5d51fea082ba08082bd001f4c803c176bfc007c339354002649f9300028080005308000670f23a10032d33c540118031d1c01400806c5b01933480960814107000460801c60e44800500802fe70156e880160903f4300003c80aa084f08004608010512486dc802a080043f00aa88801a08a65230000bc80465bbdf8003e094e1c0004,
  0x801381018dbc80fc080078b040fbc80120815fa30015908002080332b064c0480942b418401561909f803fe0800d010077b4807c0961ca700000c8042456d8000aa024d6c00720800dbd48bb78802a0803f79001cac804808017a5000f7c80d808074a700ec3c8016080022dcbc2f8801808226250001f88036080003d080006b06909d002a080032b052788801e2147c400140acae4007008000a793699c80b6038e48001208001cd8e247c803a0d665000c603cedc0002243740009408025e107ba08808c080059568e8808034084697f000078842c04314002ca080f01f0003248024080363b0028bc803e02cc180004042c6000a85c7ed000f23163cc0006892060004ed9d464002a086079700005080520800ed10e139c8038080f3d700014c8036080030102bd5080fa080c9d900893480140805945000844806c14d6c40018082d60d0005bc80420802a9d00edf88036082ff570009448046,
  0x3f0dc00481ce224005e08001c10b4c188014376ac0006a08057010084e48014093c3d90000148012080448302d0e0807208a0615000074811e0801c13036f0080a2088e01f00003c8032181f78004008024d90020288114080017f08f9d0808408005ab007d888138080010708b51880080815c65000268802a08000e54ebfe4804c08007eb05571c805005c38c008a0800ed50036e8800c08002419af6f080460761c40062069220002a0bd8e4045403daac01140801a8901c38c8026080085f0575b08012081466500049c808408012b500eda4800c03e21c00180611140078343f0c000c027704001e710638002202de64000e08003b9006148805e13431c002410c9740002080018500d1b0801204f64c000c08002c5033af48016082154b001218803ead7a04004e081a4dd000470805a0800427153404807864eb6c0060080127901eee480a24fd5a800be,
  0xa5974001622ae080032088a85d000094800a13d40000c8c8111000308b8df000166074c40014080048b010b0480fc0436b400647eea9c00ae083f2a1000060800c02c358008a2b76dc00480801e71093954802608006a3c6de58801e0800287664a5c81bc081bdc1000644802e08001cf253f6880f2071d7c003c04a2cc000a08023e3039648804a03a9dc01b6a6958800de080153701d5f4812c0807705011ec480108c382c0036080413f01aa4880080b5c780118080052f0031f8801e11958c001e08004810132c0801208012c100a17c80a406116c001cde1b84015c080c3ef0001a480b6043408017e0808ad7003edc8026080028d048fb0812c080051703b278808808dfd8000218239c0064080652101dc048012080546d0076f8801408000670b43b082260980a1300000c832a080a5a3000d5080241b13380032c8393c0018,
  0x81fba10006e0806c0584180036081320500182c800c1a446c007e08003b30751e88052080273500630c80329af5400088080022d14f43080503849d0000430e898002074a5f80018035248000608009f7010604804c0801d4b000a8c800809592c00045131d4003c0c336c00624c5fe000a808010932b489082fa4edd7403f00803cdf000cac80caa069c8000c19f3b00078082fc9900006080026750a4002e08058bd003c00806608009231c98cc8066041928001e080142f006894804a080093500366880d808078a1012508802e0800233ae5b14802a08115eb00259880327d02cc0028081e58300008480300801b230dffd4802a08035bf08019080140801c2b09ab58807008081af000228806c06df500012086e0f900003c802c5b7cec002208004e1017850802a073d34009837c9b4011a08001df3d5368825c2469c000d80800af17111b08236,
  0x802507000648811483b950003e0b47940040080163303f024805a0800c5f103aa0841408025b1078018800252295c00220800c9d039450802408005518db23880200801ec10104a8802a0801b4100467c80180988b1900001c8006020128004008001f700c58882784cb7d800282b351800140800d5500311080542194e800180802e19059d38801808015050580b8800c6360b000180bd22000601689a0003008002aba55c00801e080164f04723c800604cbe80070037c0800800800c3104958880881456c8008005d69800e20802fab0009e4803c08009ef00ef7c804a027e1800ee080005908000c50a14b5001e08005fb1896608162080204d016854863c9c9c6c006e77e048001c4cdcd0001a080374f0045a48042080010d14d81880b808449e70000a880500a1fa19000008803c08243af0000708004d6a3b800026b380c0052080015b080034700b2e1005c08008ad04e388c024,
  0x1d2c0003c15d7a8007e080782b0004cc8064672f9c00440e81b400480801a1706d994808279ae08002c0818d31000290804202026400d6080d0c100162080a208004ff007bfc801e080028350bfe0805a08009a3001a0480c80812e4100134c84440804f8500100c82460704a80030081ae800421e874c009a0800eb70594308008080147503c6e0814210002b303d6148066184cb0004208006170025bc80020adeb51000008801c0801ca300e790800c0724f80006080434f0120cc800c085e0390000b4801e0805deb00cdc8808c0800833001cc0814808005b3003270803270a284004004feb4002002476c001c080d3970006b4803008000f101820480180a2d4400385f878c001610000e521db1880027455ec008808192830005dc8066a0b07800240800043489000809008113ab0007e0800608f4cc000602a0d800600800a9f0d063881ec080534b001fb0803c,
  0x2eee70004e0800043080023b036a75001408083650001f4801ca7724c004a080038b73eca080580289b00096025cec012c0805ddd000bf480d24766e800080d50b8011229097c03f8174fac00b8026d24010a6a1fe0000a080c989000204802001ba6c003409965400023d74a00040078ae0003808008e1005bd08012107f54006a08001610e3fe880181f8dc80062080a061006cd4802a0889cb9000070804c15aa8800180958fa500001881220819d170001c482ce080fc650007f8804801a5c8001a0813b79000b5c802808000a301a64c8048967044000e4021b8004611f34c0504080032b00bed4816a14bd60004008000c118e6a080500801ff306724080063defdc000a0c3d200020080158f0060a0804644d60c00140809a1b00386c802a080007f080028d096d29004c0802c570012c0801408000df0dbe488030a9d278003c,
  0x43de2c0054080036dac92248012080341906a06880f2038104005a0801e2f0115f080121202b4001c0513b4005408002e74f8fb480120800859007788800cac461000740804c07000608806006a1c800760c1e540012081607f001d88800c292ce0000c8db2f8000e165a04008487277400160bc41800480800fb3323fb8804e714474006e8f573007500801b370015708060080698300d57080280802e0100294080780804561036e70803e1d605c000a0803cdd002c40802a15c0b400244021bc001808017f50009b480064d16d80002c84cbc004608008210428b8801e08003770151ec805c02eea40022830ca00006057b1c00360804f91000f488072081bb1d000aa480140800c41040d0c804e0db38000220800185009fe4804220848800200720c8003a061cec00080c38e400180912fc7000044800a,
  0x801ad700085080060f98a4000a080017b043a1080d21a4b4c00f636fd80000e06b32c004e908368001e27358c006a2153e802b808000ef01792880ba08002a500ede4800c08005ab70be4c80980801b590ed9348030080163310b70c80340803335000a44803008002811df51480260802335001b58808a08004eb01369c80ba07ac5001a29f88bc0192c29538013e080a10f007e2480d209949800060800139080021d080c05000e0a6ee00028080026b038010808008c4d09000050802a080005902971c800c14605c00240801e4d0066bc800c038c9c002a08010a300119080b410445800361da514002a181258000cc9b950004e26a2b4000a058980001208065ad0038ac8002080232900fc5880b208010c90120b48056080d745007e9880b40426a0009a0801369007074811403b64c02ae11f378029e080bf330015cc82420801f0d03d4a8800a,
  0x3dc24003c08002cf3126ec8022195828008a03af5c006e39e018003c08062db002120807008001bb080020b049ec104f808000c1016650835c08e8f8000608f1b65000014805201ffc800b60800355004cc4801008016bd0bab1c800e169e400054080363701bc28802e916b24000e0899fcd000020805e080890900075c80440808af500c01c800a01d44800300800d1300aae880021770dc000a080015d71e350803c080019901fc98800e1071f400728799b8002a060734000a08047fb000ff0804408008690138e8808401efa0008e08009715b41b4821e08000e508000f105e98901e62447e40102022ec800180464f800160802359006b7c80060800313005730805c0800bb90162f881482ed6280152511c84005e091f8090000188038080e0e30011d88232165e0400300809dc3000d448042be9d7000540814237000738802a0304bc0002b29e500060,
  0x80141b024e948054080028103d494812209a7b0050a0f593c00780800115080055d01022d404c0a1484007e083e7cb000078803208002936534d4801e085a4bb000118803a0b0064006008000ad080017b0ed565003608d127f000018800c08026b302b020803008003a10ac200802a08977e700003c802008075b50008bc804e100009d0171b0801e085073d00017c809408009c7005cc4804201a08800060805ad301773c80360a44300062080e6bd00014c801ede09d000100800ef90018f080aa68809c00460251100018044c40000c4e40c8001e021c8401aa0800a6f061a58818e08000c10d388c838e08004430049e0823a060894000c10000290f6504808a080338303c6c0809030a0e0001a104a0400423ab2980012080082900ba648088080576d01707c800208012c1362770809a385ecc0026080438d0364108048080094d0c5ea0801e1bd5ec00100807969000c6c807a7ae7b00006,
  0x80353b002628801e087176b0001448026116b70001208004c11a61ac800a08001e701867881680800a7f018a388032444db40036080165516ebc8803a0aa1e4003808008210045dc8022080017b58641080240800955007bd88024027660006008134810005a08018295fb0001802c5800042080016f3c8604803209542800420800e5902b37c81cc08000474469acc11608107690038f0804c080c0d3000af8805408000b306b910849408027c103c39880580210d800420800409242f4c80eabd486000060801a8702576480240801763001914802008040b700cc34800623dc40001808d470003a080201d0309e480980b856400fc080387d018c4c800408022250240b48018076f2c004407001c002208001b7067bf0801a080b31d0035d4813608001850b577081940ab783d00000880420378ac004606ad88002603bb6c002e08008ad0057f0800e0800d1f0af40c80340c399c0018,
  0x802291080570805e040a34004208059ff00609081260805b010018cc801e08002ab02f89880060482c40014027e84001e1568c8000c0800a8b019900803c0801f01003848806608036070030dc802408f854005a080f8a1000dc0805a042f04003008009f500f02c800a08000fb080013d3763990014a43c5007300801a93011130800e0ab974001e3fd07800103724c8002c080006108a040804897f4b00028080009702e020802608041b7009eec803419467c004e0800d3d09bfd080441874c800046e0580001209648c00120b308800aa2ec03400a86a6dcc00100801ca3005a54809c088152d00003c80da8fdb38027c02f9f000040f4ab8060eb9e2740004bf8e3c00060e69e80002141b44001808efcc500001c800408024d706f7ec80420800dff00ab488006023f64001203e20800aa37ed9c002e,
  0x81306d00046c809608002dd00ad78811e042c3c008c08003b301256c817e080003b08000c71225c900860877ac700004c80ae082d1f70000b080b8080004f080051b055ec103aa080150b0ebd84802a0804969006c0880ee0807c6700d8cc80660802e0d000570803c0e67d800604a9028000c08010bb259fe080320806a7500f3d48096980f3000460808edb000744805408000c560002480146ae1fc00060800049042428804e08002c5080041b00ea5d00060863c89000080802208040b1010c44805c031a74004808832db00004c805208032cf0216f080140992d8000408008e914b9208020115c60003a0362c400203ebb74004e02b5b000060806f11000ddc803c0801ee30f55cc8010080033503be5c8266a55f20009a080194900545484da0219a8003e080050b02705c806c1dcedc000402e5fc000e08039cd001b408034046938000e0f574c008a0439d800340804db10168c080360a65840002,
  0x517a800520810bbb0001a480020800a210218f0805808000c50339008014070148003c03f8e000460813991001194810e08003550160f8800e0807f33007d6c80361fa3f00006b17a3c0046080057701f0f8802414d1b0000e05039c000a0802e070278a0800e08002a50800935005ca5008237110001220facdc0064c9e0f4001a08002570691c0804c0802911006d3885e8081a46500010880140801e0b0c9f50827c84c5f80046080929900e67c8002080042d953a58812443c0e0000c42cdf800080800a61038878802e12720c00480e16540008080de3b0034c480180310ac00340804a5700c9b4802408046b10293c48032084193f0000c880480800b150573988030082b969000c5880a03efd780072490d64004208002e724d920804a3f53bc0018176714000a0800059599cb8802c280db0002a0807d53006a6c800608017e102f3f08052080009d17f88c808c,
  0x1ce64003c17d3ac004882f444000a1128f0009c08001bb2050f8807203e3ac000e0c83d8001608004190066e4801208089db003f18802c08000ef8104f0801c040b7804940803e330004d082b8080c1c3000b8081aa090d94b00002c801808001e702ef9480a6037fb00074080524500d778802a0800925051fbc8012041d70000a0802ccf000b7c805a080535d0021488050080084100bab8805e0839f4001e1041f0003608000a7080013728ec25003cda8764001e120e10003601b3cc00504bb34400e20800455003f00800e091a74001c08003df2485ec802c0801c33008f3c804008142b5000204803e080392f05cb488052ab33fc000608004e119b67880500358580046080528100668483de0800e9b0060c08294080cb710061c8808c08000ef02c68080100800065040620817a08045410038dc800208008e900212880181000065a3f74880524ba9740098080fbb100041c8006,
  0x2c4444004a08000df027868804c3f95d001761b06ec006ca7e31c021402c3f4009c080e81b0001a48302080006103b8a8801201ae5400421a0d40000608038a70070e4828208002950343d080600802bfd01ec5080160800f1700ca44805a08006f719d610802c9e6398001e05b1d40022070548003c9acec0007408075a7002e788112140e2c003c0868fed000174801460a8440004058a7c00620802eb1058a988118080010f0c6b8880480800a75004848803208005d500505c8010082ef7f00036c801a099ea0700001080e205904c005a080085f0cca38805c0cc760055008005fb00e700808a08093b3000924810817baac00120db4f8007402e330000c0800b2301f658801836b4b8003c487490001808013690142a0810808036bb000950802402bd38001e0802eb70054ac8084082f06500058c807008045c7000a5c802a0800b150029108062,
  0x91270b00001881fa10883c006403e91c0014070354002462ba0c0004083c73700009c800cb3e32c0032080082113b488800a080135705229c800e080676f005038809008006f74cd48880040aee4000440800c0b005168804809365800482b850800780800dcd0021c8806a08008cb51750c802a089400000808000ef011d5080d67fe9fc002c0739b4010608009a36eb0e0803c08122ab000ac880080589e80022080020904910480020802419031870803609c21401fe0835ab50000588054b5be0005509049e0000c080c3470021d88056080be2500015480580800815004e5480320800be92416d88016a6e56400aa0801b3b08c2588022080107315ca44800608008dd4701a8802a41924400060bedb800180800b931f3bd8805c0805d05009a70803c0804c73000878805a08003cb004c0c8010080834d000654803223294000360baac3f0000048046025ba80006,
  0x171558002608007c901c69c83d608054410072f081f4080bf5d004c5880340804c0f032760801e3e0c0400c8080021d00928c810c214c44013221c67800021228ac001808d078f00001c80582c8884005008140570014e4805a080007f2a42a0800605de3c0186058ce800180803145056668800c031400001c0c93480006080a3e5000bc4800635d6f0003c09de807000018803c0800617004bc0859608bb8a1000074803c08ab57b00004c8004080033d9f19bc800606bc58001a080643900033482a608003b3016b3880360276c400a00800a490e631c80e608084050001d0801c08005ab49234880360804ab10342b48026187de000b2080094f01e21c8048082a7ff00009c801ea833f00008069460002a3d7384002a3162380028080044f004fc88032d879dc005ec2e5d8016e022c14023008013c3002ad480ae0a3127d000010811808002cf0b7600839c,
  0x81c7d10000e8803a0b92140078080d3870017f4805a4013400012080038f05b6bc803e080145903cf20803408019ed1ac568801e0800b9907e444803c02d504001808068590006e4804a0800d032c40408030040060002a0801675002624801c0800c610eb8fc802c08026c3010384817208105d9002c58800635d32400200800139228d0c8046080553d00054080120818b59001af4800e08009ef13b08080d00e03a002a8630e5001c2080b65900331c806a08003d1003ee880361a01cc00480800c5b001e0c803c082cedf0001d48006080316109832880b6334594005208005cb36f6a8809c0800bcb10c2f081a6080041b256e8c80de080046902e5088054470240000a08e4c4003808078ad00052c80d6080650b016470800c03adb8000e080fee900032c80420800a5701547880040803a7903e430801a080049d01511c803608000fb08001af182751002e080155f0049d4802643859800041b07800026080042d05198c8106,
  0x80f8b7000644801808027c10a1764804205af10001e0800e9500d61c803a08001a30261c08038080155f00f310801621f264000c0803a3100a34480740800cf102225c8078446a04006607d2a8001e2b46d400ee0dbff0021808025310a0a20805e3d65b4005c6b876c0234080614b013b1c8012795da000640cd24800e6080044f00f68c807621ba60001412c758003a08019c700321c81d00802ab9000674802a08581a5000070800404d838005a036f6c007a08010850a76208046084c73f00003c800803469400046a32e400840806c9b002f04805ad6710000126d49040012080092f034698802c0801ddb0041e0808a0800d8500a984800adde0f80150080157d115098812e0b3aec04e0267d54000a23ede801fa0800be907fb748046080281f0007388030ac8b280012080002f0bd024802c0801a2d00136c80300bc27c002a,
  0x8001d300d9e8802209ce04004807d7b40026080137b18723881d4b35f100468081eb290001c0802e08589c000e0a66b8004c5bf2900018db3480002a08132f700021c80260b18e000520a94ac00680800d3f028c3c802408006071b709c8022080167500b820803c0804c210134588006081c669000384802a08009771a9bc88042328b0c000c08005cf27afec80200ae05c00063b8fa0000401c75800a808009f5046de880d40800d79002b6080ac08109db000978806cc375f0003008005a701a4f0801808008db004c20805408000d3014628809201b6bc004001ef2402ae0e43980004080455300a770805c08006110053488012203cfc000401f014003008526e100029482b20531d8000e286f84006a2bfdb80126080b8cd00027c809208d286f00002880b4080004308001250ba7c10028025170006e08006230041b4805eda5e78019a,
  0x812c1f001150863a32a6fc0066080027700e970803608beaa100002480067d89f8004a08000830fd2ec80180355f40024025a240024365ac4003c08000bf08000f103500d007c08056ff00c1ec808a080009708002bd0e91010012028974002008dab21000034806c080037308f9e4803a1d325000567211fc001c08116410004a4803204014800288e4aa8013406fa90004603da7c00440804445000574804208006230402f8805804375800420812b99000144823c02ce3401ce5f599000766b2164003015f30c00b60800a9f004b28806c02726000ac08018fd07fd28838c0800d21129f70801801d14000420803e63004bac802859b59c008608000fb080011901f0a100660fc9ac003a032e200060266ee0000c0800e9b504d08800c158d90001e0861bb9000054801a04ef400046080006b03defc800c0800ed52577cc8030094d940032,
  0x830ce50002d080d20800d4f13dd3c800c080034708586c8074080249b017c5c801808027190048f4806c0803c1101ca0c80162bd7180062172ba400728dec9000be4405ec00121108b00026080085318752c805e080674501aaa880180825f93000138812208077e9004c4c8150082734700011c81dacd2d600282086716900010480160800425011130805a01bfb4001e18bb80008a08000ad0272f4813a080b50f00041881360800bb70049ec80680806343006074802a06c68800ca0800eb70047c4804e080103d003f488008206608000c080006b0527b08070082051f000450805a081a12300054c802a080ed2f000198801408007cd0095008058080031d0328b08008080024b080049301784100220802bcd00084c8038080166d15971c801c188b14002a68f100000c08002f9007cf8801a0819117000a8480281ee4cc00ba0800c950c15f08054328068000c0800071020850804e1c413c00f26943d00090,
  0x1a60c40002081d25d0006d0802801c92000381a94b000b801d640000808003550116508094080161900331880680b6798007808000b508001b11dddb90022080031300e82c802c08003d70040dc801c0800ad915e604800c08069bb0057fc8012085cba9000258807a123674001e055148001c080050902067082585400600294a0be2800de91e86400660813c7f000390800808017630017608030080006d08000a3341c01009085e7a000040800e712cec088048709ab8019edd6a24007809546c00262a6ef0004201e41c0054090237f00002c802a081895b000250800a0817fa50005c4803202ed780006a44b24008e0799b000de08003fd712d948026080328d004738800c08006110355d0800632693c00962e754801982a543804ba01a19c0018121ecc004e19c2d8005008202c10002a880a2080028d02d314801c0809c230001a4801e,
  0x818a7500015880160801d3f0cc1448032080332f025e38801e09c74af00001c803608004bd606830804c0803325001f38802c083104b0009e0800c02f78800480248c80184080043f667bf0837e0dc7ac00e40955a6b00002480020e7cf8002208006bb00f44480028e3d2000040350b8000e083324500010c80a6080d687002f108062086faa5000044800a0338b8008c0800623012500802465250800060801543155e0c80aebb23b0005a2fa4dc011a01aab8003c059150000a08021e905d3cc8126080b0690065d0802c08008cb001ca8801e7d0824001e0c19c0003408001b10116e8800e0264d401a2084f29b0002b884a408139670000f0802008000bf08001f301d811000a2d1344000604d9d0007a0800649002ef48048a11f64001e0800edb00161080160802519094e548012080006d08000c1d629c1001e73a6ac001a080183507e23080e20814e4900042c81fa1736080052,
  0x12dd8400181c151c001e080025902aa60800c08245ff000268805408097eb001420800a08001eb040bfc80240800295b4c234804e0800e5900508880080824f9b000a2880160801aff063da4809e0f9010009a030c2403f835c92400d008177350000cc80420889980012082438f00006c80206be2640006080254f00084880042b9290003c06dcc80018b3f868009c08035bd0046b0801408019330038488010342ee800080800b99557b18800ca4cae0012a17f2bc02120801a2d0024f880720808f1d00073c8016c4090800125a6264007a26a100005413bd28004c0801c8107014080600800d5502df00818e61fdd401aa080b8a50048b0803a080032b03060c80020800e4b036238800a09486c0056080002b090088801c080d3a50002a0800c080003b0800047214b490072080061700e6ac826a2bd0700020022210001808095e90001a0807c0800db70580f88050,
  0x8009a90054d88054386c7000385fc440001e080217d0024a4805e08003cb0149e8806808880800780803761003e988004080114522bd80802062aec000dc0a0008001a08001bb14f744808e08048010005e88002b7f5a40004058a04001408005d516f8948052080005908000890686a100549853680086080892700038c83900801e7102f0e480280585fc002c052024008208004bd01bd2080060800acf43c9d4802a0811cff000180819a01fcf4006ca0049c047e3ffa98000c0804b7700f2a0801208004cf00ae9c802002612c00845a34b4000408009d900e244805c6e2e2c00343391bc001e11589000600802345023430807408002e3005ba8801c0800313022b3080120b1c24002a02290800440801867059510803c08007cd02e5b8802a0829bc90003748178a190f4010808620030000e481c408017b30aa3b4802e143700002a08014e71a38ec80b0,
  0x204f18000e086857300004c80280800dff00db6c804443dd7400dc080009d08001373583bd00420805a1300ffa88084032910041a5eff74032a0800c5b0108d8805c0805293000790805a03ddfc005a080f1e7004b88807e081b385000ddc801808004ff00632c801608000a3c60e70801426ebb8000430c360003c0800089020808801a08177dd000c8c801c1224b40002072548005e080016f1bb484803c039a8c007808007551695e48084177b7c006c080485902b34480a40800313009094800c080051507ed84803a02ece00002c2f6fc00e408001a308002bd03242d004e0800c31001a68803603a45c002206fe88002c0afab00084462c9801f20af52c04201451740046082a5ab0002b8803866a9e80042039b0c002a1f4b3001660800133080033d06813d00020812cf1000160806c143e5800488f1ce8004c0ed2a00054082b9390008588030,
  0x7173f00104080089f0347a8819811a058003610234400220800049080006d058f39009c080102b007ef081220291ac01b408032e90578dc81f40801b6b16aecc805402aa340006080b5a3002a088030080018d125a58805a080162507a1148040080511100ea0c808001afa400400919140030080090700bb7480480275040042080094f06f54080780800abd442f508048080124100a5c0806e080116900cd9481020804297006fe0820a65ee5c01380805a110002fc806401a46c007808023d5055c8c800608011e72bac28800c0800e95012a8080261b8e24003a153cc000180803367000750802a08004630904748068080045d059a2c828e53cdb002040560d800524506b4000808000fb821e94808808012df03219c8038080009740b7948070080269b0d56cc801a1be300000402ffe80002080011b02f234801008056330002948050055ce400dc080052f0bca0c8012081a32d0002288048,
  0x75ef34000c2e086c001a0802b3105ab68800a0883a1700012c80185bb80400360801acf00a908811a14d714013808165950022bc8528dc506c0026036da800160800e350083dc8044080132707330c809a0800c2500c45080440800a63b70d488048080043f006d48809a08000fb418914804a8366b00024cf39b8001008cfaf1000018806008016e11164a880a464c7000078080019100c4d080ea0802e6f0005cc805a08156d70019588016080071307bc3c8020392a64000c7169bc0010080070985dc34802a2c3d300120996e70045808021a100a36080060803121031f7c801008043cf05039480367d2368004214be24015c080098f0732848186080049d06d8c0801a08024a1088bd48064086583900006c807e080b6b1006a0880e40800191017d008008080118d009290800a80ae94004e08001610800277036fc100860bb9c8d00000480122d18b0001e080bc2300035c801803530c003a,
  0x80009d2f0b2c80448075b400040801a9302c00480ea08013bb0aa3b8801e33494400064a1ea00014081ca7100045880e208034130563c48002099459f000010801e155c5400dc080013d01563c801e042a800048080015b429450800608b614001e083a085000438801e084262f0001a480b608000fb0800445051d01008e6935dc001a080095f10a7708046080006d0249b480489d3f7400320654d0000a08005b30a3644800608002cf024a5080060808eff0003cc8096080321706df68802c7a99800100083b7a700048081a0080057725f1c08522141d7c001008000bf080015108316d001202a588005407d1300012020cc4001e08132af000a508002080a00100406c800c0801faf018e1480fa080002508000c50aaee1012808005b3903710803067639000062efe04009c080037300ab04802a0801b91002038805819fed8001e0800115028a648008080031d0800551005c5d000601bd3000b2043734003c,
  0x80099b0cbaac802808060bf0004ec8026038858001693ecac003e0805315039140803a138abc00e608157e500050081da024e240060080028d5f1d9c864816e03400280800c9d02ccc48054029ba4006201c0c0000a41247c000c65ee6c004e080049d2e61e880320967e81000014802ac23ec0004242145c0010081da4001e08017c918c5a0803237c7e40004080013d05582480360800a9941941880420800fd10baf9c801e01b858001a0ce13400222b317000a202db04000c03ed240024080be2700015c802a034e18002c080033b1b8980800608003c70069dc80780802fdd0198d48522094e40002207ceb4007839c5dc000674c10000180800257034b908042080023b080071f00d3ed003608006470085e0800c0800ffb03b9e8803036aae8005a01bc6c01106aed3400c0029674006008032150057f48004,
  0x80060704236080440326c8008e0f6edc046a0804c010012988378080078d011228800408016e50e2a1080aa15a814006607e2b0001008005fb00e790804e08000430791348048082411f000b7c8012080039708004a900a861002c124bb80066081d6f90010b4805e0800f7f006300803c708c78002a0800ddb006d7480124a6070000c021318004a0be55c006a080064100375080020bc59400640ede94001208002ef0637e0800c081cc790014e880120804f2d012354804a0801145005d1080101819b0005c05a6e800a20802ec1001a5c80d6082756300058882480803ebd01121884666b0a24005426cb4400320c0e2000ca0b29d400600f729c004e0d7c1000023d16fc000c19045c004c34c5b4008c080078b00398c8006080089b0dedb8801c022fe0003008001eb0201c08036d9997400069f30a800a81cc098007a,
  0x8015110034b080060801e2f01796480020800233307f008078084c10001c08000c529ef98803802e168000a0826440074080013d057f1c8052b340d80084080291101854081a004da8001260800dcd001394802802f04c0468055224005008003d70092fc80960805bf100c298801c08000a7044f70802c080018d1a0bb8800a0cfb0400960800095071388803c0800ac128bc00802c082fd1d00005880460802d610508ec800e08002a128e700801c08000292e9ed88002034624001c0800445013ca4804a03bed8001c0c45c0003e0820a9500009480120800a810097608034321d68000802ba18006007c918000a085ab3900006c802c08019a9024d34803408960250000cc801e0800b9909c6d88008046c28000a0752f4002406bf4c005604f6c0000608002650188e4800a092d600044243c38004c115c80000e08062db000b5c807834469c00ca,
  0x80009d01d778824e86062c007008059f5000594809241061800340802d9d091a40807409dc78019e080ddf500036480060800925001d3080060e23dc00a002535c00fe98c9d80054080064d027820800c0806d61001fd88094068b20000808078d900e0b0808202a06c000e08046c90425f0801208010f100610480a001bf84006e081363300097080e808004d514e3e0803270372c004c080033b0cbfac803c3ca4c4002008086d7003a6c80fa080e18900013883668f3d0c00420f4968002410f1a001f808046030085b0804258251c00086a75f4000c2771a400240801b47058a84800c73fbd400844c0a140078208004005e0801433013ef0821e578e2400640972fc00bc02d434001e07079800180800f25001e08801c080173318f6f08026081460300128c80160800cf10025f88008721358003608055d90016248046,
  0x336fc00aa083f185000068809c246f8000040803edb04ca58801805bea8007a08008a584d03c804008030fd0053c4808606969800cc0800e3561601081fc04a358003208077b3001e64806c08ad4b900001c802e0801b3105412080360229740002080160900b3b080542c3278006c08003f113c73080460879f7300005480664e0c48002408001df05fcd0805c0801e95000a88802a08035b702080c80be23956800c802420801a20beb9c0020084bd2b0000bc806a08012b9269b2080540802fdd00a60881ee080179b004c34816c08003fd004cd480a801b0e401401dd22400d0d87b54003c0800f2501b00c80860908f0001c082b64b00007880f00800e27043e18802c53f1a00060546820006628e4b4003404c79400ba0863a6900007881da0804bf70008c480262e3e58003c943a00004e08008bd00c4cc801e08003df025c88801208021950ab104805e,
  0x80014b080017b0143d1008608409d30001ac805a0803335026530803608077410003ec800a08036ad001230802408008bf00bda8817c689ef00162c1c2a400ee8004300054080c09b0039d8806c080224f000b108042607a1c0020071674002808000c7080011b216f2500360803aeb032610801e080023b5b866c807e0800097019a2880aa087014006c082c5ff000194814405b2bc03ca08028bb00171080f8080033d08006fb0094c10070080009d06ace0801e081b9110000e4801a0803c2900e4d08048080f86f000820800408016cf0b5db88038080ae23000a78800408001cf00daa080180800e7506b550800c1add08005c470f6000580a8b10008c08005810bb7d88166081110b0002c4807e0805413005f70805a0b42c4000e08001df17e700802a0800ec30544fc802a080cdfd003398801c3ae4e00032080062b00c814806601db9000b2080048b1764fc828e1323f00132023e740026080644900214081260803a150437a48034,
  0x738f3c008a76db80000e0801127003c2c8010266394003e080f44500021880941d916000a22f490c00e60801a6b00d5b080120802fc300080c800c080534701f2dc8070082afa9000054805acce04000140802e330371a8803c08001a508004c1020661001808002090ccd9081360bce5c0006039e88000604cc5c000e4a921001081fc6c001806b8340010e01dbfc00700807b5f00705c806e1a3fa8031c0802ae305e290800e08164f50001e4805e2772180038082fc7d000158804e18acb4006c08bf8270000148004026d6c003c033b64000e23d6b8005e0842ae70000cc80b008011694031ec803c4bedd40028024fb400180800aa900db3c80480801b7303ae0c80560ffcf8001c085a6f50000308096081ea9d0000848020080043f080069d004f2500340821340458044b34007e1dda30001ccedb58000c080357d0007808018,
  0x8058c100057c80c0228d8c002c08004eb0079848054080dea70007c4802a08002bd0be730805a097e1400400805f9500786c801e052e00001e080538700a734803016104c00ba08008515fd69080f2dda8ec0030074fd4002402dbfc00180803c6b052f0c80341c472400f008021d708514c805c080055d00d2f48094080327b0004ec8018080100f04f55480f0082b7950009e485000806839003e54811408004a3006874801ecb379800128111240034080092b0185c4800e270e900040081e4d9000630800608080a500410480960801993016ea88006080a0210003848084080b13100284480480800b6f504864800808003b300401c802e09ceaff000018802aad2adc0050081005d0027c480b20800223008d30806e081246900032c824a0804bbb00e82080b049930000340205980020359428004c0800257259a40805c9287c800168fe79400440a507c0190244f5c02d0,
  0x800bf5018654805a3969f00008080044307c580800a080029517022c80380800251017e7c803608011ab010a308136080008950d48c805029e63c004608009070490f8801e080602f004cec80120801d3518b6b8800808433c100014880480801aad02a788802806e02800cc0810f0003808003ad0164e082201706a001fa08003df02a454803623b70000042995680020c2ae480004863d300012154d7c002608000ef1d164080300813ae3001a2080543e3c4800240805e13000770807c0807e2f00109882240bbfd00036748454001c080474d00984c8006bbd10000427daa5c004a080329f000a88800a0801297001fd4812208003a103f1f085d668da54002a049450000a08277eb000624801808004ff03669c80ec1b8ee400580dcaf400063470b800320801db30009f4804c20634c002404fe0c00a406e77c00be0800ef9000f308036,
  0x4ed0b8002a081d50f001abc8070080e27500570c800e080072731f47880220804e5f00363c808a050a00003c080017f02ef6880d2080b9ad00120c801208011810186c080d208005ab0a8f3c800e08004cdc7fa00802a298f64009c08027ef001054805e192348002c02a5600036c089b4064c407dcc008a08002330654a88002030904000a0800445028c50808c06624800c40800139080025901c4d1005a08076c30031ec805c08022ed090ea4808a0803e41044cf0803a0478d4003e0800053044de0805e080b49d00048c800e575f780088083ce270003a880860870489000194800c080ff4900364c80cab6fb80007e0714fc00f00821d9100087c806679afb8006208122ab000a54803c49f0dc002408007c3002dd4800601efc803420802441072d64804c02cb1400360801e070072c0823008010af00332081c20ada8c017203a3f8002c08001b708008f9008ea1002808fc700006,
  0x802593005d5480360806697014970807eaea2b4005a0800e6b0010208060086cdf700006080500bf300000408001bb8534e880600728b8002c080022d1b6b20800a080142f1e5a54807e186b70005608019fd006eb483dc182ea4008608009a3042ca080100800c251c6d4080380803c0d001070803606837400240d1b1c00220b3658000e2eeaf4001099c90c001a0410f800b20e8b3c0080082bf370001f48028080010702e734812c0802c9f01d574800c08054f7012e04805a42e5b0000886b78000ea0965ec004c080001f080044f1241ad008608000e90235e8814408001f3097d808478080ad3f000ab080080278800066040c0c0142086a687000090809c0863eb3000258800e080035501dc9c80a80800a5700dc24804c08010b10a8fcc801a0211c000720801ca50017548064b28564005a241b6000145b05c800340819d050006908012080263b001e248002,
  0x80001308004272916c10030d0e660002a18a524013409e56c00b80b08d4001a0806241002600816c5ea688008a0809e4700111c802a080074b1a40c083663c5ebc00146e9c840006056240010e080808f00021481800809635000584804c080366d01a82c800e373190001c0801a2300331880680802605002f48801c08009550077d0809868ab8000be08002b32c0e8c8162080009702ba40801e08173d5000c54800e08005e70261b8801210000f10208dc8076075e280002080026b090574801806286400400800d4f0061a48002d0fca0012408018850023b8814008001df5eec0882ce080251902072481340800da300130c806a5d7980008c28e8380046080013704cecc800e0800a8505e6408034080075727d1e8802c02ec00012c9275a8006a08858a10000b480ae08dbf490000188062039f8c00ca8377e000a41ec8f80078080028305eec880340232800102,
  0x8006110445a880a8089e8ff0000c8818a0872725000024803c19ab14001e0800139080017b00c961001a08034810028b4800a09715800440828ccf0003d080060800bfb5b414482b60808ef700c7c881c808004196a057880260801459001f9c801e080002f08000c157f74100880801f91000c9080d20800989001f5c80243ba264001a080433900695080b8091260004a5f696c00160801fff1096e0804e08008330deccc805c08098dd001d74800c080489b002bb4804208001010800125030b31000c080099b0020f880ca082248100093c815084daf4018208009590090a080f04e35c0000605f924003c080227f001c0c803c3d264c00460c4428000e122314001e080cb65000160807e08003a905b9b48016080eef1000e2880ce080363b00a87c80ae0806e890002c0820a080625300e954804203f2780136100003d24b724800e19b320005e08009851854e4800e030038003402d660009e08082fd0005bc806498b56c004e,
  0x806607000814805a15ee480010084e6c50002e8808c080ac570004308028a9b480003c0240d8001402aaa0001808097cd0003b0801e1509940028aca4fc002017a034003608545ff0000888006080044f10cc64803a0806a9300bf2880680803e11000b78801e367ce400300800751011c7480cc16804400b2080094302aff080c8080007104370081d4080004f07a008803a080b6ed008e14800c0817acd00102c801e08013f90719d0802608add5500002c808208000251c3d4080e60805ca7007c34800c1b6d7c0070bcf664015032da2c01dc080a6c90056fc81ea080050b13827081b801a060006a0ecb44000808021130801d4801073f86c000608002a102517080e60c045400161ba63801341263d000e4082808000451db60000c4fd9e800620212bc00d2081c8bb0002e0800c045c580006080015b08001e7036a25004608237e50000f0805c,
  0x814e2d00026481c4080183b002f74806c088cec300003482040801d53012b8c8028037d1c002a08000a75712f0804808003354236c080420800617954c54802c0805789007a14801e84e288002808355330004f880d208012b3002c94808a08000b502832080840806ae7001cf8826c05da40006c5b66e8019c08000e510d7f080120801a3f04a40c803c08001e711268c80140801511095d44808e0828300038080037102b420804664f02c0122080079d090cb0806401b768001e01b21c00423704e80054080358f0035a08096080149f069d14801a0801525000b00804c08026cb0164b8802c27f110003a08000c5d896e4806e08018a7010240801e3c30dc002a0ba3d0001c08007bb007d5880ec02f5600142080132708df5480f0080b58d0049d4820a1e6048008c25a4b0041808000c730eee0800e082719f000a048012239c6000881b2a900078042de00006080ada50050f4802c,
  0x800f070030b4801a08026c3003688814a64265c02e6082bd050002e8804808360370003d880320801d6309a6ac800408000bf0f8d0c800c080019106282c801e080a247000ca880260800b7b00da6c80521bcdf80054416fa000560e9d2c003c08004430044fc8168080002f08000590b95b500d60804e95000300804208050e30284c4802609fe107000010823a087338d00005c80ae0800af3004820801008000c509b340800e0808f2300021480760250f800120801d35007104808408000b5180bdc8152076ac8010605391c00020df268003a08013370294b480440800527019afc806008001b145ed1480b818df5c016214440800f60802a5f024e4c80de080004f04ac40808408007cd002208818e08130eb0001048190086872500003c800ec82160004e08003970106c48030baab1c003408000df01245c803e0800305005980801808000e9010ff08046512d9c0032080118d02e060806a0803f0d009cfc81400d94740058,
  0x362b20003e034424005a24a73000880800577392e2080300bdb40010a0800d0f08978c80f65300c0066c8a2948004e080020900a5ac806aaf44a8005a0805671001854802c0294bc002a0800685010648800adb786c0030082d07900006c8042242ee0002c080669501c658805a32d454002e08015cd0203e8807808017e9001938800e0ae32c001008006f70510fc80060800359023400807801dfd00012177a74002617ff200034090e580012081740700021c803c080004908005e7043bfd014cb809b4008808006551cb4bc806e0785a8027c01aba0035205dedc02420fb648004608040430005c4800c0800c838eaff48006cbe3c80020096c28002a080629f00032c807e0812713000c08801c01ae8000200800a9f268f40801c080575f000948802c082077d0000b080307fe3b0002208fde4004208003df029a188036,
  0x824f85000c2480380803f91012dc4801812374c0016080062f00cea0813e08015c112138c801e08016d90400f8806c0806403012ed08020080016700e410802408028df0018f880ac080136d06b0d0820a08002e70298bc83a40840f7f00027480104c1a6c00680801855005024801c6be17c00080851e1700008c8028093cd1700003c80021ac0d8001208002090139ac80b802c4e4006e15e4680022197ed4007a08000e5014e6080760df47c001e080b61b0070388020080377f005578804e1ffc6c001608009353533108044080f4af0008d88036c7f4bc00a603c21000c8081d8610002208264080033b00f1b883c408096a700441080144bb4080010080028108002b3025009006e08002a503b68c814a080422f0011a88064080024b03273080180290a0000e08038cf00102480340800f9503b31c802a0951471000018801a0806f1f004144801613e9a8000801e428002e14268c0024080b28b003e94802a,
  0x82f2db0001d48062cfb45800460801b730410dc802a1d716800aa030f04000a366cc000320814a4f0010248016081270005608099c700094c802808000c5080026b11a955003e080060d004bf8808e08074150008048362082d833000a7880a80a5a1803dea41284002809534c016e068d6000120800d130083c48014080013d08001af031085001c275a2400726e4b88000608014cb00fb7c803208003fb0b0978800c080cdd3000890803a5fc274000e03aba00028080033d0177308026366944001cd15f7400360800aed00342080500ca3c003d80385d0027c0833a73000058801e08016f7001724805809c89e300000c806008007db3dd5bc802a0b4ac8000e39508c003a08180af002268801204419c00de95f958001a08043b5000a7c82620800095028bf0800e08011a700ed2c800a056880001203ca8c00780800a810015cc803e080011b1156d08082,
  0x876d44025805a78c001e0f48c0001ac1816c0018080ed3700269c815008007451e562c803a08000e508001370575e9054208004a9005434801c0804087002034802a60af080060081f2ef00007880020fd1540052080553901f5f0801826b320001a080591b00037c801c0800da323de4c807a1753c000280802e93000db0804e0808e91000da4800808000c7029a0480b4080098f0a0e4c8030080475100439c8006080443b009a30800408039830379c8802006227800400b4e58003803905800181eb618001e203984009c080021d03d41480520800f07043ef0801e0802665001dac804208003cb021e10806638f874041a081ca3b0000f084d60800053074dd4807e070e28000a08002bd00fe1c802608027ef001c788012080233501960480660dd818000a0802263002d0c8042080001308004073187e100020813c97000d0c8018080009d0475c480047ae9bc00140809a8b0001c480ae1070e0000a,
  0xa269b400569ee0e8000c0800da31d4ac0801c4a1648009c080028100cf90801e0800c770026948032080018d779cb080a608004cd00300c80020800061080009d324fa100be08001d30084b4804e080045d0216d880360801b590113ac803201d97800460803e1d005a0c806004626c002a080052f025368800641be54000608001b71080c080440802e9709086880888a7638002408df600030080002508001a3108001002442aae8004221ca5c001256de10006c08000fb080027703dba900663eeb9c00fc66ce64013a08005a7081d008262213b040084030cb4001234da900084080015d016f08805c01b190003408039bb01db98802c08079ff003eb08024322ca800245800002827936c0040802f510049c880b008601f900020880587d53c8000e080055d002b548034032ea400560caaf800721f2b440060392344007008086990064bc8038a65ebc004c,
  0x801271033bdc80b6080036d011678805e0804f490005ac800650b350001808039a7016920801445a4d8001008010b101e5b8803006ca080012080040f004fec80e008025f910d5dc809c09f990d0000148022080999b0006d880120802fdb00078c801e0801c8b001de880ec08057230006208064202638001e5aeb74003608051b900ff3080440ae3f801c613827c01bc0802eb7007c4482c00f1214005201bb40000e0859d110001948016080022d12c7f880120800ec30093848002080279d0039d08052081b34f0005ac81503454bc003c0802e3900249c80b0082d95500086c802812383400624275e000460808821001f5c80080809a610049ac800c021cbc00420801df9000ab88052bff16c003202cf600022049194004e08007517a5e00801a0801b2f058bac80f408016550023f481dc080464500106c80ea03b2580354082fd850002b081860802e6f004e9480ba06a8b00016,
  0x810573002748836c075f000014080358f000928800604e8a4001c08a5c4003e08016c3004538800a0805f6301656c80020436000030080a5f7000320803008002b3139640803c11169800160809f050003fc800e080208901fe80800608006830402f480340f1fec015208137e70007a880300ad317b000008802e08aabc00300801e2500f8c4806c08072a3000924812610d20800e0080521f001e5884fc0876f000e408002b3021b588002080e639005f848022268560001e3b57dc001a05cf9000ee08005f300d91480ba2ab5e0000e01cef4000c081d011000efc80126930f8000c08001c1117af0810c0822c61000558807a080675b00055c809008dc55300004c80700808423008bec802608013eb00a3d88046205f7400560801ab90008e08058a4bdd0001a080dbc7006f9480162fb890000899118001da0adf7402fa083997100008880f00802b3d0cd358803a,
  0x80581500214481120dd91000de3928ec02c408002a5103cbc800633b460001e1307ac00140894ffd00010c800c3d7c140076080035b17767880fc08001070a9ec080120a9554006e044740000c01d03800120800425227d14803c279b140024170cd4002e080021d539418800e08422710000d4804e0800f5b23d010802a088ce810000a4804c186d5c015e08002f9113fc882ca0206bc010e0818805001da8825e08408fb00006480220800d03071a18801a080952d00b0a481da08001b703e750803a080b90300063c802a36f16800124ee55c000c032ae4000e0237b000a6080c5db000c2480600800fd300387c805c0804efb00d16c8078082a0b50004b48028080e1bb0045b480020801105001e688042093ae6f00001480220319800042050604003ebdb18000a60813aed000624815808023b100082c81b408010a500629480a212e418008c0503c00274,
  0x919e0003c37e798022a02872c01aa080009508000df07da4100180800fa1008630801e12b834009a0800823001f20803225831c00fa08028d9085d28802408003adadeb00801a080d77b00385c804208db86f00002885760f14cc000408002ef04e51c801220ed10000c05524800240800805018cf08020100134f008570802808000e3013ec0802a0307d40006b41b6000721fd91c00380e206400160802e6f04c4a080184b9ed0003002b23000980801b3b0009a080d0080988700090080120804fb700524480180801763034d7c80540800773017b44800608000b303fbb881ac03776000c618c3ec001805b624004204cea0007618ffcc00480843f4b0001a480300822c75000504803608a09910000188030080020b06ed4880200937bff000038800c085ccf3000220818c080015b97524882b0154968002a720204001839666c00260800e090012688042,
  0x80a0990039b083d820ab600270a3aa40000608056150068b4807e3c32f800402b5438000c08003d7036420802008001a300dae0807608023c50a6dc4802002f71c0096080856f00e078801e0800bcf001f64803410e7140006080031dd029d88120080078d0167b8802aa6098c001417c4c4004008f40c000608006f10044708012080202900bfdc808408006c500288c804e69a428000608244bd0006848006080b93b000a50805027ac900034080b477000948802a080144d00420c80120800139229cb082f609fd9d500001481a428e95c015408026b30096b482a008001eb2ed304800c083271f000714805a081c96d0001c880320800dbd0e1584806a08000bf08003df05091100e608fecc90000148030080625f00d51c80162d66a80054081aa070020708006058d040068acc57c002811c2d400260804cf1001c88804238153c007808016bd10753c8022080121d016f208020080557900bda080a0,
  0x8000ad080011b14ec19001e854c9c00669626b0008a080353b00a94c8168080001f3352ac82a008008330035b480d8082179d0003bc802208ca6c10000188024d75ad00018082eaa1000420805c080308502d24881020801003003e9c80ba08037f100083080064e3a9c009a0800c610c01b0819a768c9401ec250f6c007c0ab3e6100000c803c0800607018c84805a0809da50054c0800609ec64001e0504d800360808ec700123c80a808755ed00006c800608018fd027a5080180809d61004080802a053ff400180803daf056fdc801a08fffe5000038807607f08c0030080025700972c824c081bb090005f4801e1e6d08001e0dc3a4000208301370000c8804e1725bc00520bcb38004e09aeb4007808001e704fddc801e05a66000840e73d80012080006114c21480063eae580032019f9400120800083178f60805a05665c00fc08386a70001fc804212f4300090,
  0x8002510284e0802e0242640006080187d1bece8803208ba61f000014800c08001611f1c14804e01afe000b2248a3c01323d4a1800060800167756a5c813a0805ddd001e0881c208012710024c4847a05e7e0003a0848ebf0000e480840802c5700a3d4800eaaa4480024080059f019dc0805e0800e2704869c802c3a319c0070080006503404480080208c4001e17d980001608005d50295a48012082ec6f000090803c0808105000c7880d408016970025d0805808050d50245a081d6080c88100763c802a0800871004a6080040802f7d0072488104080040f08006cd0037710004037db8003c0800e71170f1080421c8654004e0802753050fd0801e6bb19400085ace2c0030082e51100099480360800a81030c688120088ff0b00002881843030300132080026b01319480f0080011903840c80060800049099c0080185f8b30005408005950bfd7880501ff588000404758000260d4ecc001e,
  0x8050290007a080b408004ff080052700305900100800191018858802c0800059080060707600100cc080124703d17882588b9918014417eab0001c08b67c7000078802a0800115080044501260d0008027254013008002e30a65fc80ce08007730024b88198049678000408004fd080069d003ae100f008440d500048080300800757002ee0802a080251300aa9480140810f0d0027a4812002b62400400806e1501610480086356e4004608000d3080064d025099006c08002dd040290804e08004c7204bdc8096080335f008148800e0951e8300001c801c080006102538c806cc22104001e08009a91f1dc0800c084cfe1000078802c0800d870288b080360a7194000a080017b08002a5045211002026fcf000040801ecb01c42880380800679026138805e080052900c324803c08087350014ac82941e08c4017a4143d802902eed88005e0800551002e748006086460002a080015b091f14802608004cd9fc5c0800c09436bd000028803a5bbad4008608024050091d88024,
  0x812dc1000128823a483df4001e08068590058d8801808002230b50e8804c1db9800020a47f400046088644000e1237a804920f44a400180df7cc000c0805bf300080c817a9c9b380252080b501000e44800ac28980000c08001e7080023b019969002c0800f1718aed0800408005f3003f18805008002f90057b8800a3576240030080063d010d4c800c27273c0042080033d1c8648800608015490c90b48054080030100b36480909542f4003035370c0030080052f293214801e222be800ae080009d02fa5480200f6f1400100800b150071ac800e0987d0002208114c50014c4801808006bb004d0480080800a4900c10c80220805c1d0027a880060800fad00198c803e082cf0900026081f05b2780028e03a5cc018c08a80b50000848024080af430001ec8044080035500b95480640800883054bc4805002761c0046054f18003808ee9800346aca700068,
  0x800f53001344803c0c0d5c008003502c0016024a38006c08004eb1cc590804208008231847948042080065b079d58803807d618002a53602c0226091098001e0803085001524807ec24240000e74dcd4006a01c59000920c77fc00e208000c70c00a8803261565c000a081cbdf0000f080184a8740001409f0f6f0000088054097f8d300001080220829c1500051c803008013d51db5b4808c0800f4d00a30c810e08018fd0760e882ec049bc000540fb358001a0e07ac00de8634b801ea080009d020bd480447605dc004808006fb0543bc807808006a315557c81e0080004f1628bc803a0478080048025d2800bc033ad0003c1b0b38000a08003370171e480481bb0ac003e0c9038007e25594c00161891b0004802d9c0001a065594001008f90af000054805a2ce2a800b4032310002c,
  0x66d7400fe0ebfa8002208015050110648074080033500787c80481a5d2400d208005ab225bc880fa7caa2405161cc9c8018c0800d81027b708020080006d029810800a0802f410052bc800c3912240002062f60006a4397ac00440390dc006a08002570787b0803217dbd4002e080004f0800053a48e9100300800f4f005970805c01c68800d008003c703a788804a080843b013a8480b2d34dc000021057c400640801b6508fc4c801a08000b50f7c408054080c917002458804e2826340030080158f0eae2c809647d73000660908cdd00001480640800a39005ab48026083339b000530803609673c004608000b508000c1770659003c0800f7f0c042082f00800335007fc0823e080002b08001070ff235006e103fb80054080017f00ebc0806617590c0024080201d02074c803a1c8318000208004691101ac806450562c00120800bfb001d58801482ace00228083046d0000508022,
  0xd5d3ac00c4100009d05c58c800e8bfcf00010080128f00e910800808000650ab980801c0800305c043388048b91ac800d26991ec016e057e580066062afc030c080485502ccf480aa0805c0f0005008070080d5fb000420804208005d1aac43c807208000a708000b30db8e9007a19a684001e02c63800a8026968001e0800db7009584803c043dcc002a0802ccb003b50800608000710264bcc08e025a8801aa3846840038033ab4003a080099b003ff0800808004eb1b83c0808a080043f18311cc0720800377004ef8802e1658ac0336b0c700017a08024d900fda480600e39ac000e34f61000a63f497400801cb88c001e08000df080015b1863c9003a08002f93093b4805c08011c300178c803c88dfb4003c0804c1b00f19480062e5080001e090207d0000448006080032b0181e8806c08006d3028f60808421d43800a608029ed0005dc8008cb7e0c004c,
  0x80083f003b70800c1c4bf8002608001cd0133ac808a2d2ff8029e0a9ca4004a41aff801326e542400f009905c003a080006d0800133094771000e359bc4000a093a2000300800565005a00806c0800175172bd880d80bee1801340800101024550800a03045c008a370cf80020080817f00083880064d201c00ac0807d4d000ec480ae7a79d802de5776e400040800ffd0c0c84800808005b30dac14803c045b1400ca08167f900238880d80808fd5004158803215bfa400888cf2d4001a0800bc30401f0801e08006df0030d4800c0bf38c0138084119700007c81c808003770369ac80a208004930044a8806a08005d5bf1924801a0821a0f0009d0809c01fa68000a080534702100c804808033eb000c84800c4a613c001e12f720013408053830005d880be885864018208448c1000038800408005adb18250800c01f998008032a2680042,
  0x801b6b050f58803c4cd6700014080006d028798805808457f30002e8806c1d2a40062a081ae9d0000e4800e08006070186d080120804ce7020a1c8004081555700015c800608b1365000078800801ca38002a0a8a84010c080007f080010f1a4c55001408009d90149d48024080769f0005ec807801fe2c00060c161000160e4834001401cfb400240b88999000004802a377e4000be080029508003fd01d6dd006843bb3c009408005fb0585e48080080203301a93c82320800551005538802608002f908003cb0126c5006c08038d5000694802208000d309360083140800b2d0016a88036080f865002f8c800a080013380b5a8809c08018ad0032a0800807385000420802395003cbc806a24b8c801f80cae7800900808e730003a8800209f40c0070d60a04000808086c5003a84800a0b7a20011c4bdbf800189ce5180016808644003e36595001140820545000e988162080017b080073700aa9d000a,
  0x61068003e0800653397034807608006b90c1a10800c80c808001a72365c005208004433240c0806c080a11b003a988020080077315f7b88010026178004a08060f5000cc480340874ec1000024801408651b300011c80b252cf80001408000b50fd258803c03fe6001b603a35406420809b8d0001d0805a0802fed016ab48094080028d018204802a2c16c000242e86480006237234002608147b30007a0803a080131901bbac80540800a850073ec80e60800233011f68801e1d63a4004024d494001809346570000248008030e6c003a01dbf80066081b89f001eb48002034dd8006a02274c003e0803437079388802a083469100065c807608003e5006d38801201debc002a0800281006270803e13c6cc000607667800d21a27cc00460eb45800b673d444000408023ad00b7b482120800eb73c3a60801c039df8002a08002931111a48096,
  0x80003b080009d06b70d0006080def10037b0800604068c002c01b8e4003a0800755249b8880aa080068596395c812408479d1000354825e0800d0f00b22083980802b6d000b9081a206699c0060080006b62ce148086083966d000220804608007d3001d94801a0800ac10ae6e08040080136d03a860807e09938d300000c8032080002f05aec0801201fc64002a0838bf100006880baa816dc005a0803e870024e0800408003b90105488050549f28001c080254f0045c080d20800101135ad480065ec650000e0802a1d0bd9ec803005c6fc001608003fb00d99881a408001a300cba0830e86922400180800923006614800a9111c000360801d3f0058ec800653f6e8001a08e66a100005c806c08001c10118548010054a5c0038080067f0308d481e60839ec90000a0833c1083c8004c08000c10140d08062080fc9500011c80160a1ee000361cd97c002421d4f400361c4640000c080011b080042d00ddb90048,
  0x8010730013cc800408007cf0081cc80386d83a400d20306c8031c08012cd26769080a208001f7049cd4803008094970013ec80c20610e800180826fd100027880a008009ad00277880380cc058003a0804cf3002dfc8038086e5f700003480a20803c9700442080ca0735cc00060ed780000608004c70105fc801e080c0b500238880080801b3b04e058808a080069d004394804038901c00d80806571008f348012080058100d74081ce080028303c99c817c080047f00463c833617fe40025e0811999001214800a08005571064d0802c52ec280042b62e9400840e48cc003a4fbe58000e7162ac004208006cd007a4880340fda7000189afaa000300800611069300800803e71000220801855011e448006080276b0050a0806808015c1004eb0805a09b314001e040ae000280800b29090ed08036aa109c00ea080052916dd3080020809e470072d4807608002090202208042,
  0x80016708001cd01bb0d00940edd5c000208018c1015ef081126df67400420800c07004c68805c03b11002ec0865f110002588138080912700118880500546380046025d1c002a0801b7303ead8804e0820f890001bc80560c52a000060cbbac02f20f2cd0016808093ef00702080060800cb902c0f4800e081f2d70005d8800a08018df127944801a43d71000d808000c102ad00800c081e58f0003c880126d793c0012080163d2282208046583944002405672400da08004ff04e1e880240801d3f08c090819670796401ca4da3100016081ed970000e4805adcd49000245b9fc8001e080768b0097a48372080319900a0f880620812dcf0017fc801204e0e0002a080110b026b24805e0800cfb002070801a060af4009a15e418009e0ed9c4000a0249a800aa0800ad900169c8058080011508006070146f5029c1a143c0064080010d0c41dc800c080c34f0058d4802c,
  0x800cc70019a08046080023908003e500b8ed0030080002b08002831f440d00204d6e94001c08021d7005f7c801e08053fb02f10080420ace24001e0801c331b8040803c30175800180806c5900fb58807a0802a25011954803a0800a75298b90800608001c10148a4800e0802e390021b880960804ffd00047c80acda1f9c002a08006799bb470800208000f152e74c8024b0bdb4000a080017b0800223009c91001e0808ce90039e4804a4afc00002e080377f045eac803008047bf00ca8c80540804d9b0027fc801e4a69a0007e0800e59356bec809208026d506674081843e3c2801ca0d582c01420800313013c20801a081f657000afc8016062340015c0803aa5000a68804a3fa54c001c0813adb000e4c80c80804c2d000a3c804e080ba17000fd0800a194d8400c007c164008608000650800241053bd103240815ae700033880060800287006afc802808002a503fccc80424003f800680800b990434d8800a08004490075b48030487aac0044,
  0x802b4b00056480901b45840018049344004278ef5800546fd1d0003c080076d1b7608804a0801e950023fc800a07bd500042080015d1d5d64803608000b3198cc080f00807d3f005760801a0801ee31231ac8028080116f001f148024080009713bc8480126930900080a5b09000540805b790008d8819e088ec9f00004486ee301110001a93025c005a659878000408004b14262408080339dc0000408037df03bd48803601b66c015809a45400167989f0003008007f7003e10800801e50000220803517000c54802c0abdcc0006080125f00113880220200c4006608394a300016880509a1fc8002201aa6c00b005747c003668b358004c080006b0618008018341a30001a56543c008408020630051dc8058080ff5b00012c801402487400661d8af0013255e07c03f410377c02ba0824ea10001308048,
  0x2b7d800640800529afa400802a1643c4007209dca970000188008044c38018c080bf390001a0800c080033511118880220804955004d4c80080800de500119c80120800ae701801080d03864f000a2278094002a0f34c8003c08002b3274320805a1a9d3c004e08000e908004a90168f1002a1bd7dc013808001755fdd5c82e8038454025228eeb8004e61b174001238000034fab1880020800283008a348078080ffc700454c803601df68008808002cf7ca628800e08004c70033148006080031312d180805a1826bc003a082fb8d0000a8803e080095900eca48034082c38300057c8026070af800120fe87c0016048be8006205b42c001e0326a8000c0806673001f40807829261004ae66bd9c021808002bd08007550096a50036080193103b75880189a5fe8003c0800071057cd080060811d6700265480460800fa302bc08801a059b6c003a4853100012,
  0x3000003d390acc0e609bc75d00000880600800649055e6880ac0818f9b000a508018080009701c8c0805404531800ce433a24007208007790183b880522489ac002608013811095f88018082e663000058802803d3c8002a080015d014bbc80fe0803703000f98800c0801e13002bc080342e165801b6080195b253dac810257ccd800b608084e300f94c8310080006b02ea4c8108070f14001a085808009a179b740060397584001a30a25000280c62a000c01307a0008c0874bd900015880a0113928000808036590311788028053b3800021336dc00ba081f7870001d080240808ac1000aa88040ab0ac8000208162df001e1481020373a003fc0835f830002788324080580d0005608016080092300b88c80383b44e40028084ef4002c0805411004a14807c020394000c080039708dcfc800c0a82340030080b6b10024cc80020832be70007908024,
  0x80591702ceec810a0815691002290801008003c7011c108062080cd9f002144800c121bdc00040800e3b0118748014546214001c08021af00110480260800151472fc08052080048b008bd48024080a5e300534c800208006d9272090807208004812250d48018d104ec011808000e30178bc80060802807002280808c0af1d8004c4deef0015e0805827001d9c862e082f36b000198800801b14800221d781c007208005ab4a7780801a0808413001594821c0800dd507dc3c8010080c63500012c805a08014cb0111c0809881b7b0000608017b9001e0480160800133135ee880021f6eac00100801f490dc464800e384788002a452ec400580801f3900a494800c02976c00720805e69005598800616a0c4003006873c00260833c01000320804675a74c00a2080aceb0008108204c8ca780248080bc230003b8818483dc90006c1ad88800141133f0006a080c4c900131480e4,
  0xeae3800fa08016af021ccc808a080253d095a00809c0802a6d02a768802cc1bcb000700806b9500ae3081a0032ff000dc08229c100007881c41255f000640804a8f00d488802a16268400380b7df400460895cad000078808c01b26000dc08464801d602fabc005407264c01020ca1b000060801ca300e6d4805a080970d0003d0800603d55c000a09b25000c60800035080018d7fe745005045323c019c1011e400181a1534003c084266100018c801808011e70073ec811020dee4002208001070205b0806808004fd008d80803c0288580016090059b00005480900aca340674081e9550009ec804650fa78000c32f850001a08122b300013480040a4724003208000ad08000b5025ff1001008000a3018870800c0800923037758801e084c9c002a08011a5148e78801a0804291000634806a08028bb000840801208006cd04547480380810e710055ac8154,
  0x80cc590006d0807c233928000608148d300249c802c6af1cc00100800fa100129c8008080208900970c80300801bc50c85b480340581dc000c2f4444003808005d5010c8480700673740014a979240058088049100003c80d4611c44001c5382840086080b50d0001d0811202ee6c02ae8af05002680800059044e8082a608e8fc000608a79b700004880060803d2d0330cc802c08032630034cc800408aaea30000248042083a7800c283dd0c00480804be9000b2c800a65c430000e0dfde4005408055790036dc800c08001bb739a24802a0bdee0001208002a11b0c4c805a080037700f7a8807003c1c8036e08011c50277048034080037108006bb0079d5000808001a5016d3c82b0087837300002480360880980062080d9eb00067c80300bc6e4000a0603f0003ea019b400b8035c940008029c9c001e0801d87004c48802408049370011508024,
  0x18abf800462919fc000c83778c00b408006fd644f4c800808001013c9bec80540e3c3c00beb5327800320d9bf4004c1cfbb4001a638a280004080076107c86080500800925015bc0803c43e1b8008e0938e8900003c8054081822100009c864808ad305000054820a3968a00014080cc41000598803a03e8d40008385cac0078080dc610003d4805a08014e72d181080040802ab901c3388042080006b47f25c800c08017230158048006080098939c8a0808408009ef0e74c880260a928c002430fd4c001208002952136a080241bbc1800221840ec00560803b23010d08802475f5e00040080a9fd0002a080b608011ab265f84801cb2f284001a08199910001e8806a17d9b401e2080112d00a9f080b4080279500113880d80cf0e8009a02388c056c0802029000794811a08135c5000e98801608001cf9e90ac80141c2f7c0058080bbf700018c8002,
  0x8002a101bc308038080005308000df0e0c0100905cf06000120804fd9002044801e075580007208016151be7dc800a08002570873a880301384c80008080151707050880120c6acc300000480180c53240006080169f0015e8805436b99000240809985000428801e022e64001808004553eeffc8070083688100042c81c808000f109cd7480e6080312d001220826a08d9d5d00001c800c25a60c00e4543f140354088eff900008c80c0082d21b00028c80460c3948003c08014bd0039c08030080f755003a20803c08001b71fcbd880320653240040571c7400120818c9d000ea08020500ae0000a506dfc0012109428001a08030cb001a0c80780839a870000d4805208004fd394860803269bb6c0040034a64004e0800805016aa0854e03ef44001c782a3c003c0800fb303885c80a42aa2d400700800f255d19bc802674dca001200605e000c60823737000bd4801e,
  0x35f88000e08005ab01706c802e0377a0002a0cf2c4013e0384900002080003b15eb54805402f344006408001c9080044902598d00440acc9400be0800269465498815e08001df01426481fc08001eb436c8c8048080177b089b148092139f30002a0803cf102b5ac804804bb8400e208035bf011ad880140801697019d6080d229be6400281ff2cc005c080075700a56480780e557400f411f85c005a3395e802060a05ec002a205538007e01eadc004608000250a4c40800208018430010dc8006cd7890006408865210000a8800e08ba01700001c80120800071230f7880ca08002338fb17c80062462b800c2587bac0006080029302c75880160800683154f148018080016f047d848080087719500004c84723e1138021c08000b509ee8082c4080028103ceb880140800e2f03f350801808008cb213fa0808a20ff6c003a0263880018080fbc3000828803c,
  0x80c7f90003e88034080015b097ce080da43498c001608001e7b74c80800c134298000802cac8002a2f18e40006080319f00485880520427ec00488b3d4c008002864c00580914ee700003c802620c69800960801b6b0011fc80be08000b361e660818208085d30001e480ba08004b106e93884ea081c003000984802c085878d000164801008000d3080011502b5cd003808a6d3b000074801c0801b31002f4c806c080043f1a0694803e4031e0008a0a931c000a080003d080004fd8ad89006644a114008008007c308d9dc8034080107b02ab1c803206c6a0001676ef3c009c080026504787480321538a800288f0d18002a7bc63c005a061380007e09f4fc900000c80b6080207d00075880968a52b40066080094d00c3e0803a08010c100c15c8078080006d03b934809088d70c002c01a804003403ef9400180ac1cf700000c844608002a508002dd020361000c08007ed033a188058,
  0x1d79f8011808035b7000cd880a808027190233e8804e0809b17000624802c080253102e124800613d1c800540807c6700b780800c080011b0cc9888004080720700afe0802c080033b080036d01a37900120802221086a7480120863c65000040809c08095350098988054600b60069c486958000408155030002a0804a081dae300007c80640800a8b06d5b4800e09fb94d0000088070080025f012bb880300800f250387188008595ad8000a08000b5080010d01f3ed0048080045d01e86480b455ecb400200206b4002e08206950000f0801405ad48003a0826d2f000084802c0842e63000554801c081b5ef000a14800e5d2cd800b411f4800054052ec800d208007c9154b148034080042d0060cc8018be65e40026081972f0002b0804c089dc19000018820a080009d080015b039fe502be2e12f8041a082521d0007d480320800d0324203080301d0ab00018080021d2db8008030080983b009fe0804e0801723001acc800a08004c14a3c108014,
  0x800aab002a8c800618a478002202838c003e08022a3000688801e0872cc004034dc34002008265270008848030080153700428c80100800ce30064a48008026eb4007096b2ec001408033b9000a2480f6b53cb8005408001d319c330810008000b3080010d016e91003e029df4064006ea5400060d84f8000e084c74b000034801697f08000083e08d00042d4e40c00480477ac002a080c7730001d8801608043690003cc803208f4e8500003880640860d13000030800e0804a8100077c801e34fe88000ad4d774002008000a706ab448036050378006009ecc80030083fef9000608802408006fb5355d0802e08007b504cfa4802a0cf4800212bfe75c00420b32da10000088178023a1801b6083074500005481fa0216280028080118100ff48809c69d500005055d9e0001c0801e7105dee88084087da0100006080140aac9800a8,
  0x80005903c9e48050080265900284c802e080065307b78080260808ba30002d480520801273018c3080680800259006ec0800a080ecad005124801407418c002a0800bf50581b080840815fd90001788010080f7510028f8803e304544011808002f903e10c824608011a701c170800608020e70102cc803e04adf800a00800827028c0880141fc2a00018080127d1083b08060104e10012a08000e50337ec81c4beaec4017a0800d81008e6081bc0802b69001768802a0df4140004080c8a1000714807e080048100633080140807a1100d498805408052eb000f808034080023b0125e88096503d5400120258a8000e0bfa9cf00000480580c858c000211fe58005207d19c009208080e7001f90816c03b4a8003c08028670035a080a40808e15002cc88052020ea400120807a2700bfd08036088972b000024804808000d308001670b6035052e0801a89092a1881e0023d48004eb3754c001467d53c0018,
  0x80a24700309c8060105b34006608012230078008002085da1f00013c804e08001b7027a60800a08006850062ac807808002bd01728c80a807d124000e0837a2100059080760302dc00e045767c01000807dbd006dec800c08116ab000a4480480402b4003808000e9012a0c812c0800b3f00aab480b27b7950018c7ca958010a0832a530000dc844e0805071003168801a04c334003608002830dd458803c08001253aa710802879d64000a81c881000ae0a874c100000c80420801dc503f57080360800397291564800e4e39e8001809f9b80006195e8c00c00ca1d400765d77a0000208032a7004c54802a0d7c68004c08000fb088f5080147668b800181a1b78000c0812ac700158080100320a00296035a64004c080570101331481dc082cea50008cc83b214e380003008013af1918208006083146900050480380803c0d004a9c8052080062f01ce008042,
  0x80481d0070ec803e24f428004808018d700596881ea08cd24002a0813a5900099080240801475124968800c08096cb005d9080300a3c5000b61b4fc4031c084339d00005481dc214444000401cf2c007204df28003c04ad90006c08069890017e8803208010bb069a64805e0800517068d18807e0800377295c5c80020800e5d0026c8801c193020005a080089b01200c801e67575000844f7e0800442dbea00018080034718bc90801808000ad11f900802a08008bf0d7a64806630bea0008808001b70203108158025960010e084e64300016c82dc02375c02f41c44040028080199900288c8032083801b000050801208150c01060b5680002a08004190f9e7c80068a882000360981b4007a0f61c0009a08156a900315c808c0800a7b157c7c804c080097100d4348012080008b080013d04dec9002a13a0dc0012080038b00504080245fba880036,
  0x80025f2050b080300cc8700006092cd73000024800c0811c0f001c5c806c04e9fc00148676a4006470a5ec0002080010701838080045b585800180800e3500673880020800665c6ae44800cd70e5401200805ffb00058c8016080020b3adc4081160b00540186080023b14f0788154080013d080014b0556e1000e080bc7700022c84cc080042500d1ac800608007cd048720807808000c708000ef4cc411001a981b14009a71dfd8006008021fb0c2328801e08042b504be94800eb9a0b000703b673000120800d1300b154800208001e70800293012959005202ba6400240a34bb100000c802c03f8bc001e080010d01e8088102080010f784394804e08000111303d88070080085901c18880020c746a1000004809c08074150010c482200801b4101e63c82ea04ce38014a0ecdbc01626000002a788bec0600803d19003c40802a080016128e614802a080043f004a08802e09fc3c00142e2724001601ed980012,
  0xa78ea300000c80560800cb9592c0080cc027aa800ca01b12c008a08004a3601d4080b0441b2000dc02890800ec022ff002860809793008b7480500800269034c9c801804f0540030080188f0044e4804c0800449080049300768d00240f7554009e520f780094080112d06b670819208001eb0566f4805a0800ed100481880ec080023383672080e808008216b8410816a0765dc003c0803d7500149c800ca94b3400460835a490000608044085b53500005880a20c96499000004808204abb0005008003b90069b0800444aaf80018080023b015cd8803c8b83c000980800503004d5080cc08187c3002678821408035510046508018048ba000c2345574002e08001f7015b4080080805fe70003d082bc08013433e34a88084080152b0012f0800e0804a1d003d6c80400805f5d01256480240c04ec00c8080092b066d94812608eb453000010820a096895500001c80040800a3d278a3c8002080748d0142d08040,
  0xc456e000640801529000be8801a080b5ed001444801608294a9000078802c0808fe100056080a608852a90000b4800808091670002ec80ac08006470cd014802008d630900004485460800de512d06083e4abdc88002e0801c27001314801801a454001a023fd8004c080119b29d240800c0808143007518802405ade00038083457f000350800a0801a03068afc80060800f47006450801208006070c9204802c0db05c00280801ad509524480c6080173304fe48802c08037a3000ce080240800c070047188082080003d09b94c801815e9f400500401fc000608037ab000848805e03fa8c001e080001d0bbb0080300808dc5008e20800c08073e7002ef880360818b9f001974803c08006837a4e7c801a082d917000290802208029750dc404803c0a5504002a08003b304dee0807208005db47da14803608003290d62f0803c080124700c5b8802401fe3000920809eb300229c8214080497300cf3c809208063170005e0805e08000c708001f317925d003c,
  0xeee70001008004c15170b080180800aa9002520802c080151f229e38800601a1740022085e94b0001388008080b3a5001bf88046080005902ad8c80140803cdf016d8c80120a34257000010804601e4bc02a008000f11eca448086415df8002208017b300132c802a4a3ee0002c0800dfd0067b880060204f4001c0801c45005ff48032080026b260aa0806a080c6a1003f6c819408058ff0002fc80c40804ce702d0cc823a08002230800511006fa901ee4a488400fc4073ec001208c8c2d000070800605e03400040800359067314803e080045d2e36a0802a659764006634ce80000a08055850005348062275398003a07308c00440805399008c24809003259c006a0809bbd00367880021182940034081a05f000354814a08003476eaf488006080074b0b283c8104166a7400460800a6f00a338800e080f7a500040480880a0814b00000c801e0a01d00002080e58b000f8c802a0ac4e93000008803c,
  0x82c0930000788030080033d192588809601e89400c008007cf001fa481c4d6f2ac000c03232c007e080421f000410800c4006e800100800e950186d8801a0801b2f04091c800a0eb350000e08801bb000034802e092e980012cb80bc005a1111e00024080561501d7d8803e03cf8c0040083022700063c80c6082acf50005d0800808008f91589c0805eb8302c00120800e210082e080140800761c01bf880427df96c0006033e48012c0800aab008e108012080654b005dbc801c1809fc00300804417004224802a08001b7040ec0805a5504c400aa0822bbf000118817e0801391005a84839808003cb00587c80100802d710044f4800e1e3650000a02f3c400122004180020aae6e8002e02a9e4002464586400620800c6d002c9081c218c46c0238080055d01f11c814048f29c002808003f50369fc800ec4a7d0004c05d1380044,
  0xc610dc001e0803ee7008cc0802412626800224e0c24001208000ef7475108080080475d005230822608012970096b481860f8c28002c08018a71503208012019f7c002a0801ead000878806c12bb3000100500d000501494d000460802225000984800e10c17800124002f4001e82a0780016100fbc00d808007f70040448038748a3c00e408014590048748082078570020a081442500018c81f206e59800a8082bed3000438810407f120004e24811c0072096275b00002080ac08012b500ad28813a080050900741480640801835004a7c80ae08024fb001d7080b608030d702d6748088084a00f0000b4806235d83000100804ec1015c908026569cd4000a27d7d00002aac50c00f609fc4000360413b4005e080059f1ab5788020080782b000c5880fc0832a310001a0869cd8ec7800280800b5d04ea08801e08144850000cc8042,
  0x800bb9008034814c080049d04055c809c03d5740408080317f000604805a0802cef0005f0800c021428004c04cda000067cddfc010e080062f0113b880302ac288001208018df0015cc80185d912c002484fa440012074f5800500800089080011906df7900a208036ad013dbc804608009436f7278800c46305000d20802795000f9c8020427de400100801e2b02736c8008043afc0004080031d18b0c480741cd74402680ca08c00d801c2b401c408041210023a4802a03071002b80544c0005a01ffcc005e08000c502871080300803ff1017850801408006fb32b408800c707750001c5f032800b008015910caa48807c080006105e6e08024a649280048080d93900016880320803497007544801c0d2f0c003c080220900a2548038080109100a634805808000b301f5b4802a080059506b4c080064e0ffc004487ebfc017202fc580326,
  0x81a69b00083483f203fae80090080346d000fe8805aab817c001c08002ab3056f481405d87ec006a0806ef900031880320c81fe700000480520c5df000c0110250019a07b3bc001c06efdc00320650e0000c080092b110bb8804e026f0c003c0801a6b01697c8004085a49d0000e480060800727005fa0806c05e848004a154dcc008208006a10067b0806e5693bc053e0806859000af880a4081ee09000970807c8eef78008a0801a7d05931c805cc9a1d4006caf1734001c78eb44000c04e00c001e028ed80008065fa80006215fec00360922b3f000020808802c0d0000e044684002e080594b00c708802c12c70000be0801f0d0069fc8006036468004208019c714751c80aa08020770024e08064082f8090008e8802008023e3021e6880764371b4018822c804009c0c061530000048018922ccc0148,
  0x59c008000a0876e910000248014096fac00720801c8d0a3e98801e0808047000dc4801e024ec000060800515008e6480d615a218003e0881caf00004c80421484f8006408000bf021840803e080026b080038b00925d002e08001c117dfa8835408001af08002bd01e3c1018608006830690b480080626840024ae6b14006a0807d1b009ee880124a6ff4002008023dd09856c800c0800fad073f0c801e08008bd29579080060800f2500295c800a0d3f50001a487814006417c9340044080010702b04c806c080020b038e3c80fc08014d5003fbc810246dd680072080015b01c2748024080375d00076c81600808e150041f4810a0914e63000038804208014b7000c2c8054080025101e704800a034f98000c08004a9295680800c1c390800c02b132800680829b150002488036080be090031f481ba038c280078081c48015e08033a300451c800a08005b3008538800eadec7c005e080184d1bd3e08012,
  0x8a4023000054804a080025700cd90813e080184d00b0a480ca080040952c2c0809e0215fc00be080035b0171d880d22cf754002a0800a7f317f7080020800f312722c4803c07792c001808037c902584c80dc193b0c01380806b89000294817408001250c6e7c804208006071bb550802c0800a6f13d128801c0800259008ac0800e088c1410000348006d54f58004e08000c106946480160800f2907afd081a408062e90008e88156080fe1d0000e4806e0bc00000ac3b9298000e01b05c001808002590064fc82ce032dc0004a2e5ae4019e03e63000be04fd04008c0edca40024080048b0031fc80121df8f0001e04add400245f6834003401db1400320800c830b78e0805a02510c006408001330748ec801208001e7080025102af0100ba0800dfd006ef48042100003b1b8a7881bc0800fa10098108036080061f519d4480e60809cc10088e881cc0837f0700054081ec08002ef080048b0125e90008,
  0x84f8410003b8812c1747f000366aa594001e08006a3d2c178814208003c70800985003c3d018608071d10029b8801808000fb183e28800e08001f701cde4800a080025900e5c8806608002a1080042700ea9d006817c56c007e08000f133428080be08000b35f1c84803006495c004a5be8f0001e0828ca900023c820e6e356802d608dee2d00006c812007df94000208002411b70488046080013d020cac8044050894002808002c500bdb4800208007cd2122a0807201f2dc000608000ad080040f01cc71000401abc8003e080813b011ddc80183949840036080059901c210800a081c4a70008648038080083f018d54802408006df0024a4803c09778b3000014803accb59800200c6368001e080386501d074804e022480016c080454100460880145aec80001008008dd0095a0800208027d1000eec800c0800d03010894806c228a94006c2e9b14011e080314300e298800807be38037c0800a810039908036,
  0x8003cb12611480080800481015364807c08078770008c4804808024cd03ad6480260803419001a20801208000f103974c80300800e710010ac805a080115f3a12a8801e110a34000a0a73e8001ec8bb84008608015b500577080a816c60000dc080325d00769882c0089a8a90000588006084d40d000064801e08000c113c180803c7ca2b800161339740020080046300a814809a0806c35019f38800e04d374013c08046c700b214805008018a710a6d4807808008cb06565c800a983c70006608007736ba594804408050e300e5e4802e0804d3301038080420ea45c011a107088006013c90802c0080059304ef28801c0801af30c32d08008c61e4000100817b870003608038110710038e08016db266e5c804e0800e2108ab58802425e210002c08013d50044d8802e2174340006080004f2c63708032080009506fe8c817e08000f108002dd0127b100b603a0f4009c0cfbd400540883f7d00002c801e,
  0x8008ef06b06c806c01bb9c001008008051924d48038096f8c000401c5e4001e08000e311e080800842bbf0003012985000346bdf18008c0801b9d061730804e1bc664005a6782c001ea0801a8702b58480aa08000ef0f3778821c08003f12df8208318072bb0007059403000120897dad00006c801408016f901d804801008012b3000f0c80060950067000018809c080020bacaee0802a082808b0002dc8080080793f0003d480c09f0c1c00d808257a50000bc8028020c0400140bc3ec000469393c003c0800971693384801e08033470593b880321251d400342e9fa400300800bfb001df4809e19f00001120800313007ac480180800cb5051f3c8068080446f00441480100840e9b0000fc801e08024b5054780804a04438400ac080156b30315c826c081224700437c80281d6274007e0800a3903381080a808018b3002a608098096550028c279ac8026a,
  0x8229c70006fc804a08005931ee2f080060b8ad4002e08022db07da7880140800139284ec0803408070570025c8803207bd9c000c080524b01222480a608007cf00717082ba0283e401b00a01d67000014828c0801ad70008c4800819fa8c001c01de1400660c07b0005a0419c400d2082808d000258800808024cb047098800a1523c4000208b28df000050800408017a500b05880500acca8007e0815a99002594808a257be8002275393c000ca3ba2c007e080033711fd00804e01d4b4000e103e08000c080103f0041b0805a080232900124c80580800f471cb48c802a0800cfb07135880960a2534022e08001cd8b8510818c2ef698006e0227b4022008007f70f0354806608002691c2090827c01cf9800082e8278001e340fcc002e080059f13ff5080080803e41010e40803a080046392ebcc8014ada82c00220800e710323a0801490fb680006,
  0x5def4004a08112b7001840800c03897802100801a870038a881ea109b84001e0800a7f005f8881c82b27c800d808052c30225d882f008030a3002578800608362d500019c802208009230076f880320804b6d00ac848016d1c35800320843bfb00010c807e0800a1300ac58801808018c70039c880be08015bb076ca48050c39814004c08001b70800529010f2d000cdcd87400083f085400841ace64000a080065b011f10806204561400b209b488500001883068aee440044080025f01d36c8018080020b0112348022080283f0035408038082d4930002508042080b54b00035c802a0419a8001201cbc4001608006d30963d88002080316d000df480e40800ddb02617c80520879180350080a793001718800c080032b011b00803c080169f00be188004297a800018080015b033ed0804208335e7000114803e08006a3002f308070080046300ad108024080080f2b099881fe0ce8a4001a0557d8000a,
  0xe0588016208001010cc82481b6111ab8001c1d60a0000c0525d8001a0800fa701067c809c080085d00221c80060be370000a0e946c005a1452a80078027948011c3df5a000cc0a79d8000408000a744d24080200842589000080800a080e615000264801e0289500006709464002008173330001dc802818195c003c080786d00023480200657a4035a0800727018f98804e05503c002808005093a16dc807208001b103ffa8807e080074f52b3548030145eb4007a904a9801c6082abe70000cc80cc0800a2100224480840802417010914808c07fea400820800281d62540808043e5c0005e411bc4001402b31c000a05a3a801880825121000568813e08001af00de1481d208001910bb0988032080023b1118fc80040802d3b002d9c800207c9d8000a0800d2b10a7e4804e08004490fed78808c08ea2000d008008ad00a1408036,
  0x22038004a080038f0233e48018080728f0006c480406b04fc011698dc08015603307400840800e272165e4801e20e1d80078b27338008233072c008ab3ece0006c3d7ef80078080078b0033188014081de13000b9082620805e5700300c82000875ec900003480100800161012e348014080135700173c802ed26fd80008131d58000c097195b000020801c1c99080048022488001813a77800ae081321f00132c803208fcf5500003881d2080f7eb00215480fc08006790d587c800e027e30000606cb74002208006f101a82080240801c4f0555788014033310007c08008cb023ce88014402cd000a01895d001444f8ac801a408001f7011640802008004550f37008046026a0c000c08010730037bc80260855481000050801e0e8864005a08001cf709ea080be08000590800095bac80501c4099bb4007650f730008008030c701e8f08174,
  0x2bf98001801a32800180bf4d800360800d8100b03480260800059059060806609959c00120da2f0006c08006650909b880040801147104430800808d0400066152e24002a057820002e080002b08004e10d33ed0020083aad50000448024080ce51001094800c0728e4000c726464005208080e70036188030080204d002b38801e1a2e54001208000ad03748880080800f593a7ba880ea0812931000e54813608014cb0039788080080007f05b798808e03eed401b00800a1f001e9c807e08004c104c0e0837e08122c900117c801208362990000c0800c03277800240800f951ce4e080020a0fac004c089004000c8873f40008045fdc000621f4900010083602b0000f0803208019ed00166c809608001df3b70e081540800de704d508805036cbf800181e1958005e1a5344000208012b5001bf880220874c2300009c801208025130024c0806e08082c70096f480ee,
  0xe3b50008a0803b71010bfc801a0837c5b000278801615eab4004a0800dbd01acf88022bea784004a0800a311cda108148080555b0009608096130c2c04c21dde700366080279b000ad4801808043eb00686480080800ffd04615480ae08226bd0004488018080051b072ed880422cde6c003cc63b74005a0806c77000f5880100800053080060703865900023a5734002a080531d00247080180e15c0000c080358f00179880340810b8b0018c08012d9a01c00660800137049bf0801401e6f80070080006b089cb88074080060d01e460801e08005d525303c805a0b923000221e449400060801391304260809808001c912d5b0801208079d900067c8036081bd7b0011608018119830003c081045300488881120800ae509cf3c83d41b6874046208000c5c8fd8880240ab5e0003602e0b40022093025f000030802008000d3d8d3d0806c08000c103db98800a04c80c000c08163f9000294805a,
  0x8018f5039ad080465339dc001223be60004a01af44004c027c8400ce080438d0063b88258021a58002204044c00140804fb701e10c802e123060006e08007370023fc8022080023b00d140800c0800a9f0038b8803e14e41400160f5e80001a6acb4c00280803f0d00675c8002081dcf30003288042080112d000e6c801608004c701c63880300df21800d408023330008c0807c08009ef007c68800601cfd40044080136d00757c80eaa4f7200052375b340068bdb32400540800c5f90b7dc80a8d7a76c00280800cb91c832480900800a670085bc81d00ccb073000004861ec88708002233b73c001e139d88004a079fdc002a08002d702114080a80d7150000c0cf1d800460800e5d004884801a080015d067b88802208026ad00153c803608c21f10000488020080b8c1000398805808006530031f88086342a5400420805c290264b8804c,
  0x803a51019f84818c16351401da080142f02fa28810008014990d63f882fc080042d376c90801c082dd670000a88012080059500f924807a092660001001ea800032080028d01183481b49dbf6c00b42d347400080804d050018dc801c08022f702c574800e0807a570004b8808a089021500002c80124ae930004e086da4001e080127100234880d602193c0012080524b0070f8804e0800a8b5816ac84340804831008bb480f60819d650004d880121875d400641c356c001a040ca8001e0801a6b00c7f4805406f0dc00de08000490535488004471450005635e79c000a08001df0800377009e71006615d914010209c54000440821d51000c8880dc0fc180005c1c8fb80022087150900011480081fdbc4000a0800f5955e360803c0aafe8003e55a7740154043434027644d7f80018080509f003ee882de0f760400120800c5b026db8803c,
  0x68e408017a080006b062894800a08003130057f0807a1ff93c0022743ce80024080038f0177f0803e024ee4000c0803d85056f24804c0e43cc002a0804ce7033a5080260800b23002ef48198080050305bd6c801e080386f010f4880460228b4007e0803b53025f5080061e4fec0048085391b00005480d808005ab00a37481920bd24000a408002330691e880be13263c04562735700018031860001a08176270000ec80400802c3900aaac800e0808e7f00a0d0802402490800904093d8002408b803700002080426f0b54003a02ee48001e1c9c2c0204362ba40032c82400002e30fbf4004408003a909d1e48006081263b0016708042059aac0006080933d000280801c081d4d10003d8803208001c90d9e8c80541f0f3c01180bdb7c00aad9b448001008030950137e881441a9a3000260964240046080eedf005b6880c2,
  0xa37ac005a081ac95000108806caf9740007a0801945001fac81a208008db00868880b6304cf4038a45d298007808001af00a31880240492d000400801d95007410807443d3f8004002f5c8000c08001a3131af0801e080135700218480cc080c18d002d24803808196f7000514804608000f10f7800803218e8cc00588f850c001e0800b2335ba7080b4023ec800020800de7003a0c801e03f3b801cc0801d35000c3080120a200c01ee0eeeb0002408090370003b880ae0825ec5000b8481482cb8fc00cc081aa1100066c803008006ad006ef4810e0800e5d0056e8829a0e052c00025ded50011a080010101e7b4804808066d10004348054080118d30931c8036067828003c01fbe0001c0800c9140f308801e081591100102c804a1c9fd800d61000053035b5c8122085af8300005881ea0a7ddef00000c802008707e300008c808a08007db941780801008001df0249608074,
  0x80629b0007f88098c0f3f800160379bc00082c8fdc0030080674003a08023450c39a8800c6b5e90002008001b108b670804e0800dff008764808e080024b013ab8805a0c1f2c0044080067f40e9bc8052128d48001a9c9404002e053fb800f00801813003348806c080059f2d85b0801a08007619317ec802e0201600074080048100d04880d01cb88800ea3fcb1c00380885a4500013480281f62e40002080007175bfc0801e4d18cc00ac08007c90ff26480260312e001b60ee3fc03ee1b26e80008080cb3500126880b40809e330011e080060801da700edd4800c080248508f2dc8054081b2270002848088080cdd90004748002080016101a3c080c60800d1325141c80a0286e3c00181b34440042286a4000540800755010788801e0800a9902e494803608032cf000810801a7db44400d608002a500d0b080e008037c900b210804c3179b80036,
  0x81a54300049c8046049bd80054081f4930000c08044081e8bd000748800c080329f05f020805e080032b013c14802a14e0b0001405e7180040291f48008601b5fc000a900258000e0803e4006a2a84180014083157d00011080240803121018a78806c0810bd7001a30820a0267f400720815659001d68863c05fc600054080127903ad78800401cb90001208005fb1122cc806e080a493000190801e08006fb06c4e4801615c97800c6040614001809bf7c00062d7440001408012370cff58805e080f193000144806c059334003c080038f03f7448050080c775001fe48016048fc00054080071fac2d68804a0800097141fac808208045af000900803008000d3080013d05f82100682cb310002808115a9000a80801e080094f00336c801807fcbc000608207fd0002888014080e7e90008608040851ca000680800a2153eb1080c408068570003d885cc0f06d00184,
  0x80a0790001e0801e0818bef0000b48008083471b0000bc801e97451800040802f0501e750801e0f22a4008a1000011101d008048080011502e9b083840d7d1801f20800e5d0010a48300080217d0105b48108062d3c00020815ed1000fb0801c0805f7b0003d88012080151f0013ec807a0801a110016a080100800083460800800e0800f47001ae4804808025d90b0a348030080910300061c80244dbec400160800f31065b80801408012470024b8801808069a3004378804e9e7f4c003c0816cc100032c800c080038f017984803c2c1fc4000408002390b426480320800241007498800c08001b14cf400800c0800089035798805a080089b04961c800c080160f11e4bc80040801a870197ac802a0e394000d40809041000868803c098ead30000208316155814027e211448001c06e3400018080001f1e92d08026080015b00d73c80724dd3e0004c080010f028a28839034aa4800bab2ece4000208001c91353d0801e,
  0x8003d70e0298803c080033b88d5808012080013d103c5c802a080005308b2a881282a7da800160fdaf40024026f04016e0be3f800ea0ad394027808000670237bc800c080e525000664800a0801f9d000858803002d70800a2044754000808016130a0154800c1f52b400be424770004e08002330276b48306bb5c18010e08000d308001bb0676bd003608024df011700800e080144505ba4480240ca5dc0034080003b080023b0c8eed006c0f4d4c000c2e2354000e151c480030080052900c2f8806c9328d000120801297001d0c805e3a0b90001a02eb140016080317f016350807208c7931000024853619c46000180800949013a5080060e2b2c000408f844003220e0a800c4080023323e050800e080052719d90c80421096f00036084aee700013c807e0806c55002a88809c0c4a30000408804dd0000488018080cb530001388066080242903f4a48006,
  0xdb8e400058080072704005080ce3a3d14006a0800869006720822e098a0f900000c81e60800bcb01a5f880926d2b6c0012080c739004c70807e08125ad0003748004060d1400201e4b64002a080040f01d60881240808acd001050809619914c015e0588f8012c0801471000f7080220802051010bb4802c0ed08c011e0f3108002a8d578400c010000252881bc80060b43a8002a0521ac006e3ecc18002a095294004208004a90053908064081154f00028880ce08015651ef554818a080002f29536880c8080569b001c8881681bb48801920805fe3009394801e0823f3f0001b880ac08008f90651c0804e02e64401f40800c910577c481560800fa7001690808408018370023d8801c3a6350001e082c06b0000e480309601a4000c0bbd94007e08010a50c0ba0800e08121d900046c803408011a700c9fc8068080cee300034c804001c2fc00088fdf7c0022,
  0x105fe400d2062eb0009c0568380014080242900311080280800301247d408008080201d0089f080a2081081100413c801806b0ec0076086d16b00009080da0802d4d01ecbc8148080605f01e714806e0800e090015b0809c029fa800c40801537002a3080329e79ec0028133bfc007208048cd006ee8804a0819de100154c81c64578780078080019101ed6880480820af5001698801404e290002e337674009613af88004808021f104b828804408702c70000508058083d0b500024080200800029080016f0cb20100221f14e4001a070a08011211e7c400c208009a31a71a080cc027b9800ac08001010b3e5081680917a0024c080384b002bc8800228ce64000408005512142fc801a346c88001e5e75840010083e3210000b48014080009d080061102b7b500129229a0000606f7b4001c04e7ec00f20802cef000568800a0800d69040ecc80320802da10038008060,
  0x279744005a04743000060f89ac00300da1e40002229f400010080042d0961e080bc5f5378002e679e3c0012082d1b10001f88014032980007606516c006e0801f39010978803c08000c70143c080d6080268102a5f480440802b3f02701481ba080341b0023e8829a0800d790b2f5c807808018f5005ab481e008002a10d4cc4831a037d80002428a0c8003c0804c07001040801857e210000a5caeac001e1a12400008080013d03bb3080060800191339b74801008055fd0003b48038080260f0008d4800c0845a0700025480060a0cce70000108034080006b021f4880120fecac0006080122b12b6b88042081f5530003fc8062c99650000c75dd980016113db40326506300002a0800a8104bc1c802266c13800624bb77c00e20800e5d0f31e0800e08031390030948084080299b046fac8492080e243003d58800408008cb0270f0805a921a2c0024,
  0x800be1002e80801e17568c003608dfea1000018800c080001773b9c0800e03ad9c009a080040f047f108060a901100054367a8800120800f59002cc4848601cc98041a10c7ac009c080191b0a059c8038080033d6a33e4800408036af00339c80140b16f4000608094e100e9c0801e26203c006c08224ef00040c800c0818b3500058c801608ef219000048803e4a7704001c0803e8100180c800208018c104615080421836ac0016110400005c0f9ba80006639b74008408028df07b89c801c0804813000fb48018025aac0032080031d0f2018805808071e1000228800808be0b1000028801e08005d100698c80540389bc003c01e3f4005a0808df70002c8803008029050027f88094089315d0000f081d00802159005090810221f2bc015c08161fb0000dc84e0100002b18193c807e0846787000368806408010f3003ff080ea08005a725ac1c80200803a4b000a3c801810897c0004,
  0x421134001e0800989388a88804808423fd0000488042080181d04368c802a0800107094e30808008b4b0009c4c81b803b24bf29401440802a8b00b4cc800e04fc30004208076210053bc80640801ca500d26c802c08004ff00667c801e2be250001001eab000145065d80054080089b305300804602edf4002410d2140050080c12b0004b480281d3dcc003008013270037ec80440800f310134d4801c08025d9000abc802c0800a9324806c800c27f10400b808004cd133fa4806e53c360047a01a09c01d4080031d33878c80060836eb3000058802e080457d000a5c80180802fab01a40c806e08056d5032e70806a07b75c001e0ff2400008a0d59000348a88c80038204fb8005a0800c9d0080d480045e11240068037aec00068df140004004e540000608246970000e4808a0800115a53ae0801e01e264007e02440800b4,
  0x8000f162b9d4806808031ff010e5c801c9c08dc002408008713c330c803e080127d009010801c08005cf04e2e8800e06a454004e0e4520007208b5dff000044801c1603a4002406d08c00020805ced0010b8804e08009890021a4801608002a1636ff080120dd1fc00a20800829018588802c08bb35b000070803a8a43a4009e02e400028237314405ac01feac002e080009d04567880541b9a2000060802f4b00558c804e0801c73005088801a094fc7d00002c813e08013af007ac88028080006d080010f0b992900086da5d80018029af8000428ffb00006352614002603e618003c080157d01aaa0800a080136913e8dc802a080022d006e58807874404800260801c4f000f048088080269f000b6480060773a000060a6b6c00c00692f4000c08004c10800593007765000e081685b000ca08028aabbf000c80800c2501ca80815008001eb00a3a081781189b0001e,
  0x52e4bc00a408f8afd00001c80340800463154cbc802c085f4b30001e4804c08010e700ca44803eb60e10002a0542e4004008137350002ac80ae03ff00003e08000e901b46c8112302ca000660800ae7007b0c811c0804ac300192480ee080076120fe8083e401ec1801a40391b000de17fafc00320800ffb001e50802a080101f0010948012c8b8880048a055480084080010f037c40804e0800e7500188c800c080033b006e54806a01c548005c02900000a6084d0e100008480020807ba1000b90804666d62c0018138b94002c08229c100110c80360801b0500173080580809fdf000780805c08014d50618f88058028ed8016851e4d8000c080041900369080020d4f14001008000ef08003b303e725000e08003fb714970805a080d5b50008ec8288093f29100003484fe33ca7000041701180026095611f00001c800608215f30000d080be093984001e032f8800de,
  0x247b78004a08019a30283b480783bb934013808006cd00409c822e080045501e3f8852e08004cf00378480d608038710138f0800c6a1058002608007cd003a9c80041c086c003c0818215000c8480060822e5b0000c0806608000a708000bf07220500440706f400040c33b4001e080015106aea880260804c0f01769c8004082e79f00006c80080a3954003a0800053080050b0847b1008a17421c0002082379b000118801e04252c00047a1cfc0054080017b08001b10cf3850006032ac000080ba010008a0a9e3400480805a4d00421c839a0c73380006081fdd50000b48008089458300007480240220b4001c08013190a67dc803c080121d0a629c8026080013700b7988516080a3a900db5c801201a6f80028057fa800120800fbb0b754c8018085367d00005480620801fb50445c0803a04abbc016e0eeb30002c081e26300030880220825fb100090c80020800829001f10801e081b4e700028c8064,
  0x3bc23802ea080023316f22c80780800a7f05887480040245c400060800185097200803e029edc00220803b7b01bcc08092082fa9d000064805809c3fc003e082fd17000190800a03960c003c01d4fc0068088c1c001008002b300f474803c0801dd70ad5d4801e08000c1d8cfc0804a08008a5023d7c80220802abb010d58802c32c9f000241a0848007218d3ac003a08002f5010950801e084b50b00003c80320621100090030f10002e080be2700074480cc08000650302c485b2080dc7b0062b8801a0c8edc001e08039290162c88040080cd1f000228809c08026290db750800c080150b014208802c0800175c0a0c0802408003b90196b8806c0800509003620802e069bdc000808001370c248c806070067c005205c85000900811ed9000150804208070ed00cc9c80840a7e33500000c808a09ebb0003ed31f840052080c635005df080146e0a98009c1433900004,
  0xe07e4001220989801e62db72401a43d0f14038a763dd0001408007c366f268800a0448440080d5ad8c0012080199700d7f080048b42f8004e080052900438c8026080001d08000e907dc81409a0800071c57a8c8044080582b000fac80304c668400b2080011b080023303db01002c1318180028037008016a2a4384001e080f60b0057b88006029324004008006831d196c8068056bc40016080210d09204081fe54216c0134080f8d100077c81fe028a60017208544c002c8e3f0c001220800000040801b470094f8805652d4c4008a08004270bf258805408069470005b0801208027730012ac8046085257d0001e080184b69900036080092f004a64802008003b38d002c8040034df4003c08018e504acac800e034db000180800cfb001ac080a00800119940080801208febc900003c803c08000590c2cf4800802e98400cc297be40532,
  0x800593007298807004c188004e08006bb164c04802a08015d7005a188072320d54007e060618001801d2f801fa08c624003604fd68006608001b7031f248090080028d06460c80f008a847300003480a66efa0000c0080035987b58080240800a3d45a068806e3cabc401ce1a11c0035408059db028bc8800608437f300011c80160803307016da08072081755d0023ac801213bd08002a2bb8dc0008080b1a900023c8024c1e40c006a371bc8008c0ff74000d0080226714d1e081dc53fa08004c206730000e4c3034002e0802a2f000768805a08008ef01860c804408082bd0023cc801208036cd02aff8802a0816a51001bac80420801df901a62080401819200078027810003c080014b0b93b8808a08001c9021534800c080cab50009b4802a08002a500d0c8800608023dd10d66480261a0020000c0800e35010478801c58f950009c08483c50000a8801e,
  0x8bf2400281594ec001808000950c6aa4801a0f302000280800a5707edb0803c0800f4726653880ae11f99400620802c570100788616080019101fbe4802c0802b33043aa4801074c304000c088fbc00383a769c006008000b36db5e481320804ed1001fb880460800b0300a8fc801808001075ff874807e0be050002c080187101bdb880d6080059f00aa1c8066032fa0003008018c1009e4080060f8d840026080e2cd0003b880060804f7b001bdc808401b3140072080428501caf0804608004cd010cbc80a8068d0c00ce04e1280054080094d67691081f209f316f00001480845a4604003a08101ed0000f082d2080531d000394808208061c7004608801401d4e0008e0802f29027e4c80a444d12401fe0800b15005e4080460804ab10010ec803608ae06700001880420801c1907b7a4809001c92c00800802fe700a4ec801807447c00040a68e4002a08019c70020588020,
  0x8010250058b88040149298036c08019810020a0807208008050e2434801a08027ef005ff880167efe6400d2177ac8003c0800cf1002d0080da0286e4007c08001cf080024108dd45006e080083300a138801c1019400026bab17400067005c8001e08020ff00137c802417a73c000c0823c110001ac802a0259280088080926b009df88032027c040028080395b042dec80e60800a6f0022d880520803497080c1c8038080156b002b1c805208000a3080015d3ce1f101940815d930020788468080012502f608800c08009fd1731e080460801b3708061c8036080047f00eec8800c07341000540800e3b004398800e08005115ebd24805404ed6c004204e320004008006a10a4be0805a0814ce7000fe480664d87a00014080025906a9d8800a081ba15000324801a04597000343fb38800800420b80148b053c8000c080004f08000711336210044080028304856882440803edb020eb0802a08018a7000a8c8014,
  0x819457000710802208001fd04c71c802006c22400e42be58c004608001510e17988002080115f001a6c80780800dc702fd4480461581d800b408017e900a0b0815808016e508828081ba617f4c00120813d93000198807a04020400be0ac0f80134153a30005e08007d3026664800208006d90312b080042cbbd8001e0a3734001808d455500005480624a00d8001808738710001a880460834223000144817c0759bc025e08049ab047888817465c74001ec0adee801d408001010280c0801c0825415000618800c39a410000801c8e0000428af580042080127d00245480120800c91038af080020801a050aac4480460457e0005401a62800b40802fcf005a90810e080c3d10027cc802449c6a4000c86db7c003208001b10800281009cb1006a08000f12fbcd4803e0802db3001d60805e0803d21031284800e080010f080013303c0f9001008023c900bb68809005b54800c8,
  0x8019ed17a85c80340816240012080042d9d3ad0804801aa60003074b20000200800955001940806408000ef02c238801808005f3006ee8801a34155402da058c2000d80800107080072700f871018608001d30cdf8c81c20f186000de08084a901350c81140800ac12a564c800e08004c700f7a0800c21f7e80064080018508006a300f6c1005008006df047020804e0fb3bc0030080051b0a9aec801208000a7ba280080b40817e43000928801e07affc000c08004bd00b054801e376018005408abe0005e0800a57005004801808030a900b94c8042151770002c0cf29800a6097ee0700000c800e080279d000830822e63ef5c007202a11000eaa7f0140028080085100c1a4803e080e08f00127080c62169bc01ba080018d00c2108036080035b2beec48006057648001208006d9480834802a1ad7e0002004b560004e0826fe90001cc80de08005ab049df880dc138bd00290,
  0x5d16dc062a081ba7f000728801601d3940002548c98002a0805b8701ff94800416e81c002408102590021cc80560cadc8005808002770f0f48805008011d700f518800a0a61dc0056087958000a0835bc00128f3370003cb7a06800240c1bf000140800eb701cfa8804653f81400140800c0b6f203c8040081037f0026dc8042080001d0faef0802a0800239029f04801e3a05c00036472344000e0800f310030588070c1bc180018080161b0be27880cc08001eb07e1b0801a07c80404144a5c0c00100b1504005605dfe800dc046410001e080c7c1001194804e080cf07005e9880c008008c306cb88800c0800551040a408048249030012606ff2400240912cfd000024804a080668b000428812c439c1000340bfa18002c080634f000350807c0800355212bc8803cc4dd000020081962b0001408058081be5d0003f0804a,
  0xaf6b000080800623557260802208b82fb000024800820fad400241dbe1c0052080022d2c3b20804808018d1008af0801a9293e4000a5c5248001808103a300010880120804a81005e74803e08038710029a880164b557400246c258c002a0800f431e9cf0801208005ad0ae2f4806e08000a301ddd08144035b5801aa080ca2500850c8012080446500b8308046080010115f7bc800208433f90000a0804609801c003c18e99400960801a7b0c3e1082060805dd3007cb4832a080025f0100d080840800d2d004268802808004eb05fe38805a08003130273e48012b917e0000e0a721c005a973430003008001992bf070801e02e2d4003a0800665003240802c0423e800340c4380003c3f7b78006008000535892d8801201a28c002432a9cc0018227e74001e0852b97000330809c0c736800c608000c1080017b03c2dd018608006f10070e0805008004d52dd000817a,
  0x698bc8000e040cc4000c0802501004f24801c080033b005214800c0801fe10026ac80480840f450003cc801e2711e800121a5b6c002a0812f91002ac081509332a0008602a1c4001e0e26b8001c036f6000d422bbc8006608a8fc00242ce6c4054a75de30001208006c5002a54803808017b9003f1c803c0801d63001274803408027950228e480620808a770006c8809a08063ef0079bc8048048bc400b408bf413000054806804ec4c0042080e275000a888018082378004604884c003c080386f00075c80cc4a5374003c080037703a044805a090a200014143c48001c0666c000321e1edc006cc2f41c000c109f3c001208055f3009368800c08032b70129d080127e446c00040808d29000414803e05a5a800600801f010aa258803c080cde50001908130080003b080011b0eb83104d60803ec9000a8483c00808105001c54800a,
  0xb6b94400b40bbb84000e9286d80042081a30f00008c807267eaf0004e0800b1b2261b48010031adc00f208002dd110030805e08000c504d124810a0801dc50cc2e0825008004ebaa2e00806c080298f0c8b688044083c37100022080900bcc8000488b217001bc08014750010a880fc080366b00488080fa08004cd02b76480022736f800764ace8c0002080266f0329a8800a05816400123638a0001808075b500c0908018080685d013200801402b028006a0802867062ba48006080006d08003fb0373990002219f4c001616b7080062093580f00001c8082084494d00030083860830ae70002b480060801d4b11c0d8802a0802e85000e5c803405d6b4003024df5c004e08372d70002d0804e289e2401dc0821bc300059c835208000df01b048809c080033504ce0080980800a97001910806c0e5ee80022080044901abec801a08031ff01f180804e4ae6f400180814dc0016,
  0x3c758001e0800c7702e61c803608006b90049a0802e161214001801ebc4001e0825b8500049880748f9350005a0868ce30000dc80160291f000320eafac000c052cb400221bd35000389f5c6000100803983007440803219dc14017e0801541169aa08026080007108000d385460d003008036bb00208c8072080153d218cb0801c7dc508004a080052f0fc73c803a487710004e080d2e3004704805a1269c0011a080455501ce5485887ff614005019054c00a2080013701c868802808005fb038b088008080b05100045880100800cf10c1e1880508fc188002432843000a00ff2d000140cd3e800460800ce3039d8c802c08000599a561c8036647db800163c07440014081f8a3000ba4800c03ddbc000a5617c8002604a2f40022264b58000e0802ac5000784808e08008cb059010800e722d7c00102024ac003c,
  0x802f1100f27c801412e1c4002e081d387000a20805403cb58002608b7c3d00001480120803a1f000d28801631cf2c00c008006f700318c8030080067950076c802008001af2687b480060a39a91000010805208007ed3f14ac803c080748d000a14800808004254a2f64803c5a1b5c008808003ad121f2c804a0801697003248804208000a703fb3c810c0273b4012cd1b52403440800f2900230c8142577c680230611f4800120a38dc00160847bc300034880360809bb7001ee4808008001cf00fd6c80a05973b400140800d790cf58c8028080020902a8c4804e0800ae70fd9f8800e4f6114000602585000a03c8d90001808005e702f5e080140862c3b000088808a02ad1c0064080003508000c54b170500800800a93018b14801208066d1000a888004024570000c03cc48001e080705100b37c80260804e0500047080768d32040338082c3c900040c8256081ad17000a388048035ec80038,
  0x348d0c007c1a75c40050099bbc00060807991003e3080120804c7f001844800413e234002a080189b071c70800601ae14004a080eb39000a30802408087b3003a48800c0236b0008e0ab29400069b395800bc0babf0002a08022f70a6b9480360809b27008ab082d00800a13002050800a0800737014e8c857808003fd101894802e0806b050011d0800c080364d079c3880065856cc000e02d2f0005808013190dd7c080a803d710000c086eaf7000168801e15fcfc0018080042597e18c804a08dfbd9000038803408000bf08949080f0080010fa947f0809808069c50007a0800606326c004809487c0022046080004a080e09f00032c801005403c002603e18000c6934504012423aa2c001e1bbb50032c05aa1804a40802f51005d50801008008bd0336f0803c08007cf002658802a08000ad080011b01cb9d00960800683035868801208000bf535d1c8018,
  0x800481045e08802a08022910031c4800a044070000208e5d4001e26ecf0003004f1f000ca4e255c01b036d4640062080002f085bf880880831ec70004f882367ff844000608005cb0505f080285faf0000aa04658c00ea043ef803060844a4f0000ec80541a6d94004624bf280050080269b0008f8800a0800277008cf4801408aa41d000074803a0812c6b0028c8803239ba5c00120275c000241c1fc8000a0801ee307a3348086081b4f100050880dc2216a0004808107470002d0805408001c10d8cd8800e20cdc400a00438e400ea02812800060801db70012e480060809ef90061e0807e03861c001e06ef280012a9b18c00962bff38002a080002508000efcf9c0d01f80801e8900098484ac08001a502f0bc807008395cf0001d48078080060735d1a48002035108002e8f56740012101568005c02ce70001e,
  0x8013d5016fd48074067154001e01f4a8000408005171727a0802a080088300585c801808002691ca094805a032478025408004b1003980812008125a10036408214230e38009e080b9a700421c83fc70bf7c001808017bf001ed4802423a7cc000a890dd800380745d800040284a000060e44d400240801297014ba4803003e2a40006080337f0205e08072094320d00000c8054032e440012080041b004dd080120801d990b6754800249df68005429f0200064891ac8001e080011902f37c806c081077700066c805c82ee7404000800e9b0020648038080665b00395c803c08096ef0072d4801c0b1a1400d2252dc80050080178d00b22881660800cb905975481ac0495ec006605f438001c08001cf18e28080d205628c0018081150700063c80260802a970555a0802221bc1c005408027af027a14802a086fa930001e0802c08050710011688018,
  0x80035502ce08803e63e98c0100080206300954c81ee0808e510058908118080819d002dc0810803621000f61c8cb4000e0803941030478807e08d698b00002c80060800b9b30e8a080640800047061c38804e080236b035e2c80744a9fa400c633e968000a080010f1e5d9c803008e4a4f00003c800e08251dd0001e8804e080268300778c80120801e8900197880184e3278008a08021f50066748006080045d63d778802281d88400f83716e400be48262800bc0568000214080ae7100b6588086080398300ab64837e0803d1f0015d080ae08855f10000a48094080035507a6ac801e17ead0000c06ab18001e0cd38c00148d2044003c0808a1900027480703265ec0030080046306fa4480c095823c005a09ebacb0000188014081c50b000080805e080025102f94c80860800e350096b8804608181810000fc805605ea80006608016b500562c802208015c1266c10806e0815d63000d948004,
  0xb1ff000620899db50000348006080c3e30006a08016080800300021c80120802513001170809208006550141d4809c080045500a0b481b0080138b00467c8672080a2310071508034081e5170001088006080ecbf0047f4800c0800aa914ac5480020801ebb13532080360246dc00840802443000e24808208002c519e678805008001b70577d880401000f800061d093400080d0e640022080079f0cfbb8801a0801af3000e84800c0837c450001cc803408004bd7a6e8c800208eb500018080a2d1007040809a096611d00000c8012080028705db88811a080997d000174803cc4ce84013e5418c00044080e54b00726880b408108c700025081a80803c89043b00815c01e258002603413c00c43c1e6c002c08003e5c68ac480d6027b700114a9d208003e08005bf5fe31c80300800139149314800601b7a0001208585d70000f480124fd0a8001e6a3b64008402591c00420802a830012d08004,
  0x2157c004a080107901427880240453500004042e8800380806fbf0008388036c5a8bc002808006cd01e15c8378080047f4339ec803601d3a0005608000490939a4803608072cb007c488024080079d0107c080120805b19002c5c8036080410b0005b08012080022d08002c5010b45005e08004bd02abd0801e0800851007d94808a08000a7080024103fa8100060812eef001f14800c286dc4002c4c620400060856abf0001b880ae08b880700004c80948e800c007415f25400102dbebc009208000a708000c102de390012085ff770001dc801eb5dea801900806947009e88869e053524001c0800dbd003ad480180801c73009504800607af5800140800ac101abd080180800223020ec0800402380800980800b110275d8802a08024d9006e6c8058049fd4002a0800a9321a410804208021af0126b4800e08020b10310f0805808019b1014be080b40808ebd000f7880e64d56fc000a0818f49001e7880120e38440042,
  0x8000e5140cd0802c094b96300003880060800c6d0503fc800408313270001d48030081692d0009e4801a9ee1f0005a46cebc003c876344019c080263f002a6c802a53f89800b008070ff009d28801030a4b80024080118d00933080082db02000de080d9330045c481ec0207dc00ac2c8e84048808063b300089c8040091921f000024805628b1d800060ea25400223db978001213e03c003862fb3c004608001cf08002f5009799001ed6005c0054080215f0007d480f232d2c0000608017950dde3c80762a5bf80032034eec00460800ec30010f880900800c5f005e0881380802593002628808c0a6eacf0000108018086f00001e0729c4003406606c000c08021c7013a9480320813823000160801c11f6e8000e080d98b002dc480a008003df00ddc4808010f87c003a080029302d8e880120803aa5003c24819216d91002a00800b5d66a4108222,
  0x8011c31fe06c801808002dd0316a48038024e5c002805ad140068a70114002e0800c6d0594008048083d4630000f0800c08000d3249d38804808002cf0585d8801e09a79400625ac278000a074c04006e080028d09801880240a74d000e80800151015540808c0800955001b5882b00806a2b0050588596084bf5300019c802a06f9c8001e0814f21000f8c8016080312d03c360803808000df08000e9044631001e4037b400641055ac000208015430011f88022034d34001e8d68b8001a0e059c002a8d33a000109921c0000608006232dcad4803c080c7e1005f1c80120800dd500eb98801e01e72c00080979dc001c0802d610026dc805408008410048fc807803cf9c00bc08121430001cc81800800f4712ce4486761d03b8007807cf68000208001eb4b91b4800409d211d00000c801e08005fb11736080240a7f58003608000c7041ae48032034208004c,
  0x800185026ff0809431eb88001443b3e0004008141d3000120802c0f893800bab3d67c000a0813bc10015c08044080049d069e78800a08336a70004d4802008022670eb7848030085bc5d00002c80120cbf2000820801c4b1c229480666c6b70023a080546d000b94812208003590d24588154650910055808055670007808014080095f01b9b8801c1c1220002c0810b9b000428801208009fd02f314801608004c1005778800203a07c002e08033350007f88026085f7fb0001348042080fc790003c880c40816b410003c0804e080009d08002230c4d350014c99d3c001e0801c33001b4080160800dfd0054248036507588001a0809f910001f4806c01c85c002401fbc400280284ac006c085ff7b00005480261a0ae0004e0802821000afc80c40805cbd0007a48272080609d0007a883ba0924d4012a01bbd000140806b5701c2f8802a220c4c001e1c9f78001c08009250460e08042,
  0x800a630070c0800a07a16c003808003a100546480784b2ca400040800b472613fc801e08001510dda78804208216f700008480240394a400120805ae5000888802c04744000880806859004e908006080060716e06c80060800a3ddc5078803c080480b0041a0801e08005ad1db9ec8018080119b0028448006080183501060880180814c6f002568802c06296000040801319177dc88012080085d03f5ac803c082604b000ec4800c0280ec011608168530011f8843cb118c003380801f85021d30801e4dda9c004608101ab0006d880180802d9d00094880080803b1b000848801c08048e503a9b0803808054c50017e0802808093550105f080300dbd50002008004ff8d47b0805e0689dc003e080043f01a1f880cc082bd1b00016080040d831800ec0fef80002220e7dc00a208008e12ef8d8804a0801f970011548042080041b080042d004f6100284b0c3000026b88c4002a0802ce9000aa8804c08001750247208098,
  0x40641401420803f910009a880f8545ff80136080a939002ab481e60802c81048ae08014269218003601c4fc0028080049d05a1448032080337f01ce28801e0804aef001c9c807e080bd410005e080a209808e1000014800a080018500d9f8802c073390004008006a1016f50801a0814cc90009a480100802db3035afc806824086c00240801e2500c6ac809a08109e7000330804a080247909a17483c038815c010008003b3012edc801e08023ef0006c081140809ded0038b880ae7aac3c02cc0801c3d002fbc806608287c500009880c401cbf0002a15b54400204bd0b400121ae7f8001c05dba0001e0804f870002dc803208001eb080020901da41001010236000320801a2d002b548006672190001c0800a93002f88802c03d7e0008816bf9000ce087e54001c22ee34003026c7e401a615ef30047a080090534fda481c808000c508002dd0285ad000603d1800120,
  0x82c2d50001c880060899f3d00006c802cd2685c000c08000c105a2e4801c1efd2c00020800fd1004e70800c080143b001bb8801208037610079f4803a0800305460b00800e08013ed00c944803c35cd4c004e08048b903719080220ff39c003892fb1c00cc08015c11b11e481260800af30f9328812c080c7bb001820801608005cf036a7480680800abd0de964804c0800d2b0029f48012080315d0015488060080146f38eea8805608345770003ac8414714dfc007e0803c71009e488004061b30005608002a100835481f20801051002200802e05a60c006036d29c007808298cd0000b4800c08146690003b4801e080006b080048b08baa1001208000d304b12c803c080007f0c8ab480362137380006080061f0813e4800c15da64007a080170909a58081864e7c64005e080059f0225a8803c03bdc0000e080295d054fac80160800745004ae88008088d2f9000068802a07a69c00be54ac38014a0800e3500473480bc,
  0x80016f1cce6080120800e4b0148ec8014cd54fc003c08020b102e3cc807e82d4e0005a0806e15008d14805a0807e710002c8801e019eac00060802bf90019f0800c0800ffd0029f880582ca498001e080150b00164480322cb7a8000408057010005408018a60a70005001ee5000180801ef701a84080960f7994043004b3b40068087da790000a4808403ebac01ba186dc802240806283010220801e351e5c000a08003a90748b0800208594c001e7da3d0001e08004cf00674c801c081ed670000b4800e08002b3c54f8080460800cfb00ffe480549a9dc4006e0802db50005908010706410001808000130800139172f210092080061709dbf4803c08005bf0f4cb4804208015f701a900808208000f104cdc4802a08002a50ba438817c02d6d000e2080510b0002f4815008002770150fc82104c23e405640803173000b4c803e8966080018080d0a3005df880183018680010,
  0x879cdb00013880680801ec5000c98801256f02c000a080800f00f8708090101d3000420805fbd008e448066863e80004220e44c00900f67140012084dfc9000078800808000d36918f88004085876300006080660802285069714806c08003fb080045500dbcd0066080e3e10012f08060258ff0017408016c30063a883aa80e3640324081c05d0000d4806a1c0bd8005a0879b5900003c802a08930d100003080300802615008d90801803af80003066816001320b745c004a08090df000428800c3b24300012080cd670004e48048089dc5d00002c80281a2f140008087060d0000448030022114001208004a90db59880521356b4005c08007eb05b6fc83b80800a8b4df55c802408000d31aeb54803604b0a800546032100114a42ed803d493f8800010080036d63cae0803208041ab0166fc801e01d740012009d7800016082225f0004ec8030558c24002a,
  0x100003541c8788012080ad810014ec808424d664002a080858700ddc8801c0800ddb00168080840e29f8003208080f500039480e222a0d0002a7e1d64000e0670a0003a08000fb080017f01d58d00800d6024003a,
]

theorem S0 : RSFrame.seg 52999626000000 52999626997664 0x410410410110504514004514104504414410514410514504514504551154514115554515504515514514555555545555111550515504115514515551555505551514514414555515554555515515555554514515155455510555551555555551515555555455555555555555555555555555555555554555555554555555555515515555555555555555555555555555515555555555555555555555555555455555555555555555555555555555455455555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999625991808 0x0 D0 7657 = true := by decide +kernel

theorem F : RSFrame.finOK 52999626000000 52999627000000 52999626997664 0x410410410110504514004514104504414410514410514504514504551154514115554515504515514514555555545555111550515504115514515551555505551514514414555515554555515515555554514515155455510555551555555551515555555455555555555555555555555555555555554555555554555555555515515555555555555555555555555555515555555555555555555555555555455555555555555555555555555555455455555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999626 * 1000000 ≤ n → n < 52999627 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999626000000 52999625991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999626 <= b) (hhi : b < 52999627) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999626 52999627 RSData.cov b hb hlo hhi
