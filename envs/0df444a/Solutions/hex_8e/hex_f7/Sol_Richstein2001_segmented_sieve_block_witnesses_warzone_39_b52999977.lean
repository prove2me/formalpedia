-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999977
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:54.251355+00:00
-- url     : https://prove2.me/submissions/19382447-145d-4e0e-976c-28b7df40b712

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999977. Every even n in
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
  0x37f69c014a0fe960003402c9e800500805d410020088004299f70001a4362dc0028864534004a09ed080018099f3800041f7a00003c036378009c0802333000b708020048710002801f2c0005408021e50015a8808a080321702b614807e2ad9680066080013d024b94800c7b75540026766b280666080c019005494825e0802da90005b0808808000a3080019901a7c10018080c5c3005e5080140804b490022788004081cec7000360802c0802ff500a8f8800a0df83c001e08007e1359d188012080044944a354802a08011c50033c0800c080075500238880080ffb3800580800c0b0017e8800e08078530007cc809a081855f0002288002081b4d9000154801c080130700ba9c801a0839e930000f8809a080018d08003fb028b85000c0800ffd27caa480bc0800a7507dd2c802e08003d7015618803808003b905d77880160800955005bd4802608038e1000460800a0800871003c3c802c0803e2f027314961e,
  0x8013af193264806408017c91c25dc806203f838001eca21c4006a0806ac1006c7880066c2fdc00cc080080500fabc8036080007117c68880180800b7b012768802023de38004c0db42000860808e790046f480100b700c00720800eb102f010803c080017f134b68805a76b9540012228900009e080668b01d68c805208bc20004ead082c009008011a10243cc83740806f79000f7481c8025c3c0010238d7c002a099ac80030080062f0208c880300833c95000288800608604a900027c80123355c8000868fee800660358c4008415602c0012024f800082080010d04a2748044080063d01c4bc80120459b000040803437006fa8801e064d7c003c21f15c00f016527c023c0802897001d2c809a03eda800aa0371140192038bd0021008006f10181908040080022d02e89080de7e0abc0044080010f2ef31c809c,
  0xd2c3800ac080031d018a808128a780f0010208aee0300005c828608128e3000ea080140802b27001a38801e0809c5f000434800403150c009608d8fcd000018803608176b300023480980eb07c003a0801d7b03ba48801408063430020f0801008000a705349080200f5c30000a080028d01f0a4800c0800c612c7e7c804208020b900a5c0800c02faa80014081dcd5000500813685085401340e5094018601b520009a080060d215a54803e0d0f30005e08259df000354803c082baa5000c3c80aa0808c6f000d8880e20800d3f002f64801a08094b50005f0801e12244c002208c610000608006fd0610bc801e08004cf4f7dd880360b76b40008080468d00037c8066026060002e0805aa901fa04814c77474c033a0800bcf0027a8804296be44005aa8dbc0002c601228004269fecc005e080022d29cb0880b6086df4f00015481ec052924006093881c0048,
  0x800067028e5481221db7d802ac02bd0002740805ebb0290b881c4ac5d900052080115f076ca4800608021f1001c20803208010a544a124800c08082450005ec80124987c000be0800a9918aac48012080012502a660807241b8b4002408002810800463007285003608016b5076578800239914c000a080110b0ac3b0800e2ada54000608003cb080051100d1490088babf58001408029a7001f90803608c3d5500005c80f608019b5002c3884ae080095f026bbc807e08010fd003060825205b65c017c083bea90001b4801e08013c30018b8800c0800107064690800c2d7498007008053150014e8809c8e9a40005a66042c0014080aa570056cc800a0800fb5004dd0800857d240002a0800a39503c1480720af63a70000088012080808f002bf4800a63cab000020802fcf000db480184c684c00100801279003f9c8026076850003a0800161013fec80200801bef002014826e2a87600074080d6c300011881b0,
  0x64b14004e95f4e8001c4c39b0008c080013d02ec288046945bac003c080102101c974802a042ea000900803103022d40809268315c003005e4cc00226889c800420832d5900020480205a7864004e0cde08009c0e9fe0019002ba4000e4080f11b0001c8800208003df00f55c81622f2670034e080070925ae948040080803f014cf4801e0cf4f80006d16b14001a3e55580004080008b08003a101cd71002402adc8003c0805579020c1080020383e400460803f8b00084080a8080011b018c9080200800d4f007ff0804e08bf9c040e112438019e257edc001005f10c0002029428000a080252700af8c800c08002e76838ec802060ce540004168dec000c08012fd00873c80480beefc003e53b580004c0b2f98004e01e4d4002408006850086648006d56fd80054077df001da,
  0x80102b0017e880300800dc9726198805a0801f970084b48020080b8eb001144806c08213cb00046c806a080085d110898806c530a3000206cfef0001e0813d570010b4801e2ddc8800123830bc00340495b400266dac60003c0802275043da88028080139d2f2f68803c12a9200080080022d158ba080520804159002b2c84ca0cf1a8013c5da47000140976180010101d78000865e83800420801dd702635c80dc7978d40044694c0c005a0e6ce0019225bc4c00045288dc00020800581005410800a0804c150004ec80544ab61400422c30d0003003021000180c9660000208021b500200c804c0837f6700030c8020085dc85000044816026c694005408004a900a524819a0800e6b003ba882e6081002d00012c8246080047f2ffb508012080957500189c800e07ab10002223088c0032036518007e4824bc00e4,
  0x8000b52eb690800c599fe80036080100f00bc7c80180802e5b002ab4801480527c00160982380110080574d0030b8804810dcc8004c14e3800180038e8002240a51f17000008804e0800971005924800c0854eef000044803a1fdd30001e080026506de84800e0236d8002e081106900012c80960805219001770801e3f2fdc00fe08055b7027de880a0080079f0096a88072080008908000b307f9ed001401a4f4000408001b16dc224806208141af00082080121375b4004208003a91080f8801c081b98300030080740802a130118a8800a09f031300000c80503a3bdc000c08054350004c48054169b14004e08002a101b608801c08001a50ff2d080b408024b500403882dc080c6910003f08576080010708001370d3eb5003008016a90785f48002032aa00034080af9f006ac8801a02053c000a8141d000060800281080032b006ccd00ce0801e2b0b8cb8804e0803ff1023cd48018080193107d2dc802e08000fb0337e0800c,
  0x80003521dba8807808000e30c889880e60e2b4400820803d75004e4880a409dd7a300001080720800ab506c20c81240800dd303e454814c080024b02754482c208004250057d88006072444002608002dd08004cf014fb1004208003f1009d84800ccc0cf4003001be6c000c3bb8ac001c08022e500f1ec805601f9b8009606c7cc004608001910a1340804e020bec00a2100001d497ca0804e080b687001074803802e5140078081012d00093480040805f650174cc81a6080f7cf002750803a083180500005480c8085f35d00004c807e05c51002520805a13001934800a0806155000a9880260699ec00040bb23c004a968d10002e080029508005a7005e2d00680800af105345c81bc0801a4d013da482e60808b09003a8082100800e75003ea0800201ac6c001008014cb08d7d480a40cb86ef000004803c025b4c001008025ab00128480020439e8000a0800fef0364bc801208000df1087e0809e081cbc700010c800a,
  0x8012fd0014588072a502640098080658d00f6a48004083d7c3000114801420bde4001e0acb58001c087f90001a08eab4002abc81a800189899a8004e0803199005df4800c08015bb011174801c0800d3f00789c8062092139f000028804809039801720800b2900552c81647125ec000602380000240804ea100200880480800f25003f38804216de6400f60446a801321c465c03f42ab52c00bc12e9a4000c0d777c001008017bf00192c800e08006830102e0805208021f500513c800806ad140084050864002e05b42800140806d31002120800408002937003f8807e6ee4ac00480805f110004a48008080189b01331c800a0800e9b0052f88012080014b080035b016bcd003608002a50b0418802a08982c0042036240001e03a5fc006e1926e800d008009a3005a18809202fdc40076055608002062a1a80010,
  0x58b150002c080b1b90003b8807c13cb6000900fd8000056087c3400de08006a3003e088028080175d01e8e8800c1fb390005608007f70552ec808e048dc8009008003351830d8800e08003d7013b2c81300800b3f002f7c82f40802be70008c483600a9168500000c809c0cd5840002764d28004e0fae7c0016b8e660000887f59000060333a40036087ca9500008880240809311002510802e08013d5040164808aafff20005c023a2800180801169007df8804ecee25c005a1827b800780803dcf015ed88012080010dcf45a4803607ddc8004093c6a8002408004cf04566080ba04581c050a0800089392538839c0c6d2000261ec05c001c080062f84b64c806c0b9d3c001e0800a63d6b6d8801a63724400120804855010fd0800c087cf63000038804c0800287635100800e5572cc0004178d0400560800265060af08064,
  0xb6439800a008005d1006fd8802a0807d8d013b3c8014d93744002a148b0800124344dc0040080085901f014802c0df14400c4106f5c005a0c9b1002f60800ef900154c835e08003f506edd880443aa7400102082acad0006f4808e166aa0003e08004cd1c0cac8010080038b322fbc800208005c91cd300803a080ac61001d4c80de080003b0800043072db10048032c40005008001df08002230077e100600800a7b1743a0803a080010f0108cc80200800f0d184714802808000650800305192c25000c0825619001014808c0e92ac00a004f7c4003808003970049dc81ba080023b08004090144d9016808182930012488014081174f002e908034063828030e164eac01480cb07c00f82a826c003a03c018005a0f69e4003e0804f6d0002f8803608001c900d84c801e6ec74001266d76fc00600ebcb400040813cbb00318c80380e882c001c03be74001a0a36700070,
  0x800fe900a7fc80367ba4b0001c0ce838001e080015b1300ec804408031b10087bc8150053c2c013608002e700613884560800dff18e51482ac081e151000084802c1662d40042089b180004080e84b00162080780800f290be110803808009890108408022113ebc00b01399cc002a0883d800286d18980012080072705c76c801a080013dbe60a080060744140016080135700d3f880020bf1a4000a080195b00ef70801a0807b35014b04801608003b9125f10803805e3000034080003b9562f8804408000b508001bb060071001e0ff7ac00f018925c007e03039803ee04ccd40066b0c190039808010c127cf2080ee3105240068080052f006b2c8028124e84001408007e10514fc8022087f19f000138801a083159100016c801c080091d1120148002084fba30003c8800481edc000686c58d0003008004c7016df080220800ad904643480420d11780008,
  0xa65da40038080317300d2c480e210000d3075bd08060575670000e07f08400180800a9701c90481902f9b2c045802eaa4003408008ad28f3a480c808d6c4005a08003e536de58801e081e29b000be4803a071e08006c2532c0007acebef40004080b9b700696c804a081bfe30001f0804c08087c500064880b40800ae501227080260829eed000cf4801227d940004022f140002615958400420c59f000340eac1800143813a000120802803005f9c80ea96bb180064080012508001c10b44e1002010c5e00054129ea80022b893440012080006d6148b080de08023dd000cfc8186080041935836880bc080038f00b09081920805d0b02611483ea08009c702661880cc0807af900850080043ec388003e081fd2700029c809408000e3080020b0ef46d0024080078d15126c800c0801af3007314803208076db000d70801c080009708000b5719689002c10be00001629a12c002c,
  0x80107b4cdfa0804208002cf12078c804e0845b4d0004808188036290019217f3740186598ac0001c05fd48000c2ff6d00012080014bc4a9dc800e08002f5007070804201dd44005e1a22300060bc679000440800655003f8880241e826000040805680006080032b216d5c8026081fca3000f80815a0824d0d00048c800c438c6c000e0e2a08002203efdc000c05bc5c00c208030a9000838804c2b12e000a4079cd80004157290004808001f7376a4085d6086e95900018c8126080018d09eb988036080c02f000f6c8038080028d02703480061682e000780800fb50409d0800605599c00340a3fe8100000c81380801db7000c3c8032080095f03ebd88036080a1e300230c803c080763d00730c80669a8f58005a080122902af44805a08001070b1a30804e2b760c00460806c91000798800208000c587f064801802c1ec00180619640040,
  0x21df20007407fcb800463a5384002c0b8533f00000480de080263b07c9a8805e0216b400480bd984002a080003508000b316c579001208000d3080024b14b20d003034755c002c080a5610003bc805808030a3001cd481760800e7d042080804c04fe48002c08169e7000e30800a0800a9702369480740801c4b0c236c802208042830046b0801408002390ae59880223e30c4001e080107900db18800e08024df000ddc801208006d913bc5880b40802fcf043d00810615558c03da080392503e8c080dc2e0de801aa08096650035dc80620297d0002a0707a40022080166f0837a8803250f66c0018172724004c080138b3299f4803e0433f0001e0c2dbc005a06ff40000a0800607004bb4808c03938c003c4bfdac0036149170004c0206e8001e0883a4700012c801408000b3202ccc809a080057700600080da4914040136080007f173460828a080844f0009948016,
  0x2546400181d73fc00260a44200076080020b046a348074080107904c354809a080017b08002ef00c13900180800b47001cc8806c08001a305faf08032a07bac023e08003472733908182084de9700008c803c7cae0c00460800449004128800e06ec24000a080010d02ee18806e04fa5c0004080004f080048104e6b500560800c0b101768800a0803821009d2c801208d297700003081040974f800ac0806217000270854e207bd4001c90081c001806ee8c007e4ff290000203c344000c08069bb006c94802e08029ed01eca8808c080033500988081360801a0502eaf4804408061c90063048024089983300002c801e0801d71000f68801008001150c5148801e45afec00266ef86000280800f7f03f4b0810e08018ad0404048038032a5c00040800c91023acc80480800ae508954480080f27dc004608042cb04fa70809c0800089034db8806e08001190146b480101e765c008a08001a3080059900e50905f4,
  0x3878c001803db7c005a09b3f650000208078080055d002bd0807006255000320b1d0c006a0219a801100800425011e7880480802b8d0087e8810008002b3015018859a08000ef023a5480c60800161033678806008001b708004b1025369007808008c300f3a8803c625080003e0802a8b018bb4809a080114500a8308032080090700572c8072080350901dc78801e02318c004208002a101526880046957c000aa1536ac002a087cced000028800c146f00001e225fac003025196c002a032150002a3873bc004c32510400180801fa50062c48092080060d04b7d0804e029f3c00a00802ec3000774801a03ca4000768ef4ac0218c8177c01f608496d9000078803e080398300733480060801e89014530806a24ff0c00380800c830d4abc824402fbd4000208058550002e0804808012b3026db080300a55f07000010807008000bf03c3f0819a08380d700023c8040,
  0x2a308005a03fb6c015a1d22f0009c080189b01f0688032123e3c00480801145024074802454e7f401ce0adc0001cc0800f6b0055c8800e0801fff00824c804202078800845b3cc00138080b40b00439081bc088772d000068800408012af05c91080060aa7d3900000c800c080bf8900675c80360fbdc00008051170002e080102b014e8c8014d64f3c00520822b4f00034880500800071021a48803a349efc002c0813eef0000c480c4080195b001944803c0801d4100984c804208009ad0e8998802c08000df023240808e0df8cc017c083042d00035c84ce1d33500028080672701a7c0800e08051970045dc8024093b0110000148082080002f08001e718b2f9004a0808ac10005bc807c08a54810000e4800e08019db007430808808004690211e0802a10c2b4002a0800d1f0aba38803e0604940022080011908004c10280f900f075d908003c080083f02eaa0801e229cbc0048024edc0008,
  0x4e9e4001808016f90079d4802408014b7045e3480183a679400da1aeb20035808b02d3000030830254dcfc004808bafd900008c804602d870001e08f28c004403f28400064df200008a140dc4000a080085f6d45f88006080021d00e25c802a081cfbd000ac88014080048b035cf080481c24c000c4046d58002cd098e000102f0c40008c083bb490004b880160800b47006054803c0ca13401d00813b3d000484800a34b87000d208013070e8f2c8014047614002201e540000e036cbc00280802b130294fc80ba080aa150002a08180080043f192ae081f2107d54039008036b900a284800c6e8fbc003608043930049f8801a088261b00002c8006746b480004080025f0134d0801405b2c8004e057d8400120803cf1001978804e0801b2f0cbf54804c021d4400860801a87099aa88048080035951f6088012080746b0091e4801e,
  0x80082701a670801a085238100007480e20b2b7802d8080010f05ddd88222430894005e0800241479ef8805a0804d590414fc80bc08000df8568bc8046080099b033630805a790554002c080166901271c80d034c9bc0024080280d003a74801a0374f802680815fa3000168801408000a3924af0800a064bcc002cb947ac001c0800aed059f7c80260803af30096a0801208d462700001c80dc8ad3bc001407fdec0082110d180038080698300d358801c0231f0029a180b4c0338084709300020c801e08015170044b0801c05f5c8002608014a104a2c48046058080001808000d3080011b074d91000608007eb002fc4802008229130001cc800c058e340156d6604001c008001010234c080080801f0f001810803608d2473000044804012d164005008030fd01a4ec801602eba80014080044931489080181000175010ee0809c5baa680054c0ee40009a08004e10245c48048,
  0xc1fb3c0036091ad0005c40d8780118080013914f2088048080247d01c2d88038080109300a138802a0805cd101165c80040801ce1072474806e0983e0b000010804208176ad0012ac8004048fb4002478cfe40032080f4db0002f880460812983002b5c8180a89d7400da02232803340db8700098083eaf50005c080220d2da4007e08092e7004e0080c8080020b08002230250f10024080f4210021e8801e080039790f04c802a02d508000a0ab915d00000c800207f18000360bfd94009c0812649000284802211e308028208002a1698d54819408003a1004864802e0301b0000c0859753000108801e04edd400e64a44100060c35fb0007e080dd230001ac81d208001513637b08110784c7000a673eedc00f60815aab001638804e08037a90365f480da01f8380004080467f033de08030080006b068280801408001d301a168801003fa380032134a4c0022,
  0x4ca3800065ef03c001e0800be9020ae08028087376b00003080420804a57000834812601ae800144080fe57004c0880c20802173058814802e08003f50b32388002038dec00300912a4006408001df008e1480aa5962e800e86439f8000e29f8dc005e0801a2f00cdb0810a08081bb0010dc81780800971596154808614bba0003a082f7d9000ad480500802e5b055f7c835a080047f006e78801c081732100222080140bfb7800540812eb10000d08016020574008a5843d0003808708d1000020804608846c100009c810e08006ad009f18800c08000711fd6a0803eb330d4004608005d50ce9e8800608005cf015c3c804a0808333000bc8820e0800d3f0042848050057df4018008005f359b42c808a080240b04c0188058080248504e768801e0d254c002ca2b194006008474ef0000ac807c08066b50017f4809e080321d000cd0803482d50800300800c8300124880b40800049034bc08072,
  0x881d9f000168809e08010af0036ac807e292220000408000f10f14b8801e080fda9000624802408006ad1a051480620801433003a10805808008e90913208030080130717eb008024080127100130880440801c0900215080120801f0101741c80340802e3301148480a8082874d000ce4801e0800e59004b78806c0800a2100f240813808001f70647d0815ed35914004801c7e40048cf9e2c011211d09002be3ae6fc0012bf9d30005688c6e4000a080039706b6d080540807d630006a8800e8a116c001220a0580036080085d230a94819e080103f0171e080ca0a0f14013e08001bb0107d081086d6bc0006e50ad5400941d1dd4010801aa24002c086f3430001848024226ad4007e0fb9f00070080afb70083d080740473a8000c384910005a46a83400a046341c0080100010f020734825c080582b0043a4804e7ad9d800480582a80038,
  0x800b571e93108012083191f00020c801609564000300800c9100b0a08032080661d00a06c80160be29000502191d0004c52e6a800da0802bfd0013cc80180805683006bfc817e0a13b8001a0832f3b00006482980800ddb02a924802c0801d950020d480182141cc00100802329122ea4801e08015371867b0805c990b3800340801f0d022e90807a9be9b40028117ad400ec85a0d400401a42c404ec080aee90025a4805403fdbc000e08063c1007948802a59213c001e080077908751880040808af1008d00801e0a7124003808001f302f8fc804e080008308000a3073f1900280800c89239ce8800620415c005c0831d810001cc8012080be07001880802249f74c006008033b900c2dc801e08326210006c0805a0804625000414808408005a73d6b8480180fdbe4017c175cc4016e08001fd00b1808198080235902489080060806ca1000544801c080dccf0026c482ae81ba70028c,
  0xbbbe802928b88f4016a1b44f000401a2bf00068081f8b9000880800c08009050066588052080026908002e7010cbd005a3a1a30005c0801e25028b38801801afa8001608002ef005b2c806c08003d700453c804a7fe8f00070080083f002250806e03b414003c02c56c0040080b0b1003234806001e72c00080845b7500011c80160800101063ea08012080402103ca2c8042080008303d908807e07e1a4001808001a30283a48024045abc004e100001d08000894d8f0901b60805945001af483d2080028108002b3007c0900b608007d30936ac802208059210042a8800808010a3019088800a08004fd32f79c805608011390035a8807e11cb04000408032ed001bb4808c0814db5000ddc806408005b30028bc803273a750009a06adac00200804dfb0060448082044b080018082637b0000d8807a08001393aba4c8078080004f080007f03558500360a2883b0000088078a2018802c2080017f08004c70283d5021c038cac000e,
  0x339804001e080009d0a8e2880384b372800160804e3500b2ec80240dfb6c001803147c00a80800a630243248054080059366827481b6068130007a080044f03e36c808a080018d8d6db880120b0144003c080011b080015d05c29d00040818c970004bc800e33dd38004608218e30002ac80aa023768008208002cf008904800c08029870160bc81f41651ac00e401a0d401ea08008f59b0fe8803c08010b1027a50804808004fd0203a081f20802a7302d18c82e8080245f000edc803808007eb00336480360c1210005259fe2c000e08042530023b0800409577800aa02a35c00484cfb5c0006993ce8003a080002908000e52d5ea5005408005bf006bf480ba0800515004b1880240800e71001200804e0800283180fb4803e01cf28001c5855d000a808019db04a6a0801474100800480803e110020c8803c080e1bb003230802a08016af081f048042080017501c6d880300800a630015f88318,
  0x5a30d400b20803e41007230802a60822c000e0843edd0000e0800a081d00300027c80720801025011e0880548d5a000074080083302c0f8800c080c45700230080341d6d7800a8080019908003a101993900120808d85000ccc80480800035084ef4801e26a318003e01d7c40232021e28016e0614f400260801faf006830813608024cb03858c803608011a7014b98803c97ad00021826779000060a42c40006080258d04422880160800463004c14800808005ab006694800c3d59bc0012080049d04c7c080040478c800ae50b74c002c0ad7a401f6039f7800360800c950ea0e48002a818f8003a3ff21c001a080059f01e0808024090808001208277f70009148022080038b00edf080080800f43002bc080760800c89001d6480b608036e3000d4880280896c4100007882842379700498080373f0077608030080003d054e80800409001800141325b00016,
  0x8214010007f8801e08006d905841c801802dd2c004e080028101aee0807e1402d4000608000df0188b8805608008590044fc83b408cbca100001c803609cb43f000008800c08015d70268c0800a1333d400303a13c40002b290d8001c0344100006083b35900008480a210000610819c0805a15fe6400200949cc006c08009254956748028080033b080074b0074f5012e0236780094080062b0247208030023f40001e08009f7335e44807e0800eb761138882f408013450a4e20803c03aae8002a08014b1000b948044032654004e08293210000b08042178654003c01e02c012a08009e30031e081a048c7a001e00802e070069e08010080002b08001f31c38c1003804e7f0001808030df013ca080a012fba0001a082e01500017c801c3a88f4001a08034630032c080181363d0002e08115f1001ddc80c608c324500001880ec1805f00066c8bdec02a60802861000b3880a2,
  0x801247115400801219083400220a5a68004e08008531bd254805c080006d02195c8022184e00007e0c2e44001a0e5510000a0800065261984801202f02800140803703000d30804865252000b80800a61013ef0836608009ad37065c80240800dc9001af48002bc86b8002401b7700054080d393000a58803c08091bd0007f080ee8848d400aa0800b6f004c4080308f19e000483f98f002ac080062b00333880880a237800262f4d340040a02b4c001a08000ad038708802e01b38400900509ac0024081dae300153c8054081333300195c80b608034d30007d0804e2b8e84047a01d900003a0800a7503174c8008080006b080062f04935500281cc8840098b409f4005808002691e4ac480260232000034030138002c0820ce30001c0807c2661a8002408000b308001fd027001004e080ae9b000444816a0801bd7013210825e05576c0136,
  0x8083e9000288806c080128f002a3080180a0b60001a0800e35015b448012866cd80016024f5400fc08022b700720c802a08000bf01b39081aa0801ebb0b438481744076040146080260b0019b8838a01cc4c008216a43000420802b9901f284805cdb166400c40c789c0020675a0c000406a404000e080024103930880280800463b2d988801408305510000d0803408007456379c8807a084c72900004480a259ae30000a18687c001a03ad1800220803b1b0432b480440803f8b006584802e08000f10141c0801a3cd9dc01960804f8701572081a6272d0400d208113e3000430801c0b05680020080268f0dad28802a0859b430001e480105242d4005a0800337006bd08030af2cf0008408165410005288032080016708002cf00b57d003a10000671de350802a08001a3010be480480d080c017c08206590004ac8060054dac00600804a4500089c823e14b3c8011c,
  0x847374000c080160909953480cc08041bd00264c8032062b28015c0805fe7022c60813c17a43800f2322e7c002a0801c99016630802a0800355080042700574d006a1ae938002c0d2c70007ca3df5800020801b2f006a5480164645c8003c0803cb5036090804408008cb11cdf880340535e000600801e07000c608024080041b009e58801e029fdc003cc785ac008c347e4c002204669800428f0acc00321d04e0007e0800943740914809a9c9b7001802afe70003c04b28803980b3250f0000088258245df8000408000c5119490800208434a700037c802e10000590946b080540394f8005a0e394c00360803a130006a8804a080044538ac7c817a080002f0a2b20806408113ad00070880200801951008d58804c0801b2503ba00801a12c3c4007201b9080036069a7c000a619db800840807e67000660806e08032b7027d3480ee,
  0x3c135c0090089604012e080004708000b50719610006022c5400763b1138004a08028f7000a94810e0930e80084080378d03bed0817808107ab00078080e608003e52dfc1c80400800fa700258c8012a0ee1000203a8bf0009a08005c90d430480140800de50026b480c03a9184027a0800cc7023400807256cacc016e0800edb0e55c0800e08003fb007c94808208002c5005b208092080366b01780c80a808024290e705c80820a6278000208007cd12a33480d2080006d08000970932010010080003b07dbe0806c080106902f4a88054080e0030017a0801208006f701458c80780802683020274800e4278d00198080010708001c906ac0100a087bac0008a081112900288c808434727400ce0c7cd8002a6aa464001c02ea1c005c0cf5e4001c412c2c00067ac58000600800191013ec0802a0801fa500239481a0dc537c013808034910005b482c4139654004c73761c0018,
  0xb9821c00b4083232700034c800a0800ae5115e30808c080ce8f0004188078085508009c450df000826045fc01563085e00002080035900ed74805808088ed0003fc801801aa3c0014d3bc94006c080392f00227c801c07821c003608001fd00814881e008000650a7718845c08002870800445005be1001202e044000e080008908001bb036221005a0801a51001264801e092f9a700001080240801d091903b8805a4bd9fc00d60801391331de8814c020ef00060080113904e61080760801f1b0f7e9c800208028bb0c6200805a080074500364c8012023888005a7bf1dc005e1479d8008a080016f03186c80366c15a80008080c893000518802e14eecc007a08014330fc3c8800c08015831bb7408060080063d97240080e80a09b0005a07d2bc028e08007eb0f08a08044080b249007bf880100803277003d388056080065b60f574804608000c708006c5013081000608120b300012c80500350fc001c,
  0x80ae710008e081ec0ac0b80058cbe27800560800823013324809a0800bf5002628803c080020908003e5026f4102d80800ce30070d08018080d013000fe080122d6f1400d008111970025bc802c0807eb9003a1c8004080059f00acd48024080038b01a64c803608000177a89c8801a0cc52c00cc080017b01819c81ea964248002a084036100003c8008be57f403100253bc0024080bd4002a080461300c73880865d7b94001c080176300530480c81f694c004e70b0e8000c0bd440001c7d0b68007a08013f92cf0cc8262082b9310003f082d8080021d016b20800408010bb001ff8800603dbe40068080142f000c8c80100808e750029f4800808005513851fc803c0a5e54006a08064c1000cc0800808001a314f33080d008007ed00b8b08020393110001c08013690281b8805cbbd92001ce08173d7001ebc80600806c5b00053c803a28000039a4050800cc39948003c080001314a780807a,
  0x5e89000560e88ec00240449a400120803bd700c838803c08002a5006c4081500800061727460802203b96402ee08035b7060d8082060937053000014820a0801e1309bb60806a0ebe840038084b24007e0218e0002808027af003750800e1884d4000a0802d71004320801e34901400560800da3196928803ccf63400016230de400120805a2f000c3080540fa458001a01c9e401b08bdedc001e08025430007b881187ed578000208000d304f5a48006080055d41f2a880820387fc01082d987c005a5ca690044a01e0fc004826772c001a4f96d800a8207748001608001c101b9cc80440e0e4c003467695c007208000d302086881c208022ed00b64c8032a8aee0000408004c71b7ba8800e61eca40030b31f14001217dda800460a0ba0f00000c802c4b099400240332440036,
  0x8019fd00a4a8801c685470000e08011810259fc802225557000ba1457dc0044389e0c002a0801529011f0080181145500010a8c6f00006080b3030026ac8014080004776f9e48030081f6cd00092c800c08013c3082ce480520801877004fe08024072a9800364259ac00380800f4d055534805a5d73b800660c09a400a80800e4b0cb59480180a21e401024e3068001c080f403000300804a0800dab00313c811e033d5000cc08056170004088006019fd400020802519005cf8801e08276e3000eec810e080080fa721f0804e08012cd0059cc83f408011050a48bc8110027644013c0803fe9005fc480a408006530eadcc802804202400120801bc5007c38804e080013709477c809c0e2bcc0012093ea000020b1e1400b808067c1000aec810a0800b89287618804c080032b014dc080c608004ff0b36c48006084b043000048802608010a5023194800c026a14003a,
  0x8009ef0268dc804c08005db00cb0480140c6fdc0078045a1c002e2a37c800300800b15767448804e0800b7b009f248080043e1c00362792c0004608002835a7ca48092080d2bf004b7080700800a9723091080e0086e10002427a08801262dc2d4006010000e309e944816608022630dce30800c08314a500007880261068c400420801e2f001088800a5658fc00ae0800047080024b052579002a080004f0724d480f208010c90011c0817427494803880239280006182cf4001208045bb00b5c8806e082d55d00059c81fe09cdc0006c056e28000a08021130014dc8078175854000c08025f9005ea4802405ab1c005008034a503ab5c80341000065bf430c801e080017f08004b102db41004408025270ef548806a27c30c011c0802d65040cc4803c0835e31000044800a3cb6a0001e324edc002008005170c53b4801c07914c0480088855500003c81f20a7d1801d0,
  0x107bfc007c08324cb0000e4800e090a78002a080022d69ca3480ae0ae0f8001e2bff3c00b4093a52b00003480d6080017b00a9f880480800151010d58803c08b0d6b0000908012082e6090001d48134080410900053c805404f16c052ed27e40000408027770d8d68800e08021970099f4804608004690315f0803c0800977004398810a08007090e41f4801e7fe1d8001004d418001e080159b0aa4248014086b56d0001cc807008081af00057c808c20e17400c6080033d1b1ac080fc0315080076080013700fbf4802a5882b800140800d8703cb608070080b49d0090008056081180d003854801e0471080028021048009608004ff0e8f4480a208293e9000288806005ad08003c6708600036080041b0141248062080536300feb081680800df309362084961cd0ac01b804a48c0022080138b29184080062c23140018580cd4001e08001df22ffc880360800ec3007fd48014,
  0x803dbb0166a080b8080067906fb10803001f590002a88cbfc002457d89c00380803cdd0090bc8030080b0cb0022fc8012b10d0001800800e5d02e00080cc577d9800d608001c9023634815e0801d2301060083ea080025701b7b4800606f0e0000a03393c006608000a34a85c0806c0800b8900bb0880180814dc70004f8809c10590000800800b4757fe00811e0800c11009654807408c4163000014804008010a30054cc803046e68400262370d000180801cb5005a80801c08117df0001c8806e080138b00f89c80100b2614001e080033d010890803e0800abd04d65c801c229e84001807ed4400ba5cbe4801760801d630017ec81569eed2001e0080061700f0208058080020b36c4b08096080024b0ab7a480aa1083b0008a0800d8d0013c481c0080722f0003e4808c08029ed00082c8004bb9d0400e40802bcd0c39248018081b2110001ec8024080004309603c801808133d90003cc8050,
  0x80930b0001e884a40b69800102080208904243c81f227b76800cad6ac7c003e479ab800fc0801d5d008c308012ca85ec006608c0aeb00002080240801319003ea88016080017b00d314805a1d8f98002408000bf0c7ef0806604b6cc0018080095900d434801a0830aaf000500800408002570114488006080036d0076d480840807b9b009e04806208009e30c5da08004080078b4cd2f8801a0824acd00071c800a0802ec105b950803e32f86c00a608008330161b880020a26ac00040818e710003cc8078080009d09d07480300804ed7027f54800627c2a0003c022668000c080038b006f9082a009a4d000aa05668402aa08093f700253880f01095480026084b51d00004480100425640084230dfc008a0824d070000c08018733d70005608000a7067fb4809608132ad0002188016080b50f00030c802c02cd7400a6080238f000708800e08e43c001e54f1900018,
  0x804f67002d8c809425e42c00060800bdd108c60801e08082810004148026668e58001008004ff080069d0040690078060af800de08013370219e48152080afd5000fe880702000005d5a5488012062334003208026c30011c08130072de0011404db68000c021a2000140805e690006b880660800d134c5ac4800601f2e0000c0f87c8008a03bec4003c080040f00757c800406102c0066045ac8005008009770093b88004080006504b6008104080374904556881e60806d7f01afb480d2080a14100153881da0d996c0040083883900006c803c08004a91d46cc801402aa7c0132081170d000310802e08000fb01704c80060800e570146b880320801a23018ca4800a08000c5245310806608009c700438c8024166c5c01a402b8b401d009c434000a0803c65033f60801e08002dd00be7480620312e0007013b180001a5d293c000a01e048000c389460002c,
  0x82bf2700015880640809f3b00b79080924c9244001c098cde500000c803e08bd997000028801e0816fa5000dfc801c0800abd002d6c809026ed1c018208ffd4b00004083c613fa14001e0812f2b000db8834e82f654000a0b1648000203b7dc000c11493400220801445000b88801a5830fc004c02afe400620c5a68001001e91800f608a422100003c804409a274003411cc04006608003df02a4b08002080076d06985480940810097004884806003969c002458e75c001817790c000c080122900cd14804a08001b1030800804608007eb01869c804e0962280020081929b000da880580dc098001a0801ae30788cc80220a11f0007a1a2bf400ba37895801d40800a8506b660802a080050b04cb44800a0801f9102b278805aba69cc00260571a800040800925c0d4d080b01ba79004960800d4f08bd6480020800cfb00c8e08006,
  0x3d89c05120242a800600807b71004028800a3874ec008c02e424001e080009d04bf80807e0b1c74000a01ee10000c0899e2f0000d8808402df90002608163f10006ec804611e5a800aa6cf7540012080123101f900805a080a81d005e24800a0800853241c38804430307000402a75f000246ee398003c0800bc3007b3080020b9974000c0800e6b099b6c804267e830000c0ba658002208003c7795f3c8024080001f0d63bc808c373d2c005a43ada003d80a9ff0033a080230300468c80960b51d001b8047c20004008040a901c9208006070b8400260b09a80004080008308003f50507c100f808003b302bed08040081b65f0007b0801208013af090ffc803008048ef00030c800805b49c006a142ba800b0082d7870004d88048089882b0000388064080033b01395080123439ec000c9bd3fc000208008291ddb30803c,
  0x16866c008c58702c00b2084a88100004880240800259886c8080480801ecb000e10803c080036d00ba188036080038f0718d4801a0920edb00002880040800de5028d1080780800305043320802c0a6c7d7000008802ab13e9c001c202c8c005c96c044001603d12800f24ecc8c00ea0811543000b6085fa0800eef0016548016080034706324080360802d65000b64801e135b880008380cf80082dce4a40006080315d0046688096080109d014cdc800c082ebd900029480687ef8cc005e081087d004b48800e85ab54005a037b9800780804fb70003688012080bfd500044c80280800dc75c9ff48030080066506d584800608002871e6a388012053f940032082a6fb000080807008000c102dde080087083d0001e8898040012080841300d1b0805ec541a40042054c90007204703400500ee594001e8f477000462a612c014a0801b6b02e4d08222,
  0x7e5af800763c7374012c16a58c012c01b23400200419e4002e08007c3261420805486bff80026080144d0013cc80e20804a5d03e20880a4a273a0046808031ed00c67080dc08064270115f880500b1c880048080321d02f6688058080130d000d9880300794b800560800e2f0065b48024100004f44e8648004080f72d00015c80140801ba70035bc8058080543b003b048014080159b0015d4818c080010f00e4c4818a0801f750ae8708038366b000028019ef000540800515011e38802a080166d02daa4801a0800061b62d808046135c5400120817a350001b08078185160002c1022380264080020941c9c0810025a1c0025a080030138e0c4800a028f6800264e0bec0022163c980056a4617c026a171a7800de08000e530041c80220805615028788801ad182740016080e831000108801457a1e0000aa2a41c003e4d86d00046,
  0x80149928bdac80041dc7b400a21220a0001408b8e53000028801e22ce8c004608751190000f080a209618c001208052c7028938808a113c7c009c065cdc00b0080062300e20480a2085c1a9000068805808009250f6798802603df4c000608022db009af0802408041ef00a34881180801db306d5d8800c19f380001ecec1fc0078084993300024c8038080009704885c807008002590184d4801e0327a80018082db050003a8800664dd54005008018f50090ec80f40802a73000864801808005c9030834802c1a4b9c007605e8300062080032b020c8c87026e2a18001e080252703274c80100acdf3b00000c800cc0a04400020800c0700199080280801d1b015000801248cd44001e0800049075120807808001bb080050300cb71000e08ff04f00001c80040803745003d1480860800d3f001780800c080a9df0062d8807809d8d0300000880100800af3004998808c081b947000140801c080101f0016988038,
  0x2bc3c800f05128c800920802c69007b4c80be162a08006008000f17f2ee8806e08000fb080028d020fbd00e402771c0142080003b08006490927c100442340080066086b5d30000dc801c142ee40050025cdc01240826aeb0001a481922e6548033e0804f0700ca3c803a08009590e19d8802c080a291002ea080245d7618001e957cac00760283b000140640b80040080138b0f1a288014080cc410030a0802a893e7c0004043c5c0078c2afb400aa0851da90000808010080119b01f020801a094fb9d000014812a0803611008628807a8d5dec012012241c00de74709800841718e0001c15bf58003c080085f075b70803c586b78002a080f30b0051fc80503d1d1c007008303c100024c80268e7dc8012c223640005805c670006e080006508007db03bca5027008142bb000e848022080021d008e50802a17c7e400fe08001b763c4c0814a,
  0x11e3640016080033d1be9a08012081589f0000cc807e08025310b454080260802ac50210a4802e6821b802fc37dfe0025008000b51b660080d28529e400260983b00042080d5970001ac803407ae2c00a8080139d0025d4800c080019977dc9c8018080063d00330c804a0807fcd0046a8801808000a70c59c88010076de800320e7614000c0816da7000e9c8040080be8b0051e480aa080428500662880100232f800320800f952c47b4800a0802e6f00a8c081b6494f34001e080015b08002e70661c9003c03aaa000180801645008fd0806e038f4400121314b0005a03bf7400340807705000234808c025e94004e080050b007c60820808016e100af50811a080041b08004630136bd00380800be900e134805a3e34b8002408552fb00007080c4045ee801f40806c6500028080a2082eb6b00077c81c8080c18b003644801611e680000c79e7980032083c9f500010c80286a7e5c0006,
  0x3d4a780018027fa8003c0818b570025b08078080006d034fe0800e0802fed0007548316080040f24cbb881322e3ee402c4080023b0377dc8104113e84001c081186d000ce480863316a0002e04fca400140800151080080501048d0004080febd0000fc80e40ad3c40006d620c000840801df901bcd8805408002e3080035b008c1100260800f0b05d6bc804e0a476800c00803805002c78801c02b2f00086080051b5092948024952a2c0078080454100116c8052080363b079398803e052f84002e143d9000440808bf70004e8811a034d3c014808001af033cb4801a0819b9100089085e21c4224001608002f500b340801e080ee210002f4800c080009501a27480da0219b8003008044d702c8a8806408000170b4e10808a080020908002c5018bad002c0269a40030080004308000957ceafd0004080112d019d4c8038880a2c005e0782700050023990001046b630003e08000c10863a48024,
  0x802f27004688805a080043f0941a4849817629c002808001f3026ab4809008004cd09c09c8008055f64007c4c7f04004e1fd760002a08002ef005184801202dcd800c60482c400e0128ec40004080003b07c554801a04a8a000285af030007423b83800361ff01c0006072dd0004e08038c50057d480a016f764006808020ab003f14802811c0040084b117340074081afcf0003ac81680800a3d1193ec848a07ef600078a01f100020019e5000e208000c1013ac4803c08002e30a512c80320813ba3000f50800408009fd02434880180ec20800480801247000f7880c0080fa970057d8800816e068002208016e5000c3c8008cf46cc000608052ab00054880b820f028017c1b79300048a6846000303649c0003c080202900c358801c1ae410005a08025b10007448026c4e47000520804325000834805a,
  0x328c90002e080044f9a80e4809e2219a800600869c77000058801e0801df90018648012646148007008001b1066888809208023ef0519dc809608005150a6bf880e86c2fb801ce1b94ec019a082588b0000f8806a08020ef009c54809e0800607002ea881600801c2b00f8e880b617914c004c1feccc004208000c70eae1080a46106280208082b8ad0006788032080727f004544801602b8180014022240000c0880c27000148801c22ad3000087c316000240808c39003b68826a080c66500691c80b2c928e00018083da4100021080120801ee300bd0c803e0801795003a10801050d1b000020831b6b0000d481f008444290000848006080103d170580805637dc14003c0b58c4000a08000df086cb8803e65303c00d23797f8002e080029300a4f480b412fdd400146fd0f400400803b7100063c801e41478001400800617017300806008008158b06c08054,
  0x76110001410000c502aaa8801c2313f000feb0c98405920804087002d30807208004ff00df74803c0809a7f00150c807ac7e4a000d608011a1024f0c806e13b9c8004202af6400360805777005698803c692290007c083da8009c08000ef0910808048081276d0000f0801e080071f0c7f74801490877400405d3d4400140f74b400ae0801e8f0034e88024077a4000180967db500001080960869edb0000a481360e4a6802ac080100300246080de084207d0002f4801e0800e350ab6d8804401cd20002a7df05c001e080044f49d530801c022c98047c082376b000be08028080a6cd00627080260aa374000607efc8002405cf3000400802b8d0006308060080ecc3000c30800208001e7080042500b12d001001bedc01320806f830002288042303cfc0002080009d08000ef01d32100120800fad032384800a0802681019de88036405ec40062272de80084,
  0x1e633000381811c0000a01ec0c0014082fb1f00014c80463836b800ba02135402c608004bd4a7478807c0f8b80027645ee2c013a9365600006081c9c7000f4c803007c444004c3267b4002c105f1c0058080292107fcec80260209d8013c08551930000308140034690001808001a501316080060802581026bb4800a08013d9004680804408064c900bfd8803008b2c250000288022080098f002fdc801208e5117000030808a08002ef00c684801e1177e0012607172400083d5d1c0012080718700046080520ccbf403a4080122b0d5ddc807e0800b2d32949881ae022ac400083750bc0016171060003edb2f9c001c08012d10140dc8066080073725f86081407ec3a0008e08008710145d4800e081600900026880040d97a0003e0800cb902165c801c08045ad001b24803808016db0056d480960806db70006d0805e3fd9ec0012,
  0x87f5b40036b634b8000408006170110a0800cc7f7b8004e87702c002a080e53f001e78801e0800bf500201c8030080c3c7003504801a080697101d6d8816c150870000c05a078004a3505f400760801c4f004698801e03867c000c0bdf84000e080ffc70004788016080003508000ad2cf755005c0f97b4004808180550000c4806c2136dc007e0803cdd005ba080a20800ceb4bd71481264e2510005a36f724031e080348b00092083160fc72c006008007090073d480ba01a1000008057a10010c08000c5091cf8802a08934fd00005480a8080002538bfbc80202dfa7c001601f2d800a808000710800097053e69003208000437134a480520800dc7002bb08006bb67dc00260f31b80006080eaad0027f4801008000ef080030501faf5000e123670000602f51c000ab50950008c081e4db001a18810c08125b9001080806e875cec00600346cc009a,
  0x8015430018a8804408793730001908082085755f00003c805a02b9f800663a9d340008080023308005f300a58d00340fb19c0062b2d59000121a0b340024080a1290029448024080166f0058fc802a08588dd000128802e080283d009ad48036356ee0001a0deaf4004074a27c033608000b308004cf05e08100f60689ac006801b5ec004208061f1018740809a089145f000114800e2c83d0039a0555b400207a2b74007e08001b1ae9380800a08013eb1520f480020d3478008208e56c00260800c61004468802820bb78003e092acf100001480482ea25400482eb6a400360800359089140801e0a90cc001608000df0416b880c6088d80300008480a208012b303bbc8804e08011634f4a3c8140080015d3b066c80780bc83403360866fc700005080d6080025104bb3482ae053368000a3109d40012080f35f0012f0800e0803745001184801c0820c9500021c8014,
  0x27e3800223c81fc00600800335007944810804089c00140802e37022da480340804f490004a4810a0803cf700ffa081c00800e1d008760830208024cb00148481da1808c8000a0891efd0000e4803c047244000c4de53c005a0ad4f0001edb9c54007e080029503667880200871adf000128801c6208e0001e080a0010017348002868720003a05b82400360a7ac00056080b69b00134c8016080392f0088988026080138108b5ec802270b3a800c20b7814001008000710951fc80fe080be7f0050488028080247d0b6478804a083cbb10000448052100000d84c87080180c930000383229d00030a045d0003a9d63a40008080026b013fcc8028080018d047a3c803c080074b01aae4800c08078ad005c1c80540800b57003ec483a842da4c0192082e3df0000908134107bd80246b59b44000a0801c2704bd08804e04d724000208010a51ac6688028,
  0x7c788000601bdd4007e094200006626da8c002a2a2be0006224ad4400be08008051985a0825a13acd4021a0800529035538800808000ad03b678803a6090fc000c0826f530004ec807a05dcf8001e08017e900203c808a08025cd000b18801208000fb14e6f4802e08187ed000c48804208456650001a4801221e55000141ed8f8004c051c3001c80800065080038b040561017a081214300014481c41eeaec000408009490437ac8008107cd400d808023b1011794807c0cca8c01be081e8170005088066b34bec008408016451c443480580800a130491c4808a08018e500a830801a98014401300aa1cc100000c80500806ccb0193c48034080085faba6bc80904749cc000e082a5e7000238800c079ae0001c1b79080018214bd8003c0525c00138064590002c0333f8005208002230ad124802c0fa264012c7bf8b40126,
  0x800b8910eb94801e080007107d7608008080017b00ea5080480810e1f0008808006080ce4700141480160800bdd0615788066046ddc00800801d35199bf48078041aa4008e08001013c32108042080ee7300012c81e215258800940800fa701590084646623d800ee080285d000ccc80380dac54002212cc7800660800139092ebc80802d130c001c1f76c40066080008901cf38800811451800940804555001da080382752d0004208000c7024e1480ae5354b00018080068300c3e080400804bf10068a0804e03fbc4003e0800edb0abf9880be6d685400e6080631d00184084ae073adc00780d91ac0012080115f00ca508072083ed650001bc803e01a2d0002208aedc0002080444501619880181bad1801020802ff50089848204032df40010080690d000954804e08031d502f55080800800c8900dd90803c12f188001208009430674ec80340800a310079a48012,
  0x800de70aa4748096080096b009cb88072089d811000034839401c9440012080061169a368803c100010d03f6c080240800b9b00dde880360801b590013d480680800133dddc1c801c080072701bf6c8044080110b0091cc81b408b317900008480ea0806731009540800e080079d00ee3c8046154db8000608029c3099b34801e0878385000090807a0d6b8c001e08037c90460a0806c0800f950dab58802a0275740022080230b00ef70801805b2000038225f50001218ff94013e080092b008890826404763803a808174230018f880421a041c0076d34808006084c348003e03ea1c0016801c00001408001750159b8813c08028bb00192080e00805d170021a0800a0800841329004804e0800af1214cb0800c812b38004e08002bd35eb0c800e08004d5670ba080940802f290105d8803e11270c004c08018c100425480680be99cb000004801e1174a8007c080d62d000120800608002f90170f4803c,
  0x453b800d20a192c00060804f6700078880460841fbd00014480a2080d8110071e8826415fab0000208019db000fc4801002f814000e18d6d00018080008b0df82080541d2a9801cc08382003860801e010dca0c805e0266e8002a08000a708001010e667d00262fa358000602f20c001803b294000c08050b7005b7c809008356c0010100016f128f7c803c0234240090c6cc3c0134caea24000a01e03000080821cbb0008c0801e0800d1300f3ac803a298170005c329e480514b678d002ee171c54004e055a88000e0832e810000d4801e031ee0004c1ee1480006080440b00080480080800b2398f534800611ff20008208005ad058be4802c08034af001fac80100836dbb00008480200800115018d1c80220800a9f027720802c18d708001e6b5e1c0006080066501370080b808001c902a690802008009f501f630801e,
  0x807f87008f50806a04f4dc00060dd8b000441934680022081875700141c80244a597400360847f89000090807e02271c004a080067f0274a080060806ac100031c80be026cb800d8080020b01039881da37f56c0014092033d0000348018036b6c00121479b800120cbcd85000004805e08c848f00004880380810b830006f8802acf5134004e6e25b801121d778c0002081a1d3000430804e09586f900001c800a8b07a000d8047c1000660d85f400a41a025400f005a10c009a03016801b00804c6103f9a8802608649c30000ac800602dcb0006c0a5ef800ee13697401440820cdb00087c8374080007f080008922715d0006080279b0005e0800408009e302af18808c0801d7505bc40801e08004c103afe4802e0802a6d09f078803c08110b1000210800603c384001ed590a800021f823c004c080010d08003ad01a19d00b6038ae00084,
  0x800d3f456b40812c08056d50111488126467844000804384c000a0929419000018800208022f7008524803008002f901013c803a0817d0b00096080080802303000d90800618d6e4001806b174007208005990030d080060930c51000034802e0800acf00742880a8821418003e38446c0006227f9000301c0d30002a08335b70004c481cc0ca6d402a014bd0401ec082989d00008480540800ae505a9b4801402e81c00060800e2f1372308018080281f012740801e0802069002b6c807e0802c39013208809c189a700066091ad4001608004810060788006dd63dc005a08009c70092b8800e25fd24001e0800133080021d039dc100ae0807a5f003874803c0822cfd00038c80d803d474018608029110147b0800a080004917c93480060801393000c30806e558a84003a081a64b0000c0807242d5fc00982ca49c00c64b66e0040c080a5e900031881501717c8002c,
  0x11f7000036662ea4005605a69802f23bc94c001a08009c70481108096089c4f900002c810808043a90007648016085be970001088032113a74006c08071510008ec802e080081500279080b408b85e500001881402504d800367142fc03ee431d60000695c21400962959f8003608002a5037a4c80323c17d80006305cd4004c08009770021fc80140a2569d000014801608020ab020820812208001eb044bfc802a54c9e800100802c17000ca8803608027350bc13c80060807b710004b0805008018df0077b0803a083e0110002648024080350907589480b00801273000e7481f208007791004b08004080088301acb880260804fb7005e9c801c0806cfd001164801a28c090002808012bf2ac6c080180b4150002a06a4640020080161501e2d4806a019f0800180801b2300088880f20800373112c6c82b8080dc51000dac810c082692f00011480b41026b4000e0800c410293f88364,
  0x8000ad62a6d080244f4c3800ac0801087052cb0807a080359b049544804608009710b049080307316d0000804c12000700803e2f053ac080505736e0001c0803b3906c1f88090de0bb80320ba087800d02fdf7800720801f9d064be480e4090488b0000248062023078027010bbc8001e489664001008007c903e10c80e608a600f0000508030080427d000430808844e68000069c2dcc002a372420009c027eb8003608169ff0013d4803892021c000a08006550081488020080327b00084880cc08013bb04dae0804611c724005a080071f493f208086056ad4006a08001d3380100808a06b4b40290544144020a08cac801420802f0500f24c80662b4c280042081d61d00074480441ef3c4004601f5300036a9325400425c3e20000e8220340048082ab9b00016c803a0540c0001a08062d70034648046,
  0x80035515ceac807e6835f80008bffee8000c080009da94020804e08000b302b9cc832410000ad02624c803c08002832449fc80e408112910001cc815c080f773001b14800a0800f590989d08006080041b005034805a044910003c046ab8001a080371b019fb481080801381017164800a0ae36000300800be10018c08056030b14000c0cb76400c647665000c44f69f800fe085354900004c801008a7bc0026080003b08000611f9c01000a080e63900060c802475e8bc0060344ae4006c08005d1d9d124804808004fd01d8d4833008027530006cc80080420bc002202239800240811c9b000480804a0bd4f40100080088314b674807a0800d8131ca1880ee17b67400f20827cad0001b8802808000c50800175015b59003e080c56f002e4c80b21bdcf80018081d36b001548815e080271708f9148088081b6c7000564803e023530001602331c0044081f5530000bc8012080079d0133588084,
  0x8373970002f8805e0a3fbc003c08035bd002784829c668ef402a06ca1e4003010481c003a08023f303379880183f4c98004e025f140038080c3bf0001e4804208000610800065041b89002e08009fd018984802a4a97a80026082df130003d48046080033500aaa08044080c97d000e18815455a8b0030664299c005c08009e3019264800401ab74005403a6440008083ff590001f4804e31e83000b44b30c804f2084f15300014c805e08007db595b1880b6080050b0221b4801608000e5080011919e2d1002a080013728229480180800fd30238bc808c0807d39007f84803c0803ad50009f4800c083aa40016161148006608005cf01b444805a7fa1d800320d1494000608028610288e8805e1e522c007208001b707e9d8830c06fed000069ec04c003c2501c4001208016a91a4fa8800807041800300835117000418802e0800089224eec80262425100016,
  0x4ca44007208011a14ed1e080280803c3500435080300800779a5c030802c0800b23034118809a153b4c002c04d9bc003a1c57c8002c080591b0308c080181c98b0005208000c515c174800208057130092c8839a0805705032d5480720808ecf001110802a805f5c0012080243d000b888002123004003c122f14005408407c5000094801e066178017204db1400a4081e8b30002148048080b6e300224c80d20801a7d06e0c880f00803509000b688294080387d0016308046080030121152480120867559000120801801bc90002a0323c4000808000c50800139028bc50030080b47700292c801608000b5026640804408033ad01d2188090080f079004ca880040293d000902348100002080020b9e2a44819008011d100249c8086080618b001dc0831002e6e000601b4aa0002a01c854002c08278cf00013480d608017090199f88038021b18003a598c5c007403edbc002a,
  0x3f3e402606283c4001e080028d9c2f20802a0882dc001c080044502d03c8002177cb000160295ec0006080015b25d028802608063c5005f2c802e0d497000d253a984003c080b45b000fe481e8089ccc002a982ed0029a08fcbef000014800c0808b57008a148016080281f089a18807e177bf4006cafe39c0066988fc801bc08077810002a0802603beb400840800329080061f009b9d003656ea60007c080026900c5b8800808002ef07aeb8804605850c0090080013d0a35b4801e0800d87001cb0803c0dac880044b47090007e60d7b4005e081394f0002e881280819775000418806a080043f04d0f4810808039bb01061482e40729a4000409ebb2500000c805c08016e5038f6c803003ea2c000c08008f50a99c4824c08351c0190090c6a9000024808c0800bf53cc8d4801c080079d7d9b14801e0f12c0003c287328003008000470bf3b88032,
  0x2785880082083ddef0000cc80380803fcd0008b4808a08a279f00008082e2081d9402e2028658016805745801a40d3f60009a0805fe700cb7c80300801567014ab4800e08fd10001008000df8353b0800e3481dc009a080191b0ca740803c0800c0b0e34d880540800f6b003ea080080b9b90000c09e77cf000008801c7b0fc0006c100002525c81880a2080004308000ef1327d50066071e3800242d9cf0000c082be0500007880485d9c18001eab22ec005a080e37d0012a880f80800c5b86acb8807c080831b000bd085047f4268030895dd48001e090aaa1000034800a08015c1002bf88026211f1c0024024274001808042550009bc80460800305064098801e0800c5f23bb54801a29226800881b6a68000e08a5bb10000748010066b4c001a0803b5300aa78801c08004c7378990802408001252e43888042080013d06a20c800208005db015fa0803c08006653839a88046,
  0x6bf338000a087ee350000e4802c277bdc003a4d42e8005a080cbff000bf480020800329210cd08012080319101d86c80464b9ba000720800e953acc2c8024085345f0001a48020653f6c003a78f780000e41fb6400120800683002fc0802e0805dad000594801e080a855007b18801e08000fb401f948042022e78003c2d9e10001409fb16d000008803a080055d25d4cc80141c568c01360804207011c4080128793e40068080841100220c80a608001cd07cb00864a1f1e5400a00800175080092300b34d01da0801af3184ff880307b4ea8001e059f1c002a08004070e7fa8802c08003c7008650803608014cb01c274800c022c94000a41b2d8003808073e7002be88018080f6050009f8802e0800d8b00198c8032081dfc30014c88022080422f006894805491f2cc001a080028d00cae8805e8f573400140802acd0044748024200324002208008e90d98a880386787b80018,
  0x80257304de8081081db7100002262e74001608501050002408014b4c9e800243ca810001e0804e3d0022ac8006080110b0da3c8801c0805449008970805c39b008002808004430800833003e29001a0804b0b02257480ac1acc1c006008012710d9ac480d208004931874e8802c08005ab04910080100812907000ba080560846abd00003480a80800b110348048178080098f0192b481e608001bb08002390119e90054080006b1fcc8082d6194ff4004a08006230055c080220ce67c005c08006fb0057d4803c0b17640006080013331934080e40c426800540801253010b508082083daad00009c8030080157d000e4c80500ef18c0022080d2bf004cf8801201dfdc0056080c509001d7880247b5c90001ec65a1c002208373000a408074b1003ed880fc0802a8300e270845c22d738012a08015430042b4816a08001751216f08022083425500020480f80254d4004e05fc800048ab85f00024,
  0x80a9fd000d20800c082ab8d00022880321b7c64000a13b810001e0b94b40006036be800240808bd5000c008078080013d014850801a06d1b4002247926800540806475001c5080a4080c73900044880160803217003fcc80248e515c00540816a59000a2c803872347c00d2080430f001fb8806c24902001140801f39009c28803c3eaa000780080dcb500470080247e99880058bbe858004208077c5008f94801a080006d332c5080480805471002cc0804ca884d8000c10c4d0003002eb90000c080062b6b4b588030087a08000c08004eb0c6a20804808006cd01b750802415c58800180803f67007d8880080834475000668802808003ad01afb8802a080003d08000c7046bfd00389bb96c01cc080091d0a9404807aa38a18000407c86000440960f8006a03197400320201a0012c05b028001608003376ad39481e80a0e2c0466,
  0x3c9eb4001810c30c002a08003fd014c988042166534000c0805bd50025cc807608000e30b3c4080d40b17c6900000880b2080be8d001554809803bdc40160080392501debc8306023328000e088911f000124802408017e1015e44802a080055d03f20080703a2360004e080001d07e414818e15f5d8017808000e3080017f062989001e0c99fc004e0800607704460802001a1e000060800dcd73675c804601bdc800020804ee90028ac806c086859d00008c810c01c19400600809cbf00101480380809cc10002bc802ab2e19002943241a800640899a0000c486d98005674d9ac028e87338001c004050000e60b836400ca084c9a3000420803008041350015c080420800f0d18465c800c056e8c001e23fa780014070940007602c01c0002c316d000640800f59009588802a46bcb4003814f6fc002a08042d30344908028,
  0x45d878000c082b01f000420803c02b308007a1a6aac0078099bfc00a082748400ce080012510790881fc085b3003980801fa502d440803c51ed38001e3b4f14002a1a7688002270f3ec0008080098f00b90c803035d874008e08dd945000018802408000a70402608036080158f208f2c80060ce328001407948000340801145000d98804a13514c0040080187d007cd4807e08013ff0725e880d20593c40078b5965c00f002634c000e22b17800060896605000044806a080057722cc98801408030df006a90806608836090000948268080015108001f709d3a500060400c805b8026a18007e08064ab000abc802c38927c00662b7848001e33ee9c001c86c79c002c08009ad13be5c801c08004ff00a80c8086080026b29c91880306c8bb8001208024cb00463c80166c89e8000c2b9920004203c4ec0008,
  0x7e3f00068080075700b780805808006d32696708014081a2eb000de8801e08051170002e4800a547ab800720817ee10000cc80322236d0001808051970003a08078035c9000220980f4004e8b047001ce080089b006174849408049e1004a8c800438243400061e9a08001808068710094c880020800449080052f00394500840888b77000044806c0e0e0c00280ee854025a08006490027e080247692f8000408f68c30000308008059ec00012080103d1901d4802a081755100057880340c8e2000ce17e834000a438ab0000c0800287011058802c0a33c000ea0800a754b6bb480280619bc000e0800071021b8081f0080088302e92080b00801b4f19844080dc08040610021a8815c080927100051081a047c1500066688274000c01a5ac002e262e90002a1a0964004407753c00b40805ad300ae148052080220900106881e2059e040076,
  0x646380416081ff2b00007480be389ee0011c3588280190080e43b00046880480822a1d00007880362686a40026090280001c08010a50fc0a8803c0801ef7073b90809807d06000a608006bb01bd44804a087340006c0800061050528803a414d8c001ad8db40000409a08cf000018805649600c012008001c90f1a84826a065108000a03fc3c004808002950237fc816a0801a4d00dd008060081286b00014080e81116f0000206b6b40018080576d0022b4800c0800281038054802808003df00a62c802c136afc005e08000899cd5c0800601ca7c004208431f30000f0808a080cdf70017c4812215cd4805100800ac16ac348818c0a5e60001c556fc80014080c96b0004c0802208040b1014bd480b42c321400b404b9e4002ac2c20800300fc228004224be5c00380800a8b1251ac802808006fd03009c80361cfcf8003c,
  0x80099b47b4c0803402e4b80006029d9c007a046ce80064083fb5f00009080aa080157d00155c804802639c007e8f8f9000040855a2f000138805a02abc400740805b87002b0c810e06211000a050d9300026084ef5b00014c81da08041ef01835080fc080022d039b1881c8202ee80022080b96300627c803c082100d000ccc8050080275300319480ba07fe6801240803fdd00d530800601bbdc0278081cf400b208845d7000030802a04bd5c0018080735b00933c800631ea200048085b3fd0000308050080023901a0b0809c0804c1b005be880e20800e71004824800ea804b80022085d84b00009c80140fce5c0184080280d001f2c817c080c5ef005a8c803c5147bc000408c2cbf000024802605cb60002a08009f700329c803c08005990648ec801208c212b0000708058080016709b280800c08000ad01d77880484fe1c8004e2f78040080021764003a,
  0x805d0b000668800a68453400120801c19004bc080a4045c0801140801e07000ad0808e07a544000204eaf0003a01ad9c0048092c403000024810e08000bf12c8d080140803aa9014ba8800c0805c29001f10802e115a94013404fd0c02942644fc04260815a5b001bf880520c60cc002a1256a0001a0d22bc001c0801a4d00ef34803c119b14000e155ce0006a0800175080045d01473d001408032b30026b48024047e04003a01e108000c08001672b01d0808a080067905154c803c0800ad9026d2480560a08a7100000880e807f788003e0802149003e24801c14c634006e044908008e03d65c007e0801aad0381608060080d5b50007e080c20800871089c54800c0b3dbc008e394578001a7e1e5c0160037b5400c86f412c00d00804297000ccc81a659cc4800365c02ac0004080023b7c817480421800007100000dd4ff410080,
  0x8000b5a20a88802e080274d01446c801e086762d000060803e08011690853cc801e841b380028173838020605c44c070e0803a150074b0801008016b505e0b0802c0808e15009aa8800a0bcc7c001208013910246c0807e3b2a94001e35a108002a41a3fc001e08009e300e358800c080366b00b3a0801a080064d01051480964b2500005a08405130001b4804208006a308a118801008002230800293028669000e08005ad005bfc807e0800ae7ca8eb080a0a38bd0000e0802c090007cc801208228bb0003b0807009396d5000030800808022db0068e080520b3c4c0054080094d0191348048080481d0026ac80c2080b3f9000740805408027af003a8880340800359061530802c225608010c080d0c100114080240803d7900046882b2046d0404a608005d50085a88018080335f000d2880580800cb3466158803c0800607003ed08030302490008607bdb4000a080232f00111080502313d000484f7e400024,
  0x804d2f0003c4836608001f30422e0815407675800440800337004c90803a083367d00089480600823917000984800e080149900d2e0804208044ab0020fc800a080a09900d1b880a80810aa5004ff8800c05fca0001e082aa810001448030b1be5c005c01fcc4002808024f7012a8c805008003cbb0cfa4804c08014e72742b4800e09114800ba080a26b0049ac802208026ad086eb080861506d400402748240060518d54001e10004fd00475880cc081ed97001170826a0800827cff15c80300e6f7c00140d4b0404bc0d134401540806a91002634804a02d8000058095517f000030805608795c005e03e538010408002f9004ae08030080008b08000b3cd1181001c4029d8000c8787f0000c0804fa50006d8803208071870002748060080035f01d03c8006083d8ef000068800a058a94004a11f2c000640800a7f02c748803c08006f7033000804a080427d00824c8016080028d066b408044,
  0x8024790336e4801208001073ece68803808075e500045880540804fb7001b50804808000710b1f80801c08493af0000d8800208049190120ac800c080010f03431c80960809739001c00803a084149b00056480262c9440001607c59c00148c3d2c002ad46cd8003a0800a31031bb481400810bbf0011bc80842f8bdc053e08005a70800647005d610350080443f033e80802a1a7bcc000a08017a5001e1880142360f0004e080a553004bc4800c09445400763e9f70003c08001af080025900c6d9000c080001f9ae9c0801a0948ecd000014803a08007bb0431b8802a0e676c000c081474f0001148002053488003606d124002408bdbef00005c80e208004810537f0802a08000d301ef9c8030030a5c004a4113980012721004002861a84400020e2f3000060804a57014fb480465b15f800cc08000ad0800241014f41006808001cd080030103b4d10220ad3550005c0805d79006a28813e08043a5053d448168,
  0x98f21400120800a97187a88801ed1910c00080800251035df4801c06c24c002a08001b10ea240802c1e2ed800e208000977c86fc809606b328042821cba8001008082bd00598880680da51800180806c2900081880727137940016092256f0000488152625d44001008003371a535c8090098664002409e282500000c801a4110080018080065300e0f880603d8fb800100745680050b35178047208000ad08000e369e0ad00140958eab00003484963013b000200801fbb0447108018dc1ec000220801bc50018b480fc023784003208028d50043a08010080022d9f0d808002029c2c001e08c7fbb00004080420809de700456480160a72b0006204f034006a0804d8102476880601fdf88001402f170006c0800481ad97b8803c2e9840005e0800c5b00804c8014080085f777ab480460f4e90007a11f27c00600804cf102c4348028,
  0x178ad8006602ab3c000a0815e0b0001c88036274fa4000208107530003e88036080179b0237a480ae33b6e000640800f9503ad58802008005b30d65388400a5eb980014080c1bd000170804e080005938e69c803a080004908007d3040921003c04210801b8024a1800180555e800400800a8509a7e8803c0804807001f50805a0a47b4000e082ece500020080120800ac100224c821c080184923e63c816c080307d0a5c3c80e4120e7c00020807195002f0080040cdab80042384f54000845a58c00d01000035076b24800208025970047c0801e370774007e0808d850007e8838424fc8001aa03d6fc0010080015b080033d035035005a08000c50969d8805408029e30027f0801809378000200d084000401a79c0005408038d5000498815e0800c41015dac80ac0502bc02b40d1b94001e087a437000020802a0801b3b069764800614e60000160802209002574800c,
  0x800f4302c900803608003d70120dc801e080109d005318802e0fee2c00380814bf3000f0480060801e95007580815408021f10045d8821c0806e7b000960820c0a60a9700000880720f61fc005e08003a937e048803008631bb000168805c185f30003408026c30e3d48802408089950010e080c2080a17500028c804e39bf00001e080102b002a748006082124d0009b880100807039011fb880080802593000ab8806608982af00002c8006080017535f930802a0800a8502ac7c80660bb390000a08005ab0070a4800e0f01a0001608ae93d0000b480bc9c487401b4080044f41bca4801e1cfed8001e7a38a400260b705000060801ec50017e4800a349650002008bf87500005080b80802ff500264084407442c0007e08001d3369eec805e0803a51000768808408006fd24dc808024080015d381198806e1148240012080035f0135f8808e08011fb2f6034800cacfac400740809e470003048016201570005c,
  0x80024b014334805008029210580ac8046744c30000e0809d2d000b3c841408069c100b32c8024a653f4001e080a3d50016888082055b0c006208005cf006be0801029f700002408008f5008e688050027028024c0800329010880822c08006d300b3e8803608004a90ccb34807e080127d001140806e0b9e5400040a0e6c001206dc68001208003710e277c801e10b9a8001a0803ae500388c802e081cdcb000258802a328254002608001c905b1f8800a02e6bc000e020d0800720a0ccc004602d768000618c77400060c3690002c03fb18007e08033670038cc81ea080043f0039a882d008000fbc02ad880080802b27012ad88004080001f073e3080260801039012f34801608043cf0522488008b54f78010c6c2c10016a080bb4b00385481420956b801c26043bc00506048640028092e6dd000024801208008bd6ebe00801e0302640062,
  0x86c44b000198808a08443e30001bc806c08003470086c48008081a33b001e4c80220800b5100be98810a08086ef0013e4800cb038940280085ef610001a480d27857a801560800137080022d00cfcd015c0e4444013a08e70eb00001080d60800133080023901b805000e247bf800520809e330032ac809c0803d190122648012b044980068080468d000bf8802a0bb7e3f000004809c02b4bc00c6080011b63d0a080ae065fb4008408023d50054f4800404c7dc002a074d60004e0d83b4001e08001390600d8803208664e700002c806006292407380280c400520801e8f00a590800e0800de7037f24800a6913e00036ab0384001e08002392698688060080039700b8c8802a0802bbd06ce1c8066593388008408005c91a7c9080a408019fd145f888052080314b0004ec800e087e493000188805a080be6f000994800406728400149c8e7c006a08004450e2710802c0802d4d002888803c0827b330008808052,
  0x801c190265f0819e0807b170008bc801e080013d00bee8801029950800680822cd3000178800c0801a050196908016080078d004b6c804e080045d47218880666c714c001e043500003c27b058001e0911ac009c060dd400a20800241017610800c622278001201a7840002d2b3f0001c03a54800300253f80020045628005a4134bc02c8094fd5300000c802a08004c1004620802c08001670a0828805a0318ac00480801f75056fcc8022913440006c206538006608110c9001a34801247b6f800ba080550d0276fc81fa03529000dcaafda800300801505002b08806008016a9004908801e0802f810040448006019e3000a4083f71b000068800c63ffb0029208055ed02751c805008006075e8bec80220800971017c8880140801bd9011ea0804e08223af000e7480120803c17002660801e0271340172080078b689580800c08019330348788018,
  0x80be9f00952482fa085651f000098801c08054530003c0805a0800a4901368c8014080abbb00024480b805d66c001a08003cb0323c08016080d8d70011ac80ce511798008e3e86a4000e08d5c0001808029ed0168d08028080455302d0c08066080468104c98c800c08111350001bc80240ab833100000c800c3d764c00ae08000650cd8608038081315d001270801608057a1001efc80323a0d600060080d1870003a082520804ccd006bfc804e08006fd03c4608298080010dcdfad08212080069d09538c80066fc3400004d6c1b80068080c8ef00180880280800727012e88805a08006f700b3f481680800b57450c9c802c0818b5900009480161fc7d00044063398006a080142f2645c48002080013327727080160800a21004c74810e3c5bc8001a14306c0054211e2c009c105604000a85a640002a0800061025d6480140800fef22a3e481420845967000240812e080768500a624805a0968b004b0,
  0x8003df2b4b208020c321e000ee08003c70069b480680803079008cec800401df7c0002080db3100354880840807d5901382081aa08000b5021efc80e20bea88002c0801ab9009ad0802e08021e900471c80aa01b380010208737bd00007c804803b56c00a0080023900bcdc802408030bf0217148066080ea11000108800204c9f4000408fdfb7000024802a1cf8180012080378d02052c820c080994900037c8148841aac00486da304003e080052705d5e0803608dafc300007480a20856a89000050846c080025713f458801a080031d01ca2c808208002bd03c7e08042c1d604001408001fd0c8354805810a034004e078438013e080118100270c802a01d53800120800dbd00a284801880bbe4003e0804a1d000f08803c0817afd000130802408068d102000880182929d80028180000b3406f880a8042198000201dddc0072080095f46fdf0809a19b4a40212080849500b94882a6,
  0x67b3a00016d54f8c000e08028bb025028802a08376d300071c803c286bbc001e1d6f50007cb0b9f801161361e401ae896970010adc36ac00c408003f500653480b01b8f8c0046081012f00043880200812649000158817e0806c91011694817c08e915900005c809a0803e290016e0801a088a7d900001c80226a5048000c0819f39001d10807a0b2eac002a0285f8004c86763000260489ec00d608212950000d88098057ef8009c080684500d25080e808004b188368081100e6920030a080004f2801c48006080028101a1c0805408008153af5a880082d5e88000c080910300e090801608002cf065b14805008057a9000554802e0326b8003e081a6a10000948048080008b039c1c80e20824f9b0000788152060a9c00f004c084007e112f2800ee080dfb5007a7c804e0800013080001f42a6810012085f8a90001ec80a403df0c000c0801025033304802e,
  0x8018c1000ce8801e0807f4b010fac802e080008308003fd066f91005a0801885000d148066080013308001df0584d1000207defc006008004a300df6483e222f78800a2080035f019bfc80540977973000024802c119e54005a0808f3f000290809608000c70800107588cf5004c080800b00033c801408002ddab331480280806367001b9c801e0888a7b0000d88014082422d0011b0807850ae00000c032398019c026a90019808004ff01518080321d7374009001a944001e08003730800653008ec100180800c07295f70800423ac7800260800139018074800c08019b1002f74803c038b3c004208016bd0015e8806a0800a310145ec802464a94c016290eb0801a017e9b802322b556401860805f6301c038803c0800ad90082e08080080024102f9e0801208000d3016ce4804c051bac004a066fb00004080026900c4f8800208084f10020148072029ba000101df04000c2080667301793c800a08001df08899880a4,
  0x803263007e7c805a08000e9ab0d108040516090001a5d454400400c20f401ee080033ba81fa0828078cea0015648aa1c002c08022030009dc8022038fe80038080166f00f8f8803c3e0150005e0802f57013284804a08001eb0baee0808a100cac006c080bb1f00029c8078080abfb00272c80227ea140003e081f205000ae4803a0800557030ff08002051e0c004223598800407db4b8005a0b172c001a080526d0208a08054080401b05664880a80812c2f0017d8808a0803be300571c80120842ee300011080463cb4cc012808acdd500004c857408035bd05328c80140800a63004b6480120801b051942a0808202a834008461775400183f0564000808011c5001f948084080102b0549c4809a080d42f005ad880ba0801f1b1480a48114aac3dc00c608003590068d0801408002ab23d518800a0804f670061d48006080177b034248801a0800f0b0343b48018088844004e,
  0x86d9ab0000fc80600aa4b40014bcb0e40010082feb500074480360800737dac340802c080d7210006e88040034758001e080016108001b704a73d00c006df4400f6cf9540001403117800a205275c0082083f23f0003908020080038f007bd0807c08c4457000018800c2800005622800801802cbb000080962c0001e71dfec00e20801b2f17e1408356080121f045f1c82400853b3100023c805a08100c1000260817e03735c00485b06ec00244ecef40002080034700a988801c0802ba50b6310807a031894006c051a9c00521a5c20001413b9880016085c2c0006080f1af00030080424665840006145f5000540800137022a58801a0287e400a84a8334019e0804efb013078814208007b5047cf480ae08004930821e880ea0d7d2401b6052f0800680b6218003608005570146b480460801139073560803608004810ac32c8008,
  0x8c36dd00001c800a03019800240706b00014051d18002e08001253af56c809c0800a570d238481c20800313161610800c0809de70002b8802a0804c7f00618c804a0379f0000608000e903fc44804c03ef1c000c08001990217ec804e26275800e00251d800960811ba500059c805808024410022bc80780800fbb00171c80021233580024080115905fb40800408ad32100004880240800fef00e3d0801408016a9002b48800c080a5d90002b0800c08025d9005eb8805809f4f35000018804215b0dc00720358800044080768b004fd885701e3d880078080007f05dc68800a0801e17029ae4805a01ef6000b0032600001e7e52dc000405fae40066369ab000240800cb944ca7880120800aa9018b94800c08008ef33408c804408287b30001dc808e063588003c08081bb002670800caa76d8000608018c10f2a9c800608000e5017fa08024244de8000e08003f5101b3c8004,
  0x80552b00d230807e0437c400969ab348028ea8798c00560801633008b6080280800c9530219080120801a7b008454801a0e92a80060085048000c04ade0004c6796080078080483100d008816235c79c00d405b45c001c3bb5e40014038fd4004c0801ddb001c14808cb640c40072080121d0277e88076820b54006831f25c001e083a6e100004080120c695250000048030b7355401f208004c705ebf880a0080750700031880ce19c48c002e08001d30800359027061007a080033b00955c809408005b3006fcc806654190801ec080a98b000a20803c0800727007908803c080095f04db50807407b2c8001e179fbc0030050d04000608000f1019ba0804208001cf0d0a5c8016080025f00b3d080d20800b2301a6f480fc16c32c01520800acf007a90803a080dbcd00111c808608003d702587085320801fbb0b1384802c04b41c001867970c003c,
  0x89316f00006c8018020a0c0006083565d00021080300801fff14469080120800ddb01665c803c57a4f400326c2ff0000aab71c40080081da6d00151480102db934012815deac0112021648005a080187f045d5c80780947e1b00000c802c035fcc0040080ea85000edc806c080049304a40c80c82c4c1401620800aab00f58081fe641c140220081d5db00098480540806ef900839480020800dcd0034e88012080011b012d6c803420c70c0026080241703184080282b28d00024070ed8000e09e6e4006a080161500b7d880560808249000d3c80580e222400e608df5fd00001081682d0bc00076080020908002950397ed005468403c001e06e2b0001e080013907a3048074080014b080028d06c8cd000402229c001407343c00fa0802065048f7880ce08203d100026c8096080464301aae080d61a901c00aa0804d8d0007a080060db574000a080452b004ec08018,
  0x9c500d00000c806e01cfa0001e0cafd0b000004807808051cb001b14801008144410002f4805402f1b40056095180001c0800a1386d7c8807e4ead9403920800dff137af8817202b53c003008003f1080048100945d001ece0fb8003ea4b5bc007694a340009688b77400361dcb3800380965780118080059f434b0880121710cc0002080038f1c4260805209bfd4500000c800c08003c73aff44800e0917401000038800c04ce50008208020e701e654802c089a2c001802e7a4016e08002235755d8805e01f47c000208002810d3b5880d0023c880086084c9b700004c81ce030b8004b008919c3000020801c081c361000288800802cd58004808009ef00f9088010080004307d778802a080dbcb005a3c8030080094902a65480200801d4b0051f4805a5b4c800016080951700da4c800608019ab1ce31880b40ae1200036080a6df00036c80081bb2b4007c,
  0x86ef200044080d283008e4881002c2458002408000ad36fc9080fc08000a308000f1152029031208002d7012c0c800c2f74d400667b45f0003e0d10a400be05c1780062554b94002413828c0040080259700720c802a080f4210009188060085aa210000788026080157d060df4802a080150b000e38803a08003d7ade0a4800e08006550d286880ba080465d03089c806a244200007e06462c0036080164f0096d88126dc2144001a08c0f13000058802e080011b01953c8068080e7e900356c802292fda800680a6116d0000088016080433900b7e480560800d0f0a8700803437f33801ca090003900001480de03a0d8005208005ab00417c809c031e0c017c0c533c000a5bb4e0002aa7cf640002080062f003f2880a0023aa8003c080467900b6708018088cc15000060820c080567100095880480801e4d005d2880186fcad80046b432c400502c04440190,
  0x8006cd003cb4812604bf60008a08004c70056dc80660800049080038f0cffc1003808b32850000508016080014b00fbc480020800f59001a20802e08000df0588cc801e08025cf0008e88008080e76b000808805a03f5540016301308003e0801b7f15d1cc80840804ec10326e4806408006170052a480e001f8dc00045918c40008118f64009608006fb0041c8807004ced8004401cca00174623b8802b0438f7800fe0801b91000acc814a080017506b5488010080ce8f001158808a0804fa5034ac48014081a7ad0020a4801008068ff0003cc80a8080024b03f744804804beac01640800c250012ac807205470000420810dcb000a3c8012080edf70001888172419f64006817db3c003a080019105f910803e45cb8400123b5e700034080009d080080f0257e9003cad685000ce084d1b50001b480ea4cbd4001b0b1cca0000a080015b08002c5020a85000605c94000cc080102b0195488024,
  0x803c0d019e3480b4d026ac001c0800de534740c800208008db1b950880701eec58001230f774007e0804adb0007988038080081512a9188006033e14003a171528003207db9c00ac08000c531e1748084c22494026a040ec002160818fdf0000cc804402096c048a04c908008c02f4a0000617e774001208002571709f0807c089e3800204ccee8009c01f7c00048161270000a03d7040026080b6ed001090802a167f2c001008101f900207c800e08001b1224bc080340862d25000108804246de44005c0c57140030bae5dc0012db7b38002ad10f9c0022080013327c00080ba0803b9f0005dc8014040664005208254b10009c080c608023450b72dc8014095b7eb000014800a080050b0a57f8820c97376003420807a2d002c14825c384b640044a1a004003a080006d4c7628802498df6000ba,
  0x81123900254c8004029f4c000c08000e308002bd032c6500ba0800b6f00618080360801b250101dc806215673003d0080162502b8f08066080635f00684c801408001af0094ac80040810ec1001c8c80805b0f940052129b10038008185b7000230804608004eb037e24802c35275c001208002f9005af880060804bbf000f5c80220802185003a388024086ad23000090809808006550184c08016c8cff4001e07bac800120800a1f021ffc800e0211480018367858000653b16c00cc08013ff065804807e8b4cf8002e080065b004a4c804e08002770221108072095e74005a610368078c18f1e000e0070e200078080062f09e350800c10b6e80078080300d000b18807608000e90172ec80480844a4000e62045000300800b2d03397080240b1f680036b49e3c005208006fd0046f8801e080080f0038348044080327700578c80100aba44000c082043d0003fc8098,
  0x47bd5c002a6376e8003008010bb000db88016044db40024080a17d0059c485540677bc009a080075112e4a88164080026b03587080e203ca14002c202b2c001c0818293000c24807405b5ac00720201500006088fadd0000a4800610f6b8005e6fee2c005aaf92d800740801edd0548e080944002d800620802b3f07420c804e080083f004118801e753bbc00280800dfd001f74802c08016cf00556c802e075a380092b4d43c005814b434000c02f4b4017008003fb0451548042080001708000836b20b904c00ed048000808625ff0000888016082a99b000954806e0807e0100067080d8051e0001eaa1db64003608001f308007e10078c1000e81a514000c0810aa50031248054a68274001209adc0002e03879c0096299cb800900800b2908a28880082aafa800d0022f08001406214000220803b53004cbc8074,
  0x5a0e402480801e17004a44803605ee380052057c3c0014080028101330c803a080018501ebe8801e0800f1700dbfc800c08355e70006848006080f731000e8880320f12d40034043b24003e08001b704e0d0806a08000b501b2c482a008007ed00771c8074080684b008f54800c0b840c006408271510005dc8068211e74001c08016db073404809267bb08009a080049d00eebc801a0803f3d00efc0807208066b9008b548066048a90022e05a74c0142034fb000720801b4f00333c802a08100970046c8801408002952e12108046083b94100012c8012083248b000420806e24857c00c0097e351000014841e20ad3800185052d80018b0176800443738e00048b50eb0001c0880503000168803209cd9c002a10000492529e0803a08000a354feac806c97896c00f6080830b0056588008407728004608019ab07977c805608050e30002e080600896e00012,
  0x6043b0008c6a494800c636f49400280806f1100033c80c818e17c00700813ea10016d48024184aac00bc025d54011a0d586800460887b4d00003c80c0027ce400060803d6f02b6e080a40800851159e7881660802f4b065b4482100f390c00180805b0f003aec8024b1249c004a0d112000063176140036080e7530012f88010523728011008006470e7338816c1316d000360800fb502474480140800e4b00172c8040100002bcf5694807a081177f0001e8809052f83800c402dea001207bc7e001a02a4de0003c04c678002808010250010c880aa3f976c002a1308d0026408001f3233f38805a081c135001eec80460803ebd003af880200820095000328801c01aeb000242ac9a8008408016550032a0800e3145b40040081961f000d8c8072080031d06d3e0803219683400d008005d1194c7c816a0802eb7004a1881ba,
  0x80e2870001d08060080017f2bac50801e3c215c0028080015b22688480300a877402f420cbec030608067ab00699081380800049080006b3058e10050080a1c3000dc0801808011d700b9b08006098044001209b11b7000020802408011a70010a88012c7e094000c080029300e83c808a2268f8003425e960008a02a14401a40801cb500084c8026084a261000118801829c3a8002401d240000c211468000c15c4700006080118301cbc4802802d12c0008058bf4009008003a10480d4802a0802983003370803ab59b24000802059400662ec0a0002a4766b4000a080277f000eb880785e831800140800c7700cce08072090096100001c803608006491a3950808a0809c65006e8c802258594800ba08001cf17979c809e03114801ba08001b14241f481ca08038ff002680801e080092b0134e4802a08000f152e77080b2ac7094003e080565f00a2d08040,
  0x8080a5001c1080ea080258109a874808e080da770003c080bc0801da7005608828e1b0dac004e175610002a057af4003a080085f18ce28800c0800053046a10805a08000c104359c8032080015b0171e8808808083a700037880020824bfb00049c80284d538c00020ec3f0009c12a2b80010080029305f5f8801e034e24000606da10003c080030100fca8810e087b7c00800704bc00400800b9bb4168c8026084236b000050800a080017f364ee4817414493c027c01ed7402de121a8000a004d4c00080080029301234080520e2b0c002a0f9c780050169da8002e01b0e400020a065e700000880de063b2c00ae08000890d3cf0800606f61400a80826b5700030481360800241054438800c072090008a047ebc00200800b8d08b12c800608044090090b080904f63300012217ccc001608019b1001980802c080ea4d004478809c,
  0x8ef3ec002c080625100e12c802408000c501f30c80e8026fac020c0801db701ad8c82ac0eba5c0172025c50001808000b56e718080440802e33006ba8802264a8140024ba0b1c001e08002f9006450802a080045d2c295c80060801d75001710801808006ad08af6080140802513000c68808a08036ad00148c8028bde7b4000e08036610608688012080ada500c8d4802a0ad180000a080010f6a5d14807208006fd4f85e8809c0800b47016410809e107194016e5c3ee801c241e6fc00101e159c003801a1bc0232080006d08003c705bec1018e1c9bac0082cb48a000360800f31003324808608a838002e4c86cc001e01adf0000605355c00541ad21c004e44e8c0009c7328b8008c052d30000a13d064005608004b133e95080460a2e04700000c80120804d5100768080023a147c002208006a30e2818823608010bb029b0c810e,
  0x188c98003c0314600006031c7c002208003b36c87f0801208073c900ed24802008096c100029c8018081635b001fb480520c0918000e10d5b4006437edd400500801ff301012c813213e890012a378bf400ea080da05004938802629d86c00580800a75001ca48006606c000018148ad000680800337010f00801e080101f09e5248028080125f0e621480500eb4cc00300801231272fcc805e0819d87001f3884a4075630001e1a17bc009e8c2558001c08005d1021540801401ba780016083772900030c80980a057c00480800ae7002e3c800a080024101b7f880565831e400366a0280000a08687400240803835003c3c80bc0802ea3054b548036080189b2561c0802a09a97c010c08001f3008bbc810a08009590217c080e26156240074080018d0224d4800c053ddc00121bec480076119a3c002003f3a4001c,
  0x8010c1117df88036080545f000444801a080062f006fb880b46d5c4000040800bb713c5a8800e0827e8d00086c802e100009d101640808a02b644000804f27c001c18cad400540800a1301f884829c0bedfc005401dc9c00404df244000c0809f6d00198c803c08004ff01458c80180800fbb003c6c80800800b511b1c9c8058080107359e3a4800c080016713cbfc821e08a7d25000068826a3843ec0264d9384c0012080040900daf88012080074b01016c800c11f3bc001602faf0000607434c005408084830080dc801ec57480001a0801d0910d09c807802c5c400040d1f0400125a8cd0004e08001070edabc8048080166d01c91480a8080259f012c3c831e158fb800183c4db80014177b60006c427f48008a08001850656d4805e0800d131f9c98818208043390025f4824a635160011c103d38007c28f83000f808007d300e7408054,
  0x1c1314004e191ab800580810b550001f8807218ff3c015c14a47403ba0816c870013988414564ae000a41fb568002a08092ad009b5c8006080a805001ce8803a23739c000e08039a7002798801e08550630000a480242e762c0054380b5400060805083004d908028080215f003c60801e08004fd325af4805009361400228f2440006216d6cc001802ed54006408000ef080071301080d003208021af0087e0803c01cdc80006081b3ef0014b480120846a0b00047880400800649003df88030b65698003c2a80a000c2081d45300131c802e320dc0008a080058100a9a48002059308000c08001c10297b0805a08057e5001124805a08f9980456204c4c02400804db300154c803419aab400480801b550d833c803208150730003a0815a0800161bd80648006078a20002408090c50061f88036031f1400809aba94006c0c46940046,
  0x828aa700008080a8494b7000460679bc0032080008303bec080dc0821599000ac880c001a7d8008c080341b0508f081b60b1364017a53885003340800161020718814c667330000408029e906bd488030025368005c54b210005e080121d3b54dc809608008f5d7a558803c0804ac3027f90802c0d8c58003a0807039000b7c8062080151f1ee980801e08035a1000c6480100800b51007b24800825e2140016080356f004c988032a44e74004c085312b00003c810e080032b0361508428080233504f78080a8079af0007804954000a045c3000014080107b0058888042041174002e6ee84800120a866c007ab04520000a08007091cccd480560803067001ea0809008009a9003b00800a09cdd4004202e7e8002c0803e77000490803008168e30001708078026bc000120804ee901573480640807091009114800e18cd4800640802abb0005d08026,
  0xa8328001208004d500e5c4801e08dead90000288046025314003036ed9c005c4c104400840800b23014c5c80dea8344001f20802a1d00a39480829e1798005a04af64003c0e0cdc0026081aaf10000a083c0081436f00302080f00800101018b0081600306c000060802051001adc8054337adc006608003ad0135c0803628560c000c04a4fc000e0800d551c09608090b0b90000540a80380010080142f000eb8800c08000352425208026058d740088080107b0047c480a808033ad01ec0c8020089b7c002e1a5d88002008014e7003f8884cc2cb50000e40fa9c8012812dac80004ba6f600038564d90006a90b76c006208007cd1d0318802896bfe8000c43995000d208009710a80fc805a061c3800900802bcd002bc8804e0802ba900450c8014085b46500005c8012080a213000f50800c16b6e8003c,
  0x801e6d03a778800a0800655080079f00288d002a0804b4301aee0802608069a3001b44803408000e5012ccc808c08066cd0065e4803004879c008ebe8558048018646801340800371020bd081fc08001a393ab48803e08b682500002c80a80718cc000a08004812f587880320803d7900ad8480b208002f508006070059d100840811bc7002058804e0800233082df4801a3bf698007c0800a31006000808607282c0006082b121000958801008012790f1ea880aa0df61c00303309340006024f3800100900f970000188018ba45a80060082b78001a4b017c003c08006790ca1fc805e08005d5009b70821c01c4b8013a26e3f4007208002a105390080340801df5002dd8800e1a72e400a026dc9c0410080052702215c802e0818da50006c0806826677000180801ecb046e408006080e675004e948064042a5c003608033a302ef80806c080009d08000b309f58900ea08001a5063f0c8014086f3c0012,
  0x6ce7c002c06374c000a0802db30014d080120800905010eb4805a08000f102668880662eda840014da6f54004877a3ac001e0800293080046900f35900be080002b08001cf270085006008ddec005a374268000e5c869c000a08072710176b8807e08002a10111fc8014080267b00a58c808a0f23200070408a80006e099ee3f000014800c01a3e40030425aa4003c02f42c013808021f100628c8096036b08012a08001a500ede481ca026630042408055670270a88006080019102c79c807208003711c4c588002082fa1f0000dc8054086f6f7000034803a03d63800fc04f4a000b408038ff01af88802401fef00014080067f009038809608017bf0b0aa4801e08000970222e0800c064f180028193de800267c8a9400340fed3c00420800ed501da0081862dfd4400201b5cec001e08003597d3638800c0800067080006dc1e5e1000c08343bd0001588060,
  0x3e4ec000a14e06800060801c270e8c2c80540802395014e2c8050080240b004b5c805444196400522885b8003008d10ad000048809608002cf00fbac803e384b8000580804333003f30825e08008cb009d2c847a42eca0022e068eec005a08003a10444f0806e08db07100001c802a0801b3b1761e080060e8684001803a24c00120dbe8000ba15db04005a080021d009fb8800c01e140000a087023500003c802608029210189a0800a08003d100471c800e3590f000160ce66400301a41bc00da080245f003bb0805a087c44002a0801d9f00e1e88070080af43005e98804a1fce2c00060803199011a98802224b19c0060082a343000084803202858000960800ed5009c74816208032b700601080820b712c008c080392f00522480360804f9101c478801c0800a7f009e708030415e9002e425f2b80060080013d72f5f88310080002508002b30eeab90186,
  0x8019cf07221c80500800b2904eacc810e3186a0027c0800bfb007aa882a602c0140016080002f08001f7405c91001e082ca670000b480780567fc000c08000d31c88f4800ca06bfc001a0b31a001a4080042d00d3188082557cc400020801247002630800c0418a8005e080024b03204c801e080115915e580800c080016f04ef48801e1a38bc00f013437c006c08006d903855c802c0a739c00280800acf47046c801e1b483000120800107029ff4802a1a54b8010e4aae1c003e080087100d180803a08001cf09e69480d44ab1d400760800607003eb880c60bb56c019a9cdfd801c008088850002e88014080141b246d1085646c8a28001e08028bd00748c8006a36000002e089405d0000b480020854bfb00026080105ef080000608334630003e480621186100016080285d04f56c805a4eeeb000240800ffb0028c8800c06c27000140429580006,
  0x86d87000080800751184360804c775428000208003b300943480300809cd7002c548036bc9398008408015000180820cd700010080a2080077308e904802808050c9002814804e036f90008c027b980204d1929002f413f448007c0807e61000270801a0800c6d2859ec800a0801039004c68802c0800fb305dbf0802e166584000c1e9564001e08076b5000d80802403b4a8005c0802e57002a80802213226400428fd5b8000c080881b000420800208a7e430000ac805408075b9001484800a048de00056081ad170006d4806a080903100bd60800e03e4ac033a08007b502a0308008088f959000040802e08003d100651c80a4084673b00014c8190080038b00dadc803671bf50000603189c000c0fe574001e08017e1009ab080181ba500006e0a5164012a05ff100020080a0d9007bb0802408002c50546c88036080dac9000a0c809a08000670bdbe88006,
  0x8076c3012d54800a3fdd88001808016ed0036188032089edcd00001c800a080010f010c50808008004e100409080300800eef1fd15080347056d8013808001a501c1b8832653cb04054053a80c00124f919800de117f04001c0983ac00d217fa900014031298005a08045e300adec804e067a48004639303c000c08a579700002480060809e870002b8802a080215f00380480120800a97007770802c0202280010080139d005da8802a042054005a0842ca10000f08020090d70000608036e3029ffc800c0985b9f00001480460800035076d40805a08000df11af6c801208007bb095418823abf82b401640802fed0008e480e21162c801ec114c30005a19e3b40032d0aba800420320fc039a0fb0400018be3d10001e0801387000c3c800e08001c94f40f8800608005030a9414806a08002a1088ab880320d74ec000a08000294a2c208018,
  0x80599f000348802c08016eb001930801e568d9c001809da7ed00001c804608011ef149508800e0801f9d0007fc801008009e3005ff4806e40148000842d79b8003003105801b408011a700261080c6081c8c1001434806ec5144800280800551117dc8812e0804f4900290c80221ac448002c154600002e03bf6400500802291000754803495ae340012084eac30001f8808c08089570009a0801e8f7ea4006a01d6700014080061f79fe3880dc0800599002f1081700805d950023b0820408071fb000ff881680803b590015988024082ff9500097083c092a2f0001274f1ec00460800e3b05bd40801208036070115bc8026092911f000010800a05a204002a08018fd0117d880120800407097c2c800c080a3ff003cb480c608149170008a08086080215b003194800a08bf80000675663c005a116dc00018080031d005fd0c0063724bc001a080b7d3001990803a03a1340008,
  0x80c24b0008d880a60210cc003c0801fe700f324804a8a2570002201e7d40050bc6e9c000a080208901e9a8803c6230a000504f3b4000660e54e400e408023d5006d3c82c208008dd881da8803c05331002dc9a15c800900a8888011c02e96000ea0828a1d00013480c40800f5915915c803c14cbbc0002080ab9d000b688034088491700006080080824c05000410802208000c180eca48080082963b00011c802a0373a80024080468d000550802a0876940010436fa4005402168400200605b4006008002e7257d44804605b24800d208c7e8b00003c802c43c744000a080116913ebb881e60840f2700003c807a0b8658002a0800209031dec803c8304040018079f1c00849e41ac01361f91b800680804fb70041a8801c143100001a08010930be124802208000130cce58802a339a740240080a91b003e948366,
  0x20e20002612cfc4001008037f70081b480241c64640044c4def4002a05c5f00006076444001c08017bf00d7f4800c2af864000c86f364001e0801ec7009ae080c649785c004425c51400ac04653c004e0bf718002c08009eb742f00812a04e00c019e0811a2500099080140800a93001778802408004490d5700807208059bd000d04800a03ad5800800352e8004c1e123000020bf234004e25b1f0000c08019490498b880040800aed055350802408011c306be6880020802be70057ac84c66185e802fc0cfe20000a08010fd00302480c2080a29b00146880941f8060008484b47800440807dbd0027b0803a080041904119c80722864e8000804d96800c608802030000448018189704005a080013300bc788060029e88003408001510b3f10806e0803f8b002d148022080baf1008130808a02283c001a,
  0x3fa9580028080020901c278811608001cf080035901b2fd031c3c159c01ee083db6b000088824a080fbb7001ddc824e0800fef0686a88028080276d04435880184c6c68002c080005921efc0801e0db3c40058ad5674002a0800373007500800808029c30016d080360c74521000004800a0816a81001a708032104be4005a3608c8002229067c0068022f1c0088080112d07866c803e08009ad0b7cc8800a0806283007f448098080094f001f64800c08020fb0010c480365580d0000a21903c00ce08068ef006ec0809c093d7fd00002880280850ca500016880320730b4004008000e93a755c801408000df019bc4802edb8fd0006208002cf00997484a25ee2e80008080904f004ca882f4261130009a0810fc004e081b92b00078080b60800089049754801c0807b1d00056480120d36c800180816f7f000fd88006080025f00a2fc8096c86af000480df5c000500800a97001d608040,
  0x1aa04026e08039010270f0827c02da3800144e3bf0002809f2a00050a56340000c08eec9d00002880040800b6f025e608018080010709cf3080020831f27000064802a3ce15800c420f5b00068caf0c0011e0801025006e3480e008050ed00077c800608018f500c268800a0803235005db480020808747000460803008061930031408178b99df0001e029c1c000e080013901ab48805e080033d00548480441921fc00344f389c000634e2400192a811dc009ebc33e0007208a8bc0462080020b0092d8807803efc80028080beb10057d8801e0b12ac001237b078003e0800b15001d5c82c401c48400520603f00008080976f001a60803a0c35dc000c0804fcf00afec80020800d810031f0801c08001cf066318800c0800a6300fa8080c60800167080017f00d19500300875ba50000b48084a9dff4003808015bb04d294808471b754001e,
  0x80477d00156c801e08004cd21b9a0802642e08c001860cdfc00f6080015b020558807601a604005a080474b007f6880240582300012199fbc004e0802b69002670800c0800b9304a0e880a208022bd00b39480264b2188006002a9c80034080004908000b313470100e0081d5870013408030020ba0021c080105108be0880ca080ef4d00113484aa02304000180cfff0005a3fe2a400020800dab06782880427685a40012bf2510004c1be11800ae081cc4f0001d480480800d4f04671c80020864b47000058802408062a50039a080480805d4f0234b0804e080341b0049548024053e240022ae73080054080329f001b00802417d13800e04b7bb800345368b00120a71c9002e208008510fcc248002080130d0e95b8800c05dfb00012075a5400783b873c004c797064000208011050ad840802a083e3a700004480ca1449780056,
  0x4cc094002e9ed0f0021613f85400a2080080f0429008062080121d03f78480541c032400060802173007b58801ed879cc00ea08013d908b91881980749c80076061014043408000f101f1d48010080543b00030c805407f71c0006454b60001e08041bd048e0480140800dd517b7a48022090a9c9000018801e0800f25000f9c8072080010f273fd8802c0800265024a00806008654110001c0803608002832c05f48294080011b02872c800608002e30609e0802204467c007e080013300efa0802c2328e80034080687100042080300807187001d40801a81323c019c4c1364001425dce4007c08005e70046ec800e0802e85001b8884e603655c002810ec840060080040904758c804a1746b8006a072234001e0803aa500ee3880140880d00004942828004e0802239000fb481160800af11367208118051570004a0814ca7000b3c805210e468004e,
  0x800b230f2f1c80d408bc407000034804c0809c9700a0ec802c080de4d001d8487bc03724c001608058c7000900802408004277378c8801808070f9002778801e0801dc500984c80300a763ef00000c803e08001df0396d08010080085f136410800202125c005a07a51800c40800dd50a4130800c080051bcc7248800e44bb4c0022080167507a868802a081526300209480f80dc2140042086cf0d0000d0809c136e88006c5a83c0005a025b2c002a08094c300426880b426a9d0002808004b1136500853a0800fd9000ffc802a08001cd0a68d88228080033502761882109a81980078481db8000e082874d000994803001d4940016095087b000030801499ea28004c08129c7004470800c09d15800020fcd1c001801bd7c00100806d5d00048c800e169f78002401e9e0004208de737000064802a080035f02156880120800de701d1dc802a0c587000240802351002cf8801e,
  0x800eb10117008182032224028e2496a001c60800e752707d481980821d49000b7c8002124720002e0ea2c4001aa32710002208391310000e4801804370400b0406cfc0004080080f08ccf480080803029017b9c80a20796a000a69e3514006e0800f310072b8807e083598d00007480600800089080032b10861500a00805c33000654809008296b900033c83ba383c58000e05aca403f0080035b00431c80041ba3d400ba0800455023cd0802a08004eb0a505480260804031001a9080161179b400240800ab50042848050bfb66c000a08012311cb5e8801e0800e4b0010448084080e161001b6c804e08006855de568800611454c00140809053001484806c0723d400a2080094904e928800a080032b17afb480740bf194006c14a85400160809007005e38803038d4f800500801d9903ddf8801808007270052d88034089919d00006081040a8bc800240819e91000230800a,
  0x80037101e4b0800e08016db003334801c08002e70315e4801208000bf01baf8800c1000013668c408020230680002ed44aa4000e0802923002fd88094080057701a160806e0801efd0417dc805a2880b000100800097261db080c24e9464004605556000265aa474005e0292f8002406ddd001040801b83003fe880fc027d9000a0036c3005ba08184c30001dc8222080804b000428801e0800d4f22dfb4805e08005db058860802a08005510e5074800c08040db000f0c80060800313005bc8805408545e9000240800c08000c10f75d880421c9cec00020803a27000860803a080401b001be4800e08002f90800359009a7100062b0bc4005e0812db70031c880080801945000ba8805837d1d800f208025970030ec80302169d401380801d351461f48006188fd800acb4c3f0003e2376dc00280946a4018c0c8b8c002c080041900f9ac801c0800dcd03933c801201fae8012c,
  0x49cb4000c080a9310014bc801c0abb1c0002391d08003c08001070800139031ac1004207aa4c0052026a480002533714000c02f9b4001c0801bd100caec800804e41c00ac0deb4c00021adc98001e093167100001c801e080a3970027a0824a08018c7162aec81e243f3d8002808001af0c4a58800208072cd001214801c11253c004408003cb04577c800a0a9ce00036414b1c000807304c000633b6d8006608ffd4000a01c9080014080028d01d6f0801c09d092100001880020afc1c00a8b895140034c5367c00c20801c4b0bedf88090080add1000e08839a12258c05e4080b4c7000be4802275d7e8001e080199714c0c4804e100c2000027d2a84002a28fd08004e08004d5005b3480305e3bd40016249420000287979c001c74718c00240800bcf006e1c80361225b00030,
  0xe74b00018082e7350008a0802008098bf00a820805a0800aed025c248030080363b0078bc801808339e300055c800a08015f7003438807408000fb019de080040263e8001a0800c31005fe480360801ba70456988088032358005404e7800050081316f000520804e03c884005e313a8801dc080ef71000d7080e408007b5003d788154ab9c60004295490c026c08027d100073c81f808003df092ec4801e77b8f800660801e71000ba4803a044328000c250f80010e17a78c005a0800b11006630800e0855dad00002c807c7d65bc002c08079cf0030dc803011a13400640801ab90025bc82d805b60400040808699005694803e87ca480024087541f0000a080ea198eec00060802fab043e40802813c1d0001e4098cc0054080067f01602c800604a880006801ea3000b208005ad2f2e9c80de0574b004f2137acc00020809fe500e618804e,
  0x80d94500021082162c967c04d4996e1c001404c8a4002208001d308002870501f1000250371c002402f3b4001e10f74800480289b8000c080f35f0001c08030081342d0011e08046718ddc0096081672f0017b8805c08000fb7ce650804c080428903a81880480800377240be8805a082a9bf0005ac8084080028d0133d480326ad9d8003c080015123c63080121c6a8c00060800751014800807060efa00012080eb5b00039c80480c687c00fe6b46b00060059fb001980dfa8000fa99a71c007a080081503d6a880480804e8b0045588300080254b0011a8800411a90000b032c8a000540803ba70291e8814803cf1800242939a0000608004490051848012080bef900027080500a5110002407d0d8005e080002908002775c58e500fc082b57d00006c80780803e4100e9f48026085b9cf0001488048097c88011e0749dc00a20eff2804bc,
  0x801ebb12b9f4804408008e901e71c800a08003e5296508806607f4340024080983b0087cc80320800133025160801008004c1058e00806e398164000a029c100012083e5510002dc804809598d100000c807e0587a0008a40112400420800e090fd5a880a808375610000a88006034974007e07a91000180801b3b005c408078087a9a5000030803c080457d004cc88006094017f00000c80121012c8002408008f5019da08002034d8c00ae080e2af000800819082e36003080b185000e80800859223b0080501629a0000c17907800c4080010708002c502f941001208365f900009c8014081467b000194805a0800ac1922f40803608009ef003464800c0f6f1c00b40820b9100025480460802593000e58813a080b82b0025cc80820819bbf0009f08020097bd000c008001193a17b0804c08003050800a3d004a59002a0800167013e0c800c0a0b49500000c803c080292309b4e48014080a8370003f4802e08008bf00b97080f0,
  0x8056890302dc80364c186800aa080085f0a7f54856a28a05000e8313b00002408dcc45000018801808029110023b88012039c9c00141b5bac0040065a3c0030022a1c00301f77b4002a08a719b00001880080805341002378803a08000fb01db74800c08091670005dc803c2236d4007a0eb160001201d45c003a022c080024026f4000620800fe951868480fa3c15a8000608041b7015894817603661000240802f45015a28803408003ad011760806e080025f476bac8066130e28003a080bb5b001824804a46397000103de690004e080089f00446480ba0800e2100c18080140800bf502da88804e1652a40190080009d031fd4802a9c2898010a45667c039608025e1000808801005a1c800440ecde0002808c93730000308048080188503ee80808610a7f401da02a3400016c7ac94002c0800971019ea48004,
  0x801e49003168805c0800a67007a80801808027a701f990801c1de308003008030fb00c648804408007db00571080de082025700017c8004080118d00152480180df92c002a080142100c918801208010910410c4801e0800f290069488006080078d00f054801e0800cbb00aa40802406da88004e0805f5d000ad4802c0399140154080269b009e0480420803865001128801e08019990735e480060801a170abe10800e197fcc000a08029ab0ca0e0803e080375d00346c801e038428012c0800a990025d085140540d8000c0802e1f06c99080d2062484005c029b0400120808b13000cb0801c0803c0d005208803608007d3020d248036040c80009c08009055c6058801e0803be100564c81762b3b20006405fec8013a4cab3400109925ec000c0800281054aec808008050030002cc802a0e9188000c08012790072408024208748001e08004190037ac8036080035f01b7708070080079f53fc708006,
  0x59b168002870cd58006e38956400160800b990063f0801208001eb080046300fe4d000c08002ef0065ac8038023c2c029a0800d0f00623080220800427022914850a0803419000b2880360800a3100741c8002080002918ce1880063bee44000adcde08005c0a5fd9f000010809c08000ad0153f8806608022b7014bcc800a08003590180d8800c088fa1700006080a80800eed000ff0800e081acef0005ec800608029050140c8804e05c5340066080122b06bbc0802208000f101c2cc80140801795003044806004c5f4003c0802e010062fc80040dd6ac009c08007617871ac8116020db005dc53331801620d412c0016080169701657880500800455015c0880040815343000ae0800c0a8f4800480f7038001e301314003e0800b5d05bf00802e4338fc001e080067f0e599880ea0800f53011d2480060779e8003608005112ef35c802608009595ed6308006abd9c40016080a11b00c1988030,
  0x89f8cf0000708258035a80014208004eb00828c841001d61400160800175028dd0803008000c51cb510800cbd1308000c0afc20000e080109d37bd0c80a60802173002f28803c1c91400096103644001808011a1000d8c802404410c000602607000260805a1300118c801e0800509158f78802208036cd01050c8032080b5ed0024a0806c9c0f68008e02cfdc002002b36c00060263e0007808004cf0800515005d7100d2c66b14008a0b9f68001608010a5114c84805a080095947f9288210080095501a2088056dbf5d4001e080011b2fc7b08054064dd8043208141370009f4808e0831cc9000468804e080026508004450095ad0012080de6d000348804a0890fcd000034803608003a91990788046081b7bd000c9c808c2b438400640d1e4400540800907004a3481a009fae40046080024b00f0d8800605e62c0092127c58002a080050bd85834802a080010f08001c90284510024,
  0x800c259fa1dc8096080325d0007f880200840b8003c8d25a00028080348b0007508048091d4000080800445054af080580800a1f0d9080800e0800fa3001bd4814a080178d00c0708198051a6001b40801f4b02ef08800c01b1200084081c3df001188802407317005fc0804ce700b4c880342a26d0003c07ab38001209395400260afc08f000008800c0800be1005c3080ca080c99d0007d480260802c770013108028242ac0008008014bd08e7c08078cc15d000100e3af00024080028194126880128afedc002c03257c00245d35b4002a2082d0005a0e9d7c000409b6f9500000c80740805b1900042480780800047080007f17afad0064021c3c002608008f92ca488800c080327702599080fc4f96280006080156b0093ac8018080035b61e92c803a603948000c034770005604c6cc0096196f880006025b1c00ba06768800e4,
  0x80298700211c803a08008f905541080c639b094004808005150068c4802608313d30000b8801e50545c00060800059044bc0800408027c500c2288002086137f000064801e034058016213ec5c07020728900174070738000a1a052c001e06bb98004e08027350b96648024b2c7dc003c080002508002092dd31500080edaac003c09115c003a0800175080034700a321001808017a51399b08026054dc400120800335080083f004601003a080fb1700546c804a0804a8701046880160806e93010ac480140bed9bb000004802208000a30b6be0800235f5840052256308002a080038f02391c806e08007cf004d988010100e7800488e92a8006210edfc001801daac00469dcfc800060807d03002db48002080033b02d7b8803a089364000c29a4ec005608018a70b297080283930c0002a088275f00003c800218b4f8001208000b3080016f0449e5008236a740001e,
  0x814fab00051c802c0800883001c54800c08014cb1dfca48066066a10002e0806607000fe48018080074b008ab4804408002330a33548076ba3390000e14c9bc006a2f3ac0006e083a68500031c817e3132d8012e9493c4037671022001b0080009508000fb01af4100900acf20003808003d7080055100bd110028c5076000180817b3100081080680f93a00036080036d3113cc8042a455d0009aad8d6400060803ec501acd0804a082f1d10001c4802a01c2b8004e080645d000bec809608000b3076f00801c09f49800680810489000ec880360ab3f40046080152b003f00803e2fa5bc00904a8b74008808011ab04752c82d23c3670018c08004cf00a08880f4084d6a100039081a66f9f2c00f61ae16800a0081b911000e888032080d973007ae48040080006d28cb3c801e08016151ce168803c080013901c9e0803008007eb0129c0800601ebc4002c02104c003c,
  0x80005308001cf13c4f1017e08068570009cc8032086f90003408007552ae50880740801297016a80804808006070167f0800a0801ae3002cac810a080026904c11880e208001751ac10c804208001b702418080140893eed000028801c08052a500132080ea080018d080030101233d04f408101bd001414802a0801543000e90802a08000fb016e64803c0e9a1c000a766530007206300c000c0b9d840030085da1f0000e4802008051b9008854800a08000b508001a514d481001e08000890240cc800808000653e4b14c0520800823002670806808002bd10ae408042354b5c00480810e470013cc8010080330703464480780802803007194802a0c7128001e080163302a33c8014036a9c028060e49c008008007c9002024806a0809787004b90801e34bbdc004443b22c00c40802861001794801441629c005e08002575e63e08288080035500cd50c1980800e0900c660811a71909400b6b07b00000c082798007e080247f002b0c8040,
  0x800bcf16a4b8801c080004908000adda2e91003e1d531c003469312c001208001df0080e8803c082050002a204bc400022e1d880046080d04b0066cc805408009490336fc800c082895d0001a4802a0c1e18002a12720c006008007cdaa79cc804e08162490001088036080599f0018b4802608000b50236908084510488000a6c5934000208146e900029080100801b7f03c690803007ea50001a03b48c003a093018002408001b1024480800e030af400462da818003c080017b3a3260806608002a10175bc80ce080025100d86880a246735c00b20800a1320391082dc080055d00628881a087ac7800280806dcd003e28806020b5780032080047f027244805e08000617313b88188080120d00de0880ea1e829c0256045f7800309a0308004a08004bd08006d9004dcd006a08001fd03fcf08012107ff4000c0dba7400020a3c30001e573fa40012,
  0x8003d70c1014804a0801f9d020bf0808e0861b3b00003c80360828013000138800805cc4800160800f593f210c801e080090711fd90801208297e500009c80081c573c00f40800223080032b01d45503120806a7b000a5082d211f1a402940b76bc000a08079c90044d0803c0809e3b000318803c086ac1f00018080b008004a31d8720800a0568a4000608003df006c0080600800115092040802008002e3026b0080a8080052906fe50801866b7800010c7416000180c65100012081064300107480627868d8001202342c00960814b0f000568802a08c559f000064805208006df288600803e092f9c004631f42802120800c8303388c804e080483100144881c203b85400460dbf78001e118044002a09c0355000018801e0803a67009f84802408000c1080066501827d02c008171f500039484380800d8502b9fc800608022630364e8800a6e2cec003c080188f0c3d5c802607b1c0000a0800c0b3afe548002,
  0x8012bf0123a8801a0816e2b00068c8082080007f0cda708036080035f00a524803c0377c400c60c42c003de0800071063f9c849e080356500b2f8802408007cd56b5008018080068322431080420803037018d2c803625bba000263fd75c00480804d59000cdc80240fce7400060807825000530807861eac000ba08004fd0178cc80120e5168007c744030002408062e900109880182067d8000808821ab000118800a0809c9d00387c80140926fb30000148066224ce0000c025348010c37ad9000269108ac002a4ec8b000661479740022080112d027fc0829410e018035c0aaf6002460801639000a64800a080890b0102c0801e137f04002c080085d09665c801e427c70001e1b677c006c6384d4003c35099c0034aabe8400140802d3b06d9048028100002b7c7c4c8026086b3170000388084311710004008002390891308006,
  0xbf1bc400566b458001068b4fac00145d4d14001cdb608400c208002ab0057b081ba0802359035c94807e0800dc907c560805aaf565402000827d2d0009d4805a730bc801980c8ac8003002f638004c080043f00fcf0829c080358d0017c8802e094b47700000c801808000ad080040701a58d004404bc9400c617d488002ec9591c00563a27d0000a080010d04af4c800c080022d00be44801eb3e9980038080c7fd000508800a080013307f86c80660800e1d332e0883148b6f70037e08014332104dc808a080481300c940800a0800b11099a5c802008007b503290c808a025058000c0f2140000a0805a7f00603c801267a868002a196e9c006609f04800c6088126b00009c8050048034001008009ef00174c807208042290037f88008080078b36f5388012716fd400ac08001df00a3d48032695de80040080029303256880060800e35566724802a,
  0x501c4004c63518400b6080061107a300805408006fd06b3988018109138000a0802c2300075c82e4080131900271c8016517b60001408020ff04170880640803dc100fe108020798ad000f607cd5c000408006cd0047dc803809fc34000c13a4d40004b89f14003608000dfcd3e00803e080df090002e4803c0f970400460804e0b0007808026779c44005e08091bd0056e880440802777001c70822e083d0bb00009482941f167402f80a2aeab00000c8024045bac00141e5164004c080008b4e654c8002080007108001e70342d10078069680004c08007570782e8800608030d1000a5c809c08000d32486dc803c08050ef00164480a4080606b02392c814e5ae65800328eecdc0064240bdc000c080206908b434801e02fc88000208002bdb51f5c803a08011e7002a30800299a45c009408031ed000834801e611a48006e08006a301b724805a04aee80016,
  0x801ca5004334803c20bae400ca088c2cd00003080120c5afc001e0800065175650800808042c5000c808016080052f15fc54803ccc3c3c005608022250184308006088d763000034814a11381000240805ced000c088528140de800160b7c9c008a080156705f988803e0800a7f0e23cc826808002d70635048086095c497000020802408066010027b8800a080003b0f0354809c083e3ef0001d48044080521f009e4480300801b37024f04800a08009ef004bf0800c0804fdb038a48808a0828af30006cc806e080a28300197880542ae9200022080052700c354801a0826e4f000428808210dcac00180810cb70000fc80d808052c301995c818208003c7003d4080fa2ea004006608001a3383700801208025f9020a6c805a7b0d68000c0800b033bc2b0806cd7abb800a4020f90009408014e7003be8817c08007cd11bb5082e010b4b0000c0219a8000808000d308001a30c1b9900040803c010469e08062157304000c,
  0x8010211e2c1080a40802653013a48801c091b30003802c080001602bd7c00300a489f300000c803c0802a9d0bc874801a080059f04721881de293acc01fa080064d01230881ea0800b293ccd5c80c21ca9c0008e09777ed00000c80544eb58c00729f83e8006e01b37c0016080c4f70088b08006080545500030c8032082c1890000a0808e262c74005a0840e71000090801a0805fc5001514800c714a6c007c0805c470008948056080023b3e396080d6080015101fdac80f804601c0012085660005a0846cf90003ac800a0803029000708814a414c540098083054b0000ac802a063f4000b408037450813b8801c17e7a000486896d003f8027560005408005510067a8804608030590005f481e608001c90922208002082bb5900007c8024859f4c00649a85c400202a5fbc001c08003cb11730c801a3efa2001000800bcb0014a0803602f00400bc,
  0x86b3d50000f4825e0801619088db081b601df1400640acdaf100000c803e08169490000a080168c0acc006604bee8009c080008901e4b0804ad2e7dc005e0802519009660803eabc854000c080122b04b97c801e080112d0556d0801e079994002e04e0a80024416f1000d2080026908005c9007b3d0116080224f13b5e0823228c11c001a085ce01000208805208030df0016a48012080a793004380840426420800a297f1e4007008058c7005f04804208063f500e850801a2f2504009c025274000c080033508003b3005e1d00283455c4003008023b100369c80120872b9f000138805a01d3f4008c080568900122c8064043bcc001a0800503053e10801e01d9440096082b3c30001a880882e25e8010422aab000de0800dff10ed3c800c09a03c003a026a18004e0800151080015d017dcd008a27fd6800320811f4b000fbc804c060ccc003281c20801b4,
  0x8015670b5610801c5d80880014080020b0b4a30804c080587b000d3880de08031910008348110bb030c000c08014cb08e6048036ad00780010080486d012828801ebc71bc01ee0c0ce002aa05805c0008080014b080744800409317400080aef4c00840803cbf00e5ac800a080013708005e700ea4900300804d5902e60880180800f2900931880600807af9004b78802008177350000e8801036aa28003c0a84e000184c5e1000d2080635f00f4a4809e0e8df003220803e110099e4808404ab2c00260802795066bc880124a80e4004e082bd290002688072080110b003eb480ee0371b8004a085a3c000a50b110008a14286c0012d6558800ae08eb399000024805608068570077b0807005b290030204c64c004c080c69100057c8018d7b1dc00200800425005d44804e080580f005b88800c2040d0000a0803ff101695c80860800175080024b02b1f10042,
  0x80345700642082ba080273500127c803c24fa9c007008013df00df44800e381368000c6dfe20005260746400201225ac001c08076210004d480d2080fe4b005a608006080058f1f9044805601aea8000607132c0016076830009e080b82700076c806c061424000c0801147086bb480040800e210019ec80600801fff078ce4802c1508a4001c08068710002f4801e080475101a97081ac17919803e846c78800c208f7b0b00001c811e0583680030070e480056080e537000524803ac33bb8000208039eb000764803a1b59d0001a214934000a0805a3b02ac7880600800469026208803008007270101888032024ae4011808002e700840c82fa08002b30211208006a471bc00680804c4b001454808a0807219001d50800a0804bbf003dec8002951d58001208dc54d00005c801622a89800080803e6300533880ca0800e0901fecc834402c1dc0036,
  0x274f4003008086ef0002cc80120800455003688804609e5d400500a1f37d00001480340811d350037d48020086ad400825aa95000320807d77002cbc8042080b65700098880045495a00056b4053c00409954cc004a08000d305a2e0802208000e902cacc802a2b38780006080933b00dfd4800e083c3b3000160805a05de24005a12f478006c03182002fe08001c1158e8c806e0803229000ab880360800d870bda04802a061f88007243bb8c001e0804325000628801808001af01514880607cccb800b8081fe7900181880fc038c10024e0e17f400ae21edf80070080016f01e5288134080ab0d00c370802e0801b59025ee4804a080074f02ede080700800d8b01d880801e080015100ab54800208004a300c2c080060eb13c00406bcacc000208096a9002110805809f0000012109104030208000e305f7f88034093edc30000308032080737f00207481f6,
  0x82c0530006dc80be080217300f18080420a4258b00000c804239efb8003016c0c800200864e430000c8808a0895f2100001c804808009eb001f04800441f6c40024080008308000c127f54d003006492c002a17d63000360e7114003002469c0066081a16d0000a8815c08008a51b6420812042f360000e12b62400a008005ab21d76480e4080017500e37c834405ab74001608001cd471378806e044f840036072f80007c0800f4d0673c880c044b308005408038cf000ba080321521ac011e0803703033540803e0801229000f4c8042080063d6afb4080540803c290118488006080adf500bc9c80180801cb701b05c809608001010c4c1081deaee28c002010be2400488ba744001c080eb6100011480027d8ce8000408002a100d26080140803c89001c18802e0813951001314806008079ff00486c86480825bf50007d4806608002cf006540803e08001250a6e44800608000c7020cf88006,
  0x7aa6b40002213a18001c0800e8f002a008020080009d025e40803a0805ea500581480d80802bf30524dc80300834b23000144800608572f5000030800e0801b5500203c807608147dd0018d8803c08a570002070543000780803191001a80822e08005950b1ea4809a0825619000090816208029e3001e0c808408068b1021cb48030082fccf00036c807208009eb0890a0844a09b2bc003c080800b0003fc800208279ef000170802477402800040808105006d80801a4e4dec000a4907b8004208042910168548008a4cc7400ba04e79000060801ad514a29c802405952400280806d9900128480360801999001260802c0800e95002e58801805bbc800ac028a400212053cd400d808012cd0045ec82a06ecdf402fa0a4e24500000880040800dfd2a9510800c0800265065838801208002ef0d7cc4809c2a94ec006e3c21a0001808110410021b08006081c0030005a480422a51200012,
  0x3094ec000e6008a800180d30480070081db5700019880060824cfb0000b48188083073f000a348028080050340f8fc811a08000c508000fb746839004a0c68533000004800c08272fb00049c800a080006b379038807a0bd3e05000004804e08001bb042298823216352400ce06ac8801e408009891ad9f082ea08000b50aa894800a08aadaf0000188042080427d0020f480060d75c80002080095f0022e4802a0803c1100fb20805e0262d4006601e258015c082b9f9000060802058b5600072080494503a10c80240803145087d0c803c08005a703b77c801208075250078988004080236b003d508050082cccf0000d0804e0e22ac000408002e7284904804208000a308000bf1622b90072294504026a948c9002d202638c01e00805dc1000c048078080cec9000a6c8010080009508001f302ddd5004403043400180800c8307026480f6081c7350008f8800c080007108000b307c2e1011206966c00ae08006470c82e0802a080022309621c80a8,
  0x833c1d00023480480800eef3714cc808a0803b2d0275a0805008001510800779010dc1008222ffa400380804a8700127480660800025100002b114b810028080107b0e4570803008004a9359190805a14262c0158082150500095c813e08000c70315b083de13b79401ce080013308002b301e7d90192081dfcb0011cc800407ed2c00060800757007aa08018080038b01c7d0803c08007bb004548803610d9dc003e0800a21033010806a027aec0002a486780046080015118b9ac80b6427f0000100800fe903e3a08096080008b036a74804a08004270ce5a0811208008e104b9b480240839353000354808a76f560005008002cf008500806608016d3008b1c802202031000140804e190005a8804206925c002425fd8c053245e688006601b504012217ee98002432f2c00034080029500688880144dca10004808000970249e0804808002770bec908082080ba2b002a0c800608001df007f80800c202368002a,
  0x635c000a208089b9001abc8046080b3ed00027080080230e0002a11b2a4001c0800d130f4794806601dd78001a277414002806faa4001e080015da0174880484b1bd8000603003c0048dbe214000c,
]

theorem S0 : RSFrame.seg 52999977000000 52999977998372 0x410400000110500114000114100000414410014410514104004414114545454504115150515515555514514541455555455550555545551455555555555515555555555555555555555555555555555555555551555455555551555551555555555555555555551555555555555555555455555555555455555555555555555555555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555555551555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999976991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999977000000 52999978000000 52999977998372 0x410400000110500114000114100000414410014410514104004414114545454504115150515515555514514541455555455550555545551455555555555515555555555555555555555555555555555555555551555455555551555551555555555555555555551555555555555555555455555555555455555555555555555555555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555555551555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999977 * 1000000 ≤ n → n < 52999978 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999977000000 52999976991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999977 <= b) (hhi : b < 52999978) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999977 52999978 RSData.cov b hb hlo hhi
