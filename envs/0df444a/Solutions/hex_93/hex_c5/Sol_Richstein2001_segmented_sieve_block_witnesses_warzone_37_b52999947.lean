-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999947
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:32.693481+00:00
-- url     : https://prove2.me/submissions/8ba36383-ecab-4976-8c4f-a0d28421d682

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999947. Every even n in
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
  0x82b7700018082cdf5000260801202866c001e0800067080016710c401000c60bc68002e020b5c0044268894005a0802d61004ff080c4024d0800aa10961c0042080416b05bdb080044d089800e4081df4d000660801e08028c103621c80020822717000b60804c05548800120802ba90006248092080006b3e9f0080f6572c2c010608018070012188420d8a4e801c2a54df4002a080260500069080140800883006d88801804db88006a2e9e24004a0b899000065f88040016080dd690008888048296b3800180805671000948802c08000490c24e080fc0800d8b2de078801008be48000c08009490e59b0804408070ff0006b8803a080031d08591480c00802f0906ae3c807808000c7054bdc80480803a0300b75480320805c4d0010308042084919b0001fc801817bab4003c080072700d6ac80b2080004985f5c08008080062b00b2f0803638725c00ac08032e900075c95ba,
  0x802c39000f908078080150b0017a0807e0804255001e84802601e128001c7bd86000320802635001c0c80de04e740001e081d771000184864805111c02dc08081a7017614801208bfc4b00002880400a51c8000608002bd08005270134350014080048b4a9f5c8018117be40010080fd510001a4800c08021f5006864800c08da7400121b21c0008ab2bccc00a80801e17005b4480060801b250017d080260801f4b002c84802a0826d67000310802e0801ab1029694801e0816abf000168804e02c27400062f1990005a08012af27c77480440854cc10001248012080037306e9b0803c128068001ea281a400406f159c005a0809acf003018801a1cba4c004033a7f4018008018d70abe1c83e409adcd300000c8396080007f398b808020080664100a3408018021d3000220801a11002fc48012bcc3e800300897de30000188020080006b080019906ca49000c0802c09001850802aac1d8c0006,
  0x87a0bf00015c806c01a994017c563314015c1cfa5c004608008151ce3f0805a026d54005c08000ad01a72c8028080013db24574824e911638000c0841e3f000220800631829c009a71f760007e080024b080052f015fcd005a080026b3d7bb080f0bb521001940279c8000a08007270acfd4800e020f980024080ba2b0005b080a0460dd000180827bb30000c080d208d33c031a033628002402366000520323ac0018037d7c00260801b6b00088080245a84e8004c080062f0059a081ac01d42800840bf440000a08011630106ec803c081258d0010d4801e03dbd80182103d6c00360808639004118805a0801f49001d5c801e01c7d800060803e8100a06480220800b650484088092ae63d4000a30f390002a080034708006cd0057250048080026b0097ec803c0800985117b1c8018080003b057b64800202da000016080158f004b9c8042,
  0x4106c004c08121db001254803002c9f40116082e79f000230810608001b70568bc800609a7e2d000018800eb85cc4002409dec4002e026ad8002601fbec00c0078ff4003621c160005e8fb1c4012c080b21500027c801a084cbef000088804808001b718e1888022025be400120344a0001a01e3c400c03ab59c005802706c003c13eaec002c14b94c00b40801b8300617c8046080c6b90004688056081f6eb0014cc842003222400364716a0019c024e28001813e5b8001e0361ec0018112b84002c04069c0010080210d0015fc800c080adf90007bc8014080177b1be2fc8022080187701b090803c08001c10abd088050081095d0000e88478cef5f800140895c8300002080160800aed001644803008019b10c144c80061538b8001a08008c30d1e0c802a024ac00024112288000a0800a7501899c8060,
  0xb322b8002e080079d00dfd4803e0800fa10311608048050650003008077ad001190805a080392900118c80162fdf30000801b340001608043cf006774803212f7300042080d2fb005ec4800a0800cf70035e88032084fbc0016080003b0566b8801e0ef37c00e4051414000e0800065080017f68453900d008003a1003e88800c08019cf0037b080360805035026f1c801a08032ad00b690801c9c6b88003c01f7a001f2080016100dee482d808017a500268c827ab8cdb800f0300000380f1088012080092500ba54803208001bb038bd0801c0b0e68000637efe4004a08085d3007ad8803c08001af9434e0805e49386c0042080a745007860800e080374f02f14c80583972cc001408005cb0070e480c054a3cc002a0805dc101e0f880121df89c005808006472d1eb4811015c26c01b42e5c9c005a080114500565883380804b8502f018820e1ba3d40002080016f08001d30156590012,
  0x8023c9000a2c80440801c550008548024080804700128c803c1131dc003c773e3c000a032700003c08003133aed38809226106400a608002ef190b1883f0080186710825880180800e271561c8805008045a302cdc880120800089080017f47309d001e0800f6700c238800408000c501230080a416aed8001089098800243b6af00068047c80002413d468007c0801f0f14b8c08170081ed190000e084200342e0000608098f90002ec8028a93fd4003005f4b400260804db302fc388090080cf9d00071880a8a173e8000c034db00082d89414004e080235103bc1081204ca8b0003c40cf68000e0807577010a6c80100816769000474801208004e1020f88802a08002770f173480ea08045bb000570801a080122b00620c804608004c7025170800206f0c400100800397003e048066094200023008013ed01162082520800b6f00493c80a008017410009cc80181501ec04ca,
  0x803ab70037d08006178f3c004213354000300800cb50459a0800a0fcad400e4080889300030c80a8080d96f000bac81da09f48000024b10840022080295d0017b8802c080076123092080120800c8907196c801e0a8e80005e0fd7f4001a6a49b000b801eae0001408189f5000638813e048a04004220b768004cdae320000608013870a332c80f00b2b24003002ff04015608001d30091c880b6345b5400a218a978031e1101bc008e2ce5600060080243d012a2080300805c1d00684080020807f310002e4802a081169f0001e8800c095bc2100001080d80800313109fa081c005a72001040ecca800540c08b0000608032f900232c800a080116302055080de081809b0000b480123143d0004a0630dc01240805387000b94802486f39400cc0800d5500665480780800b3f3eeb3c819a0436d001a208badff00005480fc,
  0x800d010631f0801c0a7628005a0a25acf00000c810e268ae8023008009f7001f888546952b74006a0817b9300010880240807a270003c0805c0803cb500d44880587fdc5800782e44d80020425408001c080481d0168f0802a080013300dadc801208009f5009b288050085c79b0001188018080413300e6988042306664003c0820d01000ba480400800665026c94801a0805c77003e088004080f89f0044d0806c0842d8b000138801207ffbc006e046e88004e080b56900110c804004236c000808005ab04a1148052770a180024080035901668080660b9c9406a8082715d000b1c809001ddfc00849c5e8c0012080049d0084d8809802e1a800181f90d8003a083a85300009c801e080134900112880e60800419043f548012080521300264880dc1e2b20000e086d7c005a03cdf0001808022310050e080540805e390004e880840803a1f0063d080060811cbd003ebc802a,
  0x847a6b0001d08042080151f000bb4800608017f327fa408054080228500e5b88016080043f003cb480680806ebd0026e48024080007f0438148048084774700014c803a0800059080010d202fb1004808007c3007140823a023454004808006550079ec80141a7e84009c12c49c00120425a800b80846a80128975758002408000e5080026b0773f1001006a1d0000802f50000225486c40170139d2c035e1055a0007e08006a30190a4801a415810036c08001bb110198800a08030850010a4801e08004fd0070f8803ea0eeb4004c0dfa7c00320952e0900001080cc530d38005208023bf06315c801202cd90000c080068308e578801e027744004a9899a80034080358d020b208018080bbb1003ab0807e0801b5910cb248062080032b0b7b308018083bf7d000080801c062778001e08001510150548030080baf1000dec806619f6e000120802bbd002124801a0807a2d000a18809c,
  0x806037007c18802422ff900052080340f007d64803204dfa80046045e3400981e5ee4001c080158323661c801808073df0047348096055f08008c0801e250e6c00808256edc401140664a4012608197800f60ab5f4003e030b20006408008f5073d88804803a48800c28f8fac0010080653f001a94836e0f72b80012191c84001208000c50a6600804808018670009b0803c080037301c77880e422dd7000d8080122b03e780800608008e902c1dc801669d578002409c300002a08000c72888f4801408004e12a0a6c81d87fb72c01b00f85ec0006122b68006c488f1000d4080a98002808000e338c1d8800e080112d029e848046b67b100008080c15b006320800a0802987005124803c4cd27403260a824870000088136a83dd4019208002a50061f8809e080062300313c8006094a3970000108022082b6db000084800e,
  0x80468b00035c802a5501c8001010000970c7818808408000834b339080680800c730caf0080c60818049000bd48028023694005a0800c610177308020080047f0080308036080345702b654808e0805f99000348800208dcb2b00005c801222f88000524e82bc0032178958001e08024cb0033bc8042080038b06e5d8803c03f8c0003c0819d8f0007b8800616c0b4001e21e38000061b9a7c0084080398300afac80d8142e140078080025f03ad0c8048c5b624008a08003df107f088004080183702f16080a8080013912e4908012a85c7c00500803f3d010354800408055b7000e6481f42bb3a401e6080060d096d90821c08052ff0026d88450038728002a038c2c001e084fbc10000e880400800a4944d7f88024080000d69b82080140801d7d0017a880300800af302b888800629506400220800fd3618c78800c276e7000600e3490003008011f506a9b0802a0900240002,
  0x801feb0011fc80060802ba5000778802e08eb0c026408016c30036fc82b208130e100045080bc0800013180088801e081091b0055dc80120801d75001fa880420801271334bac803008099e500e564800c72b6e4001808528d9000134805e080730d003210801408000ad70cb088088084646b00019880140800d8701735080100800529144b708014081c80b0001d881667bf99c001a028b08001808005e700aa68811408003d1014950808808002e70117c0810a79813c00222609b8001435bac000460801f4b000e348042282b70001408004a902a238800452c20000062b8b1c00020801885076990802808008f91bfea0805c0800eef00f5f8801e7e3fac003608021e9078740802a08004d5060874802a08017ff0cf0b880a00943c802a008008cb078318854028e078008608030ef01c48c803009ae73b0000148028268fa4005acdd688003208095390002bc802a078c70000c0808fe10014a88006,
  0x2df3403a2080083f063400801008002a51bc660800608016af17da5c803c280cec0026058510002e080002b201a8c803c080a3e1003dec8032080648d01b7a88222080b71d007b74821c0205240054080095554026c800429b20c001e0802e39000750803008001cd25afd0801808002591e1da0801a0224fc00160820b9700018080120803cb5008dcc8072080020b008478802405e0b0016a4f550c00c0080263f02aefc80107c752c0048a5bb2c000808006410178f48052081d75f0001c88050ba40e8017801a628003e08022910008fc8298080158f00b724801809678c00aa0802a9700168881b0ac956800be052a1c00320c9ba8002a1a9a04000c0513040064024bac003005b17c0042080ea6d002a60800e8d64b4002408001bb00a4e48034080004906cc3c830608000f107de98804e096dbc00a2377d4800148b5e8000ae,
  0x8001750800617016435000e080399b00213880f60800fad00df04816c01ec84019208003b9009c60801408092b9000ad8807e080e383006a7c800a0b69b800e42d0ae0029a0800a67007794802c02038400547ba024000c2b9d740006047e78003c045b50006c0813fff00374880820805c0b0063fc80320742f0003408004490bd768801472e48000180f0ef00024441128000a0800b7b0b88e4800e08006ad038f48801c0bbaa0000c081198d00049880383e3ed800960803fd3000adc80940814ebb00291c803e08008c3654398812c0801fff000730808a08209ff000284800c08011e701043c81a4462f4401fc08032a7016adc80180800ec30bcd848012cdb450001803cc00002c08019b1072fe88052080067f002544805c1938ac005231d7a80024032be0002c4113c8001c6a0a7000306bb6b000bc080183502ed988048990f980192,
  0x82c69f00022c8052080500301a3b88008255688006a0d3bcc000290925000340806703000558834a4e4b2c028605db8800a40801f1b004840803a0bc88c004e046b90002a1c002c0032080012504ed88802a092b4c00600800e2f349c348012080029504a2c0807c05878800de0371c400080800a756058f4804e0801387004a608028a897b0004e0300b4003220b550002808006ad674f4080ec08000b5080016105cd590196080298305de1c811008000a390c4cc8060080020b080040f007ec5004808002230cac4c806602330005fa5e23440006080025915bf00801608044a1000654802a0802f6f00198080240b64a800b40801393000db080022a664c003608686a10002208010080062f25b0c0800c08005292373a880120800115080020b02e5cd002608013572d84c88082080064d1ebfac801a05a08000b27318a401a408005ab04b9cc80aa08003cb135080801c080014b00df988012,
  0x80214f10fae0812007dc20009a08002770a491c801a08004a901a138800a080094912f4a4800c0c56ac005408000c501611c8032537580003c0244a800100801b550085988008080032b81a5b8800a08002814aebfc80240b0124007808023d5004974800608004cf2acd80800804ba30020e0805cd1000e948212bc79d0019607dc1c00fe0a36f5d000008810c08008690425d0823c0247b8000408079f30007b0801e0806c19000864803e080ac7f001d3880180803e2300db58800408003ad3ffd8080501b4460001840e4100028771ea0013e08016f7001b6c806c08412e70001448090a804d400320ddff8000a08008ad00621c800c1000035b3c5148006021cf0000c3c94680078065808010a2a46b400100800a13013d34800e09da9f50000088136080817d015c24802a029a1800200d323802b00b137800126d548c0002553cf0002a,
  0x84049b00046083f40898e0f0000d880304928e800c84e55e80022080008b01cf8c80122c0b2000120807b3b001be4807a2563a800100800c0b02692880ec34dd1000100813d470000f0811609472400063809f8011408039ef0228d0803a080011b01f854804a0807aa500b70880a8080055100368880720869c37000094803c96d0b400100800b99018ccc805a048378010208001df092274845c0800d3f0a1e74804e081dd37001110803808004eb00cb00802e0800191087c3c804208010390f6ea08072a4754c001a136f78006c080009509901080040801b47014a188002dd6cb4001e06e998003008496af0001d88006080468d001eec80fc87ae7400cc080085114383c800a0804ded00cca8802435dbd0009e0bf77400c020e43c0198110fb400be0800b2d13dcb88374080c64f00074082740bb4b8005a1442f4003608058d50011b88026083d37500014c80c6,
  0x12eea000220800ed121cad4809008003593257dc801e0fe2800002080080f002dd4802207ce78003c08001510153c0809208022630200ec8010082cac50007bc80260584b0004c08023a700a5d880241ec990001e4908cc00121a523000240801f8509d218809001a23800cc08001a30800233041bb1006633225c003c787764003608009d9092dc0800c080013d9916c8800e02edbc0036085658d0000e080282fd3f00204080281b0006a883f65301fc002a082e8eb0000788018136b4800a808003c75d6558801e080013d01baa4801e901c50001a080076d1b3554801e032fe000182d3670000c0802a8b001198805a29c68c019e02d8080082080121d0e985c81b208012cd003100803c080565d001c288060080004f08005d108fb29000a0801e0b0007748002080007108001eb052b710082154e9c000c037b24004208028750055b080ec01e358003a3d23fc0152,
  0x8012df00100480ee075d0800364bcc3c014c08138110022e482c2081aaf1000870800c0338b8003008000650397388008165d18000c0801eef005870802a080050b0800577002ce5025e187d8000e80220b001e23d7f6c01860620600078021410002e0800a6710dd0c803c73e5f4000608001eb0219f0805a51ba84001408002f904b9f4801c07c94400020b0c7930000088030080a6f1001a48803406915000140805ea50157288046080123700996c8032080023924bd988082483bc40042020670004405ebe800040806cb3000c008024080028d00feb8801e0a2633100000c835c0802f75002c5483c0c14f2c002808084610057b4805624c128001ea298bc00220682f8001a08065ff0205b480a003845400385dcd3400668b13f8001c0809e53000d20800e08005510da9b4800a1086900032080e29d000554801e080534b0002b08078,
  0x13ff30005e08245890006fc81f408506c0166080006708000b34815c1004a0800407005e3c802848ee2c001808014a109957c805403423c00020800427019d008012874f6c00281f1424004408078bf00f6a4802811691c0062115ab00100080bf8d0004508224080134302fd58818408006a30c5b20800e092fd1500001c801008009f542d074808c0813ccd0002e482740d335c000682c3680050081b27d0001488018157dd800460804e0b000d1480b0080094359ddac8028081909f00057c802408a53290000b4800810647400248ba7140058077c640032080004708005810ae6f900a8028ca802be1380dc000608073df00044080220804aed0008c4808a080050b024978800808047e1000958811407be50005e080040924e0f4808c0803d9d01ea0c80040800e2f3f1f2c802a145800002c304ad8003460fcc000722cf304009608ddb79000030809c080023b0108d88032,
  0x800959068f1c8002b36e88001608002dd0710dc803e019fd0003608413590000a48048377a1c0028914cf40012082fc4b000a8080d40449a8016c8ad200008c0806c73001c58813602b92c00060802f81005cd0800e0800ad921e2648010080bcd1000f3c80120804c2d01fa1083d402b85800e203f32400060b00b8001e5ba43c008a24535800540800f6b0083a0804e080130702a15c80840800293329bd48134080060d01b134809a40266000141d9338004015976800a2080a5850034bc801e0800b890180d8803e1c2a34004e1230e00028b89e300008080064900a340800c061eb8004e0800a9fc85b94807e02d59000d00800be1064b30816a08099c700a42c80a6080056503381082d0080d5ef006db080fc18f018005c0800acf00160080362e2b840048322094003a080096b01497080f20fdb4c003438d4bc010a,
  0x114900000e02738c0018d19ecc00ba080238f06afc0801c0800f4d0010f880740801307000fe08004080f001002da880d40804d0f00aab080c408017090b5d8882c408460330000608014027368003c08000df080067f0136c10024032128004c0806d7b0005a080660801aad00471c80620805beb00217082a008002e30b5e1081680885ba300004082320b907c000e080094303424080240830f0d000158800408053ef00f210800c0808c5300c198800c1704c00084081ca800a809f802f00001880389e5ec801e4067fb001a40bcc58002008006d36da82880047a7d20000e2ade040082080006708000f1034e010012080005308d32480260a9d90002a08000bf080010136d36500d6080016f0a6c508092080857b0009c4800c0800fad00ea44852e08034f1045698801008003c7080051b00a819009e37d3d400466586b000120800b650358a4802602572000189dc8b0000a486984005c07ce740004,
  0x24156c024e08000133e350080460803f6501e744851680c958000c0bd2d000063bcf7c001808008e102765480141dc20400cc12fd640022048cf000ced268cc002e44b6380008191c6800280ae3d80078218f88006008017b30a79588002080694900229c805a08000c7080076d01ecd100120800f7f45af1c802e12c810003608027ef002b8c80380803aa500421c81ea422400001890b7f000140ab398003c08059d102e250802e08010f30f257480120800c0b02fd9080ce0801d7b06d5ac839c7607d402e6080003b202950815208217bb000404803a080924700e53880480806c55000c188006080c655002b1480060804531035a308006080033d006324802009abfcf00001c80460821ca10000a880440803b5f068e7080460800ae525d514807808343c00440805c4d0018ac80100a04d8500000c801808092d50025d480360800713026a308098be3d0000100801bef05cb2080f0,
  0x80006d129b40801208005bf01ad54801a077188000c413c50006408001d3011058803c08002ab02a5d0800c13fcf800480822d8003201c1cc0060dd58ec000a4a3850001208018ad00294c8006042780001a27dd3c00220800f7f0202688024298740005a037f1401080808ef70002348176204470005a086e09f0000ac80666a261000d208024a100080c814202fc580278081a6ab0005d88010080013d044b38807220430c03d402f44400e401fd5400580800e71002814801e3310f8002a08005fb7995cc802a0800071080027701fd71001a080c85300051480120803d37028c1880540803e33014510806408037f1005ad8800c2b2f30006008086390002d08002089a7c002e06c4b000384c03000006025b5c003a080067975bb80802c080affd00096880a005581800b60800167029e0480786eea8400c403b2a400b4,
  0x80f6dd004f5080060800bc3017b7480120cc720006e0800115080031d041165000a0801da501d490800e080392500e71c802e2f09580032157544006a08081b3000240807e08000b534d76c802a0527d00084080d37500379880300805e9f005a188024080178d000e4080480802333004830806639defc0048b7a2840350080166d03e05c803008000a708001cd14071d010e1ecb48010e080095f02b084801c14eb5400380249ec000a0257a00024474bb80054081497d000570804e08002cf0077ac801e019e18006601c6bc008a08007f7006a08800205606c00060800c61036d5880be08192af00021c802c8e823c000a0b5d4000180d2510002a2d16bc0116080c665000970834e041ffc0018084c3930003ec80a60802965005e68820c080158f016be08282080134f001cfc80487c6cac00280800f4f0219cc803e0800be1007d80804601ce8400244780740036,
  0x94362100000c8008080058f003c64801c0804d5100816c80aa0802cef000ca081ec04eae80012472234000a078d50000c083a0df0000788020080758b0008a880a24f7204008835cab400360800cbb086988800608071590006cc80306745ec01820801237000d28805a0800a49004444808a080074f09a700808210a76c000808001330800265015a55001c08003fb18cb34802402ef74003008970af00002480140733b4000a0816bb90001508030080028701e2d08018084673b0000c0807e02a1d400363a0788004408008590459108150029a1004c80800577095360807008005c9c8de408042213414002c18026c00040827109000f84802a0800407003f4880660800b2306864c803c1536cc006605f5080018019f68007e1b57e400e6080131905ed0082100802cad01e160800c0821233000d5880041c0740003e492f8c000408001f35ea12480383f2744005e,
  0x8001370251e48040080051111e47c800208008f904745880d2080b0410004b4800a0ef580000608000ad08001cf235d35005407c40400128e8378004426732000dc0800b1b040998803603f774018c080004747f25c8116234c5800ae08028490a473480de089ab9700002080b801e510019a0b6c8c01361018b0002a080556300c594809837f9940030080083f2ea8c4809608017b327ad80800408017ff0f4cc88024080064700c3f080120806971003774801a080467f000478801c1a7f60030e08001cf03317c80dc080405d05ad2c82c60248c000540800a630017c8800c0804d2702878080040da0880006080011b080017b118e25000837ab940040cf9744008a084cb3100007880120801fb5000984802008005a7b23f04802a0ee6d0000a0805fd5000ccc803037512c00780800a61082f1482f608003770bbfc0821608145bd0001fc801e0829e13000448816608028db00920480140800b990094ac8034,
  0x80060d35c6c4810e08002f9368e08830e08005090c568c800601eaf000dc9616f80296080008b321434803c080398b0071a4804224c550009608017b90020a4808208000b55d58808128490550007c08010210ce268803c188c4000fc080d1810009d880901dc2c8000e080052726900c800c0804d6500247c8072080037300d730802408058c7003d1880361f144c0076087f0d9000030800c080323505d64880ba08001cd00bf04800c0814ac100018c80804c81dc005a08000bf080051b03c2a9003008003a908004b100fe49007e025054008808008050d95e4810408003e5006dc4828c08011150243cc83980803cd1008e5480c008050290083d4804008f3c61000054806e1cf90000520800313199f74800231f598001c080005978726080300800e350068408002080294700c6d48040162ce40018099294007e07d2b00030080006704e27080240831625000048803e08000a3080044f01a23500900876ad7000044803602842000d2,
  0x1a3580096080c3ad00257482a621cb40011a081862500009c80020807b01000308804e0756f4003a0800199017ef88032080207d00427c803a3d6fe0000e080290507057480100800a9f04f4dc800c08022630035ac802004307c0012080275f00d958802a084081d00038c8024080f30b000fa4802a0800d030cd25880365e1a940012418348000c08002a50300b0804c0800eb9414ee8803208107650024a4800a08004cd0cef408080080a387000340801ed6d52400660800e750189e880360d98c4004202456800a80805a0d003f588298036d98030c080b9dd000bd081280f1760001648c36c009e19d96800060a5a04000a1306380038080161500ec1881c00cdbd800c02d6f18003009892e300001880360876b13000114802a08002bd43c8d88056050cbc001801a17c00101572b400027154c8001e080035f00d09c802a49029800b2,
  0x803edb0084a881e0081268f00052882f0022d6800e8750a68000608001f71af07c805008881cf000104805208111fd0018488002080029314c9fc801e24ddc800cc117310000c08001150212c8802203819c004e08013c306ead88026a5592400160800065077ee0801e75e64c001a0803841017290807e11098c0058258d740006080020901ebe880a4080b5af0002f080c00800829133930832808b9e2d000060802a080a93700192c848c0803e0f03aac48138080bd9b000bf48014080467b0003ac801c0800d0f00557480421ac820001a0805f5700f7e4800c0346f4001c08006c5110814800c08003fb6da034803e0800649374a68806c17fdb00010080135726c1f0801a3a138c00a804744400600804393024944800c433b2c0048080017b01fe7480840803091037ff4802e03ed00005c0bfc18004808039dd0004b8806a08034ff002f94805008003cb1ddb0c818a025830033c,
  0x5d30c005c0800445010b04801c1beb74004e08004270233e8800e2844140030dd52bc001608030fd00f8d0803c08055b7014178801205d7d4009e080079f1f4c0880126fea04007209c687d000010802a080768b000634806008004b1179b84807208038530117e880540801ec1000e50803612f514006c08032c902400480400805dd7002f4c800e0800371013b1080220814111000d14804203bef801b2080016f0327d48688132a5c0108080276b014cf480680818653000e3c809c080008308004e1044fa5000c3f715400580804a6b038d0c80144c75c4001008e2f5d00005480120c1428006208b04c003403fa2c001a0801cc9002038800c9dc330000a27d5e4005025d74400180687ec003c08093b50001b480360848ce30001888010080e5070017288018036be8005608091f10007fc800608006f125b02080ea56e754001008009ad00198c80625b76080160,
  0x8007cf021f54816a1000011968638812a60adf401a4a5e514016a08036530259b88340160cf80030080993100223880020802b8d00097c80dc089b9710000fc801e081a5a50003908008a2cb0000305e6ba0001808e714b000010800c080187f002948801c080128f03702080382cae90004c08001f3080020b00b59901224b34c4013203179000300800f2900c130803408670bd000078811c027df000100800fe90856b08180080049303c450813e08097490003cc807e080002908000fb1580e90006080271900195c818e0e9050011882d58001a008046c70032c08052083363100012c8062080091d028ad8807808008bd0044a8800a77d1ec003208005fb004570800a09d78bd00000c806e08016bd005180804c08020e3003a388038b0b5f8011a08010c9003ecc808e01b1c800500c28b8005ac5954c00ee080d957000138811a181eb40038081ce9700196480b885c11c043e8949780192,
  0x161b8c00da043a6000640808c9f000d3880383dfbc800365bcd84000c6d73b4006a0800a21004290803008c05630000308090080d91b005c10805c394c28002e200000745d0bc80c208042530308f88036082554d000f94801e62e8b0002204083c003008021350dacdc80ae05eef00186080221b002afc831208007b502e0e083c01a45a0003001adc00038d8b69000a8312c8000280800dc70170d0803e07211c0030080b795004bd480060848cd9000448801e3c155c000c6bf06c001c7e2d24000212e288002a0802b330570f4809608002a5080035900875900100800ddb0342a880320800da30fd07c8036080377f0266c880122632ac00300e6f5c000a0857e99000270802cc169b8000604eaf400040b3ab400020805b3d002740801c0800ef901195880023b0ffc00420804bdf00118080580804c6702aff0801a034a7400b8,
  0x83298900063c8030080064101c1048026080020b011f80800c0802a55024ae88012080b66300085c8036a9c91803300803ee7005e8880b201db2c04dc082ad8b00055c80460802479005a908012080422300065480260801db303ca608018c7e7100034300af8000852f2b800c408009fd001650801a084ae4b0000f48076d46fd0005a08051df00066c803c0800095025974806c75e874001e0801a2f035250803c080004740d058806c080083f2e3f8080320e048c003c6fe8f40048080008905e8bc80ac0824d91000174802608077ef006c7080520800d4f023d6c80965174a00044081005d0002a880289eea58001e0842271000294802ca14f340078098cf8500001c81140800af308292485d05437040142408288000c08202c300036080120807385010a7c804a084492f0000588004080a3310013e08054039d0800126bf4540012082a2d70001b0807229ff1c008c7f53c40070,
  0x2eb5c030008000bf0612f4844a080411500190080300800761149c60801008000c50800107017581009008e1a000541c0a28010ab3b70c00360800b6f00edc8801e3baa94001e0803c3500d9c0804628f2b4003807d15c00225be48000481a98500014037a98001e5b3f64000408004490800685004fd5002a02cd30002a0209ac001e08000c70dbde080d80806f7d0014d0802a03ae6c00020800943170fa8801c7058a0000c081e8dd0002b8804e080ef9300038480485e51bc03c2080df5b0030b8829a34bdf4001801da5c001c03060c008a08260cb000168802a08024170050c4801a08018c70c86608034080009708000c71f46b900c0080010d080065500da590042089f24d000024802a37a46000860800ed1001d8c8028080341900077480444d92540048080c86b0015dc8088d07e7400844ca45400920801237000df0804619c02c003c080082901a5748060,
  0x4226c002e12d8a800a8041cb8000608002ab4170fc80e00804955002bc4819008007bb3619bc801422639c004801dd14003607df98004208003d1011bdc8018086e42500010c801606e118005a080152b0bff7c80200543c4014208003fd009480813208006490060548078991ac4008a55b9d8000e0c3e6bf000004803c080250100ed04800a080049d011d308008080095f00c3a0804e0800de701fb74850a45931000841376a800120809bb10009d480a008049370006848090080b43d00947480d80c92640038080469d000b84805a03c8f000223e799c003e0750d0002a0534c400240b018c0040766ee4000c1cbc0c001209060f7000018803c93d2c0001e40b81c0006081b8cb0008b88050057838000a0800d3f01f4c480ae9a0de80042080016109abe4803e220ad8001c080c4b700579080061f031400c8,
  0x800527014fd080240802ea5006c48800224c8bc0024a00f6c001805ff5400060800257007240807e57e35402cac9137001747f36b80058080010f255f48800e0808617000304803405b9d400240800b9b008b74800c070ac4001e0800abd0140e8801e080048b0624cc829a0804eb30004f8802c080029500d150800c0acba1700000880420800aa90028dc801608000c715bc588060080046904bc78800e0ff6d4008e1c3e9000500814bb70000b080402a3b70001aa55df4003a08064f9001db8804808042f100451880920800c074a702c817e4d6988003c080016712bd00802008021f500c040809c697378014a028a140202399e1000087901600078080026b5d9910804808043eb0016a0802209c43cb00000c806e080044f363140802e0800043080042d0a160500a83c37a40006daf028009633101402be0800493003de0800808003f1003b908016080472f01f9148008,
  0x803995024898819c080279d04efc0800c0800ab56f4638800808004a307b548801208cfc5900001c802808094b50051fc801a081a11f0021108064080162502d948804e02dbc400da1754f8015408007001d608013870b0dec822804465c007e080c7f9001f28801e0801e2f00436480041079c4003c0cc3cc007a0a3fc8300000880060800a7f0194ec8004bb53fc0018a2cedc00666e8818004ad0fccc0046080061f08007c9003439007e5dc30c001e1013a000200590e000a208100150021f481bc08005112b5cbc837008013930688ec800c0800161195e4c8018080194900299480a8a6d82c00060802e3701d2208006080374500fc0c80382cfbb400400ea99c00d20800043c47d0080ae081d0030002dc802a08027d1067e3080180626a000cc020c58002008c49d500002880160803feb01329c80740846f750000448010080052f0081cc80140be682100000480220e5698018c,
  0x80234500fc188018080325d00a8d880cc080059f0027f08002080bff300016480100b97e400300559a4002a0800223adb8a8803e0826c0b000e3c805a08005ad0c9a8880280885d800080800ad90473d880189647a8004608009d9011e14801808003132047bc80665572b0000808001bb08003b3009bc1000c1301c800407cb4f801027f671c005c0304ac007c081085f0043d480a43c17ec037c08599690001d4825e08006177f0878801e08020ab001824801e080013708005d101c2010048ceb9b0003e3dbcbc008a0895600034082fc7d00055882d008e6f800320800f95002bf4806008142430005b4804601a1a8000202e7bc000c080048112e03c805a08002f5006268800a078fe4003008286a5000144800208001070e4fa0800608087c7006004808a0aa54000ca08008330083f48068080037106a0dc804e0217c0011808000d308003370a803100143fec18028008033d307c8d88038,
  0x4c38800360803b7100050c8028081ac1d00216c809008002693b6ae4807e0292e000060800119465a14803208000c51e57d0800a0800e1705cc4c8026028ab00034081e751000438802c0801181002b90800a080009508000b30e4aed00264df51000580800013080001d82bcc100509db7a0003404579800122fc22c001e0811213000168800c08000ef080013d1ac94100300811a230001e08018080058f00a530804e2811540084080b4e500131480120ccdc8002a070d1c0024080095f03ab9c806c022af4000c0d8d74000c1e251400d208002651b86a080121f7e4400140803f3b015cd4800442819c0060241cec003e08004c100391081021174340694080207d0068dc82ba08009c7003e90803a43722c002c0800685d0b91c80300800287dd03a4801208063c50087a080280791d0003c0839f13000078800248080c001617b158001a0ee62400480800c110102948016,
  0x801d870018cc824205d188055e151e640010183774008c0d9ef4000c1949e4001608010c92721c08038080296f0009b08036080cde7004244800a08001c105265080180293a0007e054b04000808149990023cc801c080d5130051548072086aa870000d880904bc588000e0d6bc400102953d400360804bf700b1f0806e08facbd00001c8012034fd00018080001f26db0080040800c410949c8809608057c500414c80d413575401a4080fceb00035c83ca0808785000528808408001cf06abc0821808009ad021cb080e808004b10279c080b6086bc4004c03bab40002a97d88000a52e8c4003c080110b012f0c800c0e5c8c001a0800f6b003560803608001a5008ce4802a08002ab0132a08040b09160007424d418000a0800b2d2196cc808a084e295000030802643dec400f40808285001cbc808c08183b300187c82d0be696c012c0c58fc038a,
  0xb3015800420cd0e4003c0800653004544801665cbb0003e0800257015d0c80ca08008ad40ba20842809e7ba30000108108190e80003408012b90020b88038175d680034080010128914080620806e2901258481e007d99c01ba0649c8002a0800c2f347334801818e6ac00506cac0c0024080d53100036480120777f8003008087bb012ea880160806b5f02040c802a08004d508004fd00b629000636ef34007808000e508f304831e080001f080009d140d6103a20800f430192848038080031d08004a900480500180798f40004034fa4000201ecb0002408022e50a4e488028b237e80044080399b004870801e0806dcd001d3c815a986220002c04e448000a0804603008f7c800c080022d08019c8008082fdc100014c801606072000080800f7f017a1080c4083ed110000d8806207b5cc001c4977e4003e1ca450007e08054fd03074c8048080025f0800455009cf5007208051a300542080b2,
  0x80175d00e1008032054b14005808d1f9b000054802c6b11340012080058107f0d080de28a13401200e09fc017e08046c7005a1880560867dab0000ec802a08005bf0987388070083f9c70000d880620800f29518254802201e270002c02bf180064080020b07c1d080ce08f1dc001208002ab00af7080100f96300018080002b7688a080b047b10000340804903039dc88072437ba400720808b91001e9081f404d138000c84373000300802f51000a90800c0813045000d4880520a69bc000c7819a4017608128dd0009d084d8082190b000900801408038d5012ab880040800e1d05f67080aa08ce28500005c800a0d2288000808004eb007058800a0801c13086ed4806e01aba800280800b6f00bec8802a122d6c00200803a630018dc801c333e94006e0809f3b004bb0801c0800a6f001d88803e080f4a900014c80060839b770000b08004083f48b00004880420854c0500009c8086,
  0x5a6c00008080e8bd000d70805e08165e500186c800e0f155800247a249000182f9f20001608007730f9d44805008000e9034e0480360b4b347000008800648826c002808003b300864c805c25019c009608028df007c288030080023b0593f880541eb560005a121d5c0328167e440050057ab4005808b59c000ea33150003008002a100e1b0802a0870c9f00004c805a08009e31279b880242a10c0008249aebc012208747670000288118080002f04e13880080851ecf000268806658b77c00542d49e4000a1a58f000d808005b3671880804a0c817402260dab200050080010d04340080302e316000340800c07150f78802c08144770000e0802208037f30072e48012040f38002610d00c00600801d63004234815a080050b017958800c080db8500042080b04bcec000ac1bded8026c02e9f000dc081e41b0019c8812c,
  0x47f9400067e4a70001808bbd83000060802c1c6778010008030a9002928802408003f10162c0837a08c27d9000044820e0c61b001ee0804d27002c5c801e08050830005f8800462e650004a0809c9d006e5c801c0398640036a2f978003001cc98003808003cb010468806401d940000c0800c2f0822a8805c0800b110033108028037b600008082d2e100005080480801af3034e80800608974570000948072080a10f00643080760805917002ae48062080259f05b9608028355bf0005a0713c4000208d2dc900002880ae08074b700038c804208000ad077b2880c60803c97005c5480160845c350003c08026147c040004080036d22865480120deeb800e44a70000072264edc01920797b805b8080082900913880182ec42800921a089400a60807ed300112880720805fbd00c414800208005d5111700802a082706d0000c480761000035080009504ac410012080187700299480ae,
  0x80040910533c80120800aa90017a0800c080013708002e3012bb9001408000c108006110288e10010080229f0030c081020805387001adc810e717660007a0822e5b001144825c107184005a08000ad04eb4080440b65fd1000008802a181024007c3c35dc0024080089f033ad480e008033730013ac815021a42c018c086636b00008c81ec081a35d0000ac8010080b1dd00228c8006080496d000798801405dc80000a08038330019a48008096b3c00420ea5f8003608005650097b48028080a18d000894802008002093756d480100a215c009619c350000c081ae8d000408811a0800b1b0fc1a4808a377cd0011002dd3002081000003900000c102082ccbf000174804408005f3080071f0038a501d80809ac3001674801208009e3027f60802a0827a55000e9480562681e000ba05a16c006a08004810383888122080059500b66c80ee0cfca8000c4b6720004408042d3000b4880180800d2b004298809c1e17f0000a,
  0x3a6a28003637f83c0048080010106219c803208006f101560880ac048d80006008000d30426c0800630ee8c001a0800709002a80800ccc4f58001208003b30315c480360729f800040800dab02d1b0806008001510646b0802c0800305021cb8802e0827ebd00027c804207f0080014081859500037080043a37580038080026b01e4d880b20800551070254800c080327b0033548050080031302a29c80d60825b47000270804e01ac640096080c8e7002958801a0cb68f90000048084080273701048c8076552d8000020821d550004c481360800a9f002df080800a1595f00001082ac080011508005c901a199018c0808321002ce0800608104bf00291480880c6174007a08024190cea10807e080ac15000184800a0800f0d0d4e808054080013302b6988066080044f0bf67c802608105cd00074082922826fc0054080215b00aa3480780803a6d015bf480120742e000f808007f700db10801615063c008008038ff0025948040,
  0x8b9095000014804008000e902a78c8062080028358f37080a01f8e1000601ed29000d497d8a8000a03afd4006e080184305147880340800fd300e6d080c81c9ae005d0080065500910080ae08014750e4e9c81c808013ff00f514804e2891380016080101f00378c8044085623300028c80180f2884002e080624b003468802a081333d00021c800c06a2cc001e2fbad0001e08025ab003c9c802a08001b78b1700800608023450189848002c8b39000280233a000300800281008ac0806c2634180042124b9c0008082b9b50003a4803a081248b0005a0802603e824008802c6ac002402a15c002a080144d01b798800608012c1044184803c1875fc000e0802cef005e588028080264b00cd688042081888d00015c806601a7480140081a14700020883540815ccd000100810e080062300633483000800f2505aa3c808e08923050000a8802a07a9dc001208003df0077d0800c,
  0x7d59f40508aa5e5400200800d8b003224800a08000b51076d0800e1a339c0024085e7e700002c800608000b308000c704862100ac08f3029000018801a08002b34a48448054080083301ef94801e080044f0118908058080011b0e880080140804e530084f88016080215f000d8c807453c38c00fc0801a4d00150480041a3bbc004a0506f00078081164500184080d6304d94006c0b7e94001ecdb180000c40c848008408029690440a080ec080ad5d002dc8807814a75801560522dc020a09a8b8047a08005ab09b17c80160800757003b28802a9d6b84000e09df85100000880100800d8700202880600e7d3800020801a05003c7c800a08017c9023970804e0808be1001eb48018b6016c001e5d8fe80018080696b006fa880661a016c000c78e274007e08012d10612a880de091b16b00003c807805355c002607f840000a0804b25005124800c71352c0050,
  0x75f0c008042539c005208021c7009c30804808030fb011fa0809e097b340028080f377005574806008087dd0002ac800e08003ad046a18800a0804d8d00144c8038080681700cb2c8022080430f000390800c82c578003c0800067080065b043861004211637c01d684161000040800f4f0266e88050065228000408003470800425006e41001a08016eb002cd4801e1ffe700004143c88009208041f300046c81c808001af0b32cc840e081f5550003288132080babf000274812c080314b0850e4804001db44001a48066800360800a615fd1dc80100251dc00440800af30152bc800a08002330d40a0802473d028002a023514003002ad2c004208616000ea352c1400502ae69c00cc08096d10001e480706c3fb4006c501aec0008080038f014014801c080328d008a3c8096080cdfd008418804208019b51465d4807e69fac80054080006108000fbd43e81029407f8d80032,
  0x800bdd05aec48026081918d000a60800409dd880062081675d0002e48016080269f03f288807a08000bf0b8c6c807808002a54031b4816c08003c7cb35ec80060674a0006052e360007808000e92395b080080803085015320804008000b581d86080d4082934d0000588018080312100998880284c2c480054080269b0382508032daad94034608001510100e0803297a23400ea07d6780046080013913be3480360387f0001801fd40005a0c27240104c55a2c004209a90002b2c519dc00ca86e54800200204c8002e080042db170a4801a08015d70083388022080007f08000c5b41405001a048c400042080031d00bb1c807c16fd7c001eabdf68005a08054b3000bc4806e06044801120f710403720836d9d0000f0829c0801feb00b7b88034080008316323080260814a47000cc4800609d0780028080479903c9188036c702fc0038080554f002ac4801c,
  0x145a9800124832e40066080033581f188801c0800059110c1080660802da10737dc8006080013d019518805408002a1024e70809e080665b003ee480b8080005933a0bc81ac680804000608078fb000760800a0816ef5000414801a0809c7f005798800627fc2c000c0800265017204805208003d70297308024080832d0125e8817408034370470a0822e08023f304437c826003796c02c21a22c000060800b51003a5c800808002dd00acac80480801241022c7c803002d6440010080083f10401c801208014d50184b0803201e74c004608086210003008008945c50001662f9c40024080007f080010706f56500740804adb0038ec804e080978700ca48806008176f3000098834e0208240094080686300630c8008810c04001c09e2bc0086072b6000ac0800209159678805403c060030e080a2a90030ac831008000892614ec80140805f9500370c8004a5f66c001e08042970033a8802a026ebc003c,
  0x804043020bd4800808000c7085e14801804472c00101e0ad4005608002810192b080601f9a50003409090c100001880ec08b3f0001808032ad033880800a03138c019a08020fb021b98819208303bf0005fc80cc7d8a54000a08107530002288054080075103d4408006284a840020080018508001a503652500820555f0003e086cd6700007c824c080047f09158c80480de994001e080002f08000a748a2d100b40822b8013e29b3b400900802077007a9c801c0803d1905e1c480260801319001dd8800401f8000006080008999dbe4801804b9b400360d46b8000c105cc0001e080c88d000ec4800c04712400300801a690014dc80720841d37000108806008001750800623018859015832aab80058080062f36a2d885c00b3d6800460c6e640026080a3a90019d0801c08319db0003488014c2e750005e02f9dc0038707d44001608000e96c10988038081b6dd0006388018,
  0x811563001084836408001fd047acc813a08001af0908908058080432703b5e080204bdae0000a080020b08002ab00a8b5007213ff98001a0810aa500290c801e08006d30028b8804c081bdf70001e0803008003d130f000807e0811e4b0038ac803822897c002208003ad29b4d0805402905800fe081316f003a9482e20803ebd01d308829408125d700014081b00819c81000ee080a80d2230002208564c1000084805a080064702b3c8801a46c88c00647c068c002c099c2c00300858c1f0002ec800a245670000c07de080060080037351010880ae08002b3006ef4802c08824400289369cc00180800c7322d964804836da64000818800c0034080b7550016d480d80d866c003602e920007207bfb4027008000971ae7348020080014b08f1a4800408a8de1000054800e22089800105fb368003202476c0016712fc8044408003050363c0808008192890001408082,
  0x80038f0795088016082604700065480aec8c3d000140800fa74d39688004c9b340000608000a708003130befbd004e0801f99006408803208012df0ccebc8012080189d092db08030067870005460ea98010001b31801100a485800040807d39000ba0803818173000183c19c0002808007b5b380508018080722500054081320a8393700000c840406f40400240c5b4e9000004801601d6a0003c0800f6706ed48814c024cb000060807f15008d9480040a96d4001e07de80003208002bd080079f0053b5001c04833c003e2f9bd800060871d910001948024310ba4014e52add8015808221330011c88034040da0011c080c49900014880643a72e000840800f070225d880260967e1f00001c800a0caae80084080eab900087081ee081190b0004dc811e05197800080777c800285a97980098080cad9002e18801e08001f325295c801808015bb022b4c80a8,
  0x80006d06ecd0800e081534d000d548042080076102b9308054ab296800d2317764001008019c7005a3c801e041208002c167350000a080005910646480301f569c002408016af165ec48068080023b02201c80420800dd5003be081c8080018575dbb08090521210004808004633a796081900576c001560593dc010404d35c020a01dc3801a80b8008002c073cf0001627659400bc080834d005254801c0d3644001408002ddc5bda4808208027af000d98806c08403bd000210806e925b3400421408100040100001d0d16d08006c2079c0030080195b1b5afc80b608003a90bf558803609e56c00400801093018654803210d5a800700819d170001988062080098901990c802808054f702c3dc80020808e6900175080787a7f80003c08424d3000298804e16856c0244044a6c0512029a4000a00d1880002c5e2d180018,
  0x80c02f009be4805202391000486f5be000203484a000045c1528000c0800191035e80802a996b34003008087170003fc802a08013bb004cf880260889dc005a06f658001608023e300cdbc802a08003c73ca4e8809c080002f08000c1055141006e080013304ad1c824445f7a4012008760270000548108081ba510002648008080b80f00024480183c0a6c009408013070071c4846808001d3019d34802608445df000038801e0805fd5003ba480181f699c00240213c4002402c00c0012080316700da78802808001c12ea2c880080800a9714fbb8801211f86c002e08382af0002888072081001b0039fc8020080d2b3000244805401b94c00a008003e51a92a481200815f2300011481d609931000c42acbb8003e1406540082080e27500034880e4080e60900264083b691c13c007c08085eb00414c800c01c3ec001a0800cf7001130800a08000e9739fec805c041e0c003a,
  0x80008b080016f01de81001a1595840028032f34000e01fa20000c080108700def8800a0815623001cd4803c04c19400a40cd43a30000048018080059f1efee4807e3d6f480072361e7c014204b960023c08036ad04cc58812a043d64015e08005d50800617004859000a08021c701feb480f85baddc001e0800935035168804805070800ea080004f08000c75876bd00f61ece18005e2ba01c00128c5c68002a0800161080042700ae85005a080628300036080ae7505ac000e0800c89040c28801c0800013127d7080aa086bcf3000154801c08005fb23e5fc80740f7b1c00460f9cf0002c08068ff012628827017e9a8002e08013eb00b2bc804a0483380034080521f0013208024080a1110001688110080037700b90880ac080031d31a3a0825e34470c02600801981000fec805e0801337007998800c16c9b00008081ffab000d00809c08000df0224d88006080020b014f2480248d73540030,
  0x801aff00323c8036080049d008d50804c0d76b8006808000ad23c6a8803a0801ab91c0b0c803e5aa0a80012080ddc500276480660635a8002e080004f080023307d5150044085cd7f0000f4802ab31d70007808277c3000a0084320817a13000224813e0888a000666cebb40244080025f00b2a480ae08005090079b0801408022f700e36880040800595004440805ad133ac000c03ed24000e0801fe70044f8800a63dc8c000e0803f410272488012083cc0700026c80b8080010d01d64c8012080298701cd70805c0807ea7000da8801c080327b015480805a081f4210000848002080037109b5d8801c08006cd004e3080f008000296ec730801a3fc554017e0800359611e80845e0802e5b005f44809a03c9f002220802969001c8c80d211f658002c0800fd9081350800a0803ae100b8d4805c11d29c0028080545500eea4801e0805507001e48805008003b3017af88012080505300822480ba0839997000040808808003a1008c108018,
  0x4bcaf8006c08011c30483c0807a0800653b5043c801c0ec49c01504e1224058a08b33b300002080468a3c24004429811400940811f59002a9c8020085cba3000064800c08000b308000f1072c4d001c08000bf9de75c806ea1b8c800ae0614b4007208052c3003668800c080016108002d701e461000a01e0b4000208021e901a8588010080da15005ce8805c081085f0005508048a4c1a0001c080017b080017f00ceb900261a83340004960dec003008000c1050604806c106f14002a0720d800260830b40010080015d08004a301038d018c03530406a84149b400124c66b000140db7a800760ef7cc0002080fca70016d8801e080156502dcc4804e080f2090004608018093a700018080010d030b008082120c9c00020800a8b06b3c8800c4991600006810964000a22fbc000140a91d8005224ce94000e79fe08000408002872cc850807a,
  0x22d6000012d9399c00222fe8480030080f2bf000198810e0241ec0006080010dae471080060800359079bcc801837316400600990de100000c80143031b400100800f6b0214bc807a080c065001ee8806a0800ab51710cc805477d2ac000205b8b8009c33de2001380f1c300076080013305c79c81fe3022f801220879ae10000dc83d8242404000a080d013000e4080360d820400240801eef00d3bc806e08003730d00d08054080071f029378801e01a42c00640802be70038348060087489d0001148032dd93600010080110b008340800c0831d23000048800857ad78000432367000bcc2c28800e408000491391b0807008002ef006b708084d61b38009e1ff904003c0808c3900163c802a080011502626080d048b04000b631c2dc0040081321f002f648002180000553efd0807c100003bbb9578801e061adc00360800089080011b0342f1000c,
  0x800a21003c60801a08528c001c080224b0021b480ba0808a0b0006c08024080032b5bd9e880120801e011b59dc80f0d58f1c00980800c110a1914804816cf3c03fc080a9d90001dc81d8095b22b00000c801208027b3030468803e081a1c500029c804cc6e2ec000e0801543000b38811808005a7002ce8805a080cc19002a84803033e6340048047c9400061ddfa8003604af7c00360cf600003c080074f006738802a080014b01235480320cd690003608003f501eca48088085a1b700012c805a08004cf10d6a0801e0800295020184806e080175d016238803c808c700040081975f000210805408000890f451880480803a2705e4e8802c08000fb15d900803a0d99d4006c080003508001cf06a735008c08000970800161040d45002808006a1037bcc800e026d500006082865d0005b4804e05d03801c8083d543000058819e703e2c0390080026b01516c816208020c508f578801805c068000a08005b3080063d003655004a,
  0x801dc5037e30800641f42400620803ab7018f2080100801835012a8080500960fe700002080460896a7f000084800803ac7c0096065a98002e05ae340066080003d0800043075b71004808008db002160819a0849340174080037103920c803a41c190009608018fd008e8c82901dfedc004208019db000b00804c08108a7002328804808000c70b8b18801e0800c890013a48024027e7c0018241614001a0b2e1000421798e4001e080013900f710806a080475100c8dc80028cf498005210f71c00320b3ef000a608015c100e84480f202bfa0006a4818b404820809d80096832784000c080a6b5007214802806b91c007887591c0032080010f03a5a0800663174400520800955013350801e04a10c00500802fb3000a248046041268007a080856d0155fc80f60807e730040d8817a01ec74003c080031d0131d48024a81364000a,
  0x89b630001ebfdf1400520806703006f90800e06a12c000608131ed000a788028080085941d4f8802a080f7a5002d6c801e080003d08000f1213589000604edd4001e08017cb1d26e0803c080a2a900e898812859dfc8015a1ebf0400da08000d30825b080ac05656800363cfad400aa0bb358001c0801d4100bfa0801a01e7cc03c40803b890032f48074aea864002801c92c005405bd7c001211706000123aa1840020080035f65f98c80120800ec30f02c880280805f11006288802a084facf0000b4803008003fb00b9ac801a05b6a0001e0800b5d02f5f480723c7f00007c09d068001a07c00c008808047bf003e4c801a08010852295708012028e6400100813c43000f84808a080108700391882b40800a93008710813c08015b5001d88804a08092750002b48028080c9890002c4801a0800dc77e16c080ea763184007e080010104ebb081c20808ebd000ba4823e,
  0x5d2b8004a08034e105530480a208029a10406a08004080009d113bf88050d2fad80102529bac00821133d000a2320f94003608003f504f0808056080651100eb0c801e3b5ac800781ea92800ba271514005208224a50001b080b40800fa7012438859c45b8d000221431fc00744dffd4000a01d8b000060802c59000f9c805007b56c00ae01b11800100c3b28000608003f1b5b9cc80d48aa13c000c02965c00580801d4b00fccc804428777400f001a2fc002a5c5e50008e117264005004e634001808015bb02fa8c806a94d5500060024090000e13dc44003c08077c500023c81542aa644001218a7d0006c080b6ef00016880540800593d3fa70811c08003f10d3f48856a0ef66c009c080005306a144810cb7846c00320905181000010806a080d40f005c7c8024139df40062,
  0x7ec600042231e7c001412c404000a1420e0020611e36c03fa596fa0026a0800b8d0240fc803e0800d3f0596f08018b5b220001c038508000c04365000745b12d800360800f6b23aaf4801005e77c0050080083f0098bc8004080028108003290152c500ea08000c5080011502c3a10066080004f0800071084bad00081b12ac001e080031d5c420880b4068020005e100010d08c31c80080800425006f0481380801bbf000d9481901af9f4002402232c00605dd6a4007e081f33f000f0080da03199c0040085aba10002ac80625b9a7800364795cc0078033944055608002930e1000807a1cc69400166e6e20004e0829db9000e048080080035904e7dc8012080649f000d60802e08018f500cdbc80300800925001d7c801408005290800581003f95002402cd040024080164f000b44803a080dc0d0078a8804408005091830d0801c086e7b30000a880023590bc005e,
  0x47fcac0048030d8c00060800ed5006e88800221befc0070080096b4cb2048042095b20007a080009d17483c813e5a713000ba0800f7f003b0c800a2f58a800380805999003818805e17c0f4002408105cd00263480180c2d3c00a8330f9c001e0801567001758822805554801f207b1d400b417457c000232f3a800c68f8724003405967c002c0b1d3400362290a0006a08049e500659480200800151093134802a080e431000ea8810e080027726eebc838a0806727013438800a063174000e08001b1053d38801c7dd66000620801f1b000cd4801609a650008a080467900399c80c80c8c2c01a84fa79c00080800a67001874804602b02000500807a2d019b40800a01e6cc006808285bf0003bc802e08000610800107173b81008a3485f4001a08055f3013af8806a052fbc002008013f3019e3480c0080016f0bef348022,
  0x81ee1d000714805608005ab00d160806c0aa3780054080003d0bcce08060080033d00c6a081cc08000df145698806608028210202748162063318012615239400141e07ac001e04dea80006080ba4100014c80dc0801af300a134807234afa0000e10f21c007607492801e02000003866ed8c3380808717003e9880222eefcc002c78d6f4006c024fa4004810015c007ea79d98003608004c1159a8480120801d751c24d880040800e35007b90803c13a7780042100008912b8bc8120080ebab005c7c80720800ac101eb70803e256c1c014408009232cca1c8022080008908000d3034db90084080011b080017f02d061001e1a01540072021600006e080129702332c826e080038f2b8e288050080321705b928805e0814395000aec80860800eb137ba60802a5f592400400800119013a04800e6450d0000c080999500d4a8807c038b20019a02546c029407eadc0010,
  0x25a3400301b45cc001e02f7600030080193302b380800208002dd38fbe4801e0819a6f000140802a080014b1b5d4c80120803a3103d298821c0800b9b00b59081c22ac68c004e046030002408005cb061228801e597ecc00762c9a00001a9f002c008808003590065c481160804f4900b0b0804210b9ec0052988fc8002a087ca9500009c8024b939dc000c0800e7500daac801e08006f12e8948803c0800241021c00804e080159b036834802405681400121e4b48004208028d5004d7c802c8fad9c0642c156f8001c080002f2d95a08150080099b4e9840800c26c4d800860800959002f8c804c06453c002601e17800522acc5400440807ebb0002a4801e084b4550003508016080102500fce4807808011a100189c802665f4b8008808004cf04a4a8801811d46800b008075910091d8802e080075101d04c80442518640046080629f0067c88006,
  0x36acb80028080035b046b1880681031a8007c08002510b30408020080554f009b0081b00802a01001d2080b20800209008b7481983f4fa400d41a962c01e4197a54036c0800e2706093c806833eda400060800bcb24222880ae9cbad40006065180001802f2d000940812649000a088024160920000609e916300000c80080810429000bec800c08345e30005bc807608021b31053c0800822a830001208073bd00c9c48004074b14003c08038d70016d480140c60d09000004801e0801e6d02ea48801c08016eb00a2308050080006b08003d1023691003601f64c00ee081413700019881e0080266903403882c408000250b5a4080ae41028c004a0807cd5015eb0802a080198100696480125a9488003c080007f080010d06a421004808038d5027dd080360836061000284803008005db1ce62c804e6d00d800840a94e000063294dc000c1cafd40054677044007e08043390058e8808e,
  0x8027af039fbc80940800f5b0045548050080d369000214800c0801e4f04a77c807c0802b9904baec81220853c29000158812c134780003a0dfc2c006c0802a5f000924801208000b30800175133dd1028e07d0c4004e028398005a03cec4013445dc9400162946900014080094d00f208812a0800c5f022cd4807491e70c00180800a9300a2a480040989a4900000c80aa0b1fe00046080050b699c24814c7e4b440088080010104644c800837194400421a0c6800fa067e9c019408000df01c52c820e0c9c60004a08002e31d398c80d602a2a0001e6eb58400321d9540004c08019ed000918811408003e513ed808008080d59700025081cc083632500085881c80b3b38002008055e700075880120800f4f00133480360a0ddc9000008806c080038f5a0be080a0080030503372080120801475001a1c807208003d10056e880380800841a32d78800c76ecb0003a080157f0b199c8002,
  0x803ea1002cf4801e0800727030378804a05d71c004c09cc74500000c80b60806b75015e5080781eaa00007c0858907000048803208057af00a8bc80e425000c000c083de4300052480289bac0c003808025cd037294803a082ca91000150801e05e53c002a0800025080051b0e79010036c81744006208002870101b0815c08033b90039588136080358d04743c80e6060fe001240204d8006c15a2c000200800d0f00c68080de13704401bc1c978c01900809fe5001a64802408009ad00aee4803c0800ef9161d6c80240817e5b002ae480360800107020808801e08024bb01b63c8032413ee8002808018e516ccf88036080188503bfac804245ebc801161221ac007608045bb0012c0812e0800313014e8481f206fb80005205dd5c002a08004ff74c20880aa08003b300ddbc807c080025701e42c803c08074e7001254816a083042d000050800a080115f178d4c8020080aceb00c68c80d20828f03000bc88102,
  0x42cdd00108640e20028608042dd001ee4802c02f2cc004608024a1005fd0801a023fec00160800b934b6db0809004215000322b7cb4002825349400420800175010f68805c08108230004c080700802c17094c2080da08000df080035b05a7cd01360800dd32af54080c00b64c0005a99a82400da0807fcd003f8880dec7f12c00c408004090081248072080003d08003b3102811005608000fb3097c48012080480103f0a08046080807700c2dc8104080422900748480b8c4b264010a08afbaf00003880281a4948000c5195a000081b9470000c0f93f80064080085f004290800c05e1e8011448e79000e6080f7e700049480fa082c749000390802a22c284004808000e903f11483125a8a78001a7339f4005a0512000120080133701274081480800c9504b6908144080137b0042a8800e08021b300d30c802408048a10004fc802408009432f9d4c801202c6a8000a,
  0x80151f0016708006081df8100085480040800bb90d908c802a0808bbb000b28816208008a5001e54807a0803871063f10800a85c794002078467c001208001bb00ff28805aadebac002a01fff000640800f530b3d48803208092ab0016fc808808011f50703bc81da0800b8d1aaba08146082badb00007c80360a2908001e0804fdb00043c8016080e8750006c0814408003a90040f88056030154007e08295f1000190846832fcc0001008d8505000060800603069c00022bf5b0000ac1f1f4007a08050770009f88004516900002ab1a92c0018080e02d00315c80ec04225c003404d31c0030080036d01e294800829be74002829fa0c0072081685b001f9880320805c7700040c826408068ed003e9c8096080753b01c24081964e537c0054080092b05f9dc802416e5f4000c1ee55c00061ede00005688ed3c00cc02554c016c3cce94001a,
  0x80490d01d908809a080033b6067d4807e0801867033078804a02cd1400040800bc39771cc806202c128013e080d71100029c8246080254b01234080460e4da4004ebb4e08007eca9d6400e0092da4000a0800029094c38801e080dda10007a4801e7c7730005603285400465d0888003008031ed02332880140800af13b8c908030080009d08dd10803a1cce0c002409c8c8f00000c84fa082157d00008080360804c6700545c803a29df60006c0239580036083cdc00507dd1540016085ed890000308050080058f002a7081aa01ac5c000c7c4a74001602cf5800720808641000444819a02dc40000c06b968001625b63c005008026350006ec80280804b590003cc803e0826d2f00047080c4b01648027608001c1024a2c81440fd524025e5020f800484b84d80026080025701b83c800c2fdc34001e08073df001df8803c,
  0xc3dee4002a08000470af21880200d81d80012033cbc010623f1d8005608019c724179c804608007d3051630841c080004f0a6588800c0800d2d00ef008012080430f00947c8046140850002642be7c000408001b100ce3480a808accc012e209f30011208108eb00071480563c77800018b177f00010080036d4469108068508220017eda532c006c86d4bc00420809eb300cc48807e08005951a816480440802273007f3c80c00800a9f1ef6f481060ae1f8010e0802f0b013d4c80c6c4d5b0002c032c78004e081a81b00031c80300801537003d5480a009b1cc02dc080010d08001d306bafd0074041f0c002a080028700aca8801809c178001202e49c006a250920009c0801b3b009f78801a0804e7900330480460801d7d000bb881ee0988e4018c0800de7012764800ac86d6000180a2a50006e06ac6c001008012bf000ce4800e,
  0x80c8db00020080540802033006848801c080003508dae08086080376102faf4820840d754015008023a707edec807a2fd070001e0800de548ac6480243a7c84001608004e110e3c0800c9a5e880002082f17300022c80120805209002c80803c0802e0d04c858803a08009ef05d08480660c06a8000808004c704bcf88054089316f000070801809015f7000020801807cc7000660801d3500da1480cc8d9e5c00226c54d800ce95067400a6025c20001a2bada400360816505001880803c06ee180024080006d080013711684100640800d13023e38838c14b520000602672c0010080035f149a2480960b91180008426e78003c0801e0b06580083b8080001308000e986f791011628a90c000c08016e12c7644803a053e980036038eec00420800059080017b1409b90006030ccc00c60800de7002610802a0814327000a2c80440801af304a5dc801c08007612e269c8020080b4770007248058,
  0x8ce7370000248056034238005a08002f5033cd4800a080006d04aa6080360f6ad400560800419005668800c03c9d0003a080045da4f0c4803e0ccd40002e080135d002d6c81b2080048b6f800080581f7430008c0811fe300359882a62f9aec00424ad688000a0801aab00087c80540809085001044804a3fe4f800a61c610401d00800377027514803cbebe540066060808004610f5fc00300802d9d005484805c11cd5c006a02c1f001760888e1d00001c800a08005990b0010805a25cf2c002cbe43b4005e249948003e3e02fc01000801c3307e48c800808831730000a480101c554c004208000d3080050304210900080800611013738802e3764940012080008934306880e6857f54002e08079ab00ccc0804808006536623d08504080fe4b00019880e4069420003808072cb0009d080240656d8001e1a3dd400243cf71c0012,
  0x80177b006120801e120a2c019a3079700028081dd5b0016e0804229084400260838d6b000670805a0ec77400ee080274d07c38080c0081bd1b00090081320c483c00020806c91000a28804e08002f9080080f005b9d005e0801acf083dc08044224098007c0f804000b4080c4370096d8818208004e1080052700489502627b4ad000121c01f400ea10d56800800800f670c6728803c062f20001e09bebf100001480180c7b62b00000480f008001e700b9a4800a08000c50b22c08018080074f618990808c026e78001602de4c001e055410004a0800ce300cc8c800a08007cd0df84880626e6c2c01324753c001bc0674380316080040902c3ac820a02bb48002408004ffb0a540801808002230bf37080a426e95800100755e80032080238300392c802460abbc00ca082bb5900055880bc08043af000410803a0446f4002a42196800447359e000a6,
  0x58f5c00360f29e8000608078dd0014dc81b8096d0c00ea49a828001c08003c700b580866e080100300662c804079554c001e0d10b8003c053790005a6f636c000c843c0c001e0800acf002f88800617163c0030ad5fec007e080002f31e30080320406fc004c0802a6501917c80182575d4007808046d300a85480620805597000ee08010080059501c800805c08005cb005de880160800a7b0ebd94800821f9bc00160800107012d20802408005ab037e78800e15580c003c181bdc013c08014992a627c8090654024001a0813c01000508802e1158cc005644a9d0005e085a17f00006c8530080b2a90017148030874ccc00cc0b18cc002e1c50c00002080152b011aac802821516c004e0624300030d158f0008c07b658000c0801bd1071fc0801e08168c003a080c83f001a70802008001af008b108058,
  0x80236b139f50801208029e90d69d4808c08003b90c3e24805a0803e570047e081fc08951b3000018802c365f5000100800115080011b33f8d1002a0800515003cb48012a67808005033e558005408021a10088f0804608018b309c7ec80380da7f4003459fed4002c080655f000d7c805408008a500af7c801608073610014a08050080000d271000803408039ef0670f88062a79f54000c08002870b7614800608019a9143f3080e8080031d050460802c02afe800040800133229c80803202d0d400180800a9f009f1c80d080297400e0080d03300070c822009defb500000c80980813b1f0002bc80ee080204d000fc0848201cdb4001c080606b000fb48018173ae4004a0802419000a408004080008b05efc8803824c5c80066080025f7e5a0480364e99d0004608ed04000808002690b59e4801c08167ad00065480da6283780046034d94002a0811e990037c8800c0805fcf0011708044080006b7f63b8800a,
  0x80016f080017f0d7d7100160807240062080ac5b000640801e1429f4007209a2c8d0000208060a1ca200028209a90003216dc44002202164801500800209055b18813a0804a7d01207481e408007554d6a5481dc01ae6c01c60800ae50b9418812208041bf011ee480f40800dc71b2724800892ea3c008a080249b0cd088800c0a87a000167d9a8400060800a7f8e56788006038a3c001a1cde78001cd58af000200800097080050302e45100220879fc004e01b4500008080758b000a0080640822e37000348800c08003052b1b20809e84a814007017373c0008b00a04003006e18c007c080170f002a54803808033f1000f34804608109d50046e0837e0802807000bdc8002081a2730010a0806c080696b0033e880ca021564003208e2189000010801c717c1800060800685023cdc806e08015d711ba30807e05dd64000608000430dcf788052587c34005a,
  0x80c5c3003ef4825e68df90005a04085400302c68140050080127300890c800c026924001e03c24800640800257080058100cde1002c0800af300bde880060ce5567000004804604563002600a6062d00001081b4080f65b000138807e08010bb084ad4800e0815f6b000950801802c68000420c395c00700800a6701c0d480f23f7a48006401a370000c02cfe8001a080ab5b002ef48012069400000c45f3f8001c0801aff0099908014082946b0000988022869e8c001a7c4e1000546ef31801500810b8b0001a881f00821227000108806008007cf99cbb88044078160001614346c00ea08042970161a0808a32cb44010a08004bd00527883f408000353e229080b4080f20f0048a8805c2ac3b0002e2341bc001a082906b0002208040055da0002004222000040800161164b68801e0800b1100162c803208018df0020c880124b17a40012,
  0x80023902829080120800d4f06e0dc80300800c411507bc80fe0800e27034cd080c00850d8b0001d0805e080006b29cc34800c080100f0095c4841c3e5bbc0052080007f1c1b8080360918540042b6f31000c208337db0001248070b2cdac007208000b508004bd02f17902ee08035ef00312c800808006410288ec80580800bfb033a2c80022aa628000608069bb00cb148084080062b01aeb4800a08001017a058081560cb88c00120800859017d90802c024808003c08011a13cf0e080f01e5c0000060800833021e6c80340800a21048fb48134093e817000014800424447c000e080017f080018d02b901005416dc18013606cb34015c0885ea90000b48066054dc800ec06cd1000e80300c00186080067900a88480620800a93008230805a0a8154004607e0300092080071311b9fc801201aea8003408000111080008026080199903922c80240813c690001c4801802a4dc00c608009430ad6b081a2,
  0x2e5f3c00260802db50085588024027c50003408000e5080022d07168900305a27180086080041916df9c806c3c939400a23bd9200076080049308d48c80023a6370001c08005090038b881ec10000b312db60826408007db00592880320c39d7b000004807e998108001808005c90aca98801e0239b40028111d74004a6278d80022080107b0c37a4810208cbe0003c10c188002a1bb10c001a080123100416080181a7cd000480803fad003da0802e073e9c004439e51c002a080445100d228813e2e962403a6080077900bbe08008080bff3003610802808005cb14cd00800e281c2c00a866370c01d2a87170007a185ca4000a2488f8005408052c70015c08008080a529007f908030026a7000287b4f80005008321650000a0802a08020c5003fdc80a23060f8003604f67c000c01a284005403e1c40076,
  0x1f344000c080476f00038482c0080015b00f56c811e08001390f07808066299bbc006e695908004208026ef002e1c801e0805cdd0145d880401d66e8009604c8fc0012080003d076ea880505f778800de08007ed0547c4808a0800755145618824c4ba9c0001601b24c008a0800049080010d04a401005c081c463001798813615d8e40026b79370002e3ad1fc00f0595ecc003201c1f000760800d3f0020f4801e080220f007488806c31dc100012ae7a34003808002bd00f91c8178080197904824c80f805ea5c026208002770cb5c8800c08232070001e0803204324c001208016bd000e188028080735b0004988066277af40050117e5c003008017ff00f7fc805208003df0a174880f80801795023d58812c08536530001f0801805d6a00010b5b540005008003554beaa0804c0800239055638806c01cad000500809161011ff0839408001670155588042,
  0x80d1d50059548058080970d010be4800e992de0001008002c5445200805c081180d00012880d011bae8000e01de1c001ecc6250002208075fb000c9c801a3380f80012080214f01937c803a08112eb0012c0800e444434003a09e310002a419544006e05a68000b408175f300096886c03989c8004e0805cf9001784800402c94c000604a35800c608007db00267c805a70d838001e08141af0005f4801865196c000809674cd00001481667cd160001e4cd52c007a080a0b5007670804e03e7ac0016243fd800081ee2e800040800dd5006690806c5bdad800a8499e480006080085f00345c800e08413db00010080160802ccf00191480aa080cd3f00118081dac3790c0022080005902b15880ec080127924cdf0814e08065a5016fd4800c31f1dc004e85f860002039ab2000be0800923010d4c802a08025cf06c8d0807e,
  0x8ab18b0000c08054085126f0000d8800c01ff8000320bc31570000048010080002f0e739c8044106bc4011e0800455009a68806008007730b4e8881160805fcf00c6bc8084080139f36c5a480520806bdb010da08246059cc40008033224008808000e5070bcc802a020ee000200806b05000260803c08014b1008f68837807e1580012319b14002e29ce38005a0800a6756fa84809c080742d000a8c80080800f17011654804c08056830009e48026080121d01e728807e08149a500067480100a1886300000c8036475f50000c0801421002238803240dfbc00b44bc27404ec082890700017c8022081ee9500009080300801a2d015f3080420800bcb004fa4800608008690194a0806c080011908004eb020ef9001208093ef0021fc805a08018550dbab0803c1a56f8000c080175d20f1608078498210000c79a0580038081efc10003e8804808077e100e758814249260c0008b9204c000a080926b0005108122,
  0x8052ff003a48814e0800199027bac8068071b34023e068a00002a4de95c000e24c5f000460802d49052a4c801808017330a998c80080907df10000148030da64ec00a00804847025e24801e0800df3004f98802004fc18007008000251add688050080048b309d8880160801241002514840e1e882000ba080020b5dcda480209ff0c400660802ea50261e0801e080049d01b524800a080267b01623081160803bd10097f48016080043f015d08800c08be6000080800059dd8af0806c08017f3156878800408003ad1cb390802c0802fcf0007b8807c08f02e70000608026080058100409c802a08015cd00574080b2899b4401045c92fc02161bc2c8019e2c3a5c00dc0c3f0c001e08006d3004f08805c026840000c0800959010e58803c114a3001b6081737500015482820934c0001208cfe3f00006480703863c4004e0807d1b00df20801e0468fc000e0803491000d288004,
  0x80246b00159881180800b1b001ea8801e08000ad13190480021a0608003c0825129000190807c0389e8014607cd44006c08199550002ec8052080007f08000ef7ba2f10098080092b12be6080c608005cf01697c80460804483001d88806e0800035080015b33f28500e808033830011dc811602f7b000ae0800dbd001774800a0208800012080042503459c80200800167086fd4800a082caad0000d880320800f53003974809c05a01400a00800a7b0059c4803c0805d0501737c820a080019102766082fa080a5e9005cf4807808011c302303480ae6206a00014066f38000621e1ec003a0807d75004728808008523570001188054080004f039e30808808177b5001e00800e080ad5d00172c802208040b103ea60804a0800fb50137bc80769adee0002a080023b00a14c808ca75f3c003c2dba5c00a2080088301afc8809c036ec004061237d4000e08c62e9000068802467ba100022080470f02253c8032080458f0066988060,
  0x8095e3006e2880a80802c4100e958802c0802e5b00b69082f471a4b804747a14c00016078dd4003278ae1000347ec73800020848eb700029c8082089340001808085a5000f30803c0800409013428800c08001a5089d00800c0800f47003ee8805a0800287007a04801a082925d0008008064080097734bb58802408036f7001fb0810e196cec001a0800a9900bc208030092b869000040802a0800089032a648034081b133000f0c801e8eaf280030116958000298ce3c00166acd880050021538035a6d02ac010022c764002024e62c00b4be409c006408022a30077c4801e27da580002080ada1002b9c804e0830abd0002f880be080250700fdd481b0da7c0c00de08016251b2b8081680802881000db08134080077902a80880102c1d6800560800b5d01c79c8018c7fa3c000c0b7a8400540801a03001b34806408018d900108c80540be92c0212,
  0x800d1300146480c807e824003c080013900cea4805202d2400092056b7c01c20802ce900c3b8820a05f7bc02100de32c0004080187f0373ec8066374730003c01c4b800060803b1b001194801203ccd800061269cc00680800cb9016bc4808406da74002a0651b0008e0809d5500071481e80802329011834800a0d833001aa01fe0c004808013ed022c2c800e080041910f2b0801208020fb03367480300805117001d9c8148038c64026468766c01b00801ce100108c80920809faf0023308010b0f370003808007ed1606c08034375a680096080075700825c807407cfb400880233c4000e0801b9d0010a880722a2ddc007044af24001a080427d00c9e08054081f18d0001d8817209d7dc001a080008b1cb1a0803c08001af183d288018080919d0045c8800608005e72a1ffc8070483804003e1567d00036081837700205c8016,
  0x80000d0800133125431001808029ed01278080140811e91002d08801803cce80064080050b002ca0833808002ab08003ad023db101240924f6100001881b8080074b004c88801208e590900003480820c597000560e2e2c00160801945090b288054080004908000e31af0d10006085259500003c80900801cb701146c80800800e6b040d2c81a210b120009008007c978c9008018333cf000421c04c4002ccb31c4003c080ace700019c80600800a810053248004bd7254003c01dea4000208669c50000288028080d50b0019c880ea080454100224480f608004bd07db68808c06437000b20802ce300e5a481a0088ae5100007c804e0808c27001570808a084edd30000dc80163ab9900102ceb38c040a6dbd58002e5985e4002c0a15fc0036237818001e0437540010080e747001c748018080005308002331b1add000608001d300a740801a0914a4b000014806401aa540050074324004053cfac009c,
  0xab46800a2050d3c00060330180020080003b0443c8806408028750014d080aa080222b0013f480247da6c40016080353b009858801408000b5080031307e401001201e8740078089a1e90000448006206320007812bd10002405787800300210c80054080253d0036e080580800eed00cb70802a22fecc000c05f9f4013a083dedd0000b080ae01daf4001c974c1c005008065ad0022248082445f9800080800251a96178801603195c02780809841004034813e3bde9000a20801ec70ac96c813e08005cb00acd080463a59e4003e080595d0006e880160800161b4042c80420804fbb000bb880300268c8000c080a86d001a40801e0807115000474802a0801e6d0186908026220a24004608000e3037c08805404d9d0008a0801c2b02352c8080a6511c008240fb78005c080232f0258e080104be340000c080bf0b000168802008e2a39000038801c,
  0xdd04c00d808270310002ac819808038210023ac801a026708008e080009d46bcfc8008192e9c002e08086a70001b08008080014b48c440801e049634002a0828ed1000a90805a08031b10007f48006c110b0001c080380b0728888018706fc8000208001cf0106c480a6b2fea8001e05fb2c016808005bf014fdc802015cb44001c0806c65018d44802008116dd00172c81fe0800bdd00308883f00724e8015c41eea0000a02526c003608017d5000a2080260800089080068502c435001808001610505e4805e046c6800328cb37c00fa080010f01a2508098080095528e6a0802aa9330c00467ed140003c31ba98000607bd5c000c07cd1c0072080020900a5c080a80803e1d049ef08032bb0a840010033aec00540806c7d019b848002080008b07dcc0819608000f101782c80080551e4000601ccb8000a080074f003eac81a40800b8931abd4862a,
  0x75f28002a045094000a0804ffd0012f08018c457e000ae376f44002a0800883001cb0800e0e7f1400281babb40006088e46f000138804e0800be9017454800608193b50025b0807e080ffc700122480960804cf300e988804e08001a508001c10101ad006e0807f8701751080789c14c00076081d30b0000b4824808003ad00691c815c1b26cc003a08004b105e2188018080055100c2288074100000b08001992fda01000a091bd9900003c8078080142f04b474800c0a1279100000c806cbaca5c020c081ccc700022480100807207008fac801807ef0c001ea7527800180812f79002d48805408025b100fab080800893347000050814213451400081d5f4c004e0803f8b003d6080480800f4f020350805a5174bc001209f43b9000008806a1b252c00424bf5a0006208000c101a864802e0801e71003a8080623708a4015408007cf0adb8c835c081e33b0000ac80ca0cd12800780800b110037688036,
  0x3858c8000a0800593af1a9c8060adbca4006e080085146eda8804002c50802b208002ef01a1b4819808036e900abfc801a0ed89000840865bcf0000c880120ff1e4001e08459df000478803c0801ac9009fd080a60802e330537cc80d805f67c011c08000df08ae84801c0804813000b9481c2082d20b000180819a08090430001b480784920d4004ed037c00018080017500e770801008006bb01c6b08002cd121c000a3435d800480801dd70607c88056082d5f900085c8040093b19300000c809c11d294003608009a342c8e8801e080be93008634801a01fe28000c080775f001a5080240803d1b0118488048080042764b83880900350780012080b31100243481140809ce300e10481f00802a1d0028d480360f7e60001e0800d3d002484825a0808cb1000370805498beb801b6b1b08c01b00801ad700634481e60801de1002530802808004a900f1e0801e0812c6b00396c80720339c00044,
  0x80a3f1001b5080880800685585120817cc158f802040801c27169360807008044d7045e408006080832101311c8032096f70007c0a7a48001407291000340920e80018094bb2f00001880420801a8904af64807408018770524cc80e8080010d033264800601e750033e1c8c8c0004080181d031554802657e9000046080010fa897ec80900df9a4002c080016708006d901513d000a08002ef12df98800e54f37400101cddcc00240801aad0077dc807208000113e6280803e0801faf05599c800c0f0404005a081cc250008788102127f3c00b84fa45401fa04afb00016b9a4a400aa080560b00161080b40800cb50016188102080009d08004cf01e26d000403d71c00120807b4f0001f88002080160f0020a48004081ffab00123c800608f712900006080e6bd952403ee03cf78003c0809073008e80800c0801835033678800205591c009024e80400463145080038,
  0x803145000d5880fa080ae1300057c83da29be50000608089ef008b4c801208013f301af608010080006708002a107ac41007215c23400021c63a8000a0803a4b0015cc80a403152c00e40f7304002408036b900790c83ae08002a502c6f080520b7f3c0066082996b00006080427e8c7c003602853000120acb24003cbe545c00080800ac106e014800c080008908000ef03658d0034080025901efe480121f15e0002663d724000a080004f08002390492010012080517100957c80c808002dd4573f480ea03c60800a808000e901cb88829230bf7c01a038113c003c080602300181c80c40803cdf0245f4807a01f49001d2080108701a5bc82580488c4000602d810000626406c0054c29cf4001a07fe6800700800c5b070ab880740800ec3001240800c081c8f5000398802808002595e9ae880182ce03800080a40780042080013d122b6480ae130aa80204,
  0x80059f002bc88048128568002a089d42300005480260285c80046080a87d00846c803c05b5cc006e080080f26b808802a081b77b000614800605a50800101b757800060800a1f46e18c803095267400f019584c00180807c19000c0c810403665c003a08002f906b94080084617b00006090678700004c801008000a78a02dc8026080326307a168803c080009701b040807e081087300075480b808005ab080061f002d85001a080eac7005da0801c08002951a6d48802a1120bc003c09c984000e08017f302df808088111bd0015c01ec4800b6082543f0009a480e2080253d033e28810e0800ae50022ec805c0800d0309d7d480b408022ed00163c812a150888035a08009d902a0b4802c08001e708001f700b31500840801c81004fe480284268ac007802424c003008086b700e1fc8062591c8000160814def0007a4800805f3fc000c080f2810001e48006067c60000a0811593003bac80aa,
  0x401cc004202a76000a0080040f010c20803c0804e95001428804a080b6e3003874802876a964031208002950100e082425c9ca40016080371b00249080449f1bf8005eaa0d6c001402395c003001a55400160800115158838805a0801f0112fe64821e080035f0c653881720800fb300588c809c0805abb00120c80c251c6f8002806cf1800e40803c4f069930806ebe2b14003a0800d03001a408030025c20000ea9dc440076081821500025880207f40980114160eb00004083df5d000108802632bcac001e08000b5258be08030080c655003500805208005e7371e14801e0801381001fe0809808001a3340c30c22808000f10f5fe082a617560c0010080172700b54483c20800347302690805a080357b024694800a04b258002a0c1bb40008080341902867c80340801d390009548024080b807000d74801e08101bf000378805c0505a0001c0800fd330dd2880f0,
  0x8011c30770b8803e2027cc00120220e8012c577a90008208059b300504c803e0705d0008e1b519c00c605e5d800263a990c003602d79000420801aad009fdc804831b6f4005a08000533844d880b40576200028080003b08bdd080660804e8500258c8060080014b04f4f4801a0639d0001801a6600160080124100942083f208cdf4300008c801c0df2fc003eac75d8001608039830090b4807e066de0002008000b308000c5a33ae10034080b263000888806617676c000e0a00e0700001080220f1524008ca4a82c0010b1f0b4000c1c6bb40012026ad8000208005f300544c80581b76ec005a0800115080030504dd31003808075eb000340801c0800301013098801e210f54010208018d7002058801207d64c01883d48fc006c0816ae3000124805e080049d80640080ba0802cdb002694803e073af0003008fcfef0000108006,
  0x886e0000608004091f7f4c809208000a30800199019a5102aa0800b930016a4806008000c701860c81586d82cc0120083adb700008c81d8086baf70000e48110082b9ab0003f480401bfc3c00ae393e40012008000b5080033d0859810008080024b01fc9080102670300032080b939000de48054698864002853b29c006008092c3000354800e52db4800180802b55081ea8800a080021d0800685009da5000c080061f01077c805a080c8e30015d88044524d80046601c6140092720c1001a884f540001804c650005008000950d2970801208000f101dd1c801e4d5c10002208001390756548038080161b00125c801808006f71462f481140801d7500dbec807008003a900fc2481200806227001194810e08000490c6b88802a0802fc3000d74801a1a03c0001e0be084000601abb80058d59258003c080002fc71310841008101f900143080100802263001890805a3f015c005408056e700147c8006,
  0x56660007c04894801d641aee4023204ef48008a08007b505790c80d20928e0002aa343dc000e08c290003c080031d12d868801e11476400240801fd3001f7c8058ac5d5c000c713f7c001e08000131148108008089068b000020801e19034c000c0803b2d00080c800a0802e9d0007f880860800dab009e44809a022698007401fb50006a0800101059e5c805c090334002802229c01520801e17010810817e0844f5d0003cc805a16326000440805b01008ae882a008004630036e8822e4879ac001e08006b90701c0802808017a5004bf0803e08012c109899c8088b43c9c005a4265100032080c2ff000364814e40cd70000c5b3ab8000608005652364b48026080110b246d4080467e5c9400325f68700006203a1c006408004550aa7b480262c84b000160859101000084806008000df0c9c84800c08f4f570000548006,
  0x3c6748006408011e7002ee08098080247f006ad08304c3b6e80036063d7400180800593012a44802a080008b02e398802c38c620000c08114eb000578801899a3d8006a440f340026027cc8000a080863f00f54c802c08011ef00b444800608072cd000800807e08b2f450000348136080612d019128804a08112ed00049481f801a024001208000b308dc70803c82ecb8023808008a523914881580803e2f000c68800a08013d90311ac80027f0fc0000a0cf8f4001282780800bc0806c35021430803c08000430439b8803401a9100122080877701428482e604e4e00060080009549b7e0800855165000702a29700030080356f000b1080e6086a4c5000034804808002ef0fcbd4809a0800c41001800808008000ef046700801c0817c03000348800c080191b023f70801441e7d80060080385f003b988052b1dc440144081c30300060c832608009230239b0801208004cd006f748006,
  0x2280800460650f4004a043f480010080abd7007c388030081a4c5000588802a08006b90c5a6c80e40802485021b1c80560800683008cc08088c459f000a80804643015ba08014026c0800340800359017610803e897cbc002a0802a9d02c80080040228180048081fdb30001688216020a0c024c0800a6311bf8c812808019b5001bdc8004080004908005290b66f50042080008308003fb0331c900ec02a310001c0804d2f00073880480803b8900ad588054022980000c080112d1164a88020080413b04bf8880480800209214a1880b2438edc00c019d3340006080221b00133880082ed7e800d80af353f00000880760bde9400f8080095524106c80120818c5b00270880340b8380003c0cd1b80020108a580066ae12dc001e08024f50d58c08018080035b014290803406e118001e07b8f4017c0679e4009002683c027c080ba07000154803a0800043080025f27e3e90020,
  0x834327000120804e03edcc002608015c5040e9880b808019510017b8806c2065b0003808484190001c080a6a3430400ec04c9b402760802b970151d0801e080013702a2ec801c10db44003c08017b30018fc801e095af6700001880480801ebb0164b88086766964004c0376a4006c08805f100002480600800233080089b00974500a459f2fc02c20800a9f03c090803c080055705a288801201cf14003c0800f0d149214801a1c0af800540801eef030d0080a0080048b23afc0801a08010f103be24800c1e4a24006c623e94001e08023ef11ebe0809c3fd77800ee4d91cc01a6081ac1500220080fa0890865000054809e080003b08002ef041ad1001c0804e17002d78808402e29000781e20a00062d19e6c002a0a7db800dc080074f56ae7081ca082b337000064806608007f713d6f081aa1beddc011e0800b2d041d6081460800779003b24803c01fe8c000a5e0e480050,
  0x800059080039702f341003808001eb0324b080188d7220000406ab18002a080006b08001e70cd795000c080b63300015c801208030df03a27880080805ea502b0d8800c0801fbb01e32080040800c9128fab8821208008bd03c8bc802e08090430019c8805c0bd3a002c43a1ee801800809467007a9880040809991000210805608002830177bc8112080062f007d40802c4705d8003a0617c40026086cc85000088802208023c901293c80a20802a55000de0809c01cea800183eab8800140807bc70102508094080658f0024a883d4356bc0003408438490000d8802408002691526108014026048000408012310047a080f0081a7a90010808024080025f02cf88800808030cb001f488036070d6c001608064670115b0803c092d18005a081855f0008648060080326f0004ec83e608012d10175a8806008014b1006968804e0608d400104ea9a4001a8e6628002408006bb0abd60801e08037ab0162c4800408001e704659c801e,
  0x80675b006c7c8034080263f000744805c080636d00098c801208023b1019280800c0810a7b0004b8803c073430005816ecc0000e0801e2b006e2c803c080b269002a5c804c1c652400360a0a88006006f2e8028406e26000100800e7107e540803e02b9dc003401f86c001a03914800dc02a9900054080848b0042d8801401a060005408013ff010f58807e08001010785e48258083f69500055c819808004cd19946c80420800cf101aaf880041832d0006e080023b00644c8058080024102c13c800c33fb4c00240d0a7c0072080011508005150141c100da086a25f0001cc800a0802947006e288012cfe81400380e8a5400308deaa400462e8138003c048180010e361ca401340800089080023920e1e504d8080440b03017480201426640006081a6ff000100804c0800ffb00793880180807faf0004f8802c0800dd5005f60807008007cfccff00814606b134009a,
  0xaded74000402247c002008007d31760748012d9168000060800c6d0285948018b774bc0004034fec00120800c4102e8d8803c1438e0026a07cfd401bc08004a3a26dec84c20800e2f071d90800c095fe8006620c94c003811c09c008a0804c57000d28801005542800140807c19001160803a040f8c003e080046308004b100c1f1002474f428009a929c04007409bbf4000a0ca4b800020949cc900001c803008275ef00076c8082357a50003e19ebd4005208001156cbcd0800e17f4c4001017ccc4002648ba3800940322800026081dce10001fc80ac0812ea7001af4823402e23c063008451fd0001ec803208002b301fd9080a008022b7001410803e8683b4005a0801505004240800a080103f000dd48068bee52c00307a98040034080025f03b544800608008f902203880203f2128003a0800f671db5b48008,
  0x336618003e081c8bf001124804202d2f800a0080004f04cf6881b80b31c8040008062d5000f1880560800b3f23e9fc809a067968003208013d9082d24805e3c544800060813895003144801e0800065038d90807e0801d710c97d4802c0801511014e8481de04c5c0001a02fedc0066098bc0006c0b435d9000008800a0800d791ad78c801a0991a5f000020804664e744002451732c006208015370b3f48802408025e1000d40801e08011a718664c803a080edc50003908134080076d00291880cc080156704c9d0802e08111b30001a4808a0800f5949de2080241cdef800c2083ab3500028c802402d7c400d6044a60000c080571f00034882d8042ad80442080bd71000d2c800c080025f2d362480262412d0000c050f7800b40c0fd0005e080007f01e9cc8030080c55f0001748002074e30000608075070007e48016048b280078c19f38002609676c0018,
  0x1cb2ec00e40800b93027d9c817408008bf022d9c8546080a32b005c6080040801ce100f558808408001c97dd930800810d98000040803c89007c688020bf2388004c08007c305fbe08020387e60009655872400280800d0100744c801e0f14e8002408007cd003c60807e0800745003774820c080055d0066f48028080010d032bd4802c0816fc70000f480a20818a4f0000e08010080102102cc40807a20290400120e6758003a06ba0c00a2084584b0000f080f00801d211c2c30826008008a500d450805ad711c40004080417701b324801e02d6d8003224410c007808009430147a4826e080d393000228801408de80006c7d1938000c973bd0001c08005cf1eb4d88030036498000208b8c40096080110b008d988028931c38001a025264002eba9c48004422f820000a080013d00e3048078081d2fd0001d4801498efac008e0800a7f0030a880a8,
  0x8cee800060300d400ca08021e90a8d088092083c53b0000ec800609ed08003c7d4b30004c080246b01510880440806a690160f080480806ac9000640806643152400fcd37554006c081bd990004ac80780bbefa300000480700802a01079014801a0854d930000a080340803cdf020da8801e5e674c007a080540d001fa880d60800fad008dfc8066080526101fd1080183b23e0041403eb0801e0604ab8010e08c963d000024801a080041b08004a300752900820234fc001412a72c003017fe0c004e080164f126b008016080f74300045c80320805281000310800a080015b23697c805603419000d2080bc3b0003dc800c0cf01c008e09c4263000018800c1d154000c6026814000602a258004208001df08002cf051c3d0050afef04003c139c34001c08050c9003f54808011803c002a101c00006008000672b1d40803c3d631800de101ddc0018,
  0x800be115aa00802408029f30027b880acb94420001e0823dcd0007bc8048090ef35000024807a0806901012260804e01d3fc01420800d7931b1808014080786100134880100807d39000438803201facc00160eec380098080cdfd0003f88096b7735400ee08004c7007230800c90631800060e013c00140d2424000408062ff00ec94803808514df00008c80700b934c02dc080635f004cbc814403abfc029a08014e303754880fe532a44001e08001b10baee0805ed4765400069fb148003208006fb00ef6c8028080b0530005f48056080018d01b77880d0115c98003e0fcf7c00060800a9f9aa15080ae08047050027f48010080013908001eb0fa35d01da20df60000808019990008b0806408091c1000198803856af58000c266ec0003008090c1006560807e3ca10c001e109ec80024080070901126080940c106800c0080039700f52881981bc5e80128,
  0x80103915461c800c026944002a08012af00de38804c0cf8d0000208005ab08bb648036a82d400042546334002a0800d030119f881d202d3b401b8080ab7300beac809c02279c001e96fee0005a0ffd9c0046348ae0003001ecc0000c145ba80032152e4c005a5c3cf00112080b80f006ce482c60f21a0012408036af04ee5880860fd87400120802605006ad88012080595d012a0c803c043594000a080007f08000e50599e9002a08006a1008cc4801a0800257012a30802e0802737000804807e0805e9f0106f8806c0801669012d80802a080efad001284800e0803eef047cf080060801aad074f54801e080de7d0011a8804004e0d8004a06160402be11edd8041e15603c0006798c90006e080833501203480220804c79032670801402fed80094080085102448080240dfd28003c08005cf512dc0800e02e15c00be08028f7018dc88014,
  0x81976900168880524e027c00a802edac02000802a8900f28481e41e045c038a0801d9911c74880060800a81049df480120800be1004338806e03d8bc0010078f24000608015cd0b0400808008001af0f1f00800401ae38004e080185501647c800803ee8400ae08000e303d4b0801c0ab108008a999c54000e080a075007d08808808019b5015cd8800e08b741500007c80420803445001d088024c5dd100348080129702a10081986987d00012030f34006608c0dcf000020817e14991c0024070d640044080485901fea48144124da402280bea2c000402aa2c00200800301014a148064080307900db2480140838fcb000244801208057ef0098e0805e7af13c001e0804ed1000498802a083d42700059480420886c990000f0801e08000b5080016f06e15501943fb354004608154fd000ae0809608010030caac4808a08057d1000ba083de03f59400300800d1f00eb8c8008,
  0x870b95000020803c0804c33000518805408054e9002900804c0800af3a459c880aa08002f540749482d61562f8009c080e4d30023f084a401ce9801001b23e80024081be17000d20807a605ee40010080028300dd34802a0807e9d00133880020800c4100388c805208005932ff7f08030034830006008045f50014d08024080134932a4c88026080005908002ef05eebd00a208021f5002db8800a06cf3c006c08000df0edb1c80380804a45007714805e08000c11be580808a0a77240072080014b080040701efd9001e030c2401281ce0bc00a0220f7401b8daa46c00ca0801aad02a2e8812808668c5000088807c0d82d0024e2bcef4002858a43c00240800755010efc800e0800dd3004d6080520800f6700360c804a08327bf0000588028080366d001038802a0802fdb008a84802a08088fd000450807e08070ff0041048002536fb0004e02c23c001e0fc688001611349c000808001c1080037100c13d00ea,
  0x8000e3021c20800608009891821f4819808052c3000d3c80a83892e40058237b940036080042d1c1b68800c034aa00012247efc001a1750a800340800b510376e0805c02d178027408003b327c180812201eeec01ae080036d9d0da081b808013f30497f08126080063d005314803a0804bd9001c50800622e66c0048057d14001202433000500801613085330801001e450001402fe88001c08db10000897cac000f008001e709be6080360a736c001c08006539f2844801e08000b301bc0081ac487d0800544000002cc83e0c26a7b8cec0028080452b0181a480b608006410288b080100800649054c9080723a443c026647cba0004008000b50350a08098944e100172a645440024bca69c003608a8f17000018809c0801aa700096080021057c40012080266500683880220801a7b001ca480180359c40014080cfef006604801e,
  0x80045d03bde480080803e2f0425448052060d38002c08009f5173e70803a080037302fd54807a0801e7101106880be0800c61037ac4818e029cb0028c0800949018f18827202669c01d80805c2f003c9c800207eee00054080713300168880040801ecb01f530805c08002ef0104a88004078db0000e080051136744480a20802f6f000e5080761d841c003c0801eef033d8c8006080022d0800287006de1002c6d6dc8000a0801a0300c69c804e99af98000c080076d05f880802a082cf75000aec809608000b508e500801a911914004e6c82f0001608037d50080ac802c080015100f944809008010c904174c809a080065b008d78809c08fc6df00006082362c240c00fa0801b8309bf4080060801e0100099c80360802309017d488144126b40000c08018e50009d8802a080321700098480c837d7ec0064080002f0800371074e2d006e03062000340804bdd007038805008aa4a9000058803ccc96e0003066f6400150,
  0x6db09c00140801241001664803c043b8c0012081560700011880540800053059ef0803a0d65fc00120800f2901f3388188080009514436882b808057770170f880280807c490055f88060080035900abd88056269bac0018163a5400640801039008cf4802c084d1fb00021480040802e7f0144e480a22a4f2000b00800a8106374082ac080177b0c2578800a0832563000054800e01ba88005208001a5046cbc80023ac0d000de08001192a410c80d201b110009c08001370800167016379000a08f311b00003c8018080075508427c80a808091f3000a44805ac65850001a0800d81254eac82620d2b8800240800c9501de5080569fc20c01da0801d3f00269082da080753b002e448006183d5000ea02643c001e8e6440000e0328b4000a08000df0b439080d408085870004d8808a080019901a61480660f4df8001631f79400ba0e30e80002080036d01e6f4801e08ad0f90000288046,
  0x779dc000c6a851c0024080025f01424480020803ae5035558803a080631d005fdc80080b841400d808267e50000bc803603f96800541bd0c000840b24323000008806c0800737010c6080f63a310c025e0801c1900527881b60802dd30098fc808a080b1bf0001b8804808340d9000128803a0847d17000474805a080015d0bec80806206553400220802c770059b8805602efc4017e3113700026998bfc001601d538006603cef4002408005cf160bb4801e08029ab001308804a7b4574011e08012af0a44a881aa08003e50af7ac806c0344c400840800653019c148024079cd4002a0797b801e80802c3900c23880580800185017028807e68787c000e76a810002a080e66f00445c80040800f430016d480620807063011b90807808000c703064081740874280204080038f35453080fa1f5d74002609380f5000010814e08004192dff548012080006d17b650802a,
  0x1a59a000040800737002bc8801410f210007803500000220454ec000c08001eb04f7f4804a08017f30044b080100800bc309d530801208072cb000c3c801a080305b0027c8801816c3b8000c06d33000220af05c0734080014b014b4c8054080022d00ca3c802e080070900f8a0800c08000ad0a8048800e01a444006c0800a633afb7c80460800097019338800808000df0e4db881200804e2b019b08805e939474004e08004a303ba60801e08008ad1687bc800808028ed054bec804c0bb854001a1b98d8007202383c005e080062b01afe8802a0800035276d5c8048080298f00192c802408027d1007e248068479ddc00d20ab7aef000008800a08019b50014ac80aa28dc200078470e30002e350244063c0800eb10017f481b60801297000db0811649096c0016080081507aa788012080017f1231bc80443409e4001e06d910000a080011b11a2dc8002231ce80016,
  0x474e80010080007f072558800c0800b57002fd0801408018d90097b8801c04839001682646600270080017b01848080380800665015d908018960ca00048080609d01f6f08006080028121b4d4800a0800b6f042db0800202506400940801ec5013074800208011a7103f00805a0811bfd0004cc804c093714006815718401b045562402d60800d8d0024b880160819213000edc804264aec8000c0800515012750806808013f92995c080181021d000428b007c0010080e48f0001a4806c08012b3002214804a0800067080062b026801002e53517c00241e6dbc003008005113620c481be0477800294d60258004c0324c000060801feb0a51a4801e0800b0347c8688036084df39000174804208002a1b67858800212d9f4003a1cabb0000e3fc574023812b2bc0246041658004208003b301d39480260802e850058788066035494000c14810c0012,
  0x82b73b00020082140800d8b003228801e2ce14c00140805273019244803408466ab0000848032a294d80016083edd9000354801e1cc440001a02b3f400ae05f3f0001059e11001380301e00042087059d00006c80060801d630e26b0801806e160003623e55400da04de40014803fe1001400929b001bc080151f00102881b0080011b062108821c80f7e000644f08d8001e5071bc00080801c4b00e06c80340800c7300e9dc8012198a80004e0574a400260887c5b00003880340865a190000f080181b4200001408005a708006230052890022283f14007208001eb27db30802a080219700147c802608387fb00013080a82b9e4000405d51c0004208007bb4def2c802a0fd038002401a6a000200800b9b1216a0800a0800167025044812212c6b8029802638801bc086234d0000608090080b659000cc080f8080015b03ccd08084,
  0x42f24c07ec080052f387d2c803e343d08000c0800c9d0078e0801e0818aff000454804e02b808001c080749b00ed30805c02aa18000c080009d1621408040080010159e740802c8d63e8001e0801f0100695c801e2ff570003a1f2624001408010030042a480160802ea501fe18802a080009708000e995bee500120800653a128f0802002bab000226c0fb40038080bac0004096d0dd00000c80500d07ec007e080010d48c3b883c68782b401a44a025402500801d7b012ec481380802ba9004b248018081331f0001bc808409996c003c0c0c24000c2b1ea4000c05103c000825bd64001608018d7000be88026684cbc0076080de9d0032a0805c08098830003b8801c080062305d1b08020079af000420800dff0244e4803c0bc6fc00063bdd8803f62ff4d4007e080575f021440801205a73400b208002691697e880fe6a67b4019e,
  0x4ec8400381d4f4c01a401f664000608075a70013b8802e111354005a080b3cb008598802a01af340048080024b00c144807208009a90083d080720800013195f54c06c98f18400a40801a2d01d00c8102091ce800100805e1b002358806e2879e4003608001b10d14a0801008028c1017b8080ec138a280022186fe400ec08043af01f60c801c06ffb400bc03280c02943dd09c0136022a8800c224333400100d49040020085877100004c809c080118d00d12c8042523b9800720804c0700482c80721db2a00016089d7050000fc801252ccb0005605e12400220800c9110ff20801a0802fdd00466c804602772000420800a81005724801205aeb80020bddcb801542d32d0000606c714001807ca340060086d96900003c800806a31c007c1b23f4008cb241f400ca08000350800067057ea1008a,
  0x811a4f0001bc801a0640d8002abe105400400800313051ccc813a0802da90017908018341aa0004c080004325a478801a084958f0000448022080085db30f70802006847000180805ebb00b5a08010080312d01b300806208046b1005cb48070080046928f44c80147935c4003408004bd34df94803e07d1b0000445b32801dc1db6f001a2080006b0853d483e4089a67f00009c82540800a6309229c803c76709c00ba0801b59003d9080280801279023be080081308b000160d1b8c001e081495d00016880cc0b09d0001a080d4890036c4801e080002f2f8fa0801e080135d0495d4800a125f70001209312c00240819c550002348008035d14001c0801f7b0016448002086ca01000058803008003710656a8803634bd64000610e8c000460802309001284815e08324e30001b8801e080035b007f94806c0800283082edc801801abdc02b01985ac002c080d55900182c8328,
  0x83da5000020800b93002d2c807e08005db03cd7080460806e29000b7c80a416cc0c012a080280700b9b887820808ad100130480106eadd4006208000e525f0a0802e0803161002d6c800e093088002232919c0008080005908654c800a08000c505a78080c0080821f00030080481605900026a160cc000608053e902f728809003a288002e08016b500135c800e457e8000640807b9b0007c880240803d0300d590802acd38cc00300806b0f0005ac811c5fb474002a0b1cd00042080d973001e64801c05682c003c1badc4000c082adb70000b4808c080010d0172b4801e958a300004070bd8001e08008e1004374803804aa4c00040801cc90905948054ca974c00ba080121f00c31881bc08023dd0390c08020080d321000500802a15b254000627406003b82463f002ee08077ad0075e4800c0803cb500126c80020df2b8003008016751936488046,
  0x4384800804dbbf8002465dc70006a04a42400c608005fb022e9082d808000c708001b706f68100d2080023900ee84801c09dadc00f00800b1b0089ac801819410c0026075d28001208017cb00c80c80180705c400480473b4009404475401be080195b01ec408174080010d01e89880dec9253c003c044bfc000a1e96300048080001f19d400805653611400120cc35000104d9f10000608ac3c000e20e048001e089343700001c8088081cbdf00012c801808af28900002480e0a2424c0514137f9402ae080fa99000128805e08087b30002f4803632bb000012395cc4003c0804787010f2c802001f87c0046080393d00efe88042081a1230004bc80c208001cf36a9d08060bd3b50001608007610a001480120800083101e80801a08008bdaf324480600800ad91a48d480480e417c001c0275c4000208001e70d9c408028,
  0x8017b90e3b8080180800f4d09b970809229f71c00d607b180031e08479db00038482340807edf00117c80140805ea5006d34803c0800cb500617c804008007091ccd4c80560800cb37cb8f0804008fe4d1000030814a080d76b000264807ec72000015c08025430ab8588050080065322fe58802e3ace8400205fd41c00360803ed7001160800602bdcc00041f4c7c000e081685b002ed080720818f3700018480120edb48000a08000bf02475c80120804be90009f0803e5f8c640066080763d0022a881ce321134014e093930030808027370016a0804e093c7f300001c80120800f59001220801604bfcc00120801d99019f5080200800abd0682f080160867829000054801a080d033000550801608d782d00002480bc3540bc022e0825e5f0001f08066080065502b4e480460bba5800309877f800cc08012af0017a0803c080026bb37fd88030119568014408220c10006c0808a0805a5b00417c802a,
  0x850e9f0000e880060800e096c4a3c80060fe560003a0296ac001a08072cb0057688114044c500070190110002a05f61c00180889ff900006c800e2ddb5000b2062a0c004e17db10004863b640001808de76100003080602da9b000aa025ae40046080006b0b5ef080720812a85003eac814008002dd780f7481aa0804717000848831e080098f00d5a480e2080b1a9000a98800e080293f00118480400a95fc006615d410005404ab6800d4057f800078080074b062930806c0b35e800a208053b9000b54803a0800ffb030f0080420815ffb002a3c800e0801567000c20800a5b34f4000cbb79ac002608445c10004e880a00b9358003c0800293016bf08036080856f00e16c803e08016eb009398809423b1a0005a0474cc0042080047f742038803208002a510bd0480040808fef0015fc8012081ac290005288014066df0003412f9480024,
  0x83456500070080480800db7007a30804e02cb94001e06dd98008208001d3307cec803cad5f440038080080f09044c80ea080030501d4b8800a1753bc00906c25ec010e08000c7087b5884c208005510ee3a48156b6f448002a35f94c001a36e57000700802beb02d1b080020805707016ba4803004daec00240b3c84000c080144d005a14809008006ad008e84800a1fd388005a04adb4001e0800f531285c8800e08d86a100007c8006080f74300016080c40863eb70000788012080003b1bccb4800e043da8001201afcc004807566400a20800745041ae080120800c2f002dac801e649f40004c05c4a8000e2356b4000c085cac01bc23a41c00a0387924002c2f0384003427f9cc033e080159b1c5b00823408010b10042988070080052f0415c88030080096b00e5c8801e080f5170004bc802a309eb8000208003354e7f948006,
  0x800e9b36a044800608004930099488008c20938004caad7e00120080279b0577e08296080e05300047c803008004190f583c800a080100f0fc180801a0ab5b4004606f3c0010a53b9040294080ea89003ac480180a4bc4003c0800cbb133dd48096216670001e08c063700001c80a608023c9000a988062029fbc00a81c8b44003a08006b92f5ce0803808d5eff0000708072052f2400360803607005da0804c032bf8003808012cd00ee58807c0c8e20000665d59400060801f4917e878803c0802be708bbf0806c08000610bef38800208033b9000adc80be0843e2f000258805492b4d0003604ab44008408001910210fc81940a85cc02980894fc03920f6da0004808232a5000bb0801008088670006908014d9b3b8000a023d8400fe33a598005e457fec00a40812e870005bc801c080f7d30005648026ba9970006a08000df01a10c800e,
  0x800737d6afc4801208003590063008056081d07500009480b441cfec02220a5b18001c0804369000810800608106bd00165c803c08001c92dc20480068a4da000140821b57000a28800a080091d002f9480b40803497005f6480360820a0100033080320803145001dcc8072b307f801900800fb302e39880600480d8002c40649000d8081ca51001120805806f870001495e468003cc18b90038a06a924010008079b100068480181b1cbc004208003b31dd8e880060804adb01fa04800c08054610018cc800205ed60005e080029301077c803608001190409f881520800e6b001784814808043c7000dbc803808006f10179fc803c0821d970001e4800408007550152f480200800be124098c801c1cfefc00b012034c00122cf79800100803b030039d880380804121000ec880280821301000cd8801a059dbc00b208007730dc4a081580834d5100089081240800ac10942d880cc0804f6d000450807e,
  0x2f507c043c194d5401400881c7100001c801e093488001e02037400160f8ca0001208352ab000624802c1210ac001e0cbc980028104f88005c09695e300002080240802029005ca8800c26cd4000340866bf90000a880c807b7b8004269cbfc0046080001d080015b159259003608018d1029f3480067676400048ccdb3000a26099cc003c074b8c01bc1d1e0404ac03c7c4005a08021c70821b0809c08051c1008f48809a080018d08003fb00a075002c194abc00360804f670016c08058080064d02dff080a203e3f4004e080382101e870802a08019450416ac80140800443299fbc804c08000f108002c501b715000e0803215004000802a080421f0373f480762886c00050080042d018260801201e4c400460800095119a90801208005cf004e6c80ea0801d3904093880a80801675005988814c03907003dc1a7e58002a08018c1025ac480200802ee7005d448010,
  0x817b87000834808c08ac3d300008c800a08027730012c0800208079d90009dc801613395000180d6da000601801200062080456100235480660800ad900b17080221158fc00547e402c003082599c005008002830680ec800c086e3c0010080aa81003b3480140265f4008e08023f900dcc8804ed848cc002001f70c00460804a8f00924080080cf430006608010af001b94812a2554b005fc0852f630000c880ca080ed2f000da480020802d6500a880804008000a37fce00803e74a5cc001208046250122e0801ecda764009a0800a6f00207080060801525002a3c802a08227dd0002d080e60801ee3003e6c80186fcf74000a26f2800024084488d00007880260800e9b4fa69c802407f5c4001c08118b500078c800c08002ab0094ec8044c65c9c00100821c0b00017480368dfb40007e08008514ad75c816e084032d000048805601a14401ea08008210158888176,
  0x80011b080016704035d009e08009eb00b4c88450414278001ecbfb340010093a44001207a7a800020802b4f0bc96c804607f4b8000e031d8c00120354380042085483900011c80783d5b14000a080051585266080966ba4d4000c08009f58feb0c804e37ad00002a0803e65018e3481220800481007dc8802208000950511a482c60800e6b05766880d008016390022c8818804cee8009608090af00072481f0160ddc0044080005308000891f485500a008000f123a594802408014a10016a4818c08005773e6a8480020801edd008050803008000f1057cb0802a080899500674c804c033e4c00c008001f70a21d48014082705f00010480120806faf00e3788010311c280036080110b00d554803214c1280034c3bf400030063de0004a08df411000034805a08002a10b16088010080560f003ca88290080042d033968863c0461e00012c5018c00880804c4b000a4480240802ed30951b4803c,
  0x970188000202371c005235b62000022f93e40072080007fa0cd48801e08006ad16591c8036080069d07dd1080168f1b3400500803ee7001fdc803c0800ed5011bcc805a0801d891aaed88004080032b7353f080204aeb10003a080013d04e99c803e08037f70019a080b809527b30000308186080005308000a70f7525032a712b300036083413b00024c80140231bc002a32e948005ea0584c002c137d8c0096082a98002a08000710800097cf6bed0066080332b0071088024a71f80001049a76000741e13d800300801c2700c4788066b73374001c080004708000950345b5001408daac00240803259039c8c80e40241fc0076036e7000680c40a0001e08050c9001dfc806c07897c000c468e24002208059ed0004508078058bc000020800d2100bedc801e080393d000c80801e0803a3100ab04801e1d9818004e0802abb00190c803c080059f03b6848130,
  0x3fb5bc00440800ac1163f9c8016039048000e13e8ec00661bcbf0002a081136b00016c80b20852d59000168805408006b9009d508134072dd804b00808acb001bb883cc05c77000101b3ff0004808198590015c080448403c800284d875800200abb38003408000f10482408074022178001e3cf44c003a08019490196c8802a0800a9306f8c48032080010108001cf030891000408002ab0899288030080075500a338806c081411f0011d080682edc600028239430001e08001df00849c80625323300046080189b007a04804e080006708000e90507a9008c7d5e1000300802659000d10801608002692db0f48066113f58000639ec6400380802d49003184807c039b04002a01f950003c0800d3f001248800c05e0e0001e08005815b3a7c81ce0805bd501981884200b7318017c08008f50c46d080281f824001380802597021e1080f09252300114,
  0x8d948d00002080ba0804ac50027d48202080092b23ecc8862c15277000160b7774005408aff7f00009c802c08068030006bc8006b861780028060b88001e12a38c007e0800e21044730803205be94004201a10800160800233c1152c808008015652925ac80900802831000f04802e0800011080017bd26cc100360e36dc0018080127900843c803e1c96e8000c223970000608038e1008ce480340f434400861b07f000f00803e57032330806408013d5001b7880fe226dbc021c02593c04f0080152900e73c802a98c580004eacfb54002008789c00040a915e100000c800608002810303f0801a0834b1300026c802a0801e3d01b4888096081ef250000ac802e08000c108001371f3981001e0800c8305dce4801e080c091005748804a041b9400480800c7703fbfc80040800c2f013dac812608019a304c4d080420ec154002002af94001c0800c89891384800e08aa0ab0000588016,
  0xc187e0004e08000111b240c80200898177000034800a0801c99088e908026096b77b000014803c2a0364003c080161920e7d480400800be1010254800808083b1006fd481d485e72400fa743cb80170080094d1684488006a2418c00129a8bd8002e97ad54003c080019108001d302388d001e047fe8004201b6cc0008bdf45400820801cb5049950802a0802fdd03f9848026080011505a83080483636e0003c081897d000538802e046bcc01744ce68400140812e050036a4801ccf9504019e0800185020868825221653400780802303019fbc801e17cc28001a15be6c0028080285b009fb4801a0802e93000c8080300809f050032608024b733b8004008ff5e3000018804808000c108000ef07249900e60579f4000c083e240012079f40000c074f38004e07f88c0028080206502c844805c0205b4002a080b33f000490805a08526fd000274804e,
  0x7f404005456ae1c00e608022a304cb28814a0806c5b00262c834808261c013609f018001e0f8d840042080058f0a0fc8802a0827d610000fc8030080010d120ffc80120801c8101d190803e08030cb000d0c802808007bb0025bc809e3b5af800ca12000c000808017ff1cadac802208001f71d64c080120804a8900120c80200800dcd1760b48052074e0800625e214c01180821ed70001d4821007380c002c0817ac00060815661001f4080760e2c74000208002cf016030804808e5ead0000408024080009508002a101cc49006608184e7000a64804808002c501baac801e3319a0001614e404001e02d678004408009e3013bd0801e080a5e3006d0c815608001f700af5881a408411bb00004080f41d2f380024087b69d000030803c1a2b78000608003590150cc806608003fd369540801401dcc800480800b15001a08802e0d5ad4048802c5240136080002b066d508048,
  0x8002e76ce4c080485fbb300078080425504f74084880803ec90054b08022051c24004a1c1ea800540c0770004c2302c80024083833b00027080080d1e40000a076b3c007a580e88001c0a2780003e01be0c00300800f2905dd6c806c01d7f4005a08014e700188881cc080005308000950e178100720643140008080311901bc64806608015c1031ac080d808050710005f0801608002bd080037102a48d047a4f7cd0013808050450070808066c1ee34002008006171cbb5c80546218d400b4080080506dd2480ae03177800067f17340018022a5400460800a63065dc0803e7189940006080338300098880360616cc0028080247f015e1c801434e904000a0800a31013440803808684f1000050804608000652f04cc82120800cb300e7e080ac0801acf1def38800808a91290000c880120800097080010f0d03c50096085bf390000588048829d0800182373e8002e,
  0xfec4400220800527004710807803258000020800ae5001f9c804660baf0010a7a0c9c0508453714001e1df910002a1575fc000eac2c200018080099b019f708004dc5288001e08007b500983480300800035080009706f66d00960800ddb00ea60802641707c00420839e750000b0801008004a314889080140811b810041c88030067508006a538344009608000b502c59880080846abd00035880ac3d56c001b801ce100108037cc0002831bdb000aa01a2f401a4080082900f3ec804c08033a1040b548024080357d0010a480360806b9300ec588032539adc00e408006f10051448060080521500e03c8082452ad8006608003c7005c1c82de0801b2f0173508040082d845000b708006c65ae40032214ea000280802b69085ef080440308a80010063348002a08002f52b24ec8018a872840012216180001e08011d149ae148042,
  0xb9c9c01ae0803b39002dd8800c080286107f1a080320830ea50000d4801e085d0ef000100803c83f6d800640800f4d0045c080120a75ec00020249b8003a080076d03980480240800c0b4f67ac80066b7030003c451308002c5800002c5fc12c02e08010910028a480b00800ffd02b37c81921627a000060803bd10004f4801e080035b01a19880820803c4302640c8042023310005a080a4ef00768c806c0801d090d1b2c803c141d2c006e08003a1041e3082b8080067fc5b9008216043cf4022e793498001c08010b100444080180234900066080013d08007d3011d250018bbb744002a0801529007bc0803c0801855023e38802a091764001e080037737f5188032029bb402aa080035b009000803808021a100a910801608020a100cc6c80022bbda000280800443004d708050d0da10005e0817267000324801808001d340146c80203a18c40108032ecc039a080008b08001330dd4010026,
  0x1674c4003c02e45402f202af7801ac3c6d6000b41f4e8800162fad5c001a29c16800723c223c0016049f08012c0453900024082d121000168803007cbd8003802b328001058027800440802a9d0462108052080012508001370f6505000c05cebc001208004e10d7cd080180a8d2001aa0804dcf0003fc801478bf54011a086716900007080c40811953000f188114051f0000720829d230002ac800626f3d000509b1250038408010250054c88178080010d0208c88078080062f002c888020167338009c08015110c8890801e11c74c00280f13d4005008020650028f48054080f1fd000e6c804e0800eef45aa60819e4e413c001c080017508001c103d0d500020e93f8000a04917c002408415c008a08020b1074b38806e0836c050001ac80a2080059900b2e88160080007f226038806011df1800240805107000510845e,
  0x8001915df094805e0805dad000468804a08033250060bc8016048e280036075d2c00020803661052198805a03221c0012080ae8b002110803c26150800ae0811eed0003bc801608035ef030f9081c218507c001aacfcd800a811e3180066080279d004de480b4080327501bcc4807c0802a730276548042080028300acf8802c0800641029b608030245600004608bbc7f00006c801a08077ef0065c0809c08030b900053880605046c8004e416dbc00fc0800eb101ee9c801e237b48007008037f70010388204088c12b000030806608007cf4bec7c8026a78f18008801af5800381a1148028c080041b08b4a081dc0801c0903c788800c25db900004080ebb700085880506a87a800220819f150003e480060d0ab800180813163000108803e0d3504005a08021d7033b0880488d8ed800283494e800c60bb13401ee117c700030191ff0007e,
  0x1d9b4005208003293c38b880a808047c3003cd880480800305153678843808000e50273a880200800ceb0018f8804c0bf460006e0805ca7003e248022037a40000c080266f007428801e08033d300f81c803208008a5022918807808021590a4668813c019e6001c48f8b68004e028dd4001208004a94bd25880600802c0f000718801c083cbfb000120808c034ca8004e080079f003d54804e0823eeb00007082040d5428001003ce880036021b94000608003c7123bd0802a08408fb000234801e08009f7004620802001e5e000220d87740060694a7c0062030fc8017a08000c503201480de02f1f801f6243a5c0080080f1ed00092c80240801df900195480340800599083874808a0801567003288801808004c704fd28805a0800751070d7c800c054e1c00302008ec0074080358100050c80220979b0020a36bc64006008006fb002db482fa0801b31005ce8807a,
  0x80de7d000bd08038733f40000c080021d00cd78804e32c884008402362c00f401c53c000608003350bc250820c083eda300008880f6b65c9c00762360a0003258af9c001603a110008c08dda8900002880947bb190001408012fd0233088042080c1e100047c8058664074001e297e88004401b170001608034bb012d14802a080035502055080120d5bf400da05d908021408000a70755108032645af400d00800dc9022074800c080008b0394748006078f18006e06de4402160800049289000815c081880b000fc8801808644b7000038803625171c00640dd814004807bad4008a080013309c840803c08115f90002b880e05d1dc800700808e01000678804e4637340012080041b176e98806e0800e71182554801c080cc1d0010bc801a108760024a08000d3080058f0142bd0102c1d178001a08e08cf00001c8036080328d010238801e,
  0x805db90210848032084fdfb00019080840825619000b38804e080063d005f8c8046348780005a1b9edc003c3f37d400120805b0001801f2000006080037300eba4801a08005fb69fec0802e080002508003e52740d5000c080fe7b00051c801223d8b800360803f3d000e1c803c08005dbaa7c6c800801af8c0246bafe1800a01fc1280030373008001a215914008e0281b8031a08006c5003b2c80d00800277019644826ccd3acc001c2d8ebc000808e3011000044800413902c001e080018d014b808048080127100eeb08026024c1c001006537c001808002651260b4804e08010211b0288806e091eec006c09382a700001c8006b2ade80006080f0e30016e4803001f7b40022080b2a900091880bc08002e7a8e530820a20db5c03769001b0002a08006df01e2948008080051b040034800a0695e8002a578c9400120558600018,
  0xccdf8013a1eeaa402621affa000142e9198004c0781e0003c0805a290177788012426ccc003610699800385c8fb8000a0a51bc002a080094d184d40803e080065b007a0c80240861a9f0001dc802a5b2fe8005e0801ea1001a4c81467c7fe0044a96dc5400607dba9c00be080a469003d50800e29ae540090053e04004618000173fe178803c4e7e3000500db5f0001c0779e8001e0804df900f0b4811a138a380008023348007c0809ca30019808032080ff8500052c80781e3c94006420340c00420804c73006ea08036480e94009c08001f7011454800e3dd4a00010041a00001208060cd00a3a4800c08003a900b874804a080052708008150040d1000a2f388c006c087170700002480b019badc02520824623000a40840e080042708e9048156764e78002808a35a300001880080809efb0048088082,
  0x8021b5006da080c00801a050321e082760f79cc003008441110000948064080133702007c80540800577005f34800c07fefc00060802c81004380800208e1085000034805a0e4428001e0309ec002808026f501d3dc805c2351bc00e2080035f00b7c082b410085802104e75c8005e0855c3d0001ec80120289c80024a7d5d000b608001190c4964809402b0a40050080357d019d8c8066080159b006ef08264081056b0006588006080c3130015ec80040802983047c94801e081e701000108802a0800257015924806e0800d0f001438802e01c32c01020807861001f988050083b18b00032880400807e43016ab880240808fb9000c00801420d008008e0471e4001e0800d0100348080e40802a83003498801a051d6400b2a7052001e80800e5908039082be100000d7e50ec804c083b7850002048032080024b078248802e0800fa101530c8050081156f00482c802e080102b007080806c080011b0800313039c790048,
  0x82cd910000b4802a34d3b800480f5658000e02aa64002e7ea2f000320a601c00762c36a0003e1fa2cc00d8088abad00006480d205519003d80915a4d00002080360801a110035e4802401afd4012c08001610114bc806c08004d50121f4801208036e9003958801e12ca3c001c0800e7d01500c80660bb968001e0800a6f286a7c802a3b443800320ba66e5000004818cb89c3400d608000e56f6360803c6781c8015c08003f1012ed08018169f800056080268f000c948034338f94001e2d6c3000060800d030436148056b41198004008007510c4038801e8ac89400240804d1b00204c804e08023a7002f888224081393f000190801c0805701007308807802b998001808000971853b880662e7784003c2edb2c019808005092688cc80200c822210000048042080033700d700802241b71c0086084749d0000b080360801f97002bf48132,
  0x15de78016e0262bc007802550c00380801855012ee4805a0800cbb006658800c064760001e08000717c71ec804e08081430002088004082a6a100054080d2080b01500a3bc804214ae8800200804b0700360881840800e75003750806808028810ec300802808000df2a91b08464080e8bd0018e880060bdfd5d00000480120f1c28002a35e9b40058523ca40042080156b13d3708002080149f096fdc8040067b0c004e08018e50b03d08062080147500526c8018080c371004dfc80220801d9514bbd880a408a74c10000d080c6080a0750055b480ee074628005a028f7400140a99f40066082f9ff0002808154347088028808190630000a8802c02bc3000826b6dfc001a75a8880016,
]

theorem S0 : RSFrame.seg 52999947000000 52999947997336 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114414104500014514500114510410514514114514114554544555510545554514515105105155545151555104555555555155555555555555151145554555155555555555455155555544515555555515555555554555555545555555155555555554555155555555155555155555505555555555555555545555155555555555555545555555555555555515545555545155555555555555155515555155555555555545555555555555515555555555555555555155545555545555555555555555554555555555515555555555555555155555555555545554555555555155555554555555555555555155555555555555555515555554555555555415555555555555555555555555555515555555555555545555554155555555555515155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999946991808 0x0 D0 7536 = true := by decide +kernel

theorem F : RSFrame.finOK 52999947000000 52999948000000 52999947997336 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114414104500014514500114510410514514114514114554544555510545554514515105105155545151555104555555555155555555555555151145554555155555555555455155555544515555555515555555554555555545555555155555555554555155555555155555155555505555555555555555545555155555555555555545555555555555555515545555545155555555555555155515555155555555555545555555555555515555555555555555555155545555545555555555555555554555555555515555555555555555155555555555545554555555555155555554555555555555555155555555555555555515555554555555555415555555555555555555555555555515555555555555545555554155555555555515155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999947 * 1000000 ≤ n → n < 52999948 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999947000000 52999946991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999947 <= b) (hhi : b < 52999948) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999947 52999948 RSData.cov b hb hlo hhi
