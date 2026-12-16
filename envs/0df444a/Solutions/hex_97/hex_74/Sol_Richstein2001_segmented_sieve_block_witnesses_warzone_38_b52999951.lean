-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999951
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:53.153231+00:00
-- url     : https://prove2.me/submissions/71896d89-853c-46f8-88c2-34fa2134d428

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999951. Every even n in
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
  0x811f6300041082ca08010b1118afc80585fac8400060800191072a20801408004cf06293880a2080031d04c23480de01ed8800160800a1f00720c80780990d5900000c800e08008f9005c008004023418002a0800c61106fec801a03d63001060800373260364813e063a38010208b94400fe08009050095688006082cc410002ec806a152e980006080f4090006cc80121408c800140815c8f000830802a080003d08001cd05da0d00c65d905003700800a93036bd082ea0a3f6c0060080443f002864802a0912980052081370f001a1c80262dfa180060085a10300009880f403bfd000089088a0003a0818ebd001044803608005c9014e80805602d5cc00b40819b0b002324804c0a50240042080006108002dd033db1000e060584001cbf253c00060815edd000210802a9f9f840002080031d0e0468808414dd30002e080753d0015cc801e26ae5800140e5150162c,
  0x8000e308000ef434c21004e915f1c00463465a802dc0803e81000f0081d00802fdb018520800608040bd0014b48018083cb5100005c802e0804db3000ac8800e0800a75050fd4802e08006fb69483080aa0800fb31720b48036080067f019f30801e693634003a08002e3048ba08026080078d0024a480302693a40028080113900c1bc80420828ae30007e0804208039bb001d4c8012128fe8001e0804b6d000324804a08129e3000c98809420184000f240d4bc014808008c33d2ad483780f04bc016eca4580006208014b7039a4c80de080401b00610081840800bc324b1d880247425f00098031d80005202c5d4000808068d1014654803c030a340028792714006208272750009408028085ada9000090803e0805fbd00085c800c08005270899d480700801f390738548018080037702202c80200800cfb015fa481ea0801c1900106881ca021344007201b8c0021c08008f504fac880520234e4001a,
  0x801c27001734817a01ce60007e080135700354c80c8080175d001bac80b83f8bd40104201f7c00ca08004e10082c8820a33eed4001a100002b777c80802804a9d0001a080cf5f00628c80a608000ad24ced081401b80500018ae4000000665156c00360800e21003e788012080ada5000d3c800a0800d81003150806c080229f0134e8808630cbd40148257e1401340801c45005dd482380802159000984802c01d5cc000a080065313999880200821c01000e78802e080010712d11c80a44244fc00940805bc902a8ac802403090c019208035c3012de082a0080c3110017a0804869b0d0002608000610416248012080062f440a2080040818c7f0013c8804a703e140006124e88001e08010a3021bb4801cc6e48400b0080148d0dfaec800402904c0026080ddcb00037080828a690c00fe0e389000ae08639310000bc809a080010d080025701578103202691400030,
  0x8001fd01e4b080446f68a8000494e84000302d50a000500800a850323c08072b548dc0078081659500010c803008018850144dc80460800115ba0000803e08ac4b100007c80b80801df900d164818289cc3000460842913000084810208001c90800239021a8101b001f7a000c60800eef28d97c841c083e8a3000214802e0801d7b000f008014189ef8003c080076d013f6080181802f00006044c8c000c38a15400e20397f8002a0ec0f40078ac75ec003c15318c002608002e3012dc0801e21b2e4008e080045d2a69a8802604471c00be034b60002a55c5e4000251fb980214072ea000ec08003a901182880dc043ad0002c08ca88003a3f9084006008003ad0051fc802408335ab00072c81280801697000a3c8052080035f01b0d880240800061889e0080140810f1b000248805a6db97c0042080e375000560802289d7d40084,
  0x8052ab01012c804c0801ecb0d5e1c80120802ba30017a0801408009a90085b88040080040f0069a8807e036e64000c082157d000564800e1222780004081a1c50008408060170d000068080310300223080be08003590086dc8212022450045a081786100066c800c08009d92bf89c8036088908000e080018530edc48012502eb80046080062f067584800e1300300024080016f07956880587d36b8014c022ba00022120d8c002608021e9037150800c0800bfb7d3c388018080015100d618804808333800b408002392f50d0807002f13000120384b4003608007e115006081faa45c0400b40822e730006a48064021534001e080160f047f4080a40800097080022d01a8a9002e7c3f44000e036c8002103217a002580803a2701e650801e05e3ac00820800b1b07df108080082f8bd000050802803d4a000e00800b5700c820801c96e028000c0803c1f0016508060,
  0xbf8f00280075bd004ca0801727006b84807e08000f108001a3039f810046083dd590004ec802002c8dc000a080cff10002a080420817b7f00026480022ea6f8004e0803dc900355480a6080025f03ebb0808c56e1f8003a0968640012080016f07f080805a0e07cc001e08031d507797080449673b80010080028707498880144e98c0000617ab2400040a6496b00000c80420801f51013d58801e01cf5c00320a8f980052697fd400ce0daa68016c0696f004161ccbd402dc040bdc012c64e664003a08007eb0429c080183058b0004e083bb1b00003c80480800da3002a248006083dfaf0005888048080006508000bf4c6e190054c6daa0000e01a56c00285c8eb400e6083b3f9000088806013c8580036080352d000674808e0800779033720800e3e8dbc00040800fd94c893c80240800b2d34323c8030081669f001f5c802a17f2800212,
  0x801a230047f0801608003050535d4806215c9400004080077303a398819208011270fa764803013ab2c000804b3ac001c1f3cbc003e0801da50027b08022080002508000c1066b7d002c8c545400b40801181000cf48078080e9ef000274800c01af54004e080010d044998804808023530a07088012083eb85000484807036ca2c000e087b4c700006880f4081e17b0014108072561dec01560801bd1187920810a553afc0262082d1870000788078069d980062080038f964bbc80d888019c006a469dd0000818800000900bbd6000de08005cf15641c806008051970002bc808a099370004c1dcad8006e02c2dc00cc0801e2b00764c80ac034cec0012080043f2240b880180800f6705b2d8806e40c72c00120802cb3061198800401f230003c080118d0010388054080670002c1ce8d8003c08001d3080037700e661003477a6a800c80cf56800cc,
  0x3d598001c08037a900d710801e0801c3300264c80305f3304001e08005f3009a38807a084a16d00028c80ac35cc64008a080ea43000108800208018d10c57bc8004c4131c001e44dab0000c04f12800300907afb0000488018080219704ebe8800c100002f2dfed0801e08007618e8a2c80360eecf802d226d07c01c2080095501a860824c080009d08001cf1ae7c900640c69000024c1909800129c030c004801e6b4000e0807ced0031e8806412fba0006e281ac4000c2cd314002208002772c08c880543df140001a0929f8b00004480220b860800680810525000b4880c00801693009b3880a608066f5003e1c804a053a88006408000df08002090284d10008261340002a46bdb4008208004b1035b088030080015b080055d02266900300800d031a6e6880120803a8700075c80c008012291d6e7483b008008ef01bb2c835208001df12b400800e08015d7000de48028ca2bc40032,
  0xc61d4008608001b108006c500ce210036040dfc00780800fb30036a4800a080085109f0f08020080928d002a1080b8080479900420080240888a800a4096b2ef00001080102066d00044534268017e01b6b4023408007db05e7dc818237d1e000540b6359b000008801608007b500495c8020210d0c0046080214f077f40801e08001070154a4800208000df4ccb808054080008b080014b1a7de900223418ec00ba5050e0010a08009850050a4805808a37ef00005482ae0800b5d4f370080040800295374a188002081e61f0002a480305f7e7400520800175080060d00a83100bc285db801985f17e80390363ed800240839f07000620800a08487610001ec802436b79c004220000035b3100802a5153340012204108001e0800ed53fc7448008070ad4007c08003290800617005c4d005c066acc012c5fac14005a660c8000ae08006a17f4d5c82ca0802eeb0104b0809c173e8800d8,
  0x13d35000360804c790024ec8004dd2a4c00360803cd1001830800808001cf08006a3008201001805b790004e0800e871d739480301494d400c60800a49693478824a08d03c00e40e5cec01a0085dd4000a032dd8001408031390078b0800c080229d002e1880181047e800360c427bd000004802a0398c8001e082270b0006a4803cd9f90400dc06f5f400080821ce500120483de9fe3f0001e08091f3000bbc80160860e7700007880320b02ac0016286c6800600800f31624c4880060805701001314808a1c7778007e2b0a64000e0802c0903bbc0801640c26c001e0800abd5ba1d8806008002d702f8c883c2cc5924010608008bf57b35880180519a8003e08005150426bc807008005f301ce848026604af000044e2ad80014080098900698080461406dc00b03f050c01201b90ec003c08007791d6314823e1a2e60011a,
  0x14d188004008003478759e88026cc631c0100123594001e3f3d8002e808012df0cb850807a5e5004004c0e89a4001e48370801880800a971073d8826408500930000708064086a75d000048814a08006df022e9c80060803c89000e888012080013d074f1c80320844a000103bc1000044081a4c7000268803a080771b00e394803c045e34006808013d900db94801008003f5040164803e039ca0004e080027702b19c800c0cb5b4009c08016d303c3ec80de080d32100020880460337d40032085398d0000c880fa08007cf00477c80bc080024120a31c8024052034002803fbf400f60800115058458820a08006858a9f0c84020772800114c7405801680ea55800540802d07004e60800286d454001e08005030064a0802a08333c0048090824001866af34002419072c004e080020b036908801c0800f5b014eb0812c080746b0029b88014,
  0x802bf90024cc804e8bab20000c683f580258045a38001409b5f0008e080df550012cc802a08000896d5840802c080079d016898803c06cb9000ea0801afb000c64809606ba50008a086ec4b00008c80fa08002572052d8808ac68a2401a00802e5b009ea48036020b28001008014cb0088c880440805d6d003280802404149800040295b0004808018c70016e080c61c86fc002608003970379d8806c0805f7b003650831ca73748004e304d4c005c08129e50002a480b408763e70000ac80061123d0001608011ef03d6ec80560593680064217bf000a40806f6500503881e6080010708003fd049f6d01f60802d9d0159f080720e5c7400360800bcf006600803ea281f4000408001af2376e4803808008ef031754801c0b193c002c08414a700020c8028080201d00bd54801a906368002408020e3001b508004858c78002c080172710fc1080760802b99059de4806e,
  0x801e01001c74800e21bfa8001c08079070003c08026ccffd4001640a08800bc719e1000283f34800038080048110679080227ed2b4002a08002f50071e8805c080002908000a708f2c1002e0800c2f005bec800c080035b006504800e08151450004f080d008029a10db1b08042082d323000a7481dc48d71400ee08006070835388066030fe4000609bbe000500800089023f00800c08017c9003ad8803c080269f001d9080760866b7b0000b480203c2eac001c08003fd006aa48002080b281000b78803c08b5d000600806c5b00059084300e8ad000d4080349d02a658803c1421f0013608015970c4b9c8024054f6c001408003733a78c4800a0813fcd000de0801a98d194000a01df28003008039ef022f98802a05f13c00500e87cc008a090d5b1000010806c0804e4f0012e881e40803dab0457b08072b42664007a245018003008073ab012658806410f050002a,
  0x8036350294b48008af7a64007e080078d073678804c0704400020084cf6f00010081a408059e301efb8865a5f8f4c01fe0462c8001848a11800660800ed104c6fc800608001a58ab600800a8dd1dc004e1a6b50001e0c75840018082466d000abc804808165b300174c80180807f43016d0480189aabec001a027040003408026050079688002082b35d0005e4800a41db40000c08001bb5390e880060800be1033cfc801e0800065080042704092100ae0819b79000ef48018a2249c005418fcb40062082b2d10002f8807c08018710d8b10808a0800a130190bc8116080de5b000230801e06ffa4040008045f50032f480187d81ac00b4084666700009c803c46f2fc002a080008b08000f104a9710002409aa400dc0aebf400bcbba1d401300800713026274807e1399800048080d141008af08050082bb5900007080ba0800c9d00796c8024080204703e7d4803071d64c0010,
  0x914c0b000040807e0c8a1c00880800e21029f7c8080078164001e08009a301b42880be7284e4003e080011508003b903f2010034080c0b300487880240800ed10fecd0800c08029d500ccd88026080019108003fb02546d00048919fc004e080029300acf880320991e1f000014805e1f65d800c27f723c003c081d98d00128c801849847c002e08004690073e080a218cc8400088bbed4000a081b4150000d8800e080079f00b35480b21795f8004a081365b001654806008047990055dc803008002a5023a4c88580801d7100d9c4806c183dcc00582eacac00360817e4f000f6080aa01de4c00280433a400140800b89001c24800a080187f0130808038081479d000f508022080d4830048548018080159b016824800c35a5ac0012b34120000c08099f1002148808c0801e6d007df0804671523c009e080d7b1001b68802816e2b8002c0805beb00034080163ca14c0038080346d01ce1c80a0,
  0x8277f801fe0801c4b0259b4822e08012d100692080e808006470a2c90804491b2a8001c0807f0000c234be800020392a400464fe3d800440526a0000a080031d58c56c8006081e911000300806e4ec86c002a4bfd700058d7baa000060b48dc024208022750868f081a22fb6ec000c08017cb0019bc800608035ef00118880180800557401b0882ea080bd4100115c80ba080810d017b3080ae0802c41000d6481361eca380020a042b8000a086b1cd0001a4801209f990002c02b7a8001c0488a00012080d7ad004b0c80500815b3300034c8070183d8c0012073c38000608003ad4a1414801e080fc9b000330808c0b2bbf1000008802208178bb0001d481a0046b34002408002c50800427005e9d017208000df052f088494080004f08001f7062921001209c9640046080cc23007170802a08e9f9f000024800808000e901b1ac8036080043f00376080100803805056f408080,
  0x800d870040ec80021c52b00028081f97b00072080027d867c000a0804c2d00af0880140801eef001be0802e08147790000b4806808004a300377c82da02ba4000c208004ff06f8cc8132923188002208048e50010748002080005308000c70327d100340801ac9002958801e0824d5500015c80600801f7b0345b4803c86064c001e080022301a50880420abe8e900000c801201d430000808149a50008c0801c1a6d48004a061504017a6b440000f4080189d1827a88122087326b00005c826208003d7004d70808a1b2db4000618ed30007a08003b30e9f5c8030080074b0fa06c80661d24f0010608001610afaac8006080092300c3a88078470f88004a579e9c00f64aae7801f603d554006c05eb6c00060800c3176c7e8801e02e7f4006004aed40018080254300101480800807877008abc801e08004635789f08060089450001801e6a0003a023fdc013a,
  0x9ebe80022080101f001d7c807e538ae80014495cb0003c08009499c761881d2042d1400c2080136900e39080f6321a94003a05ba100110125ff00012080dd5f001dbc8012088490b000118803621491c002e080636d000b40806c20c7a800609504180062081307f00310c833c8daacc010808000e90800bc805a131768003a033924004208004271edbf08006080062b013be4803001d3f4005606ffc80022d81b24002a0af980001a08007db07baac808e0804735000330813408009050048f882f2084c06f000204802408002e3005e748066027bd00012033c0c004a9f806800040837c5b000150803e08018a709d9cc800a026e80008c08411d700039883000800c611c6c4882160800eb90029bc80be08030fd001ec0801215453c001e03b6a00012080095f04119c801829b68c000208040610009988022100002b3041dc8048,
  0x7dc59800bc08002232e1420823a336efc0774080058103a28c80340fcc0c00a80804e53001194804804afac00020371080004083788b000570803201accc002a0808b0d0005c8800a253dac000c0800d8158a0f4803c0e00ac001a0800e6b003fe0804615af8c004808005510ce70c801809ef1c00321da8b000240812e1b000118803403d380007a08040b10061f48004080c98900081c803809c334001007e1bc0546082d5d500061880540800b2d00b1c080381b431002921377b4003611ab4000124e4cec006208b89ab0000b8802403e5100042720c7c00d20801025009da8801e0251d4003608011690011c0800a06ef94008a155d180026082a9790003d4802a0805491000818800a2b5e0400380391e400046c2ebc00264f5ce00066cfaa0c000a21b04000560858dff000034801e,
  0x800115080042d0140f100ac080dd53002e08806e08006fd00bf14813e5483000058080f87700165080fe0801cc91cf7d480a20805e130250708030080033715d9f08046081e940008b9a244004e0805e4900270880be03786c001e080041bb99dc0801813a130003e058834003c0802f29029d1c803c03853c001e0803437020ae881fc09421dd000030801209f5c4003c08b87a100003c800e081b92b000368806408004c100453080c2082e219000b2480f696a10001a2080a0f1000204829608007db002890804008003fd02a930803e0350fc004601bfa801f40800125160ee0804604590c00a8080335f0160ec802007a29c003c080096b00231480e8353e2c000252a0c80036081790f001754800c221294003a09d8c0000608016bd009e0480243dc50c00500842f5300008c800c0881d4002e09a26bd000018802410395000180801b9d001f2080140df9880010,
  0x80008b01e00080124ae9a40002028168001c519ea0007a0801e170054c4805208013df0b50f88038080052901b60880062e2874007808100a500467c807203b13800b8049518001a08053db005bc4800a08026dd0012008038082328d0000d08010080017b00fa50806847fba0007c0802b6f000768810a0800d81005c0c838450d82403240806217000b8c802a6adc90001c08011d70ad328803808003f510760880a0b00c580018752748005408318c50003f080260800fef0030d480a00416f40036080c3a7001998802608055b100176c812a08022db00106880021daf1c0012080014b02c1508040081689d00015080060803a1501ae8c8032075080007c0807d530005b8801e080029300cbc48030081002b002fdc80bc08016250018ec801c080009716fe84802c25dee400640801f85015bdc806c1f7a0c015613c728024c42630001e8146a10008e080f25f0023648032,
  0x801c810c80a4801e020d8800900801e95015d7880040c99c0013422f58800180808785000b3880e480b160042c08000c50a32c8823408000b503abe0803608013eb0019e48016080101f023a78807a1443ac00a005e14c0006080a8d7000df88056080037707f444802808023f90d356c8030044dfc004809c520300000c801e0800025080015132d9610018b1711000540631680008080f0770031d8803a08001af00894c8086080483d044c1880760800eb90035ac81260cc7800308080565f016850802229d9cc001454a90400461960080012080ada10006e4806e0802273006458809c08018d703a4c0814406843802460b8abc005e5ce650003c080213503ae4881f4152270002a07fdb4000c08020fb0084148028097ba2100000c801e0246d800241f4430000c0815f23000f788360080545f0008b882360807a11004754801608000c108005150266a10008080758b0115d08028,
  0x52ff8002c0800283034340801008002812e4be0802608030a900aa9c809604a00800520d0854000c08b92c005608003050a27408010069c600024080051ba5061880260800ec332c714809c080110b01790c802863e0f40056200788001c23b560002c0804453008998802802fa4800620805281000f6480a808000c70857e48070ba55a40066507438008a080009708000b3c2eb9d002c0800419007cf4801808d064005a080637f0029f8800a080903b0008dc800208025bd0045b080481dd4c0001e0851da90000748052080169703f8a08030294180011408000e9136c98840808005a71511e88032bd748c01420802f1100312080b008001070152008202081875d00039c8084087a4d300018c805a0843a5f00024080440e898800a80385b800400800e35001968800604fc2c002a7b364800020802ff50204d4803008003730078c480100817a350001448084080a5e300c06c802c,
  0x80062f02f29c803a080079d1e6648802ca0f120002e08000bf080024b02b86d00560803ee1002b78804e100001729b7b480b208001c10800409031f39002640ea7c003608a959d000020802a08003d700b2f480a00a7dccd00000c8008025edc001e415e80025648f7ec02f66a3e5803e4bc7ce0002407c3580054083f0c1000070800a080b111000714801e117720003008007cf00ee8080300aa0a00020290f60007611ccf400a42f5294009c080001fddd2a4802a08024f70078e08010b9970000542af798003008468a10002588002475214008e03d5a800361f38cc007e272f700026080169307cf348006080031d02cfc8800abb544400720800043037f208030080020b013740802008005a709cc80804619ea44001e0c1428000c0802db50161a0814a778104001a08009f70112d881d808011c3268d28809c0800029058d7085a2080c97900422c800a,
  0x81dacb000124800c0ab244007e080239508e508804e080af570048ec80a201c31800ea0998e40102080153d002e0080ca3b5f5c00fe0897fd300007080220804c0700bebc8026080dc99002c6080d008003ad226ec0820c080a5f700ba0882c2080009d080022d164f950002082767f000460803a4ce054000e1c35b000580810993001860804e081719d000ccc801808b9599000084807e3d9d28002a6f41f40008030d84005e0829c230000a8801e0805aef00033c80800da0fc004e082bcc100016080161639ec006208012b9060890815008000fb026210809a02d9cc02c608001f3924a30821408006cd00dea8802a08395cf0000cc806e223538004812a88800b80b83c8008c3e462000d802129000460f03e40042080184300096080180801f7b0201f0801208001b75d63fc80780802309023364800c08007f701ac7c801207e5a000120a90ec0044080c93d000afc8084,
  0x8047e1005c7081a601afcc00760c3138002c0800cb9013580803c0800427016ac88016080587301b03c80081ea09c007608002ab05bfe080c210946c008208074b70009a88036080254b000d2c80060802f6f0015608030080025f15048080ec08002651083c8805a0babe5f000004819e080dc6100486882a614f53c000a0800fa7096e88800c083f209000540807a2e49fc006a03cca800180800269adcd1880501001480078027748008836c4c8000c0800853013b90801a0718c400040803ebd02c274802601cb88002a080048b041374801602a9a800f66fdac4027e263ba0032208226f10000b480c6080020b00f5d0808c357b38009c08002a501a08080100805afd000960808c0801d090010b88072d0d9bc0022080302903c4e080901c380000060800a970040bc80985c6d04000a0803707026f70802a0ed8ac006608003a10199508060080cbc3001ef08002,
  0x26d9c014a080258d0068e88014082050f000110800c186bd800ee8937240024085467f00006c803e08001990fe8a88012035114002a83e640001c080092b0059e880480800761109c08800e07d9bc005408015f70014a480880801e4d090cb480141edb5c003038e1fc0292080491f000528863608002b300594c801e0800745018ab0803208001df0743ec80220802f0b0007c880ae0806265000a4480141e6b5400240c3549700000480040a3eff700000c8002080071f0061d08052083b43b00053480020800dc71b8b588036080ebb10047b48024049894003c08020b1016acc800456db4c0014081c44100095c80220804dcf0017888038082e9210000588028080173300295880922b6a0c007608003c7018438808002e6a802d002b868004008041cb016ae8803c0e84a0002c45acd8020e123f84004402698c0012080038b004d80808ab7b21c00a00800c83088cbc810e,
  0x20940c001a0aa5b7b000008803a6ab54c01740801b050035c480cc080021d03e1e4828e080334701b9d88002080039773feac8036080010f04c168801e087d4550001648004081a131000dec80200804ad500177480b42bc5440010083e8c70005dc80200800d8b03632c8006082b0f1000080801e082fad10002a4802a08009ad00a91080a80800bb9006ca0802a27428c001e2b7ff000340e854800080800d03001d38835e653fac007a081d3690002d88018640f5800700800be1002d7880780800cc7023028800830c99800042b107000960803263001e9c800808c6c5b000014815c15a0dc005208000df08001391f5b59000c0809bdd0002a0805602707c00181598540052080052f00ed6080060b331c00c04c1ff4000208000178ba810c1721941fc0206091c6001000807771000420826c08019cf000d5880840800d13069140801c05437800240801b2509a8c08042088413d00003c8048,
  0x80116901eae0817c028fd8012a02943c006608004eb014ce880080800b651808a8801801e8080028b17488004e0644ac0092081077d00060882ee0814ad90001e4813c080b827000594808a0c5af00044080010708002690183f9001c0809395002f70802a021c3c0068081482b00010c800a04c72800140b7dd0001c18d03800623d1e04000ac65ca00020080003d05d5e08076080ef2f001734801e080004708001cf046759008c2a74200058983250001a08006fb0b556480ae8276e0020409e52801780206e800200801b2f00ab08804601b7d40032623758003a0815349000fb48054351324006e08004930149008204cc76580172080247d09e64c80720800b110048908030080189d00ea30800c88c93800782e3098001e0804b5900129c80320dfee800064998dc00345884d40008080139f0062d4801e080177701da8880ee,
  0x2a61e800a80d1dc800788cd62800520800827018e94816e080032b05a708800c080571f006f3080060800d8700fd448050088e7400420dde600042041e240028080009703807c837a080dded005de882dc0800a9f4350a0802e140a5400383c7ad40004080003b04a97c80500533fc002a2279c8002a7236c4000c08021b300c2b480cc0802b55041dbc80461c9ed8000645eb4400300800ae500cd2c82180947bc01380267dc00220807027001638801e080cdbb0002c480120800d130113b88066080118302f2a4802408009fd13007480020b1340001c01fba8003c080bb27000a508044306ae80016028e24005a080106900f708803008016d9008e98800602f55c007408001eb00d084800aa23b400036126ec4001e290628003808000e37b3658803408000291e3e4080060809f73001e2480183527ac00420576000090,
  0x35dbf8019208000c50f6014806408004a3041f1c82cc947d44000c05db9c007845fa4c0004090ce40080080e5cf00043c81a208004a9386c10815c08026cb000a688024080246b056970806098cd3000080b218000160801319393f3c807808002c59f9bc48072453480006e0802a97063acc80280802e850011348068228c5c00780815cb90005a4800c083e1b5000064801608017b90009f080020801d1b0009a4807e08008f5010e508076086ac1900008480ae37216800f00807f6300385880d80978367000018802c24a6a0006008002e753a22080060802e970099dc806408003d101338c81080802eb1047f3480024cba5800a2082fe9700047c80c4160eb4002c080011b080078d00ed350160433c8c03ce08085a30035a880600803c890038f8804e100c24001027486c000605331000140a8431500000880300870b8006a081881b00051c801a080149901f2a0801c08030950144788020,
  0x100002b1a30248036024e80004e08600730000f4801608053450004988038080213502ed3880302a7af80036080013dd9e38c808411b424000a08b6e0005409649c90000188006a355dc001e08004cf0c66f0800635de640008088b2c100001c80c42ad2540060089f1a300003c84820802afb00e37881cc491910022a0800fb301d264813008001eb038f1c8042080010f080058100f049001a080cea700047c800a0f8af0002464075800260804bf100d75c803602aa90000c0836283000058801e04e80c002e080008b0f30c0805c0802e9d0071a8800a0800071080008902ef75003206f43000340802db3003e2880b0080f257001018812c08000e9013970c0481983a000640800b8d01645880de0802b6f028584818e0819c4500224080e81bd6b0001a0802287010e64803a692fb8002c085ca29000070801e0eeb34001c02628c0044b8b0bc00040800bcf0528cc801e1aa4b00044,
  0x82326d00015c8042080016f2ad8c080b60802dc70008bc802a08002cf03da00802408010850b8f88800cacbce0009608001eb0577ac80ac08216b9000144853c1feecc01c608002c500e5f8800e03a8bc001608005d506a650802c027e0800460a49c4004808016a900210c802a0800b9b090f488014081d86d000220806c0802329017a9880e40805e0d0259c08006175a24006a08019a3126060802c036c28001202ad94001629179800900803ba7019788800225bd54000a0800cf750d4808048080a85f001110807e0843d350000548006075f7800602f53c8001802dd08000608008e10079a4805c0df874008a441920006418b2f8020a080037703227485f0080006508000830adb0d00160800bdd002838801a08006fb0180ec806c05a59c001808056b10149a4802a12eb880082080018d26ed7c807223e440003808007270a643080c405539800662ff94c0008,
  0x2c31d80026059614001cafdbbc006e08040b100fd588040082bf01000a38805c0801efd0198a082b2080b647006704807e08549e9000140837ea389bc00f60801a0300f938802a01ae7c001201b9e00004080199706214880300807a1b001b7880060a80a3b00000c800245d7d80034080004f08000fb270c010038088ef69000070802a08001b1015c5c8012024f88005e04c6ec001e081890d000360806008048b901db208090080219500e94080a8080011b26d9f080a808000890382e0805a0618cc0014066fdc035416196c001c048894002a080a2bb00069080188581e000300795000032080010f1c757c801c080556f00099c82fa08010870320708152082043d0004c4802807658400200868bcf00011c806a2e117800b47f0b00005408002951e7818802003668800f04c5b1800765ecc14006613f980001420da880006080116301147c8004,
  0x2f5524000c08003a1a9f95c801e0800641002e68800ea53acc0010086a24002c080486b00c014802e080277f00895880147f6ac0007c12e7a8002c08000ef11fc30804c08028bb00d5d8800608111df00012c805a08bf3800a808382eb0000d8801a825c2c00a008021130019d480180804d3300162c80d450d14c000a8963b8001803646800120800025b023ecc002af9430006c083d463000058801c08001a5042180821c0d171802660807c6700066480dc0803ab7001fd480180848940092463f30001e04e3bc00dc0833b9300005481620cc5b8011a0801349086b148008080c109001b74802808025f90102cc8006080020b025f388072026484010a081c45100086080281093b000380800c9d06ee60804ec3afac000c074b1c0078080044900341c8036080325d002a10807c08048a101bee8800e0269a40006080029301bf50802e0800757045b34804e,
  0x21b67400fa0808d37001350803c0c8dd8003813730800420801021006b44808208000592eb120803c0800757004308802a08139f10000cc80440880cc00280914a0f00003c8036035130002608075910004fc802e042e5800683484e8006abacbf4005008009fd735d9c8040080763f00479480062a832800060d385400d2080040900de18806e05bd3c044a0542c8016628b6e400d40805c89001ce4812408000df08002650171cd003608024f702bdd0804a041a34004203fb08004008071db00ba48800c080380b074be0800e362dac0024080038f01091c8054081b5f90000ec802a1c4f8000460800c11003354802a0800c77001aa0801a02318c002a07bfe8007008015431a962880aa08087bb0006ec81361004e8001e0800f590d0644804e08106390005a080802a1c60032aae7e1c049208050b70004a8807e081e701000ca4801005d8f40030,
  0x8015171e41ec8070080035b00c0e4807860075c0044080024b013a5c807e5bfed000a008005653ff630804208018b907146c800e08006d95ce850806004bd70005402e2880006080112700323c8004080217d0546e480a4080078b00377c801e7da790000617d13400d01a14ec00d406022c02fe72b0a002fa08003a1004b84818801a7ec00061bf8500040080f4c30007b0801403f088007c3012300096080051b1ee9f480140c6f837000004800c09ae009000014801e080024b26da1880400d92480006081b6970005648054562c44001209e970002627617c005a080049d61d87080b85cda80001408000fb08001990259e90006b5921c002209154f5000018804a04448c003c0d81c400640805a1f003ccc806808006f173e7b480a60460680092031fe400780821e4500093482c205c580014c0801a3504faf881f2080004713e55c8120,
  0x2479200026082c9db0000a4803402aa5c00120800a8bb24d188008022538006c0802231099d60800c0801ff3002c38832e083935b000444802c080214f0499ac800a0802e0302484081820cc474d000004804005b08c002c0802225046904804608003370e07d88318084a243000318818c08001bb1bea90802c08041b700144880363b713c000a08011690cc3d8802c16ece000280820d59000b7080140322b8000c0a4b1000040801391034d58802c080079d0a90f081720801bf70d707c8020080049d00d90c801008009d9057c9c804e08002a1433b3080140832e730004b8805ea829ac005608005ad03c80081ba083266f0005dc84e201d0d800040ee14000180558f0003c22a7a80014395470007028f230002c0804ac50005a880060809ef50001cc80b24b8c5800020802b69014884805e08000f1080028302d1f9007202a984008410f20c005c08006a3b81a04801c08000c5021bc48044,
  0x3383600016088223d00003c803608021c101c8a8805633c214003c0808eeb0003ac805e0803afd000468810214fa9c01200a1694003c07899c005c0802ce9000dcc80420804c0f02a550800611540c001216f240000a3791c400320f6508021008011ab05f078808a080463d0008a4816862876c004208002f959f8c0805a77fc3c004018e274000c040ca40002077810005a080f03500275c807608415490004b0828a08000fb04342c80700801a6b0570b480120801e6d0b0fb88054080aa5d00015080ce089b08d0000dc807008002b381b3648156081e0a900055880120893bb900006c80380805ced006a64802808000831a289c801e0ac36800240999000012080010d080019107e33d036635db1000f6081b77b0002f480060960fa5000018800e0800551aef25c8018a785f40042080026927d588807e08026c300e26c80c6c9b540001e08052e50003a4802a08003d10bbc308028,
  0x2aff0004e3404f4000cbc7b6400320301a800668dac54000608071d1012200800c762ce80006082521300014c802e1486800030080017f080033504b06100480800053037710808c080ba550006f8807608bd4c00247f0074000e02bf7800be080131900b6dc80480801bd10d6b24801a0808a19000668805a08001254079148048af422401aea963680168082b9090003a8800808004432e88a8839a49692c01e608036bb03c018804a08003a1005804802a0802813004b8080364d1f8c0004080017502a66c802601b1c0000a45cdec001e0814a29000690805008001f30185b080045f0928003c08000b30d34708068a14b80006608003ad01ba6c801e08044ab0010b8800a654dd40002069b60002a0801d4b00b264807e1c4210011808017c9000d20805408003a9286db884887b831800780777880130080122320f778807208064c7000a5c810a,
  0x837fc8001c1e42f000422106cc006e2ae21000046b4a380060020c580020056b58009408484000561990e4000a08004a30402008012026d24000608257db0005d08038167d2000300868a07000100801c6397c8002c080007f080033510e13100c4100001f15439882e808023510b6e98855e02ed94008c0808cc500d654805408018130048c4800c40c73c002e2cc838003008001390c7a288054080035503c060803008008716fb1c080020bcac8b000004800c037754000a080214f105ed0800e0811545000524802205c8b0004265b95c00020805b1f0020a880840800b8d15256080960800115080018d00dcf5001208b1ccd000050803c08006fb2e092880dea45da400124a30080034093953d000030803806e3e00142080334701f64481ee5534c005940806da50017c880240806f170178d080880228c0001a082c95900035c802208007b50993a8806c,
  0x5f3f400180840999000054801e0801ce1002a78800c08003d72fe2c0800c11a8b80038839188001e10213c009005414c001002c33401b243e00800120cd58c00720803ba700c1108060035b1000f0125a7001624b2524001c04d6dc00d4080adf3005714819e081d933000490820a0a258e100001480820dca280036a9125c0054080043f0229a4800608e2549000018800605175c006e02ee500018080159707970080ea080eb63002fec802e08a279d000030801e08002810087e4806030b844001808000170af4348008080293f00223c804608002b30800607006319009c08a636900009080600a15b0017a080169301be948020080cbc30007348022133908002408725ef0001b081160d1dc4007008018c7258c8481be080008b08000e512be4904384626980192080377500061c80840390a400540802c0900b02480100802cff0005ac80080489740066,
  0x806e03001f70807e24d23400041bab24002a080a759002598800808004cd0050d88058265cc800140800277080032903d271003c087a8bb000028800411c910003c0db3d80032081949f00122c802208b8c7500003080aa0627d400be080001d21b9a0c16808007eb0099f08074072568001c43ed50008c080015d21bea8819608003290123b48308090178500002c806c3002ec00e4080017b08001f70f11e50004080142f000b4c800e050248003c6a3be000180f781000160a6395300000c803628fc38003c66fde00018084ed4b00009080aa084289b00007c81e6080aca90004d0805e3a1d0c00083e4464002826c6f4000c08005931a2e9c8060080375d01a0c4811c08c333700003480c608007b5003fe883f6265f9c01481d277c00de0e2e6000062db70c003e30e88800462e0e0c00062b0ec00032b421f400060987c0d0000108046,
  0x575154004e08014e7022f50802a080167506b874815c05736c0048117ec400140bf8aaf0000048040081b037000bdc802a452a18002c0805701029c80807ea529a400840809c2f00cd04819c34f374010808006c502652c803c08002f949d3ac80140801981001f1c80360f41a801860800727017b1c85080fd14c00360800641022f208012080025105a33c800202cbd8000611c59c00541c6b0400240803ab7003e6c8004080020908003c701b6cd00240c52740048082697d00009c803e961960002e085b73b00003c802a2b4cd0001e024b7c003006f504002a0800edb002b80805c080af8b0011c8801e0831985000274803612eb60002208011e70056c4802408008530110f4800e08001af01ca3880280b1df800b64f4dac009003452c01c845b8cc022c080166f002cc485cc0804a8f0005bc803005aafc004e080050b0d192080340370680014,
  0x80065b002cc4800c08003a13cdc5c80621b90e0020a01c5bc004cb88024000230e3f00016080a6930009cc802008065e30026cc8004080100f05a36c8050038a74003453b59c003e061f1801001bce88007a0800427858d9c80cc4f7864055858c0c40082080163d005178801201b7ec00501d47dc000c0817e4f0004fc8096081c171001030802e080110b11a4d4801401f98400423fb338002239d86c001e03d668000201f93c00ea13357000ba080150b07768c804608046d5004a10800208005e700cfa480100e904c0036080002b0586808024095988003601f014002a4da2b8004e2a762c003e0c0a60005808009d900abf08050045df000fc036bd80316080030108301c80320803d3700e8b880400800a9900b9588042080085f0066b48018080005315027c800e080226300fb08800a080476f001434800c,
  0x80009508000b5c35aa10012080096b5779e480e242b028004408001b1019e70802410f70800b409ebc0004001aac000021271240030685c3c001e16c2a0004c305c580018080944b0002b880240848d1500021080f00802f2700ae308002149bb402d40836da500006c825e08105f500520880e60802d65057404805e0882abd0000c080260aac5c00780cebf40100027384001408002cf013d2c8042531988005a0803ebd000b8480600801c13078b2c81304f0be4002c1c78dc00d22e47b8005e08108b30004a48014080025101080480640801ec5005d6c8042523698000c08048cd007bc080200804577023f80806a08008dd00bbec81f4080158f07b07c804015aee4058208008c3005ac0800606d4dc0002080005909fb508040080038f0fe07080240800713007b48802612812c0018080a765000bd4802e01a5b0000c080011901baf8801203ee74000c,
  0x727a500024bb185800308a1ca80030637c4800fc0800fef002f9080700807f8d000b7080320846dc30004cc8022d826b8002c080472300af9080483fbc20009008088f3002fc080281dc9d00096080025f071a3c800e080019905334880a808011450a82c8803a08001150b2704804808033d300263480266680d801ea081cdcb00045c802a0801391005820815c07aa780336891a5c010402eb9400f4b9822401a0080477d01048c804e01eef00018080dc270004c08078190490001eb807e4001e080e8e5003338800a08000970800313041d9d005009051cd000044801628594800060800e5d007d64800e98ff90008208004b138febc80bc098ee4003008861530001548030d959ac00220800cb900bcd0801202394c002008029e90010fc801e0802bcd0256d08012084c90300035c827a08015cd0b67a8804a0807163001afc813008001bb0576cc802008050350230bc8042,
  0x80035501a2cc8744080595d00092c80060801d35004730800a098f7c0014086c4c300004c804608343f300010880120804a6b0005048020031d7400540808dcb0031fc800c0902fa9000014802281d7a0009c0807721002b9880080b133800040806fcd000390804208b939f0000548038b9b4d400760842ce9000090807e0324cc002002bcdc005808155f5000984801806f78c003e0801b6b0820e88028ab37980018080281f0775f88056083e7c0006068ce0001609d68c003c080094d32c43c80242e9fbc000e0afb885000008802acbdee4007802b3e4003a06cd2000de02bcbc017a0800e7d015d50806c0801609001d88835a08017e100125480ea08000b303d71083a2068d54003e053170000616fb5c001c080075101175480600b57c4003201b1780012080b90300104c801e0801aad0e5c48805208000f101d97c802c0bdb6c001e,
  0x56808010e3126b406d2032538001a080010f0c9784808a099d3d5000020806457ad88000c080035b012840802604111c004008000b5080024105a02500c80ccd9c0010080fa5b000bac808c085c06500007480240cb39c00300800a9700464c804208000f1026d8081180801e01001470802ccfda98000a080b7d300174c805a1834b0006c084d04b000078803208000df0584bc803c10000e5018fc4807008002392ed8a4800c08101ed0007a48270085d34048e08014bd1b665880c408000b5080017f12fc01001882bf300018080044300dce0805004c300000c08002e73f65d88016080127300180c8026080094d0315b0802208033a300e70c8008082bbd90006ac803c08009d98016048006080079d1000a880040800c5f001e3080200ad3f0007c0803ab7024e5880b00800bb702f948804008081530009a8801408378d10002b0808e146d9c010217a81000d20801c33004974815008006d3029f34800e08097d300e8708096,
  0x800a130054048012080016f00a7e08016440de40068039884003408012d1028dac83aeb87820044a0800d3d3e16248116080476f00f260800a081d1fb00069c800e083d9f90001d0804c080096b0124c88020085b00f00020880120800b570020748004119d6c0062080013d080042700d31900300801db3012bc8804008011ab000f18802050ebb80064080024b1f1400801a080189d009d6c80ae84a790000404c008007e5da7c400145172340028080023900c12c8018080233300207c80f208009230127a0864209cb9c001c080033d007ddc8050080e66f000104800401da6c001830dd94003c080279d005bec802c0d52bc012c080277709aabc80be080a09d000318800243a7dc003a085d1e50000308066083025300060c800e02a8480006085debd00013c802e0212a0000808007db015fd0803408002bdb94fd8801808001850ba0d880cc0801f01022fe0801e04302c000e2349f80010,
  0x8001df10646882ac0cd900028608037a30005dc801408003f12bf174803a08045ad007668802a0937ec000e0840e130000688004028c20000c08018c10093a880541262a00030034a40000609ddf4003e08006c5004588801e1e6e140004080092f1641b480e401e89400120bd2b80032082b1cf00010480040ed444001a080f93b000118808a024d3c00168fb4e800b60818e8700109c806608002ef06c0d0810e7d2e8c017a08016b50165e0803a08003fd0279848026289fa0008e01ac34015e08000350be3e88444410440003408000f102d0d8805a0e38a40024044afc00080804e170004648006075d40003a080095910abd480c6080000dd52dc0802646776400160520f800480800be1003cd880069bb53c000c08003df00e4fc805a08085a90023a080320495ac001c4042ec00b008bd92300003480dc06b1240014,
  0xade83800dc080a1410008a080480808995000f9081500800509a0857080de0833fe900015c81205dbc0400149ba8d4004801ac3c005a0892c2700008880889dccc803545ee750000808058df006dc080ba081e5bf001594803008009f501eb8c803c09342bd000034802a097b200024080018d08002a505633900180868d8003a0800e95028284800c2e3f2c004a031c780004080287500090080562947dc0054080195119228c814808002f501368c83140c4804003ca32d1c0018080321502d45481601b08c4000808006d900bbf4801608001df8c12108032080562f01229c803c0800577004174801c080c64100060c8042080c24d00463880c008003cb0064c88062081b6e90010dc80460813153000468803e0800c2515aedc801e08038e3002030800c6e2268036c08005c903cac080102f7960001e08013af1ad15c8012080004f080019105bec1003e1d7f4400060846bbf0001b8800a08001c10c2a2480e6,
  0xa9e2c003a08000470f726082100800053080015b048841001a080097101fb34801202a6f800600825055000ce8801806d52803de08263a100007c81b004a4140088081c8fd0004ec802c023cec00240869397000154805a01d3f80120080241700576880040d87b0005a93c1a4001a080def1005d58801016eb28008a080010720979c800618154800eaa78a7c0030080074500a2e4802c0abb9c0004080218500144c805008007571da8b483040800d850b7534800223c5780034074fa0000608073570038f4804a03484001de0bca2400380801d23000a94802202895000c008002394b66f080540800cb900ab48800e0800bc317cc14808e08080a5015f3080860dffc4003cd4a524006408007ebad943c8002074ea001060801a7b0616ec807e188f8800600820ab30008b880080692480016360ffc000601d0100032080ec2100238c802a,
  0x80308502b29880184419c8011e080166f00ed2481ca0808077006a288006080603700469c804808028db02a38c802205ce0800a8021a38003008000d301bcd8803e3186bc00ac08019930cae2480260800af10053a8803ab1bdcc000208009430033a0801c080009d2721a8806c0803aeb04f5f080720944d4300000c80142f104c003a080012505ca3080b60801aa700636481241ed734000e376300002a08000b501618480460812ce50001e0806808003fb13a11085ec080801d000348800e08094a5003cec801008010e70399cc8012087dc8008c1000c11001a0080525fc88c0018089a77b0000548068080095912293c80221875d8006293367c00be01fab8002a8bcb2400d20801ad71019a0818608d6cc00080802be7001fcc803c0800d790c1ffc801c03abfc001e080065512cf4880180800df300574880204741a800300804973000f08801e0846c9f0000448010033e7c002c,
  0x800463857eb080320882511000104802a08264070005f88010088b48000e491284003a0801d7505ed5880440802507003560808e080020b037d3480960dc57802e8080023b009e28801259592c05840b8ddf7000004804608009eb00def080260801e070027f4801206586000524ff8b4001a08037df0018588004080259d0006c080de180aa400263acef80012080079f022d448018080041b005aec803a0807e610025b0801a22dca40024080074b03d6b4808a0801acf03b5a0816608000a7015c0c802c080149937239480c4b2938c002c02260c00040801d3f0f6e9480140775b4013c08002e318c17480264df4c80034226380000808218e7000590802a38c07400f608010c9009970801c0cb328009c0f3cc000381b3730006408016b50263b88174152be002a008000fb01a820808c0800be1001e388054080021d007220816008028bb00b9a080020806949004dfc802a,
  0x8006df0367b88076050f04054003abb40030080e72f0002948008035e3c004c08004bd007014800608038350354a8803008007510079388024080e791000240802c1a2ee800360806305000ca480240397b40082080055db8d8b080381b2b400012041a740012065b580064080611300177080020b2abc003a2e53d8001803cd6801049ad3800018084bd190001d080660801bef000974809a08004550a9c5080d8080008308002b301f4a1001e0a010401ca079a5004e60806ca900034480a203dfc0009a09ed42700000c8084080388f0003fc803608052c70016688060080440b0009d8801408002e7083270800c01bad8006ad36c5c002a0800b29013830800c2a85680006080667300033c80507a1694004c078c2400080305740006db464800420800c5f00adcc80d6024af8007204cd04001231ac40002c104fa8004c,
  0x88685c0142030de002ac3788e8010a0803497007e7c805e080032b00b20880080fecd800120800e4b02c074801e08000c1021fe8801c755130049e084e7c00e4b5920c00c008d4efd00003c800e2f5db0001e080040f080042700b29d00b40802bcd01137480287f710c0032081ebc9000688801803e5b800040802be706cae0803e0f217c0018082729900050c800c08002b3903ae4801808030cb001ebc81c008005b309696c809e1c2eb000de057ff400960803bc3000ef88262085d6400b4280d0400440d4c9c003a08919c7000060802a165d8c0080080568900877c80ea080074b039dd8801236bc6c001c0803dab005a0c802008009e3002594800a08009498d60a8803c0801615036c90801801d3a00042434e8c002c2b2644008a0d11d0007e084a57f0002a4802419ceac02f8086c43d00005480e403bc940024057aa40002,
  0x808357005dd4803c089469100008c802a08001d300d580808208186970000e4811608000fb080036d0140f101d808053ff0029a085000995ab7000020803408010912cac78801809ac08d00001880aa07b6bc009c1a3e940028080753b0192b4800811ad0c0034082f01b00045c8042033f900036080015100de84807e080d8290062e8801e2018f4008c19cf1c00120442d0003c2fe418001805fe7800280f04f800300804393001e78804e025974016a034aa8011a081ee1b00190c803aad62e000180801ebb001410801a080d76b002864819c082c06b0000cc81fa080050b101a70825c05c388002608de3c000a08008bd081a3880486f6d3800120bf4b4006c08011c50014ac8048080220f03b04c803c080010f014604803e0800679003d4880c6080003b08001e70606bd001c146ea4003608bf201000018801e69c72c00023980f800c608003f52249a48006d4d860001e,
  0x812a7300158c824c080e027000754808808000fb122664800e1c8188004c056c40002a08e4f400260839e9300016080a20800f31001bbc803406f924016a030820002809d230002401c548004e080008313623c802c08004cf0c449c807e0835425000218801675c9fc0078080544101e99c800e080747b001760801cc95808000c0817a1d0005d080449f30e8003008948710000c8801208099c7000f44802e080096b059c88805a0458f4067203da1000500805c1d021ef0801e080366100bf6c801801c3e400be080044308004e10043c9010e0d6b0c001e0372f0006e066464002a080033d0a89808012080043f01027480820567a8001a02ec540012159e0000600802383000740802808003b30786f080020800fef00aa8c804e0ca8b0005208739fd00003c8068080ab19000e8480540277c400b408234c700016c807c08d81a9000084803c08048590004148008,
  0x80062b987438803c080dcdf001ce080360811bdf00401480da0802b3302620080362f5dd4060a080011b014280801806609000781de9200054080023903ea1880600801d990209e88044080010f080014b01cd310006078af4000a758430004a0e2abc00660800c0b17d7f0800412fb28005408c4c0005c081aed3000ae8803008f166f000058800a080026b04053c804e0800b2301d53880142e36f00022b8c8e4007e8b49d00030080132d0030f08006065f4c00123a5d80001408041930036c8803c0805e390020e0807021db0001b6b5af64018e0806b2d002968821402745002b4045248002401fea0002208000a308001010a8d5d002c01e9ac000a08032c9005e5080683d7420001c2ba68800e4080fb2f000de08006080083f00390c801a08178df0000a080040800089086a7880140687d00012080114500a39c8016053fa00062080038b1210cc80c0,
  0x2a634000a08001cd04b4b0803e08011d10284e4802a0809743000d60805e0882211000054805608000890ace388058080cd5b0009a8806c6238b0002606416c002251e520005640a5940084081553f001cac8016080007f0b628080d21116540014081e0d30000a480e20805a85001b908002080788b001edc8052080044f003a6880c053afd800e40800301081f00821273523c019c0488f403003a1b740098267bbc00060ecd880012051ebc00184cb074004e08009055ec01880a808038cf010fe8802808004c7aef558802a117a74002a08007558a8430805a0f3564004808003770095048014a0451c005a08012b9063bb0803a08005bf007014808408001fd0435b4802408a2c4900003c8044036a640006054de800d803275800540804a1d018f208046080a7b90020c480120800b9b143e50809208091c10066648004084489900015c80440803b9f00ad5c80b2,
  0x813c91001f388008041248001c0a07d0002a6e97fc00d251dba800f80da318046039efb8006608009eb178adc805c0800e3506082c8022080a5e3005ee080024ffe34005814e4dc00320804a5d0066b8801024e8c8004e264d4400a2080111532c8f881aa044a84000e080094db3c22880be080089f3ebd64803608001850800481021c3100060804c4b0229ec800822297c007608014bd0441d880300801e1701e318800e08958c900007c801008008150d6df48020080cfcd00024480c0120dfc0006607040002a080008308000a301e58d0096080025100dac08126084644003a0807ea7001980817c08242b9000148813c080443b0417f0800664f4dc0006080097117f2c8800808003b308003c7016fe9001e08001cf031784802a24e0c802c808162ef000108801e7448dc000802a13400583524ac00680803ba500e98c811e208ec00264080031d01cf988194080139f000c108006,
  0x1fb54c005a2af5b800c00398280192227db403680804307009e3c80220800355380d30801e14aef4005a853740000ca32bb800020c392c00420800a6704e1a0802e08028310019bc804a0800d8100b5d0802a0f3a840058b1afa4001ad7eca800100800c912c2158805420f8b000189c1200000208044db00157c80120806415003038802e0800d3d83baf4805a0801fb5001de882ea11eb1c004607c4e8000e3b080c00181b8edc005a082b765000418800a080232f008c1c801e085c6bf00004880b408000bf06819080063e5d1c0074099720d00001480ca877db8004408005c902c920806405b60800540800e572e5330802608008bd733024800608bfee700006883480804bad0044c8804244a1ac001035c49c0018034a7c002c0805b1f01afb480220a0878005c0800551041060801c0814ca700199880062b3f5c0042,
  0x8009551c5d50804408004d503aa48803408c720b000060800808b96ab00005080121c7d1c001e080122b0015b080c42226d800c808023590092a880b80214680018081d06b0008888030c90e280086080028d06a8d480dc0806109005d54805a08012d11c1760801a2c2874009a09e08800ba08001610800577010915007a0803a79030dd080de0e53b40028031494027ed45978027c038ff0001e11d0f4004008001eb080039702c15500600284f401a00301040010080191500846c804e080f8f900136880020800e6b0b9e4c81d408001af08001f7040a15000a08057610055f8800c0802b9905dfc0800c08009a902eea8805ca067b00006098efd1000014803a0802a7304b930801a2bf07c001e0da680002808000c508001390361b1004201fb6c00120800371c52cf880180b4ee8006c080094d506b8081a60800ed116d9e4807611848801100813ea100215880660800c25001a3c818c080415902812c8094,
  0x8039af06c92c80220800b23042e4080ce113b3400100fbd9c001210000e50c2fa0801408118a9000568800c1889e0004e08060e9000a34802a08139bd003070801e0838bf10002e4801c7dc9c4006e080135d010b2080c008007570366a0822654c05401f80237b4035c08004eb00679c80f007679c00280828b9700015c80da022e88001c0801e1306a59080ea08000471e2c64800631a1f0003c0687180032080b53f001edc800c2a330400340825fd900006c805608000610800191158309001c444bd0005008011c500199080480808a6d00028080e401a0080004084b043000270800803b5600064084dbf9000078804a025084008208000a708002570ebd41000611916c020a25812001040804fa5005198815a080058122e7bc819a08e993300007081540291780056080009d0c36ac805a0813f030009e8802e01d22c008a08001f767aa1880b602308c001204a378016c,
  0x801ad7003e588048052548021c1364400192096f4ed00002483b60803a030205f0805408102fd00032880240d18c000c40800b9b027858807208003010ee13480260801529002ee8801009934b300001880140805945000ec0800c091a54b00002880360800e751e58cc8030042f7400340717e400443d9dbc004832c57c001c7f926c00380800397004f94801e0803eff0007b88124080049d003ed080a80804f85003ea0803c08006791c6f98806808012b302351881008d9b2802d61b9b7c000e13c1f000841c2a2800161065b40002081fa3900008883a0080008b08000a31932d900a20824709000d74801808001eb08002f902b195002008012d10047a48012080061f089d8080160d0fd4003e08348800d808008db0442d8805a0bbaa1b000004802a0801ba7001720808a06b434000c0800a676b713c804e1a6f680004080029308002f50308710026080004309912480ae080008b023a08805a080398b00d8c48078,
  0x636c00001e3c8bbc00120808335004560804ab2571c01360804c6700132080081fc0f0003c2c5a68003a034404002c0802bf302677480360802047001160800408d20bf000018803cc7c9e00026da780c000c08b9d5b00001c809601d090001e04735400100803b890522cc80ea02f220010a03d6ac011808007c300e70c810408008ef3affe4806030d01c0042080259d0007d08636080024b006eb4804608009ad020238800e0803607030dac805a08003551636a8800407a4c000661924a400200800a610354ec801e0379780028c215e800420819f970000cc800c080006b042dec8072165e280012080058f02af54802408004a3005b148086051eb0001c02ccb80152082283b0001dc802e17dc7800502d8dc80088032028000e0e99b4003c08007db3243dc80a808003d1058ff48010083c56500008480b69643a80028,
  0x718e00001e08100c100012c80125680200038080059f0427f0800a0c8724000885ab6400120800b5d0077d8801604821c008a0800ef9001158801e080042708c42482d808000e908000f1239abd00a633a8f000060806b11000ce48066782a4805602055e8004203e95c000a581640003208016970ef0fc801208d874f000038801008c5aeb000018801a0800be90059cc80e208001df1d86208054080b11f007e48800e0803853008a74802808007611c14e4802c44a31c001005b50c005c4d452c0094049ca400928c8c3000a6080082118900c800e7dfc98002211805c004808001cd00812480540801d870027e4805603bd80002a1650d400060801b2f102ce08028080041900c57080860802abb0220e48052080008308002a509b761019e08010af00671482761103b803bc04d380000409ab691000018800208055d9000eec81380c08497000004806c081a8b70002448016,
  0x80477d00048c806c082a1210005dc8002081908b000200802874d4b0001a9704e4002a1ea118010ea28474002808001af022d94804e0808e250004e0801e01ca4c00544c830c00c80807a150014fc803a0805bf10074b8802a080467b0059648104021ecc05aa4226b8000c2a1e90009c08001f34785d88026380fb4016e08001b190f230802808006790051c0800e080350900109c80640800dfd1f491c80020817a130000c880040800a210133b0800e093cbc0024a540e4005e080015d14a810801a0dba8401980800bcf0013cc802808170e10003b48006080565d00273080020bb954017e6414300012080017b0104dc801208004a902dee8803231b64c00e2053580019a1d5e2c03a60807d7700bd0081b208080e100b49480e40800617242534808a7205c0000408432b900040880920802e0104cf84806a0806781002c408018081f6070001b0804203b0340006,
  0x1be200012200e9c009605b7300016082575300051c80087d335c0006025ac8003c1d5cd00070080bbed008250809e270634002291e750001a54ea7400b4080ca404009f078c01e60314280038080058101aeb8800408038470027f0800206af7c000a0801d1b00a848801e080b0fb007a1c804e02766000c87b2cb0000a08ed7c000e08002f558676080a24f46bc002e0800f170030c0804a551774001ebbdcb0008a1fba84002a5703f80072080100300eb9c808208278a5000120817408001073e33e8807202055c003c0804f2d0031bc800e08047fb0014c0800608007bb0c39ac805465914400901a215c001c0af10401c449efd400a808003c734097c803613c3d0004c2ab958004e0303fc01f4159124039417f0c40068025cac002a09b9380016,
  0x1f2bf800040555c00080553ac0000402908800381fe898003c01e23001180acda0001208084af00e334806636d5300030037a1000200f75d001ae30069c005408ed7ff00002481d6022d60000a3453fc00140801051009b5c805e0801ecb00364882e40800293080051b011421007e08003ad00cac48082041220001e080431f00041480380801529043904807c90a53c001e0800f07052a4080183faef0004a11925400160800611085410801418920800a60800a9700396c808a08024cb004ae88054080dff1000120804e081264100012c800c08000833160a48032080076d0e90f8800639bb34005a03cf380018080a135005db881fc08004bd0800617003a21003c08007db059358802c6f895000180801807017ce080b808416b70003f082286a812004160800e5700157c803c0817ffb000154800a35f4a8000c0284700042080917b0072e48056,
  0xe42f0009a080378d019734801e7cbae001940802a83014468808403ceb00004080008b08000bf0f8da9006c0d4bb00078525420001e01c29c0024080b6b10013a48002116098002a113254007e0800a1301fd4885b808093a700041880e408018e504a8d0800405251800126b3634005a563370000608224f500017480420801319061ce08006080058f00f654800c06cbf400d20814b850006a88024848f7000380815dd9002420801008000f107bfc0803008cc067000060805c033068005a0843d210001cc8016080ada5000be88008cfcad800ca549bac001e080046927acc88096101c940030b82504002a0808c3b009a98805c0800335009b90804e080a247000e1480ca0b382001d6060034000a234360001a1aaa540082697a580032053854006c0805d9500028c8040080009d165984803e05d2b0002208279cb0002648032,
  0x21d42c01a2080150506268881341d19d000f605234c02ac082d5dd0000ac81121f6728001e08055a9010614800c08000830800097d2329500140802635009ae48024080ac6100c65c80042125a400260801bbf001a30803a08000b504b0b4803e080a1e300544080161473fc0006079518008a043f8c003c08018eb15e1fc807a08004ff856948813e08007c90077448040080406d000504802a0810763002f88840224c084005a080015d343500800e5f7ca4000a0821d3f0008d0804e080242900ef048050022c3c002409d07c000408089d1003b64807a0a654870000108096b5dd2c0028249bdc002c08002cf01f094802a0800d550f2918807802b228008402543001f65078f4020615fef8011e01bf0c008c7b3e5400422b2fe0001c0800db700d4e88008080033b0446d8805a270b8c0018287f84001008006fd01de5c803e1e23d800e4,
  0x800b9b0d39ec81f408026690269b48094bf7da40014080026b05b07c8066bd6200000c080006b048268806a08008bf07092c8020138cdc00660803c3500a0588006084047d000334801204ff48001e080184d004a84802a087e3d1000028801e214364003003fa54000a20eff8005c394ea00022080006504533c80b418966c009e082b8370000688016b112840006080015b925a4081206d5480000c08021f107c3f880140800a490ccec0823e0808e7f002b1483660801223002868816e080c0ef0009248246083c97100015080f808006a36b1f208016b4d734003803563c002208000c704a94080206e128000300800d0f00946080526bd93c000e0800b6f00632080480800139029090801608075b900039c8012080025700ac808008c37cd0005a080082300f68c80de08008f5078a0080a8069a90001008b40e500003080060825fa5000294800808005fb017b9480543d50740078,
  0x80035901a58c800808684410000648018080970f008cd480400a4ebc0048358af4000208000ad080016701a081001e2ce2a4001208b2e7f0000a080700800d2d0978c080502eb5e00016080050902ab1c802c0805d050186bc80822fc5080002080106900c92c80340801fbb039474800c23b6a40024081437d00012c802602de0000040800ffd025cf8800c6e36a000ec06bb4800ac08004e100b430803c036a98011008005510128a88126d3766c04480803acd0170dc826cb0364400220421200020052c60005a08004e100508c800c33e674001c0800b4700c60c8014080116301043c80283907ec001419a44c0052080128f00e4d8801e0802ce900e67c8032c2d33800422ea8fc006a025fe00080080100f03ad6080ac065328002408005b300e100800c081435d002ec88044021160005a04bf6400160801d2100c7808098080215b000d108526,
  0x8032290554c4806208062210010a8800408005110fd380803c25696800300813f55000ac8801e08000610a916480ae08071d1001a70801a2c4c1400400808fb700177c803610fa70006808016f901de6082b005ab4000b608d730900004482a6080110b298bc882620806cf500029480a420b8440012327c98001e08218690000f4801c08185530000b4806e0d0e58001c083ac4f00033080362ccb14004802d174002c3eb0cc000a080114702728880180804d8d000e58809e082ca91000884801202d14800220809bf900a05c801e02f898001e092424002a081123f0002b8806010c72800360800c110055bc801e0806a91002220802c080148d006f28801e812d7c000a922ff800d20800c5b0aa31c80ae092c8800260805ba30006f480541a7bcc0288239684064008008dd009d14802a083844f000060800e0800a6702e3f4802e0800017119538802c728050005e,
  0x8001c908003770106a901a803f64801980801cc900f46880140f8a100048080ae710067a0802e0800593189d2c808c0806c65007d1480121339e8000c08007e10c2dd0828e032164016c588dd400420809a8b0001c880ba08003f5004d1c80bc08008cb007c1c801608004ff014820801403eff8001c080012508002bd04f981000e08043e700203c800c0801567003c1c801c82edd4004408004c71a61d4803401f83c0002151960000404dfe800380800eb90cc1a880b4b178400042082b5c100079480540800985010dbc80b46b6cd400900800a850bd16c800435534400c60cc678001408000470365b0801e080006d06ae1485da0460e00050dba94001aa08289db00092c805e97c470001a080158f02d584807e080008b07940080660800049445c54800a5e6fe0002468767800ec08009fd001d008028080b263001b908068080431f048a60804c08030cb00f198804408010b1027340803a,
  0x240880024080098f0054b0803603b144001808029d50016dc805ac4a6c001921ae06402e201ee68000c08044a5001540805808007ed9908d080069c0e7c00320800713007d208018080a061005090802e0800f53012ce48074595984000c23f3bc000a08003f5715800802a2eb7a4000e5f5f30000611b25c006a0d06b0000e04033400100800b510770c480360802be70018788008082326d0006e88066080189b004aa48022823218050424b16000c63e6a0c006c882abc001846668c0012080006d080016f10975900500804be3008c7880541715200040080178d001ce0801a0801b83060514805a0805e0d0271a88036084a1d300028c800c080024b317c5c828008000a304fd94811c080854b001a24806006253400040833dc002c08021e912d84480060982c170000108042054f4c0022080024b08004e100f7990012c5241c0008407f54001e,
  0x53a81c004a080005908000bf5ded71007c0441a800560800d791e7f4c803ca2ffec000a12a1a0004a1b5b9400be080b53f00b5b080480b3280005a082b43b000a44807e0801f010ee89080e069caf0006a4c908c004404c94c01a8814b3c01220800bfb017360801c080da290007f8803c0800dfd009c9080624a282c01a408006bb00c3c48054034a3c0028080018d01b6b480660800d8b033f60803809349000cc01eda800b808031c3002bf881943a850000e20800239409bcc804208009eb0166c88012080282102ba94804402be1c00a20801ba7000b388012081c36100015480d2080003d080027714050100161ceaa40024080476f000c84800e08003a103ce30806008002f5022490807008008bd1bf210816808003291fe00080a20803ea100116483c6080025f019590800e718e74001050accc0042081bf79000330802c0a1738000a0800293009c9c803e080e1bb004ad88018,
  0x835b2700015081b008025e110b99081b608045f50295bc8158090cdad0000348048070f540094080048137bc3c805a3cb08800205b7d0800b2158cac0056080096b043478805219d64c0020080841300205c801e13eab8000c0ac6400132080010107277c80d601c830005a08183cd00041480240800cb912e904800208089f5000c1080061e787c004804c52c0052083cd13000510808a944ae4015e0808f23000320819c08009f503d788815c083131b000690833e0820b4009450277c007e080099b002190800e085b6e5000094803635fb280006088f32d00002c801e71dec0005e0800f6b00839480200800ceb011d1c805e08007f70192488014081d60001613a13c00263f9598002a080010f080023b01bbd5005a035b600028080006108000c10a54b1004896cf00003208366e900007481aa08038410325e88004362dc0005a0879ca9000084806e08001510d31b082e6,
  0x1b4e4002e080035b05ffa0802008020c301c96080522284d4003c1515cc0012b8da6000260800e7d016ae4801608005bf012948808c083387500007080120a1234001c080316d001c74800608000e983e51880060800e2f02d4ec80aa5353b8003443c9e0007e08031270030e4802c08aba4003a0810c03002058802a08137530015e480440322e4001e08004fd035d4081c60803bd700177c801408180cb00012482d6080003d0a10e083ae08142bb000254801008004d5032ff4801806dadc00120800655828cf0806808e023f00004080040333480036080553d02fcdc80d808005150428648098112a9c0016070d400006080017525b024800e0800cf1002cc880600219680052401b2c010e13a4480018095028000e0800a39140534804208030a30031b880720664c400248eec1400300803e77000824806408010f304926c804808000c702a99c802c0805bd50066dc81ae,
  0x8003017af2f8800c08378910007b0807808003590074a08014c150680004080036d018090805a08015bb01026c8098080ed3d00026c826208018430163c880fc0d3410021802d2200066059e34003c0cd92400040800b3f164094801e0844d41000138804a0809017003a9480904dea0c006a0800445211e3080a408002572f3008808e0835dad00086480c208001bb013eb881860800287096b5c808e27114000843ea078006082a928001a0b1b9c02ee1843e80148087846700004880e4080118d0022b0803c0352c8001808dae7900001880ae644034001e15e850002a1434e40014080ac15008f0c803c080016f413494802208014bd11b5a8801a2ed2f4000a0a2b70008651da6c002408ea2b7000014805a0800dbd07d6188036049e14008a080001323ab48801294366c01c608067030034c882a80803cb5001e98848c050890002209042330000248098,
  0x26dc4002a0800515b4eff8802808000c106e1a880f008030550316388024182c70004a92b4240036080029335f3f0800c16668800761bc39c00ea0802a01000b8880200801d7b059ca880c44c059000de08004bd033c248014d28ac4003c080068500d8ac80060cd05800040800b150029a0801e080338300618c80ba0800bdd01ac1080b4058398010809ab117000018803c080003508000df0da1c1009808023290027d0854452bfa8000c080024b00add08024027768002c04a950001c23c1d8000659e19401ce39ff3000320805ced000f8c804e080445100049080a20803a5100ebb48012080049d1526f880520814cff002cc48020879f140006532e28000603b5e40030087cd4002e08005ad06d590804a08000610321948030091089d00001480a80801253016ccc806a081156f00013880782545f8003c8062b00008080099b008740820a08578ad00028481a2,
  0x809031000ba4800a080013d02aa80806608153550000e4805a08021410066008030143ca001080801307129db08308080006b03278080a22682bc000c083c197000124802803c8040006b22e88006c080098f001830800608057610096fc806c08000111274ac801e3e6790002608008710177dc803a06c33000f01d8d700192080417700146480f20801a5100c06881500800aa90499b8809a080eee10003e4803c083432700033c80622de2b800340f34b000200806947000e30805a08011fb102a54809c08ce63b00008c821a059370026608004c743d14c80a016ed5c00420809f23008c40803e0cfa9400220801433019b0080242000005080006d446bc9400807d6a8003409f9c000481000083061d7080088232a0004008008db00c720806e0c631401aa01c7f001fe78a8ac0208081ecaf000654803e040be8002a08000ad08002f501c12d001c08a24c00420802861000828800e,
  0x800ed16f8ac080020807441001e8c800a0a1928003067e4c8001e21ef6401040351f400460827c830000a8803804745800b808291470002b8830c03ba0005a00800eed00144080720802f45005a0c801a3d9e58001e08079ab001a9c80a0041ea4002c0800c3172943c80425aff700010081e3ad0002708008087164b00002080243177c800420856ae90001c4801208129430023908006090716700004480660800e3b0052588016031c4400380f08b4002e6937200030080215b01b00080260803d0d04354480703d9eb400200204ac009008010930026bc81c6080193301f2d88272080099b0103348060b3995c00220812b57000c008140060080009c4f583803fc03c83000a60800c0700317480140800d010268048046080157d024270800267f3c40028510774004208b2ebf0000a8802a04d364005408060cd00449480500802ddf002c5c8024,
  0x1abd0004e9197b4000a0804bdf00a2c0800c080045d0105188032c4859c002208002330fb7008024243a38004420e4b0041a192ca403e4080062b0b1cdc805808167110011ac80086c71a400340801025001b3c801e371850003205b18c000a093438010e084e03500027c80420884e8006009a69bf000018800808012df0047a880100811b6f0001f8802a08000bf3b6064802c06853c00b80525cc00680803f5f000ca480120818a5d001b58808208190930000b482600801e4f0034dc828082aebc012608089fb000be8814a0801c81013bfc80060833c95000108802a3f735c0018080782b018d8c808a0801ecb000930821267363c001e08049e500a4f08084080df090009c8800608016e505763480520801c4503d93880480db138001a0800b7b0040c48012080cd930004d0801808008291969c080660800b1100e6e4801c02948400260800fd10a5b908030080abc1000e308028,
  0xb9edf00058208bc0000634a4b400540237b40006080035b03c900805a08059e9000c9c803e03eb7000405051d0006028569001b20237d400cc39251c000408fd31f0000548042144d38005c0800287022ab0801608000ef08006bb01d5a500120801d7d001e00803208011d70096dc801c097a0d100000c80180800137349cec8024056124006002c34c001eb800500090d6a19000540803dc100ac3880600d13b8000e0800481061f5481204955fc003a0800185097c0880f001d7d8014c53ce60001606cb1c0026080cce5000118800a01f02c00200802e9d0ab50c80520650100044080258d00107881540800035080006114388101ec080073702dd3881ca67f1b40046040a580048080d7a70004988056080014b603c048058086df39000024800e0847d91000080804e162c040076132d98015e0800e0901dc5c8054856cdc0012,
  0xa370a80006b793f40042080011b4108d8819608052810004ec828a080402b00278882b2b1afe400c6080181d0064e8800639685c007209f398000a029e2c000c32cd3c003004173c00a4080013936fc5c828208001f708002bd00adb1000a1a361c0006083a68b0000f0805005d07000580801619084420801e0a1d84000c2445b4001208002d791a17881560801069017bec80c809f164016c4f07c40018080296f012144803609098b90000488014190430005808000fb70b2a080449a34f800402f6b6800c6080d2e9001f2c80200800e7d6f54ac810608017f501b3c080569806d40046045768001e08012c100210c80d267c66800500800dd50c87f88036c945d400b4271d4400f6080151f00291880960803b9b00060480de054f2003c655c1140028080091d01ce9c802a0827d0001808ee0000920a742c0036,
  0x8196ed000114806002754c00364904280012080161b02d264801a1bf6a00054cb012800782b811803fc080c49900013081740a5ae80024081da610000a08040696a20001202e04400121db2a8003008060790010f88024080043f0038708018092940000208001d3a53fac800431c74c005608006a301001880160634a4000203dd680022045d8c003e08005655fe9e880460866c6700003c8104046a3c01daa63e5000400801a170045f0802073efb0003a0c3534003e1dede003cc08004cd014dc880de105d6400540382f4005e08002a102d588801208000e381801c8030080229102acfc8036b20968004808006bb3d53a880383ef5a80142082310d00006c800c080016f08003c702fe150042080cdd30003488020ccaf7800c408015670122d0819e430e3c0008042e140142068f400012081ee170008ac8002,
  0x244320008a4a8cd4005a080b963008b08802a1192d400300816c7b0000cc810a01e97000122aa5a40024024c1c00221d72a0004403de2800d20815605000f14817a080017f04238080f60261dc003a08001cd0cfde0809c2639880020080064d36756880cc5680f000040808a77001a58802c08007b5010d30803408087f7000eb88012027c240030080102b000dd4803608028ed0179e88074080006b1dfbf08028836b20002a053b5c005608000df065560864ec89d74016e0e010800180800329045728801004f8d80024154d10001e08001910094a4803c032f040038080c3130018c4800a0805aef001d8880502e4f78001601be1c001e08023b101e5d08024080125300bda880663516b4003608003d7053010803608013bb004fbc807a0a8bb0009433c9d800fe4dfeb401847a98ec00320f4a60005e,
  0x84430f00009880163aeccc00bab0542801761768dc0136082b513000060803808203db000190808e08009f5002afc802a111a80006e19981400220a1ca000ae08007d3c5f75480ce0800607054fc880524cba440036dd0898007218a05c02b47b495400c015b014001201bf08000a0313bc00980c5f89300000480940801d41065f7c80c2081d6bf000178807608034e10435848026080016701b1c082580809f950019f080ae01c48c00c4127f14000c08000c508000fb0293350012080632f008250804433bd980036096000f00001c80a6be64d00074942ea80010285708000c08b6ce900003081040803463002e7880a80598580048081b29f000728803a17b164001e0800bc39bbf688018d153c80308080010f181528824405bd1000123c8a54002a08031030009d8809008016c3000d3880680805f950091a8801e26cd940016,
  0x800cb50317d080c608099cd000474804e08003050e6238803606447c000808039af01a2fc8016080526d00e1c0803c33c0a800440800551021ac08052080570100e16c816e0519c001fa0800b6f00ac3480ae1fb9b00034080007f032898803e08015b5008a2c80580809b2f0071ac80da2c7848030608000b508000c7025125018c080080f00cc04811a080713301d15080040810b79000108803c0848bf30001508006465d5c000e8a6788003c8ba39000580dc80000840805077015ca88038052738000a080265300e484802c0609040028084b8030002c4801208008290581b8808c047dd000a07f7310014698924c034844149c002e33bdd8008a080003d1b492c8006034cc800020802665001414807011f964003c2043fc000c0803b53010ac4809e6ffc28000602ab54010601ea5000b6060ea4002e11bfc8002008093010033688048,
  0xab331800026121b40070ddd7ec005009d31c00d0523794006c1e1c440020080006b40937c800a52726801260800bc318a7dc80ea0819b91000198802a080cf9d000ce4802a080134503a4a08020508be0001e0800977028fcc80e208000e9080056501b12100200822e13000760800a024474009e081f2a1000b9081601cf170045c0800853074a48816ebc7c3c00240638940002020830003c08256800340597f000180857f290000608014246908001e2969fc001e045700004204fbd400120818d690004b880960841c4002413d9ec0142080042d9c28e081c4087950500003882fa0a2d0c018c080fd6f001e8c805a5d671800d008011272af76880e03630e8003408030850021908018080218500fa2080840807a69000708802c1be240001e1a384c001808005033923a4800c939dc4000a083248f0007f8800c,
  0x802d9d000f3480364de790005a0c865c008a0802225003ae8803a08000951625f4800c080fc6d00074480660702f0003c080648d0238388030202128001847b6680044083acdb0002208064399cd800560800bf50025f4805e08005bf1c5090802a0803d0d0004a4800807d0fc003408005cb34aba48062b7cb6000b208000e902a06c831a08001a508006790118e9007e0237bc028c080015100fcfc80e6304cb8000ca9c5d000180a89a0005e080618b00a92c8042085320001a08081df00022c8042ac037800040817851000360801e08011590768b480601719fc00687cc124004c36a1dc006202184802460fe3bc003a077ef8009c33a8c000d8080028d0075308090036930020627cd3404200358b4000c080058f0f085c802a08fa68004c081d1bb00072080240804b43000b28803691428c0056082f9330001c08004,
  0x80c7cf00155480140801a93003e6c8004b163e40024518b14001408006651248dc800a08086800120805dd3000cb4806808029bf004abc801008125050012cc80d408003370fce2c80d60bb2c0000608009e331275c8044080048100f04c82be080002f5d3b30c23408006df018248804c6c84f0004808003e53169e08006080555100600c805407764c00380beabc00be080009554000080f208fc64100001480f408016db052884801e080070900754880aa08000a301e46c8058080061700440480020800821006050801c08008330086b880929af6ac00400805f7b00131480121484d000c6ac7c34005608015f713a0088006080aabf00097480400801223003abc801459515400c408000e30800241010555016a0802113029e48807e05d3d403484def2401240847f9300003c8020091dd630000448028080f4250063548120074e8c000808001b7080085900b51d017e04d418001208024850ac53c804a7ef5c00042,
  0x8038a7000480808c08077cf00e8288028084214b00004880080de928008e080b9ef00063c815002538c00c60810d530018c08048080083f00681085160aa243d00000c80240800293091cec800c080094d003354802008067c1001da480120800709104b40805e08009ad0c1bcc801404ee8c001803967c000c23ea9c00700802a5f0200348038046a2c00d216d7a00010100000dd410008008083cb6b0000b0802a0824b0f000cf4821c2118dc01c60811a95001878805c0801df500c9e080180384d000b80800607008580803608005e750808c812808011a70add8c825e080153d001fa880061f62740028080465d0005dc8144080062f01e324803c0800d8102ff3480322a6748002e08003d1b5be7c806c0802ec100da1c800610000255dc2888080049b580010152358003611b68c0024021aec004a080061100706080a8080d2fd0005f0803c0800329041ed88004080015b08005f301e3f100386e09600082,
  0x800dd5038b9c803005e90c003c0800c9100b73480461d1bb8000c91ff80000c3ac008001408000a702b4c0801004c0e0002c0800223012ab8803008020290099388024083fbe10001a0812408007614050d8801e07e66c01260d4af00092083d99f00058c800c08073e50002ec802a50d64000220800373043eb4805444d9540002080f595000a90809c080039700e998c08208006cd0545c4825a01b46004080ab070007c0803cd1000558801e08003fb2fa66c80185e0854001a50d518005a0801ddb0064e48084081db7f0000dc80040800175019134802c08044ad011714800a080010f054888800c0800463039990802c0c3238000408005810029d08032200ffc00e207750800ce080329900152c80300866440016080045d0092408026081a07d000ebc800a0818589000ba0800c08077d50003488084309b40016a08650b70000748060080009508005c902501d008224f7980054,
  0x24d4b0001e0804fcf004dd4806001affc002a463fc000960809efb001f7c80dc0803995001284800c080069d0043ec808c021454005808c334021212ac7804a8081304500121881ac080b417001bd080120343fc001e071e90004c07afe8002c08171bb000da0802262f424001a1dd2180046081dff30000cc80240805e8b0214a48086080577d000f68801808b99a5000038802834279800300861883000258801804c008001e0fdefc00081a89b4002401d954002802ebb40024083db3b00006c802408008f92f6a0c80440decac004808001df303cd4805208001070180188024080041b0a89008042080d5310028a480060808891008d9080c60801fe100270c84c41a01d40010086ff61000024807208010e701cde880140800fa3005a10805213473c004e12d6b0007e08017270b945480300800c6d069b4c82c60800359007bc8811e32a6240068,
  0x8000b552f0bc805c06a39401a20eb140011008012730c1c60801c0801ca514af7880083132b80070308dd80170026788016201e73c0016080444501b1c8801808083b90004f8806808013d50257c880640801639021d2080b632ab5c01cc08006d90ae1d4802c080c59b00037c8024080e8750001fc801c081764b002a3c804804218c024e06477802b801cb380004580320004a0348a40006080958f00c74080400816a090000c0803c0804c0f02b8d8805c08c4759000050801601a76c0008d2da84002208003e500e0d080ae0f7d7c005c080017b0354bc814408000b303b6248058080041b22703480d218636000422df39c00b608563950002308030664cd001ba08081430025bc80de08005770df860805a995c1c01f408101ab000914812a08005cb01dd30800c0380e8003c080009508005ad03042100300ea240001424a108003a080e6ef0052a4804a,
  0xad000005808000c72c4ed0803608006a142e3c4804e0991309000018808a080a32b00adac81201cb2ac023c094f3401f80803aa50005ec8010230eec001e1ca7f0006217beec00180805f6500479c8024080563900173c802208018d10bcaf0802003e6b0002e0800c3100fa148048096a5d300000c805a08002090108908084081e0f7001578802408000e3080033b019c810026c1d71c00060c605800043a13a00066080001710d2a4806e08021590f40d88438080016f080025100d319040e0e224c00100446dc00240803dcf04c02c800e096c38002208032290013bc801e0800107017c8880426026640072080022d357d80802408000e32f20c8800808023bf006058805a05246c00640800a6f0080f480ba080430f020628801820e1b8000c0802ecd0047108044b55a88000650924c000a0800f4f019308801e0800e5700135c8006100001f825c008032020114001e78a12001d2,
  0x100001f408708802a0803a1f012e0480140801b23009a848004d64cc40024080006d03df4480427dd6d8005c1747f0008a0800aa914792c817e0801583001800803203d92400068613b0002a0802ea503b09c804608ee90003c080120d06aab880320800fa300175c8030b30e940022ddd2d0001a080a98b000e8c802a08306cd000118828008004c702dca88084080d9ff00066083b408444e300016880fc08007cd002ac08024081f039000af880320801aab00946c802e081dae30002288038080195b190bb880300a786ad000008801e025b8c000401ce840080a342c400360a7c18001236db2c00823e6a3000740d80e80060081075300015880100806fcd0044e8803c61779000c602714400cc080188f0da43c8014141a940024082df7100036480540a32ac009c0c613c000c81473c00d2097360014801fb90023c080098f01ec58800c,
  0x83283100020483924618a802860800a9900bd3c800808002a1010cc480129e21180022081407700216c800e082c98100015880340a9b00002a080025f030774801208522cb00007880085a7c78000408006a1160d1080140c6b980034080af9900192080422c68d400308bb714004208001b113ebb8807408352f90007308036250e5c001243970000b2088674100003c80080261ac00fc080dd7d0002e4801e0800a3901b4b8806408007bb0020d0815636d3bc06560bbdf8004e08017e90019248070080014b5cd9fc8036080028108004a90135f100aa081a85d00034c8016100ef0005a0854d09000294802c080006108001e71bff05406c08009f7019acc801006ee8c00b408005e707e7bc805401d454000621f8d00020097810002808008f500fd20800e7fb07c0018080061f100b5c802208010fd007c50800611460c000208000df04da808012081f0f30010dc801e08004091d52208004,
  0x8001a308001a50093c10012029e740012080181d0151f880542f0cd000388913e0002a0498c4001c8799fc00960291a8008008017c9001f28804002173800320803d790029e4803008249c00340bc1fc001a080006504f8e88004075fc00026081f1f900132481620761f0012008004eb42889081000800a8b004890822a081e67d00022482a0c431cc003a0814855002b388044a8f520003a0800e2701ecfc802a080005311e6088170080a55b0014d8807208001f3047e9c8034080003d08001fd09267d006c11b644001e080035908004ff0049f9006232003c001692df480092080a65d001ae4804c08f7a1d000024804e08c61e5000030808c1fb208005820ff58000e0800c0b0458fc806a9f823800140378700012032c2c00a20801c4f0021e880580807f31002118812e7c211c019e04f000000a9bcc3400126ecb3800a8080035f0194888126,
  0x800d3d00250c80dc08064f70002c4815c08033c100090c827608055b70011408008051ef00052325e840002088e9d90000b88036080138b00c61c80d2082b7f9000068819c80f340035a0803085017364802008003cb0089e48030065e0c000a02821800740a2e50000a080569b0009fc8030080187d00a044800234ecc80042056734000408091db000cfc8042088b9d500007880020b551400243adc24003608001850114b080300875f00066080bd8f0004948030180a9c00120807e7301780080280801139001650801a231454007836466c00601e64b400160817087000f60805c0804d29000f3880761c5b3400de08011c500eac080bc0851c802be080186701266485e60562800042082fb010003fc8008083965b000304800c08005e7004cf480a0a5eb8c004e6832f8000e080142f00a79c801c080ec1b001cd4800208025f90022a0806c0cbf980004,
  0x3cfd8004a0b2814000c0801a6b12625480585b55ac000e4314b00012080628d000514804e080134300485080060d147400400800f0b00183c81ec064014013e08050a1003c9082940800dd5010e48800c7ee370003208002590fff6480300255a4006608017950046a08030d5d1c000067e6764001808011590016dc8054094236300001c8006080c3b5004bd080400801525000e70803008004cf003930804408058a302ffc88040043e4800b603fe84007c08015c1080b1482000803f7903a8f4805a7f5fd0019217b12400be107130036208024d701092480160801e2f003fc0804a163bac003004a35c004e75d190001c08ffacf00004880680bcb58003a07155c001410b9f4000a0e2068001408009fd011030801c0810399000108802c36aac0004208000c50800257020b05006a08013ff011808800601b42c0048080206304d1548098,
  0x80220900728880fa08001f7080025101b60d007a080007fce5b208016081091b00153c807e07636800c206611c0012037630004208001a505839c809a0801e4d0059b8814a080289f0006b4836c081d3db000804813208935a100004880080789c8004208029e900177480040b297401823f372800422b999c00820541200206086076700012480a60956880018080010f027b58801a37b35c000650cba8001e08289910000ac800a08085d30001f8800e082efcf0000c48060116024003c06da5c009a1a5bc0007e0804483000f0c801a08009250d1510802218567c005a080169f00d6f88104081679300139083d00803a13005730801208031090550d480362399a0006c080003d080075703a729009eb4e734022c410f4c00f007959c006c080366d050d9c80140a4ecc0030080015d1142d4801c249984005c1c74c40016034ab800320303d40016,
  0x800f5b029d10802808003590a7b20809892819007723a572c01be083418f00077080040800edb0144788002126484003c6212cc004e0ab7300034080044313f4e8802009cd85500000880640801c4f00dbc0800808003df00a870803010051000065402d400b4080c6eb009e2c8004080134502bbe48014038e9c005208001af080022d026d19000c310e9000120800b1b002ea48036034e60000808276350002b0801205b34c0034314b2c004e026958006e30c014022e08018d90083f0801e080f8d1004f1c8778080001712474c800201a2400010080016f015ba080182fcfd00008080067f00f6e08004091f87b0000488024080198124ecd0807a52096c002808001fd0072e480121254a800200af59eb000008802408003ad0733a0803c0800cb50033c88052080017504284c80121d63a0003208130b7000b0c800a1e1d5800540853deb0000c0802608001f323f0b48096,
  0x8009ad0e2aa4803a08017bf0024f0803602712c004edaa228000c080217d00fbd080300809d5500a7d080780802ae300a320826405074801564130f4023608011d7109000800a3a63bc00201084b400a6080011b2d7aa08020082260d000820800c0237b80016080493d001fbc80120d50d8001247ee9c005c08f481d00001c800cb3b2dc00540b679400a00800371004a1c801a0800641146df88012087441700005c8006082d9a9000068802213fb5404ee0806f0d012838831608005771879a480124cdd480012059a2400ae0c18a80014022ea00010c7ac4000260800581009c1c803c04b0c400160800599019d7080620c424c003408837400ea0802717000f9080360803ffd00f41480500230540048715b74000a0801ea11121a080140800d3f16c0d8803601a83c00dca7d32400140801085003d9c804e08004a90091308030,
  0x808ce3007d58800608016cf0f071480140df6fc0022068340001e11486400203786dc0012080186700bde0802a11733401c608014210045c0803608000b508000fb06681d003e93af280090080023b0d43a88006080a759008ec4815a0802c590025f8806c41aae0003c5fac48005c0842a5d000050804e080d94500722c801e0b11a8002e0c263400240806b57000924823a08000830520808258080004fc73cb08120084605d0000908032080030103c29c800c0800295080046300b8c5002a08010bb4907c080525fbefc000e0802753025900802a0801f9900986c8022472ab8005601e26c00780383740166081e2bf00060082b40993b8006408002dd013470800e088b4f5000134806014f4c40048080060d0f67f4802e0802ba300cee880480800b2d4a2e7880265755dc0066590420009008056d500acc080ba080061100bedc808ad7483802620801c2d0096e4806e971f18002a,
  0x2af6a00024a74878029411d0b001b452fbd800f83858280034082278f000b708018080006706ce4080ea56f58c001a438418004204a744003a0800e59004140800c1044a80024080137b03a7a08014244208003a080aa3b006cb4802c4c963c008402471c009608044a5011848800a0823e090001bc801e08002510aafe880c80800b8903f748826a213ee4024a0808fb700141080060803e1d00ab0c800601d9e80008080281b01bce8806421d200006e08024f50822c4830408005a701101c80c80800bfb0012d4800a3302e800c21ca204003c420adc005ea75ec0002a0800cb905d804803085cb9c006e02ef30001e044b3c0036050e580060080024102d868801e0baea4001009fd10100000c8012d55ad8007e0801e4f00360c803c062454009c08008c3d68cb4858a262268000c4a56d0001c,
  0x2dd4c402a2b8c2b001c80800c891b55c0824408000fb16585881ee05f864001c08000b5759414800c08238eb0002dc801e080cfd1000ed080080800ae7006040801e0d5f34002808092870001a4806cc8accc000e080042d08006fd005a41002a13ff6c001e081a1d30000b0805808246790010808008080101f00b090808403f008001c220830001e0803307003b4c80c0080035f0631d4800c08058f10004bc80720800455023508801e06f834003809fa0c006a080003d0877f880029a8e0c03160801d7500b4a881be08b165b00005c8060080007f08000950aab6d002e0801b5500eb50800c0318d80078039678002608008a51d75cc80300807a4b0007f4809a11d2b8022476430000460db8940036080178d004368803c024e7000260800abd01013c80769a1e38013e167d9c00aa4a3578001608000c721b9348068080934300c1f4806c08008ad317f24803a080009508000d30b2d410110,
  0x80010d08a804823c09b2cdd00001c82741e5604008a08001617e4e00802a080003b0a0f8c80021a98d80012454084003602d05800188394c8002408329cb0001a080a81a0510001008003ad4387b080240800409430068801808289810000d8802ca0ca2000160801f7500471c800e0ace819000008807008012970027d8801808018070793c8802647158c00300800fb50f0c44803605a130007807870000f6080018504444480ea027440005ea8696c004a080020b0147b080127c040c060c080004f08b60480ca05ad20001e080094f006edc802008009556876d4804608001b782a568801e07e3b4002a0803b210580c8804e0e84c4002a286998004e0802861050a8480801246fc0016835dd0000608003cb064e6c80a467feac00100dfadc006808004b19f2b7c80120909e8001e081ff0d00035c807208df6a90000388030080254b009ab8806a,
  0x11c9380042081d65d000bcc804e044eb8001e080258d00f8b480401a80d400061d13f00002035e1c004008022a3018534803803dbbc0058561f2400cc3f72b400480cbbbc001e075d68006e50ffe400060800647011080804e05be340160080020b03ea6c804808021b5000edc804e50ee4800203b4ec80010080006708002650293290036080078b0221ac801e080052705bfb08020880250007616d64c048090ed24024802c9cc00f41aa2dc00080800f590c7c5480520803ff1011a4880140a7ef000100806b0500a770805c02f968003601fb14000608005ad14a460801e080065534cbdc805e080011b08003b303d27900120806b93002f64802675b818000a01aff400aa23df70001208040870024c480700800c070bb65c802c08009072dd4b4806a633c6000aea7ace4007e080122b0134e8803008083d700055882fa,
  0x24862000662c563c028808001f701ffe4800a09bc10001a081e15d000e54807607bab0001a01fd0c0042088d06700003880060802a2f09ee1c80301758ec00360842aa5000040801c0800047055b188012080205f002a54800c23c814005a07f0f80054060c30057619c494029a0800d014a81d08048080002b0648c08048a1ab10000c080016f013ed88006958b0c005c080018dc22e9480b42b0c6c003008018d1002134800408005c900609c8042080817f000f00804a082d91d000314802e0ad9d000621d101c001e088c10007207747c000c0801bd703eb04806a0a2e400032c99064002802d74400088d24740084c5e0cc001e0474c8005226c66400b055384c00ac09d6d4002c0b5f0c003609b63800160800851062dcc80e024a3fc00a6080c03b008ca080f82f5090054c,
  0x8ea2a7000018800e80161c01ce2c1190009a0830e65000114803208005ad00adc88040080b179001fc8800c0802a6502a6c08120080002f080006d04fc81001409bd08003408051b9003390823c080017b2006c881fc065b80000e08028bb03545c803a8e0dd0000208254e90003dc80068396e0004e0a663c004c0800ac10494dc80380800c2f05100480662aaf70001295f02400a26744f8002a081d18b0002ec84501b370c00420817add000130804c033c4800361a93dc006c08044650023948006083bdb30003d88036080950900312c806208000ef016fa8806c0895ef1000020802e1c18ec001208052bb001ce080140808e01000b7880880800a3d0037f8800c080064d24c930801203d674000c0805bf300029480f008002f533a02c802c0800b930212d4813e08001671dfe60805803093001b8080501d0337c083400801d710015c0800602ccac00060802f7d000e588018a55c28008c,
  0x8de7fd000010801c08000b31027c8805c080009708003fd0632610088082b0ab00057081040802c8700e0c8811206b82c00da0d8130008408008e90f1bc88076080136700a1f4801e0800043d9878082c00800061145300830a08002bd0236c480244734e4000e08083ff006728800c080299b0cfdd080180b164000a60802e9d020e8c808608004bd05d668802a149ac40028100003b3364a4805ac16bf000720800397049e0c8030080134500156c805a0800409053478803c080c2050013e08006254544001a0ad260004c160d28005c5431d0010292c78c024608000c5019c00801c0800061078528800807fa68000a08034e1005994806626bd5800aa12f5d4028808004090737ec8010080038b24b2bc80142afd7c00940255b4000c0800047080005904d3f5001808286f100027c805c0800b1b4dd67c8028080794b0006cc80720801dd70107d08030080009701e75081ce01a04c004a0385c0004c,
  0x9bbb4000404d0c4005a0800db71c74c0801408014b100a418801e08011a5074e6c801008008699cde6c8012618d08001208003fb01296c805a0800161080025706cfc10018080051b01f4708060074c70011a080af090005ac8218170d140108daefcc002e08129af003300802471686800c242475c00460806965005268802c5bdbd00226021a2c015208000ad02cce0803401ecd800060463bc000c6feb2c00620c6ef000a00800d690027f0804a0926bfb00001c80340824cd700006c800eb7e188001e0800f0b022774801008007ed0800805001ddd00608b770c0140080035f0f9e8480c60922d000fc08024d900705880640800d8b199bf080180da4600072245664003e31c04001ce080552b0010fc807608357970000788138201a38016e080024b02e1dc808c08002f51345048052121fb0004a08011ef0acbc480100800d85002364806c17199c004a,
  0x982a97000010804e0ced7c004844f30c00a80f95e400128aecb0006c0801d5301ad688010080365303e9e8809c08002ef023820800e0834b5b00005c805a080358d023f3080100804e9b001b30800208092a1008c54803c080549100448c80520800e09120c3080a80a9e0004980802e5b00fbd0838008002ab0084b08024052418006408004450111c0800e080028d0cdd14804001f74c000607c33800c831dc0800280800dd5004638802608067cd017b94801e0eaa70003a0800a7b08325c805a080016f0124f8808c085eb85000050801202e73c001e0825a2f0001d0801602c5ec000c0802c2300c4bc8008100002530a87c8052612108001208000e30a2bac801edd9d48000e1a03e400360804997001f1080360800b7b43ef1c8030042dc4001602ad380038080949f0038f882a008030fd000b18824ccab77000cc026dc80186080422f00102481b01e605c0078,
  0x2d93fc00060805d5500c5b8803666476400683b7e6c006c0801297171254808208008bd00b400806208003c70d448c802208001150103c8802401c530005008167350003d0801e08d55b900007480a6215ec801be082351300008c808208002c50518888482042ca4000414bac400681ed1a4001608001fd06660080541ccf98000e1fb3f4000c08003f502516c80103863dc00f802afc40034080243d000744804a081b655000158800609f59c008e053490000c080afb7004818800e35ed2c000a080004923cda8802408ef20000e0809d270011fc80907336fc006a080134f036db080c008097f7007cb080b608da0bf00001c814208024fb0fb2e08072794844005402aa5c006c0800407008994804408010fd1f2e9c80040223a4035c0fc004013c6356ac00900207fc003e1c98e0003c08001af08003ad02931900280f5bc80014,
  0x8018d90009e48024082bba30006cc801208005ab0621c08068230450013208004cf006314815a061a88001a9da4040004085be490000848072629f28000e080a3e1007b0480280804c93005a0c801e0813c4300021080de0a692c00ea02a90000de080038f00f3fc8050080016107293480304056bc001008008ef51a34480060335b80068080555b007a6880543238a0043c0264d8000c08007cf109290800e0800cf1011aec8034333aec000e03ebd000104bc030002c080510d0007d880420d7a14000c070414002e080008b0800125039c01005a0806db700d0148014080246b02ba54802e086ab55000048804408005f309cbc0838a08dc8dd000044825c080368b00978c80d4080038f358204804c08000ef038f04803208004930c9ef0809a8580840074081754007c0800fad03e034802427117c00260801337004f1880400800259032928801203bcf40002039b80002e,
  0x80191b01553080462ddb6c003c04f22400380829d7700011c802408fb3ad00001c827c0800409006374824608000a7080016701f5d10030080015104e0708018080f107005420807c08009552af4c88018080464300e83880060801855007b9c803c0800dd500b4e4805a27b88000f21d3c7400128e2bf80034080187d001590800c08051170032888002081d7470000ac80046ff474002a0800061029bf8809690aac400722136d800e0255c5801da8d7b7c01a20c963000c0c851d001e008004e10f7d10800c10000251db36880440a70343000010801e0801b31003c5c801008008599de954801a0802527001ee0803608000a7080026903053d000a08023950260a080ba01a6c4006c080230300f06c81700801c0900c3dc80e42374b400520ec298001408002a5006860803a50f4840092420c58014a08058bd00056c820402a56c0174080a0990097c480160817aef0001088026080134f0040e48070,
  0xf0c10034c02d9a8004208000d302250c803c0802dc500fbc480240803835003f0c80027edd50000c080091d122828804208002f90ad9e4802a5a736000280803c2902739080300800d793fcff0800e08009a30028ac8010080021d00f83480120351f00024080dab30003a880184dcec8012c0800043705c0083920fb95c003a044a48000e0806fbb000ae4807e0333b000340c9d68004408116e70019a08028080009d19ee7080b60802f45007d44802a080a7fb00b3908054af21b8001008016db298cf8800e01a9bc0010080127d03b73c803c81bf4c018208000df080010d01d6f1022e04174c001008072a30002ac810a01c34000160800295007e6c8050080d181004bbc800a080055d00522080020800233080042500f74d004c080004708001072b54bd013e08065a100c1c8803c097b90020a08d60af00003c80480801c2d00c36c81fa0b49e80004080011b080085f0127b1008a854094002c080d5b5002614808a,
  0x8000fb0da0ac81440804fcf000d7481020802c870192c0800641cdcc004a08006a30381e0804208001a323f7dc80ac0a367401ac0821505001594807e08092ad0032308012080035b00c0d4801c0800ec300189c80121fa490004205c4e400c8113dec024c11d74c003a032370000808652330001c0804c08004e10bfc88803c4988d0002c082739d000a888006088b96f0000bc801c0858ffd0001d4816a087b42d0000408468080092506a0d080240800737004b9880220812ccb000e0480060800f0b2c6238800cab8c400050080010f08001a508b6a10016083213700015c80382ea3d4042008006fd002ccc8012156f20005808015050197d0800c173898001e073f7400300800251028bcc801837f8cc00a40c911b5000004808208026cb00e64080666e02bc003238d3d000340801ddb011988801408146e9001100807e4aeb1400dc066e1c003c7e2bd40006080017508001a3045d69008c,
  0xdc97e4001edbed88009029c5a80016289674001808005cb01bf9c805c0800fe914f21c80724a3720001008510eb0003c081d008cebbb000020805e08a8340018578b5c002409a893700000c80200806e7b00035c8034080ab0b0053948044081b92b000b5480180800257290d14803c090f34000a0801b0502bf8080120800c2504b9fc80140be59ed000004804c080019900c00c8096080220313c170818c01e13800e00800fd9004f7882d6078be403780803bb90003ec800a08000a72aa51880080251980016059514001e08001b700e61080740693080004220080008c6a56c80064080091d089e20804883cfd000fe080044519b59c8078446354000c27d10c0004098abb500000c80180829f230001d4800ca10694001e124f80003c0da86800120aa11e300000c8084080e7550012fc802c1bacfc0148080008b08001e70640d50170837c8c0064,
  0x800e21001440803cc4cb48006e08438170000d482220809a8b00d3b880304c39d800160822e37000e4c801804f2e40012080158f1f2258806c0800517032730804808016eb011ca080240371280002033284010e059b28004098a7c80072080ad5300404480ae08005272ac8e880060f78fc01b203c17802c20803dbb01986c8108080001d080008310b7150030080dfc30007448036228b280014080134f0361c0801c02b57800020800a634278d4805408003fd0040b4803608000951c21108114835e9801cc15ff30001e0806c31017e7480323e3570001e0e593c00be08311bf0001c880020800c7700260c8016080089f03c7c8803c080157d008a9080060802b3300bafc8048264f6c005adaf160000e0bf774003c24f88c0006280dc00030a144a001240800293060c488662180f94000a0816bcd0000c0802c2b76c80054a39b400006,
  0x80b0e10001c4801208027c1014dd080a01f35f0001a0813f3f00121c804208004630052e880540800ddb0037908010aaef500054080006d0348188036080040706a5fc80260596f000400809739001230803208b83402da235e4801a0d6508800ea0fc3ec000430cd14001e0800eb7003ba0804808005c902ffd080620800ed102868480040abfbef00000c80840460a4001e0ae5400006080043f047d9c801801b4bc0026080c8db000bf8808e63f8ac00920800f954098b880de080e10100466c80420884d800a0080790100c4c88176090c52b00001c8186080954b0076008282080165502539480400800151410f34807808007b5005034803208039fb008b7880040802c81095820803c056fe8015c0801ec51716f08048cc2520003c08001a304f0f880480cd12801f4080ae590021108060080033b06f6d0802a2619140048292454001c0d75d4000c57f2f4001e,
  0x16a37400120800a634aa9e8806c08af65b000070800a080024b008094802404e45c00308fdb7c00020807a57012b3080900922abb0000108028ca4ca0000c083ac67000528801468c0e001ba080f6eb00018c85c60800d21375be0800c0920c800064d9d44001e080022d01190080241a436800960804511000afc8072080058119487880889c1ba8000e396ddc002e13f0e000060803ba501b51c8062d87b50002e12cd4401800800fad00192c80240800e4b007524801408004a3008104801c0801bd9011f3480080801bd704211c800c036c4c0076055fc8007808af48009e685f3c01120801a23012ee883c608002ab0104f483920815b89003058802a0805e39000a9c8036080201b00717880040874b27000090801e0874d1100009c8014080587b000cc480060800089080032b04850100605e6240002e0801613005c1c801e065a18000c080006b0fd9b080080842dff0002808036,
  0x3b88e4000c082cf5d00083480362491080024d0a520003048bd00003e4b157c0298106b5401d602598802400b957801d808064f700b808802a0800a7f8abab480240708b4003e5cce6000580800af100a7d0812e082a99b0000c480c408005d11d94cc800c15a914000e080fe2f0004a8801e088c8d300001c8028694014001e06819000543d6b18004a37b0dc0034068fac001e25a3700008080077900b920801c02401800e6095b64003a0352680014501940000a0a991400364350c00078080095904db50809204657c001808002d7156fac82560daf70034a080082100a324804c2cbcd40048055cbc000808005cf3db8a4802e100008907fe4880300270a8004e94f41c007208000a70398e8813e219d5c00e40800b9303b8bc8020080586d0005ec800a0b00100032,
  0x8001df01059080020802a5f004564805a080041bc223b88046056d3c001402fedc001608041090022f8804ec5feec0078080d3c0006080035fd3cc208056573e2c00d6086a3d9000108829404faa003f803631000820d641c0006080013908001c902166100320292340096080152b16bf7080160802737014c6480380d3864004808020270046b480400802c69002e8c802408000d331ba14800c01b63c000852501c004e0800ed5013b88805406131001242172d800427777d40020081b98f00041c8016080163d0d9a28802c08000c5080010d04de61006408001010111a8805008002c5089858866004080800520801acf0370448032043790006408aee2100004880b0100001f22b8c8800c246cb00022080114702b98c801208004fd00cc1880420800c2f04b35480240857f400260551f0001e05a554001608005cba9db388026080ab7100660480760231900012,
  0x8016bd0029a4804e08003d71d79b0833a3b475c0056080044302ee5081fc0805c8900d998812e096e09b00001480720804be5010258802208067450032ac8054080172700306c80ce0811900246bb35dc003419fb24005c0800397b50cdc803aceeef0002a080757700032480320805b670097d8800408000c5080017506303100020a8a84003601b200000a80a66c0024080015102b14c808c146324003a0800c8300676880860800be100e9bc82aa2cbea8000e06bf84013608005cf004cb0807e1de01400061d7b58001435b6000046080207d000d5c8030048294000e08018351d3b1880b410c370002a080098f00197c8076095e67d00003083a4080195100153881b62b9bf4004e47db00003a623fc40002080220312d1a8800408002a17c848080420802803002db48002dbdb8800c00824c7900026881500846cf9000118803008035510026688028052c98000c,
  0x800bb70ef410807c4ab518001a080115f052a0c804c01b7ec000c080085f00764480481cf8240018905fac00660800e5d25ee2881040800f430290e081cc3c16f801ec0800d2100969080148fc8b8004c082ce45000270800208003470881448030080e1bb001a3c80d80546bc00580843ab100005480300990fc005a0c0eb80002080010f54b504800c0854a1b00013c8022080013300f408805c080b57900014081d40802c170ae2f880e808007cf0032288084073740001a0801e95000934809008088510005ec80347b6f0c022421baf4013217a0080294049ff001420800eed42f2348032027448001684279c003008001a30492b4801208019970008b8802c08005a7011fc0801008256b700006080061c2a74001e1268880014065cb0000408b85c100001880060801849009d14806c0800b11001614803854344c002803a464001e08001913fbd48803e,
  0xa35c340070044fac019a0723f8009a0243b400060baf18000205f32c002808001d32968d48002080045d17b8a0803a0801169003bac803e0801867008b70802408017090b0978807c1c641000e0022070008808276bf0007e0800e080051515143c805e08018a70099d880665b72bc0012027a0800240860dbd00003080c20806c19000634834e04b77002fe0800d1f0074dc803008013f904a7fc808008003c706e62c80ae084ac4d00009880580e4468006e080e6d50017148012080080f451208800a0803db50004ec805a0800dcd01c2008018082d4ff00081080120800b29008cf4803c02f5ec001e08196bb0006a8800206121c0018094ccc0006081d41700044880e20bb38c005402381400301dd384003c0800a6100251480660802519028a888018080031d00b1d880680803ba5006e48807603a49401a6086b14900007081861ada6c01720801a7d0c34808098,
  0x9a818000e08003f10139cc8018080562f0022fc802e080009d08002510b00a1000e08002a12e0a2480060550a800340801e0b00159080482b47c0004208c16c001a080398b000418802808009d901996880122e1664001e09580ef0000188012040efc002608019ab000998800a7350fc0020096fddd000014801c0f7adc000c01d39400124d3760003e08c719f0000148004415eb4005003f1940040080142100f15c80920800ddb031d7880c60801d3f0a7b3c808209c498030e080019900b45c808a26f0f802b0080392302866880ae080a60300045c803c01e714005a4d8bf0003c94177800380ab6f8001c02b41000060800151700fd480aa080f8ef001f10801090d530003c033a68000c068a00006e0800dfd0150bc80700802eb706c98480380822e83000154803c0f305c0012080268100104880100df3c80006080566b0028148080,
  0x80041900612c8056287900000c425e78003408004450ac980801a08098a70009d4801e0801df90012d080340801c1901a29880bc13c55000480804bdf000320802a0766ac00100994ec000e0801d750008b08006027f34001e0948d87000038806604e41c00480257e400660261a0002e0800ddb00120c802a01b510018c080151f00abd8830e0e5b64039c0802fc30031f480dc055e0c00685fd1840042b4522800220c000c003208003010af5b0805208002511581b480084f981c002e0800e8f008f4080060802c9f036024800e0818d310006388024c7e6b000487cb4c00084080181d001448804c080045542bee0802608004d51c6504804608003555e636880060f4cec002463702c00080800241080041901e585004c081256500426c80120818af9000198805aa74834022408050fb00382c83dc08000fb0334ec83b60800dbd27ab688070088e780090,
  0x8089ef008084825244861001f00c34b0000e0808cad0001b4801202081000a8080dea1001400804e8102e40016082800100007880320800e3b005f3c8052096930002407c788000ed3fc3c0034080e6ad00078c803c202a04000622aa60000208021f5001b2c80101a1c3c004a080016f01b8a8807612a2b40072080dfc700010880b4080006d0800119027e11009e5736d4000602684802f808095cf0015d881642baff0035812f0c000020947ec000a1c051800081122b800cc70ad8000a808001b789fef0802448f2c8000c080109d44e2108004057a680026029bcc00700b7e04003c08001cf15cfb48050051664003005965c00880800551212acc81500802c170a8b348008021194004622600800e414ebf00288028b00033608010f12ea87480a2da48d0003e01d08c0094,
  0x8007bb003a44806c09edfc00e60816b9b0000e8807801a12803c60b686c014e099f60000c080009d0a37e8800e0c1f1c00160802f4b07e90080682b9cf00004080015d02caa8804a053aec01a2080044f37929081da03d80c00aa08004c10ff26880042949c000140807d3f0016e8801612f084003208001e707a918809a07104c00360800d8b014e6882f4c7cb0002340808ca7006168804a3af334006c100001708000bf0dab9d00721a900800c40801727007440802c0a280800360e71c400162ff0d00078080092f008ca08026080244300f274801e25c5b800480808293002eb880bea31ed4015e0800da30085708004080047f00ebf880060b44740026080e23d000350802a04b15400caac9278000c0801a87040ad0801e3f1314004408ba875000044801e0848281000430804633e75400d408005ad23ef6c82b072d1f40044,
  0x8000951422808166080398b03e19c803c37554c0042022458008c07a96001da080154900b7f48262080146f04b6a880140565000028243f90004808000f112efa0800608017b9000f3c8030d2d5b4004205d03000324c4af400d2028088005e0800823047f1c82be0802807097950802c0a8e49700000880540802735018710800608043cf00052c80120893b2d000040804e081bf730001f4804e1126a8001813d3a8022c0806faf016e00814a042dbc0176080015b02b8808028080026b9968108078080148d006fc0800c0d5eb800080b2823d0000088166078c6c000825ad74009c0800209007244801c44b7640098081b4330006ac8076080de290006f081160801c4b00305c8136080017b01e52880ae081fd6b000a5c803808001914dfd14803004b8cc0006080082300a220809008001fd080022300efc100280420f00060080002b11b35080140801fe7000d8880581b652800de,
  0x4e5420004811c4b00010080010d0b2e30802a0c5a540056b947100022025b3c00a2b652a8002c080079d02df10800408003d70078a8803e080157f0014fc809603362000120801a030d8224802a021b98007ebb4e64002a080052903b938800a080d1c3003864801208007bb1d6be080a8d5ced0006e0813ea10004b480720806fa30003d08136083c9070001d4836e08005e702d758805208086b30061d48048100006542894c80680943c4011e0d39f801da8f940c0074c7e44c00280800b8d34d01c803c8ba0dc002c08004810ce4ec8046531f00006e080cbc3001ab4801808001853760ac804e080006102bb8880b48ca91000c61829fc000a0eb4d000024505ec0022080050b3d0d5880ae08113dd00054c812208003f1005ff880a2062c3c00781fca0c009a08007373dc50080382c7130001808001d300d360801208002bd0c364480de,
  0x6720c005c0809aff0043c48012368780006408034f100f3a8806606edb4001a08004fd08005f30042b90048026888003a080083300fa1480ea08007c902c22082420b7a6c9000004804e45ed4000780d6f100190080a10f0062708012095f65b0000248036d805a0003c1f32d8009e61f97c007008665d1000114838608010b10023808060155cc0003a08197bd001adc80320800c11001b88801e080094900f59c802a08000c104ad08800c0c86c000100800d0f001620807409b468004601e7a40012080e189006258801a05c7440070085068300012c80506d487c005e652a58004a08008cb1c016c80ba950f9000244aa21800220800c8308b20c80504c0cdc000405e4c40024ccdadc00080269ec028c1d0274057e01b49000be0e45ac003e023d88006a080187d00c92480422948a000680801b6b0039108018,
  0x80568d00e4fc80a2409680000c0800b650b3b988038099ea8024621d8f40010044de4004229bcc8007202280c002cbd943c05c408153e500010c80360802905006c58801c080001713e66080a87c8570004a03ea34005808007cf19f3d4801808011fb014724801a08000c7267758801208f2040004081123f0033e4805a0802afb00c76880246d26c000600802b13089b80801812b550005005a8b000101b9510001408000e308003b901c169004c08027b30077108030080003b05b710802a0817a401700803eff00a7ec806064a9e40028080064d49e9248018234aa400660800eb708ceb0806c0801619002ad881380246a801f408002f92f6c00818008003df43610080b25f429402f408014d501524c812881fae4003a080025101daf080080800089049a20803c082390f0002a880180807b5f01595880060802bcd001d2480221369080030080016f2187d88096,
  0x387e8000c08da425000070802e08029ed03363c803838b96c004208008a51f0d60800a056784005a0967f8001e0801709003a5c800201a3a800600802593000d8880841c5e30004608001eb1c49f480a431519c000608001bb059a1080cc0df6a800060800d69001414803a305988002c1cce40006408000d3039018805602977400c402d93c001a0800c4100a730803649214c00041a36ac006e0cb44000ae080163d001dbc803411c94c035008023a700151c828230605801a40ca13000100801b4104b0f08054082d5e70000a8803008000674e12488038065d580004080300d0008d0808c5562b8004c080022d247440802a08092c50095c4802008021a1005c0c802e08040a3003c90803811092000c605a67400ba28282000160800dbd001b6c8032080e6ab006310800a084d9210001a4800e08399710000e0800a09cad40024,
  0xc5f3c001208005510713e08004080071f00295880063ee554000e0839a6f00017080042213b8003e026f5c007208067cd0084e8806a0800d8d0e24648008089ad40024080149f005144806035e364003051209c00420800dfd00114880280816c670011e8803608000e915d14c803c0c953400561efd180072459f7c007e080b381002fd8808808009d90016f883865016a4048008007cd025694809c06f89c0016080187f005e0880620ce5cc000a08000e333612080360800dff02e88480060340f8005c0800869004bb080460801e4d002afc80804e389c00160801a69090dc8800609453c0020080697100024480360ab200007c08039a101abc88038302d08014e07c80c008c082b3d9000134808208063c10013e0804208008e128176c810e08012410036c08072161d9c012e080201b173e008520080010d0597c08078a8a8f0003e0800301004d2c8006,
  0x714bb00006080bf8d001754804809b261b000014800a1ac340006e080ea2f00116c803c0800209084fbc800a41b15800540806dcd00c75084d60803805001094800608000c108000d30277a9004c0822e65000120801a0aee5c00220802ac500b4188024044160001408007cf00f4d882a0081799f000bd88192080010f01748c80040800e751c1eec804208071db00b7a880261aa8d4001c094d04003608bb3bb00001880080815e03002e58801c08005a7193e30804e0800199008fdc800273faf00004080cc590010f880240800851037aa0800c080003b0850c8809e0206fc001c080b69b001d34804a7801c0005203290400120801d2107a268805c9dfc40001e08008f900c7cc819e0275a8001608003590c7fec80140baf040064080018d44c51480cc5ae55c027e080205100081882a407281003f602a18c000602fa18001e0805e8b0006fc802406420c00060846c9f0000788002,
  0x9669800520d305c003208001a5092440803a0805917000d2c818608004097932c082fa081815100249c801a08007bb03cc58818a080030500eafc815c0b4a740122080393d00c81880120d23d40012bf6b40003401c188008c033f40007608043e1015e34800c0800c0b05ebb480260802add00103080841d4cc8005e0335ac000e60c35000545f1d58004e081d23f00017c802a0800dc7009778800a4a19b400bc01a4dc0022035aa8004205607c004a0802ed30525108040080049d041c1080140800065080036d02966900340800b7b451c80809816c030003c0854ff5000058808a01ba6c012608052430002d88268080103d0c163880fc08620b3000150817a08000f1140a3c80ea080008b01f398803219ff540022080048b0077408020080160f00230080840804ea102f8a882dc08b2dc90000408022082313d000084800208003e500a078801621917400240800b1b001c44804a,
  0x800b47917b0c802208009a9001fc8800e03c1e400be08048130168c0805a08029ab0397a4802408a4a910000e48026080009d01b208802e19557c00ae080024b13b84080120800049080064704f70500860bd19000cc08021af00e3c8802429aeb000e4783388003429a48000c89fdb1000f6034954053a027850003408111a30009d8800c0565b0001e0805f3500bea4801e08000e3030ac8809e0804229005104805208000c7016278806c0801ebb000d20800c1eb9b8000608001cd3eeb248068974d74007001d00400060456000036085896f000054800e21bdc80046080e789000e1c800e08bea030000708076c6276c003208000e3080033702cd81400a080003538276480020800955001fe88024080be75000d6080cc092bd80010098d8e300001880320c93525000004805405b88c001206cc28001c08008c300a800800c08023bf00232880120761dc0060201bdc009e,
  0xc4b0f00038058f4000940248e8008c101980003c09c3e800062764cc003408046c7010374800c0801d9500654c803885961c0010082f95300027c801e0800dc71bb0d0821655889400e0025b440058080006d080032b06fb1d053004922c00a68ac498000e08bf56700002c801e0802f4d0068508036c09064001608001011faf8880d208000c502d5ac802c02f3cc00160f627000a8080004f08003b30bdc0100241bfee80030080d2a7003468800c0bf640000e0833bb100023c802a0805a950019f0800c47e948003c080dca9000740802e081427f000d4480180580140008081cb0d00008c801c0813df900207c806e062030002417c068004c08004c1011850807208011f509f92481aa0800829577f38812e0812c710000c481540800d8b00d284844c084eeb100007480240808243004dec80220801ee30226b0801e0885aab000054802a01a940001a08001cd08002bd01471d0078,
  0x809a6100b1e080100266400048080483d013dd080320804133039a1c801208039cd00a288802a08239ef00071c802a080023312788082e20fbaf4005a08004eb003818800a08000a7056cac803601b168002c159130002e100002b441f5480240809d5b0006548012082ae2f0001f880660803bf500d1c4804ece700000060ab9e6700000c803801b29c00e80854acf00027c80ec25013c00060804cf3000a9080240731680018080001f08000890f39c9004c08022ed0012c080a208007cd0226a4800c39a2840038080017f352bf4805408012b500383c804098f4fc0036beea20002689033c0046036768010808006cd00b05880d8080008901c36886e00801f39003278806c169970001666939c006608001bb040068807a08096e501102c8018080007117419480040864313000024802423343c0048080264b00092480140807e9b00f85c8016c43e60000811d550003c36b8e80094,
  0x823ee001001f0da001e80837dbd0004d08184080019100b29882a20d3e1c001008006d3020b5c80020819963000e2080be080491f00813c80260804ffd001c48805ec5d774002c03ba2c00460811baf000e28801808033350015a8801408000fb0158e0806a0827c050002f4800c080035b0051cc802a08002654b3d20803e042f4c018409e0dc0188ce6aac00060820e5500028080040810b9b000198813407109002104f1050017208002572eb59480d20bd948000c10263000b00268f001140667180022080103d0014c48098081aa8f0004c48048080699700098c8012106120001c080c595000f4880500db518002e0800a7b04ae14803c0ca98c00060802fd10784388030168d38005a8313cc00b40fe304000c08b25400260800c9d0e0338805e0e8764003203723802040800199028ae08484080844f011dd8806c0808bdb000c008050,
  0x49762c005a158a880112085a12b000174818e07f02801ec08059f3000ec080280822bef001170807e08000a308001df019b55011adc344002b80800fb30244b0804a0699040034080c01300390c802c080276d000724802a543238000c043f10001e3be9dc00420800161080097100ab11003c08020e7000b48802a080004908000895a66950018083cde50003648088025e54004e2a0108000c6aa8b000480804c7901620080f6118d7c01a6080ba070007a883f60a024c002e100002b421080801e01e834005a2cb050001e080004308001e707911d4020264ac400420805e39005270805208007f72fc40c808408005953f5d0c8014079f6400100800b65010e848050080044f00f7848052095358000804758801927f09f4003a080f4850009f0807e080e4f500383480a4080321d001f9c80422a1498008808000c1080012530b9e900120800aab46d154804208009eb0033f0802404fc680044,
  0x8399f50001c4809a08001cf080044f017b690362080753b0009f4803c7e844c0042020558003408006412e560080080800b93037c3080a886ba20000a10611c003608033a105bda0805c8e6ca80060080305900a5c8808a5079bc001608482800120c1f1400a4080b53f000d4c80100804cfd007c14807e08b2f4b00006080da02ad34003c080f1370000ec806a080059503e16080421c683c001205ea580084020730010e080002908004810a863d0360080dd1500563482dc047e14002006bdf4001c080254b00102c800e8456a8001e02c1c4001c08012cd03e60480140801acf0527fc80d286a7a8002801f72800060800419227ea4800e08010c906dbd0801c0823a1d00007880620804a5d0057a4800401c11c006e0277d0002402bec800a24b12340018162a84001008809ef00003c803208001913322f080a008145f9002670800e080976f0025fc8024,
  0x80636d001544802a080f535003ca0802201a97c004e08000673e2980804205efd400a2086538025a080166d2bd5fc81560800e750010e8800608279f5000064804e08040a90013f0803c294b080082080011b010cbc801803605400240abf99700000c804208029a1002568801e08000b30356f4804e08000710274e08078080013908001fd01d2b100d4080011b00e78880542998a000160800529042f548084080247900087c80240801a6b01c284805a01c9b0003eb00d740052084e6b300003080e408068630003488140b3a308001c0802ec100363080060800e8f23331c801401c6b40004575f4c003640df28001e0800c5f00303c806e08003f10096d081f60579e403200800c9d00632c81963114d800121897ec000e192298002a296054004032228400140813a8f000b8c801878e6540030ad5d540016080bf870006c0801e080d159002cf480a80800fa300189c802c,
  0xb18c8011a0802285002f3c8016289f68004e08868930000548012080191500133880840319b0003008013c3003ed0807a68aea400a80e0fec00460800185241bc080360802a13007464807208006a1009cf0805a0802cad000c84801e0816f1f0027008014235558008408068b101d830800a0800017241cec80900d89cc00180801e25006b4c80c808002cf3d66b4809a1cc72801ac0221500040080014b012ab0803008787270000308030080259f0d1f10800249751c00460800fa701b18081200800e951d6dc0809e1ba384016e08007bb2f6e88811299fdec02ac09f29cd00000c801208002f958a0e88026080174108494c803603f6d000820804ed1020cac8014090855300004c80062cdf88000c080127918f88080221a919c00544a69ac009c01d70c00bc08008ad00d24c818c2f168c01ec038dec001209a250003c0ab03800be61e8040014,
  0x6a627c00420804aed000db8804c0806d2b000450802677c1a4006a0327f0003613710c000833a9dc007208000df0e26f080120801bd702c05c800a0800e174d383880c00800119038088800e08000a708002bd06d9950024342464007e08043cf0003e883f6080007f0363c483d808145b700028480ae3ba6e000120405ec00460cf990002008000fb080051b02a071000a08012b5007ca480260d633000468ffcdc005402031c004a02c278000aca0674000c08029e30007448084ac7a0c00840807be9006bdc80120232c80038080016f080041b014999000a6e273400200810549004c5480d6061998002467f89000ae080068501bc8480321e6fb000d2141a9c00226c53e8007a0877653000154812a0800199010c80815e0835333000434828c3475ec005a04bbb8006808043390007d880040800125080015d00cea100c20c9a963000004802a08003fd0049d880d8,
  0x814ad30031f882880800af16acbd880262d1a740046080074f05da5080025f3c3c0054080125f024fd480300bf08c0076270948001e080002518b7e48050080026b08005150141f5014a0b54c8022002b8d8001a0800c0b02141c801e080059322e0e880280272b8000c080035b066150803e0245bc00303ecec400580816c37000834802a047730006e092044000c08057a900028c8004075fb40072080015d00e730805cacfe0801a8a17b2800ce0db634002e0817d0d0020d0803e5b5d64005a08a46001663990cc00c801ad740016081e63d00046880c08ce188010803c3780066080060d0062ac804808003d13236048050,
]

theorem S0 : RSFrame.seg 52999951000000 52999951997152 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500514044154145514555550154555155105555141151555554155515155545445115555555114555545015555555155455555555515555515155555545515555555555155555555545545555555155554515545555555555555555515545155555545555555555555555554555155555555555555155555555555555514551555555155155555545555555555555515515545555555555155415555555555555555555555555515555555555155515555555555555555555555555545555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999950991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52999951000000 52999952000000 52999951997152 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500514044154145514555550154555155105555141151555554155515155545445115555555114555545015555555155455555555515555515155555545515555555555155555555545545555555155554515545555555555555555515545155555545555555555555555554555155555555555555155555555555555514551555555155155555545555555555555515515545555555555155415555555555555555555555555515555555555155515555555555555555555555555545555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999951 * 1000000 ≤ n → n < 52999952 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999951000000 52999950991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999951 <= b) (hhi : b < 52999952) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999951 52999952 RSData.cov b hb hlo hhi
