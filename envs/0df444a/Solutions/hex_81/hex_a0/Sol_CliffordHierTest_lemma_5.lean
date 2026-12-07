-- Prove2me | solution 1 for CliffordHierTest.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:38:23.144038+00:00
-- url     : https://prove2.me/submissions/ae4f0308-6b86-4abe-9ed0-325822cad275

import Mathlib
import Definitions.hex_7b.hex_90.Def_CliffordHierTest_PauliNorm

open scoped Matrix

open QAlgorithms.Papers.Independent.Extend50.P30

theorem solution (d n : ℕ) [Fact (Nat.Prime d)]
    (β : DiscretePhaseSpace d n → DiscretePhaseSpace d n → ZMod (phaseModulus d))
    (hβ : ∀ a b : DiscretePhaseSpace d n,
      cyclicWeyl d n a * cyclicWeyl d n b = weylPhase d ^ (β a b).val • cyclicWeyl d n (a + b))
    (a b c : DiscretePhaseSpace d n) :
    β a (b + c) + β b c = β a b + β (a + b) c ∧
      β a b - β b a = 2 * (((symplecticBracket a b).val : ℕ) : ZMod (phaseModulus d)) := by
  have hp : Nat.Prime d := Fact.out
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set τ := weylPhase d with hτdef
  set ω := weylRoot d with hωdef
  set ψ : AddChar (ZMod d) ℂ := ZMod.stdAddChar with hψdef
  have hω : ∀ m : ℕ, ω ^ m = ψ (m : ZMod d) := by
    intro m
    have := ZMod.stdAddChar_coe (N := d) (m : ℤ)
    simp only [Int.cast_natCast] at this
    rw [hψdef, this, hωdef, weylRoot, ← Complex.exp_nat_mul]
    congr 1; ring
  have hτ2 : τ ^ 2 = ω := by
    rw [hτdef, weylPhase, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Complex.exp_nat_mul, hωdef, weylRoot]
    congr 1; push_cast; ring
  have hτ0 : τ ≠ 0 := by
    rw [hτdef, weylPhase]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hτD : τ ^ phaseModulus d = 1 := by
    unfold phaseModulus
    split_ifs with he
    · rw [pow_mul, hτ2, hω, ZMod.natCast_self, AddChar.map_zero_eq_one]
    · have hodd : Odd d := Nat.not_even_iff_odd.mp he
      rw [hτdef, weylPhase, mul_pow, ← pow_mul, (hodd.mul hodd).neg_one_pow, ← Complex.exp_nat_mul,
        show (d : ℂ) * (Real.pi * Complex.I / d) = Real.pi * Complex.I by field_simp,
        Complex.exp_pi_mul_I]
      norm_num
  have hτval : ∀ k : ℤ, τ ^ ((k : ZMod (phaseModulus d)).val) = τ ^ k := by
    intro k
    have : NeZero (phaseModulus d) := ⟨by unfold phaseModulus; split_ifs <;> simp [hp.ne_zero]⟩
    rw [← zpow_natCast, ZMod.val_intCast]
    conv_rhs => rw [← Int.emod_add_ediv_mul k (phaseModulus d)]
    rw [zpow_add₀ hτ0, mul_comm (k / _), zpow_mul, zpow_natCast, hτD, one_zpow, mul_one]
  -- lifted dot products
  have hdot : ∀ u x : ResidueRegister d n,
      ω ^ (∑ j, (u j).val * (x j).val) = ψ (∑ j, u j * x j) := by
    intro u x; rw [hω]; push_cast; simp
  let N : DiscretePhaseSpace d n → ℕ := fun x => ∑ j, (x.1 j).val * (x.2 j).val
  have hW : ∀ x : DiscretePhaseSpace d n, ∀ r c,
      cyclicWeyl d n x r c = if r = c + x.2 then τ ^ (-(N x : ℤ)) * ψ (∑ j, x.1 j * r j) else 0 := by
    intro x r c; simp only [cyclicWeyl, ← hτdef, ← hωdef, hdot]; rfl
  -- the product formula
  have hmul : ∀ a b : DiscretePhaseSpace d n, cyclicWeyl d n a * cyclicWeyl d n b =
      (τ ^ ((N (a + b) : ℤ) - N a - N b) * ψ (-(∑ j, b.1 j * a.2 j))) • cyclicWeyl d n (a + b) := by
    intro a b
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (c + b.2)]
    · simp only [hW, Matrix.smul_apply, smul_eq_mul, if_true, Prod.snd_add, Prod.fst_add]
      by_cases hrc : r = c + b.2 + a.2
      · rw [if_pos hrc, if_pos (by rw [hrc]; abel)]
        have hsplit : ∑ j, b.1 j * (c + b.2) j =
            (∑ j, b.1 j * r j) + -(∑ j, b.1 j * a.2 j) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrc]; simp only [Pi.add_apply]; ring
        rw [hsplit, AddChar.map_add_eq_mul, show (∑ j, (a.1 + b.1) j * r j) =
            (∑ j, a.1 j * r j) + ∑ j, b.1 j * r j by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
                simp only [Pi.add_apply]; ring,
          AddChar.map_add_eq_mul]
        have e1 : τ ^ (-(N a : ℤ)) * τ ^ (-(N b : ℤ)) =
            τ ^ ((N (a + b) : ℤ) - N a - N b) * τ ^ (-(N (a + b) : ℤ)) := by
          rw [← zpow_add₀ hτ0, ← zpow_add₀ hτ0]; congr 1; ring
        linear_combination (ψ (∑ j, a.1 j * r j) * ψ (∑ j, b.1 j * r j) *
          ψ (-∑ j, b.1 j * a.2 j)) * e1
      · rw [if_neg hrc, if_neg (by rw [add_comm a.2 b.2, ← add_assoc]; exact hrc)]; simp
    · intro z _ hz; simp [hW, hz]
    · simp
  -- the lifted `ψ (-(b.1 ⬝ a.2))` as a power of τ
  let s : DiscretePhaseSpace d n → DiscretePhaseSpace d n → ℕ :=
    fun a b => ∑ j, (b.1 j).val * (a.2 j).val
  have hψs : ∀ a b : DiscretePhaseSpace d n, ψ (-(∑ j, b.1 j * a.2 j)) = τ ^ (-(2 * (s a b : ℤ))) := by
    intro a b
    rw [AddChar.map_neg_eq_inv, ← hdot, ← hτ2, ← pow_mul, zpow_neg]
    congr 1
  let k : DiscretePhaseSpace d n → DiscretePhaseSpace d n → ℤ :=
    fun a b => (N (a + b) : ℤ) - N a - N b - 2 * s a b
  have hNZ : NeZero (phaseModulus d) :=
    ⟨by unfold phaseModulus; split_ifs <;> simp [hp.ne_zero]⟩
  have hωprim : IsPrimitiveRoot ω d := by
    rw [hωdef, weylRoot]; exact Complex.isPrimitiveRoot_exp d hp.ne_zero
  have hτprim : IsPrimitiveRoot τ (phaseModulus d) := by
    refine ⟨hτD, fun l hl => ?_⟩
    have h2 : ω ^ l = 1 := by rw [← hτ2, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
    have hdl := hωprim.dvd_of_pow_eq_one l h2
    unfold phaseModulus
    split_ifs with he
    · have hd2 : d = 2 := (Nat.Prime.even_iff hp).mp he
      subst hd2
      obtain ⟨m, rfl⟩ := hdl
      have : ω ^ m = 1 := by rw [← hτ2, ← pow_mul]; exact hl
      obtain ⟨m', rfl⟩ := hωprim.dvd_of_pow_eq_one m this
      exact ⟨m', by ring⟩
    · exact hdl
  have hinj : ∀ x y : ZMod (phaseModulus d), τ ^ x.val = τ ^ y.val → x = y := fun x y h =>
    ZMod.val_injective _ (hτprim.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)
  have hcast : ∀ x : ZMod (phaseModulus d), x = ((x.val : ℤ) : ZMod (phaseModulus d)) := by
    intro x; simp
  have hadd : ∀ x y : ZMod (phaseModulus d), τ ^ x.val * τ ^ y.val = τ ^ (x + y).val := by
    intro x y
    have : x + y = (((x.val : ℤ) + y.val : ℤ) : ZMod (phaseModulus d)) := by push_cast; simp
    rw [this, hτval, zpow_add₀ hτ0, zpow_natCast, zpow_natCast]
  have hWne : ∀ x : DiscretePhaseSpace d n, cyclicWeyl d n x ≠ 0 := by
    intro x hx
    have := congrFun (congrFun hx x.2) 0
    rw [hW] at this
    simp only [zero_add, if_true, Matrix.zero_apply] at this
    exact mul_ne_zero (zpow_ne_zero _ hτ0) (by
      intro h0
      have h1 := (ψ.map_add_eq_mul (∑ j, x.1 j * x.2 j) (-(∑ j, x.1 j * x.2 j)))
      rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at h1
      exact one_ne_zero h1) this
  have hcancel : ∀ (x : DiscretePhaseSpace d n) (c₁ c₂ : ℂ),
      c₁ • cyclicWeyl d n x = c₂ • cyclicWeyl d n x → c₁ = c₂ :=
    fun x c₁ c₂ h => smul_left_injective ℂ (hWne x) h
  have hβk : ∀ a b, β a b = (k a b : ZMod (phaseModulus d)) := by
    intro a b
    apply hinj
    apply hcancel (a + b)
    rw [← hβ, hτval, hmul, hψs, ← zpow_add₀ hτ0]
    congr 2
  refine ⟨?_, ?_⟩
  · apply hinj
    apply hcancel (a + b + c)
    have e1 : cyclicWeyl d n a * (cyclicWeyl d n b * cyclicWeyl d n c) =
        τ ^ (β a (b + c) + β b c).val • cyclicWeyl d n (a + b + c) := by
      rw [hβ b c, Matrix.mul_smul, hβ, smul_smul, hadd, ← add_assoc, add_comm (β b c)]
    have e2 : cyclicWeyl d n a * cyclicWeyl d n b * cyclicWeyl d n c =
        τ ^ (β a b + β (a + b) c).val • cyclicWeyl d n (a + b + c) := by
      rw [hβ a b, Matrix.smul_mul, hβ, smul_smul, hadd]
    rw [← e1, ← e2, Matrix.mul_assoc]
  · rw [hβk, hβk, ← Int.cast_sub]
    have hkab : k a b - k b a = 2 * ((s b a : ℤ) - s a b) := by
      simp only [k]; rw [add_comm b a]; ring
    rw [hkab, show (2 * (((symplecticBracket a b).val : ℕ) : ZMod (phaseModulus d))) =
      ((2 * ((symplecticBracket a b).val : ℤ) : ℤ) : ZMod (phaseModulus d)) by push_cast; ring,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hd : (d : ℤ) ∣ ((symplecticBracket a b).val : ℤ) - ((s b a : ℤ) - s a b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [s, symplecticBracket]
      push_cast
      simp only [ZMod.natCast_zmod_val, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    obtain ⟨m, hm⟩ := hd
    unfold phaseModulus
    split_ifs
    · exact ⟨m, by push_cast; linear_combination 2 * hm⟩
    · exact ⟨2 * m, by linear_combination 2 * hm⟩
