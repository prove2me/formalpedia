-- Prove2me | solution 1 for StochGameMemory.discValue_holder_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:35:34.911398+00:00
-- url     : https://prove2.me/submissions/b929bb71-14c5-4329-92fa-3d9dfe2bc555

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game
import Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec
import Theorems.hex_86.hex_58.Thm_StochGameMemory_discValue_continuousOn
import Theorems.hex_a1.hex_98.Thm_StochGameMemory_discValue_algebraic
import Theorems.hex_9a.hex_f6.Thm_StochGameMemory_holder_at_zero_of_algebraic

open Filter Topology StochGameMemory

theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ β C lam₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < lam₁ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₁ → ∀ z, |Γ.discValue lam z - Γ.limValue z| ≤ C * lam ^ β := by
  classical
  set B : ℝ := ∑ z, ∑ a, ∑ b, |Γ.r z a b|
  have hrB : ∀ z a b, |Γ.r z a b| ≤ B := by
    intro z a b
    calc |Γ.r z a b| ≤ ∑ b', |Γ.r z a b'| :=
          Finset.single_le_sum (f := fun b' => |Γ.r z a b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', |Γ.r z a' b'| :=
          Finset.single_le_sum (f := fun a' => ∑ b', |Γ.r z a' b'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      _ ≤ B := Finset.single_le_sum (f := fun z' => ∑ a', ∑ b', |Γ.r z' a' b'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ z)
  have hvB : ∀ z, ∀ x ∈ Set.Ioc (0 : ℝ) 1, |Γ.discValue x z| ≤ B := by
    intro z x hx
    obtain ⟨-, -, -, hlo, hhi⟩ := discValue_spec Γ x hx.1 hx.2
    rw [abs_le]
    exact ⟨hlo (-B) (fun z a b => (abs_le.mp (hrB z a b)).1) z,
      hhi B (fun z a b => (abs_le.mp (hrB z a b)).2) z⟩
  have hz : ∀ z, ∃ L β C x₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < x₁ ∧
      ∀ x : ℝ, 0 < x → x < x₁ → |Γ.discValue x z - L| ≤ C * x ^ β := by
    intro z
    obtain ⟨Q, hQ⟩ := discValue_algebraic Γ z
    exact holder_at_zero_of_algebraic (fun x => Γ.discValue x z) (discValue_continuousOn Γ z)
      B (hvB z) Q hQ
  choose L βf Cf xf hβf hCf hxf hb using hz
  have hne : (Finset.univ : Finset Z).Nonempty := Finset.univ_nonempty
  set βm := Finset.univ.inf' hne βf
  set Cm := Finset.univ.sup' hne Cf
  set lam₁ := min 1 (Finset.univ.inf' hne xf)
  obtain ⟨z0⟩ := (inferInstance : Nonempty Z)
  have hβm : 0 < βm := (Finset.lt_inf'_iff _).mpr fun z _ => hβf z
  have hCm : 0 < Cm := lt_of_lt_of_le (hCf z0) (Finset.le_sup' Cf (Finset.mem_univ z0))
  have hlam₁ : 0 < lam₁ := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun z _ => hxf z)
  have hlim : ∀ z, Γ.limValue z = L z := by
    intro z
    unfold StochasticGame.limValue
    apply Filter.Tendsto.limUnder_eq
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => Cf z * x ^ βf z) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ => Cf z * x ^ βf z) (𝓝 0) (𝓝 (Cf z * (0 : ℝ) ^ βf z)) :=
        ((Real.continuousAt_rpow_const 0 (βf z) (Or.inr (hβf z).le)).tendsto).const_mul (Cf z)
      rw [Real.zero_rpow (hβf z).ne', mul_zero] at hc
      exact tendsto_nhdsWithin_of_tendsto_nhds hc
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (hxf z)] with x hx
    rw [Real.norm_eq_abs]
    exact hb z x hx.1 hx.2
  refine ⟨βm, Cm, lam₁, hβm, hCm, hlam₁, ?_⟩
  intro lam h0 h1 z
  have hl1 : lam ≤ 1 := le_trans h1.le (min_le_left _ _)
  have hlx : lam < xf z :=
    lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (Finset.inf'_le xf (Finset.mem_univ z)))
  rw [hlim z]
  refine le_trans (hb z lam h0 hlx) ?_
  have e1 : Cf z ≤ Cm := Finset.le_sup' Cf (Finset.mem_univ z)
  have e2 : lam ^ βf z ≤ lam ^ βm :=
    Real.rpow_le_rpow_of_exponent_ge h0 hl1 (Finset.inf'_le βf (Finset.mem_univ z))
  have e3 : 0 ≤ lam ^ βf z := Real.rpow_nonneg h0.le _
  have e4 : 0 ≤ lam ^ βm := Real.rpow_nonneg h0.le _
  nlinarith
