-- Prove2me | solution 1 for LownerHeinzCore.ratio_add_t_operatorMonotoneOn_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:47.040503+00:00
-- url     : https://prove2.me/submissions/ce9310e5-fb01-466d-9279-beee1d54b273

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Theorems.hex_3c.hex_13.Thm_LownerHeinzCore_one_div_add_t_operatorAntitoneOn_Ici


set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
  ∀ t : ℝ, 0 < t →
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by
  intro t ht
  dsimp [OperatorMonotoneOn]
  intro A B hA_sa hB_sa hBA hspA hspB
  let g : ℝ → ℝ := fun x ↦ 1 / (x + t)
  have hrepr (T : 𝓐) (hT_sa : IsSelfAdjoint T)
      (hspT : spectrum ℝ T ⊆ Set.Ici (0 : ℝ)) :
      cfcR (fun x : ℝ ↦ x / (x + t)) T = (1 : 𝓐) - t • cfcR g T := by
    have hne : ∀ x ∈ spectrum ℝ T, x + t ≠ 0 := fun x hx ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (hspT hx) ht)
    have hg : ContinuousOn g (spectrum ℝ T) := by
      simp only [g, one_div]
      exact (continuousOn_id.add continuousOn_const).inv₀ hne
    calc
      cfcR (fun x : ℝ ↦ x / (x + t)) T =
          cfcR (fun x : ℝ ↦ 1 - t * g x) T := by
        apply cfc_congr
        intro x hx
        simp only [g]
        field_simp [hne x hx]
        ring
      _ = (1 : 𝓐) - t • cfcR g T := by
        dsimp [cfcR]
        rw [cfc_sub (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ t * g x) (a := T)
            (hf := continuousOn_const) (hg := continuousOn_const.mul hg),
          cfc_const_one (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (a := T) (ha := hT_sa),
          cfc_const_mul (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
            (r := t) (f := g) (a := T) (hf := hg)]
  rw [hrepr B hB_sa hspB, hrepr A hA_sa hspA]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left (by
    simpa [g] using
      (one_div_add_t_operatorAntitoneOn_Ici (𝓐 := 𝓐) t ht)
        hA_sa hB_sa hBA hspA hspB) ht.le) 1
end LownerHeinzCore
