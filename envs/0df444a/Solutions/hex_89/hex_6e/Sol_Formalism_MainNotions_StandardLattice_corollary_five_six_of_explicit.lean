-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.corollary_five_six_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:13.438156+00:00
-- url     : https://prove2.me/submissions/990d0eb4-6896-4761-95fb-eda4a35ad88b

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY : ℝ) (h : Conclusion5Sharp D sc C0 CY) : LogXuLowerBoundOfWeightFloor D sc C0 CY := by
  intro Δ w hA wpp hw0 hw hlog u
  have hL := scale_one_le_L sc
  have hA' := hA
  obtain ⟨hB, -, -, h44, -⟩ := hA'
  have hpi : Real.pi ≤ D.host.v := hB.1
  have hf : (0 : ℝ) < D.R.f := by
    have h2 : 2 ≤ D.R.f := le_trans D.R.two_le_m D.R.m_le_f
    exact_mod_cast lt_of_lt_of_le two_pos h2
  have hm : (44 : ℝ) ≤ D.R.m := by exact_mod_cast h44
  refine ⟨le_trans ?_ (h Δ w hA u).1, ?_⟩
  · unfold lowS
    have key : (D.R.m : ℝ) * Real.log wpp ≤
        ∑ j ∈ range D.R.m, (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) := by
      have e : ∀ j ∈ range D.R.m, Real.log wpp ≤
          (1 / (D.R.f : ℝ)) * ∑ ρ, Real.log (w j ρ * D.host.v / Real.pi) := by
        intro j hj
        have hj' : j < D.R.m := Finset.mem_range.1 hj
        have e1 : ∀ ρ ∈ (Finset.univ : Finset D.what₂.Tau), Real.log wpp ≤ Real.log (w j ρ * D.host.v / Real.pi) := by
          intro ρ _
          apply Real.log_le_log hw0
          rw [le_div_iff₀ Real.pi_pos]
          have := hw ρ j hj'
          nlinarith [Real.pi_pos]
        have e2 := Finset.card_nsmul_le_sum _ _ _ e1
        rw [Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul] at e2
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hf]
        linarith
      have e3 := Finset.card_nsmul_le_sum _ _ _ e
      rw [Finset.card_range, nsmul_eq_mul] at e3
      exact e3
    linarith
  · have hg : 0 ≤ ∑ i : Fin 2, Real.log (D.host.g i : ℝ) :=
      Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (D.host.g_prime i).one_lt.le)
    nlinarith
end Formalism.MainNotions.StandardLattice
