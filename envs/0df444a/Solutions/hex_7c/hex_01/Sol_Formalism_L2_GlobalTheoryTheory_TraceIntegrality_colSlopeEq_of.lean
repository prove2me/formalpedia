-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colSlopeEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:08:59.816476+00:00
-- url     : https://prove2.me/submissions/62d05d83-9957-4149-9deb-ea9e8a508603

import Mathlib
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
import Theorems.hex_1f.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_wsum_eq_colAbs
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_21.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_col_mu
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h1 : TSpanEqVV) (h2 : ZBasisStd) (D : D7) (h3 : QSlope D) : ColSlopeEq D := by
  intro u CV
  obtain ⟨Z, μs, hne, hμ, hdet⟩ := h2 D.what₂.Tau (D.R.N 0) ((D.fm u).lam 0)
  refine ⟨μs, hμ, ?_⟩
  haveI : Nonempty Z.J0 := hne
  haveI := CV.ne
  have hm := col_mu CV (h1 D.what₂.LL D.what₂.Tau (D.R.N 0) ((D.fm u).lam 0)) Z
  have key : ∑ c, ∑ τ, ((wsum ((D.fm u).lam 0 τ) * (Fintype.card Z.J0 : ℤ) : ℤ) : ℝ) * (CV.Q c τ).mu =
      ∑ _c : (D.mem u).C.cls 0, ∑ τ, colAbs D u τ * (Fintype.card Z.J0 : ℝ) *
        (-Real.log (Tu D u) / D.R.k) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [h3 u CV c τ, ← wsum_eq_colAbs]
    push_cast
    ring
  have e2 : ∑ τ, colAbs D u τ * (Fintype.card Z.J0 : ℝ) * (-Real.log (Tu D u) / D.R.k) =
      -((Fintype.card Z.J0 : ℝ) * ∑ τ, colAbs D u τ / D.R.k * Real.log (Tu D u)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e2] at hm
  have hN : (0 : ℝ) < Fintype.card Z.J0 := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card ((D.mem u).C.cls 0) := by exact_mod_cast Fintype.card_pos
  rw [← hdet]
  apply mul_left_cancel₀ (mul_ne_zero hN.ne' hC.ne')
  have hN' : (Fintype.card Z.J0 : ℝ) ≠ 0 := hN.ne'
  have e3 : (Fintype.card Z.J0 : ℝ) * Fintype.card ((D.mem u).C.cls 0) *
      (-Real.log (gramZ ((D.fm u).lam 0) Z).det / Fintype.card Z.J0) =
      -(Fintype.card ((D.mem u).C.cls 0) * Real.log (gramZ ((D.fm u).lam 0) Z).det) := by
    field_simp
  rw [hm, mul_add, e3]
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
