-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.massData_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:32:06.90852+00:00
-- url     : https://prove2.me/submissions/6f2e1e37-3b06-495a-9d63-0f57b0046af6

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_0e.hex_52.Thm_Formalism_FourierDecayAlt_P_mass_formula_constant_one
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.FourierDecayAlt.S3
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {P : Type} [Fintype P] (B : MassData P) (hP : B.Pos) (hI : 0 ≤ B.IntN) (h1 : B.InMass) (h2 : B.InJacMod)
    (h3 : B.InNu) (h4 : B.InInfinity) (h5 : B.InVolumes) (h6 : B.InLevelS) (h7 : B.InMasses) (h8 : B.InColumns)
    (h9 : B.InOrdinary) (h10 : B.InTyped) (h11 : B.InIndices) :
    B.d / B.dimπ * (B.n0c * (B.IntN / (B.c0 * B.c0'))) ≤ B.d * B.d' / B.Dstar := by
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23,
    q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, _, _⟩ := hP
  have hc0 : 0 < B.c0 := div_pos (mul_pos q23 q21) q27
  have hc0' : 0 < B.c0' := div_pos (mul_pos q24 q22) q28
  let B' : MassData P := { B with
    δ := 0, supdens := 1, e1 := 1, KtopV := B.IntN / (B.c0 * B.c0'), KV := B.n0c * (B.IntN / (B.c0 * B.c0')),
    Sig := B.ρ0 * (B.n0c * (B.IntN / (B.c0 * B.c0'))),
    Kgs2 := B.tt * B.Gam1 * (B.ρ0 * (B.n0c * (B.IntN / (B.c0 * B.c0')))) }
  have hK0 : 0 ≤ B.IntN / (B.c0 * B.c0') := div_nonneg hI (mul_pos hc0 hc0').le
  have hmain := Formalism.FourierDecayAlt.P.mass_formula_constant_one P B'
    ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23,
      q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, zero_le_one, le_rfl⟩
    (le_refl _) rfl
    ⟨by show B.n0c * (B.IntN / (B.c0 * B.c0')) ≤ 1 * B.n0c * (B.IntN / (B.c0 * B.c0')); rw [one_mul], hK0⟩
    h1 (le_refl _)
    (by
      show B.c0 * B.c0' * (B.IntN / (B.c0 * B.c0')) ≤ (1 + 0) * B.IntN
      rw [mul_div_cancel₀ _ (mul_pos hc0 hc0').ne']; linarith)
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have h := hmain.2.1
  have htt : 0 < B.tt := Finset.prod_pos fun p _ => by
    have := (hp p).1
    positivity
  have h' : B.tt * (B.d / B.dimπ) * (B.n0c * (B.IntN / (B.c0 * B.c0'))) ≤
      (1 + 0) * 1 * B.tt * (B.d * B.d' / B.Dstar) := h
  have h'' : B.tt * (B.d / B.dimπ * (B.n0c * (B.IntN / (B.c0 * B.c0')))) ≤ B.tt * (B.d * B.d' / B.Dstar) := by
    calc _ = B.tt * (B.d / B.dimπ) * (B.n0c * (B.IntN / (B.c0 * B.c0'))) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  exact le_of_mul_le_mul_left h'' htt
end Formalism.MainNotions.BridgeLemma
