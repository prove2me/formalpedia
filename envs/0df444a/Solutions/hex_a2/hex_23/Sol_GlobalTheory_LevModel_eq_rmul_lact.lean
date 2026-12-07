-- Prove2me | solution 1 for GlobalTheory.LevModel.eq_rmul_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:55:51.102097+00:00
-- url     : https://prove2.me/submissions/47d1d328-a8ff-49c5-bdb2-ee66f5a84c93

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_cf.hex_04.Thm_GlobalTheory_Dict_Extend_lact_rmul
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevModel
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LevModel
theorem _root_.solution (X : Data E r) {γ γ' : GL (Fin r) E} {x y b b' : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
    (e : rmul (lact γ x) b = rmul (lact γ' y) b') : x = rmul (lact (γ⁻¹ * γ') y) (rmul b' (invF X b)) := by
  have h₁ : lact γ⁻¹ (rmul (lact γ x) b) = rmul x b := by rw [lact_rmul, lact_inv]
  have h₂ : lact γ⁻¹ (rmul (lact γ' y) b') = rmul (lact (γ⁻¹ * γ') y) b' := by rw [lact_rmul, ← lact_mul]
  have h₃ : rmul x b = rmul (lact (γ⁻¹ * γ') y) b' := by rw [← h₁, e, h₂]
  calc x = rmul (rmul x b) (invF X b) := by rw [rmul_assoc, rmul_invF X hb, rmul_oneF]
    _ = _ := by rw [h₃, rmul_assoc]
end GlobalTheory.LevModel
