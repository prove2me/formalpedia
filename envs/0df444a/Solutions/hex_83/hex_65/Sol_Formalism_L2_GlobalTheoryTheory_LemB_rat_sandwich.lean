-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.rat_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:03.581087+00:00
-- url     : https://prove2.me/submissions/1395194d-9aa6-46fd-b020-b81fc31d8558

import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_71.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_RatStab
import Theorems.hex_59.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_LemB_rat_diag
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_85.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_closure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable (D : D7) {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν)
include hν
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (K₁ K₂ : Matrix (Fin N) (Fin N) ℂ)
    (h₁ : K₁ ∈ Submonoid.closure {g : Matrix (Fin N) (Fin N) ℂ | ∃ (a b : Fin N) (c : ℂ), c ∈ ratO D ∧ g = 1 + Matrix.single b a c})
    (h₂ : K₂ ∈ Submonoid.closure {g : Matrix (Fin N) (Fin N) ℂ | ∃ (a b : Fin N) (c : ℂ), c ∈ ratO D ∧ g = 1 + Matrix.single b a c})
    (e : Fin N → ℂ) (he : ∀ j, e j ∈ ratO D) (he0 : ∀ j, e j ≠ 0) (q : MvPolynomial (Fin N × Fin N) ℂ)
    (hq : q ∈ bwA_span (ratO D) le_rfl ν) :
    Formalism.GradedWeylDivisibility.rowAct ℂ (K₁ * Matrix.diagonal e * K₂) q ∈ bwA_span (ratO D) le_rfl ν := by
  have e1 := Formalism.GradedWeylDivisibility.rowActMul ℂ N N K₂ (K₁ * Matrix.diagonal e)
  have e2 := Formalism.GradedWeylDivisibility.rowActMul ℂ N N (Matrix.diagonal e) K₁
  rw [← e1, AlgHom.comp_apply, ← e2, AlgHom.comp_apply]
  exact bwA_span_closure (ratO D) le_rfl ν K₂ h₂ _
    (rat_diag D ν hν e he he0 _ (bwA_span_closure (ratO D) le_rfl ν K₁ h₁ q hq))
end Formalism.L2.GlobalTheoryTheory.LemB
