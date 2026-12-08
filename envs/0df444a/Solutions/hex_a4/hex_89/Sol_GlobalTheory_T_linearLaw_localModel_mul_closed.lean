-- Prove2me | solution 1 for GlobalTheory.T.linearLaw_localModel_mul_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:19:48.417717+00:00
-- url     : https://prove2.me/submissions/7b77a0c7-5ba0-4fc6-8e98-d0d61cd7b6f7

import Mathlib
import Definitions.hex_70.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearLawLocalModelMulClosed
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_98.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearLawLocalModelMulClosedStatement
import Theorems.hex_6e.hex_de.Thm_GlobalTheory_LocOm_LawMul_lawLoc_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (S T : HSp D) (ω : Om S T) (μS μT : kˣ →* ℂˣ) (Y Y' : Type) [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (Tm : SB (Matrix Y Y' k) →ₗ[ℂ] (WO S T → ℂ)) (g g' : GA D S) (gk gk' : GL Y' k) (h h' : GA D T) (hk hk' : GL Y k), LawLoc ω μS μT Tm g gk h hk → LawLoc ω μS μT Tm g' gk' h' hk' → LawLoc ω μS μT Tm (g * g') (gk * gk') (h * h') (hk * hk') := by
  first | exact @GlobalTheory.LocOm.LawMul.lawLoc_mul | exact GlobalTheory.LocOm.LawMul.lawLoc_mul | (intros; apply GlobalTheory.LocOm.LawMul.lawLoc_mul <;> assumption)
end _root_.GlobalTheory.T
