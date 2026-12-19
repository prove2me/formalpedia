-- Prove2me | solution 1 for CompanionTheory.Groth.groth_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:42:22.479613+00:00
-- url     : https://prove2.me/submissions/5843e181-04c8-4cfe-9b61-372bc6e157e3

import Mathlib
import Definitions.hex_fe.hex_52.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothOfCls
import Definitions.hex_d0.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_PeelGood
import Definitions.hex_e2.hex_53.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothOfThree
import Theorems.hex_3c.hex_42.Thm_CompanionTheory_Groth_cls_of
import Theorems.hex_64.hex_3d.Thm_CompanionTheory_Groth_groth_of_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Groth
namespace CompanionTheory.Groth
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation)
    (hI : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], Zc.Cos.LUnlinkedIrr k)
    (H : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      CompanionTheory.Exh.MidP k ∧ CompanionTheory.Exh.RefineP k ∧ CompanionTheory.Exh.SwapP k) : GlobalTheory.Published.GrothendieckRingPolynomial :=
  groth_of_cls fun k _ _ _ _ => cls_of hZ k (hI k) (H k)
end CompanionTheory.Groth
