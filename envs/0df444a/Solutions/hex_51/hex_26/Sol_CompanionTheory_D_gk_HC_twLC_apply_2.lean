-- Prove2me | solution 2 for CompanionTheory.D.gk.HC.twLC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:19.013705+00:00
-- url     : https://prove2.me/submissions/8af36ce0-f1f8-4ac5-997b-1d485ee5f677

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {p q : ℕ}
theorem solution (E : Fin (p + q) → Fin (p + q) → Module.End ℂ M) (j : ℕ) (Z : Mat p q) (v : M) :
    twLC E j Z v = actM E (rx Z) v + ((j : ℂ) * (Z.trace / 2)) • v := by 
  rfl
