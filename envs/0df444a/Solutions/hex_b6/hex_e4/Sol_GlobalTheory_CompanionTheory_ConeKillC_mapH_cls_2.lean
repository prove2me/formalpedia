-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ConeKillC.mapH_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:13:53.561317+00:00
-- url     : https://prove2.me/submissions/dd75a81b-0472-41ad-9b7b-9fbe4ea417c8

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}
theorem solution (φ : Cx.Hom K L (RingHom.id R)) (n : ℕ) (x : K.X n) (hx : K.d n x = 0) (h : L.d n (φ.f n x) = 0) :
    φ.mapH n (K.cls x hx) = L.cls (φ.f n x) h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
