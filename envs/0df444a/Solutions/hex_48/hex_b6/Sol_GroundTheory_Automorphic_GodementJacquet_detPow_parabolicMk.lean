-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.detPow_parabolicMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:10.164126+00:00
-- url     : https://prove2.me/submissions/6515f455-edc7-4f3a-b5e5-eca16455a2f3

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_f7.hex_c5.Thm_GroundTheory_Automorphic_GodementJacquet_det_parabolicMk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (m : levi F n β) (u : UnipotentIndex n β → F) (s : ℂ) :
    detPow ((parabolicMk β m u : blockUpper F n β) : GL (Fin n) F) s =
      detPow (m : GL (Fin n) F) s := by
  rw [detPow, detPow, absDet, absDet, det_parabolicMk]
end GroundTheory.Automorphic.GodementJacquet
