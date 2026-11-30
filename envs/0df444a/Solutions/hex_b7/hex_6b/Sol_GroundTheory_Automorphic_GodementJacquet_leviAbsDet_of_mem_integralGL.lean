-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.leviAbsDet_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:03.493133+00:00
-- url     : https://prove2.me/submissions/25c3a20d-997b-4959-8c4b-222f71f67fa4

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Theorems.hex_89.hex_da.Thm_GroundTheory_Automorphic_GodementJacquet_modulus_eq_one_of_ord
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_19.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {k : levi F n β}
    (hk : (k : GL (Fin n) F) ∈ integralGL F n) : leviAbsDet β k = 1 :=
  modulus_eq_one_of_ord (det_ne_zero _) (ordDet_of_mem_integralGL hk)
end GroundTheory.Automorphic.GodementJacquet
