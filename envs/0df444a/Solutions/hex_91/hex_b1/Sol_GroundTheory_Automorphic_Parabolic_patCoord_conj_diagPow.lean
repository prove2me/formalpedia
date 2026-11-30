-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.patCoord_conj_diagPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:32:27.140543+00:00
-- url     : https://prove2.me/submissions/75dbadef-6d7d-4052-9f2f-cd56e0300adb

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_e5.hex_51.Thm_GroundTheory_Automorphic_Parabolic_conj_diagPow_apply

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hT hU
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) (g : GL (Fin n) F) (p : PatIdx T) :
    patCoord T ((diagPow F n ν)⁻¹ * g * diagPow F n ν) p =
      (GLnLocal.uniformizer F : F) ^ (-(ν p.1.1 - ν p.1.2)) * patCoord T g p :=
  conj_diagPow_apply ν g p.1.1 p.1.2
end GroundTheory.Automorphic.Parabolic
