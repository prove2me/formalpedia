-- Prove2me | solution 1 for GlobalTheory.DegMove.mv_iotaGraph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:30.009258+00:00
-- url     : https://prove2.me/submissions/f6a0af7a-348c-4138-a434-9fc52aedc188

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_DegMove_ext_smul
import Theorems.hex_67.hex_a5.Thm_GlobalTheory_DegMove_smul_inf
import Theorems.hex_a2.hex_be.Thm_GlobalTheory_DegMove_smul_sup
import Theorems.hex_b6.hex_db.Thm_GlobalTheory_DegMove_smul_prod
import Theorems.hex_57.hex_67.Thm_GlobalTheory_DegMove_rs_smul
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_DegMove_smulLat_smul
import Theorems.hex_27.hex_66.Thm_GlobalTheory_DegMove_flagPairDefinitePartLattice_isometry
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
variable (hs : s ∈ isomGrp H) (F F' : FlagD H r)
namespace GlobalTheory.DegMove
theorem _root_.solution (Λ : Submodule R V) (g : R) :
    iotaGraph (mv hs F) (mv hs F') (s • Λ) g = s • iotaGraph F F' Λ g := by
  have hc : ∀ A : Submodule R V, (s • A).comap (LinearMap.snd R V V - LinearMap.fst R V V) =
      s • A.comap (LinearMap.snd R V V - LinearMap.fst R V V) := fun A =>
    ext_smul s fun x => by
      simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply,
        Prod.smul_fst, Prod.smul_snd, ← smul_sub, mem_iff]
  simp only [iotaGraph, flagPairDefinitePartLattice_isometry, mv_X, rs_smul, smulLat_smul, smul_prod, smul_inf, smul_sup, hc]
end GlobalTheory.DegMove
