-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet.relIndex_frame_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:34:28.040418+00:00
-- url     : https://prove2.me/submissions/6e3d6577-c4fd-42bf-87ee-50cd1019ab40

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
import Definitions.hex_75.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNorm
import Theorems.hex_aa.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GlobDet_relIndex_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
theorem _root_.solution (D : Matrix (Fin n) (Fin n) (𝓞 L)) (hD : D.det ≠ 0) :
    (frame (D.map (algebraMap (𝓞 L) L))).toAddSubgroup.relIndex
      (frame (1 : Matrix (Fin n) (Fin n) L)).toAddSubgroup ≠ 0 := by
  intro h
  have h1 := relIndex_frame D hD
  rw [h, Nat.cast_zero, eq_comm, abs_eq_zero, Algebra.norm_eq_zero_iff] at h1
  exact hD h1
end GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
