-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.topLeftBlock_blockDiagWithIdentityGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:47:40.596+00:00
-- url     : https://prove2.me/submissions/d96b6e06-1cdc-46c2-8019-cd6bf6bd5fc2

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_80.hex_2d.Thm_GlobalTheory_ParahoricLift_splitIx_inl
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_ParahoricLift_diagOne_mem
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution (hr : r ≤ n) (g : GL (Fin r) κ) : upperLeftBlock hr (diagOne hr g) = g := by
  apply Units.ext
  rw [upper_block_val_submatrix hr (blockTri_blkOf_le r 1 (diagOne_mem hr 1 g))]
  ext a b
  show diagMat hr g.1 _ _ = _
  unfold diagMat
  rw [Matrix.submatrix_apply, ← splitIx_inl, ← splitIx_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl
end GlobalTheory.ParahoricLift
