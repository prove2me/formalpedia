-- Prove2me | solution 1 for GlobalTheory.PlaceDatum.resS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:38.660729+00:00
-- url     : https://prove2.me/submissions/659f8eb2-9856-42fd-b0fa-5d793cd54589

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Theorems.hex_13.hex_24.Thm_GlobalTheory_PlaceDatum_resS_natCast_absNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceDatum
open GlobalTheory.PlaceModel
variable {D : D7}
variable {S T : HSp D}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaceDatum
theorem _root_.solution (PP : Formalism.L2.DIV.Pl E) {x y z : E ⊗[F] Af F} (hx : x ∈ Formalism.L2.Herm.intAf F E)
    (hy : y ∈ Formalism.L2.Herm.intAf F E) (hz : z ∈ Formalism.L2.Herm.intAf F E)
    (h : y = x + (Ideal.absNorm PP.asIdeal : ℕ) * z) :
    Formalism.L2.DIV.resS F PP ⟨y, hy⟩ = Formalism.L2.DIV.resS F PP ⟨x, hx⟩ := by
  have e : (⟨y, hy⟩ : Formalism.L2.Herm.intAf F E) = ⟨x, hx⟩ + (Ideal.absNorm PP.asIdeal : ℕ) * ⟨z, hz⟩ := Subtype.ext h
  rw [e, map_add, map_mul, map_natCast, resS_natCast_absNorm, zero_mul, add_zero]
end GlobalTheory.PlaceDatum
