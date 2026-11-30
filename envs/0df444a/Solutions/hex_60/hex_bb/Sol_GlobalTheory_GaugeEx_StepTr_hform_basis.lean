-- Prove2me | solution 1 for GlobalTheory.GaugeEx.StepTr.hform_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:24:07.738053+00:00
-- url     : https://prove2.me/submissions/070c98ef-5159-48ac-8365-4a221891e939

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
import Theorems.hex_9d.hex_ad.Thm_GlobalTheory_GaugeEx_StepTr_hform_eq
import Theorems.hex_00.hex_12.Thm_GlobalTheory_GaugeEx_BasisX_hform_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr
open Formalism.UG
namespace GlobalTheory.GaugeEx.StepTr
theorem _root_.solution {A : Type} [CommRing A] (σ : A →+* A) {n m : ℕ} (J : Matrix (Fin n) (Fin n) A)
    (P : Matrix (Fin n) (Fin m) A) (u w : Fin m → A) :
    hform σ (cT σ P * J * P) u w = hform σ J (P.mulVec u) (P.mulVec w) := by
  rw [hform_eq, hform_eq]
  have h1 : Matrix.vecMul (fun i => σ (u i)) (Formalism.UG.cT σ P) = fun i => σ (P.mulVec u i) := by
    unfold Formalism.UG.cT
    funext i
    rw [Matrix.vecMul_transpose, RingHom.map_mulVec]
    rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h1]
end GlobalTheory.GaugeEx.StepTr
