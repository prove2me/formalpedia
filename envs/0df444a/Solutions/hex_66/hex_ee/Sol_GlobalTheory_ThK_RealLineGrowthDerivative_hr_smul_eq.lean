-- Prove2me | solution 1 for GlobalTheory.ThK.RealLineGrowthDerivative.hr_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:54.373236+00:00
-- url     : https://prove2.me/submissions/797196c3-b459-47c9-bbb3-57801b179d3e

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealLineGrowthDerivative
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.ThK.RealLineGrowthDerivative
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (M : Matrix (Fin n) (Fin n) E) {c₀ c₁ : E} (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) :
    HR R σ (c₀ • M) = HR R σ (c₁ • M) := by
  have key : ∀ c : E, c ≠ 0 → ∀ g : GL (Fin n) (R ⊗[F] E), g ∈ HR R σ (c • M) ↔ g ∈ HR R σ M := by
    intro c hc g
    have hu : IsUnit (inclR (F := F) R c) := (IsUnit.mk0 c hc).map _
    have e : JR (F := F) R (c • M) = inclR (F := F) R c • JR (F := F) R M :=
      Matrix.ext fun i j => map_mul (inclR (F := F) R) c (M i j)
    change Formalism.UG.cT _ g.1 * JR (F := F) R _ * g.1 = JR (F := F) R _ ↔ Formalism.UG.cT _ g.1 * JR (F := F) R _ * g.1 = JR (F := F) R _
    rw [e, Matrix.mul_smul, Matrix.smul_mul, hu.smul_left_cancel]
  ext g
  rw [key c₀ h₀, key c₁ h₁]
end GlobalTheory.ThK.RealLineGrowthDerivative
