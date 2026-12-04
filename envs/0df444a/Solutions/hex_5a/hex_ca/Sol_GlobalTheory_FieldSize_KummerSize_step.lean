-- Prove2me | solution 1 for GlobalTheory.FieldSize.KummerSize.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:58:22.093581+00:00
-- url     : https://prove2.me/submissions/c9860270-c580-4b70-8674-14ee7b4d5777

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzAdjoinRootOfUnity
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzFieldRangeEmbedding
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardFilterLeLogClassNumber
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots
import Theorems.hex_74.hex_a7.Thm_GlobalTheory_FieldSize_Capit_coeSubmodule_pow
import Theorems.hex_18.hex_de.Thm_GlobalTheory_FieldSize_sz_sup_adjoin_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.KummerSize
open GlobalTheory.FieldSize.Capit
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
namespace GlobalTheory.FieldSize.KummerSize
theorem _root_.solution (F : IntermediateField ℚ ℂ) (a b : ℝ) (hF : Sz F a b) (h : ∀ x, φ x ∈ F) (k : ℕ) (hk : 0 < k)
    (J : Ideal (𝓞 E)) (γ : 𝓞 E) (hγ : γ ≠ 0) (hJ : J ^ k = Ideal.span {γ}) (z : ℂ) (hz : z ^ k = φ (γ : E)) :
    Sz (F ⊔ ℚ⟮z⟯) (a + Real.log k) (b + Real.log k) := by
  have hyF : (intMap φ F h γ : F) ≠ 0 := by
    intro h0
    have h1 : φ (γ : E) = 0 := by rw [← coe_intMap φ F h, h0]; rfl
    exact hγ (RingOfIntegers.ext ((map_eq_zero φ).1 h1))
  exact GlobalTheory.FieldSize.sz_sup_adjoin_root F a b k (intMap φ F h γ : F)
    (IsLocalization.coeSubmodule F (J.map (intMap φ F h))) z hF hk hyF
    (by rw [← coeSubmodule_pow, ← Ideal.map_pow, hJ, Ideal.map_span, Set.image_singleton,
      IsLocalization.coeSubmodule_span_singleton]) hz
end GlobalTheory.FieldSize.KummerSize
