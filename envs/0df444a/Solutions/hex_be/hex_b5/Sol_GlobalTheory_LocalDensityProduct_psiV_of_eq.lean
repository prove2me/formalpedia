-- Prove2me | solution 1 for GlobalTheory.LocalDensityProduct.psiV_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:33:07.951599+00:00
-- url     : https://prove2.me/submissions/576f5d47-4c1d-4df3-81d5-f084dbc99ce4

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LocalDensityProduct
theorem _root_.solution {ψ₀ ψ : AddChar (AF F) ℂ} {a : F}
    (h : ∀ x, ψ x = ψ₀ (algebraMap F (AF F) a * x)) (v : HeightOneSpectrum (𝓞 F)) (t : Fv F v) :
    psiV F ψ v t = psiV F ψ₀ v (algebraMap F (Fv F v) a * t) := by
  classical
  rw [psiV, psiV, h]
  congr 1
  refine Prod.ext (mul_zero _) ?_
  change algebraMap F (Af F) a * singleV F v t = singleV F v _
  refine DFunLike.ext _ _ fun w => ?_
  change algebraMap F (Fv F w) a * singleV F v t w = _
  by_cases hw : w = v
  · subst hw
    have e : ∀ y : Fv F w, singleV F w y w = y := fun y =>
      RestrictedProduct.single_eq_same _ w y
    rw [e, e]
  · have e : ∀ y : Fv F v, singleV F v y w = 0 := fun y =>
      RestrictedProduct.single_eq_of_ne _ y hw
    rw [e, e, mul_zero]
end GlobalTheory.LocalDensityProduct
