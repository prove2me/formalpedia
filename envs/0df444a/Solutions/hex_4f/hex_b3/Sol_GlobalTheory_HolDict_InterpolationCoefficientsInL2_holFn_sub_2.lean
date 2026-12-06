-- Prove2me | solution 2 for GlobalTheory.HolDict.InterpolationCoefficientsInL2.holFn_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:05.264045+00:00
-- url     : https://prove2.me/submissions/c9dae181-8670-4b1b-b6a7-bee0e7f079be

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_fa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicType
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralHolomorphicTypeFamilyHolomorphicType
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_7b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAutomorphicHasRepresentative
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmFnAndKilledFnOfHolFn
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2MatrixCoeffBoundedHolomorphicFormEqExtremalVec
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.InterpolationCoefficientsInL2
variable {n : ℕ} {ι : Type} [Fintype ι] {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
namespace GlobalTheory.HolDict.InterpolationCoefficientsInL2
theorem _root_.solution {f g : (ι → Mt n) → ℂ} (hf : HolFn Hm q x₀ w f) (hg : HolFn Hm q x₀ w g) :
    HolFn Hm q x₀ w fun u => f u - g u := by
  obtain ⟨P, ⟨hP1, hP2⟩, hf⟩ := hf
  obtain ⟨Q, ⟨hQ1, hQ2⟩, hg⟩ := hg
  refine ⟨fun x => P x - Q x, ⟨hP1.sub hQ1, fun x hx b hb => ?_⟩, fun u hu => ?_⟩
  · beta_reduce
    rw [hP2 x hx b hb, hQ2 x hx b hb]; ring
  · beta_reduce
    rw [hf u hu, hg u hu]
end GlobalTheory.HolDict.InterpolationCoefficientsInL2
