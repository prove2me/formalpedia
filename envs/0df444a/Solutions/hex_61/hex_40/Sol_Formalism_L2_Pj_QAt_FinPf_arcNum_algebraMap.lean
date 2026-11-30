-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.FinPf.arcNum_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:07.281918+00:00
-- url     : https://prove2.me/submissions/c8d94e5a-bc40-496f-b809-796622acf9ca

import Definitions.hex_f9.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_ExistsCoeffNormOne
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_d0.hex_c6.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcSPin
import Definitions.hex_9c.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FinCorePf
import Definitions.hex_ee.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BasisChangePf
import Definitions.hex_36.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_AlgebraMapArcSInjective
import Theorems.hex_07.hex_a5.Thm_Formalism_L2_Pj_QAt_FinPf_algebraMap_arcS_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
open Formalism.L2.Pj.QAt.FinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
namespace Formalism.L2.Pj.QAt.FinPf
theorem _root_.solution {K₁ : Type} [Field K₁] (P : MvPolynomial (ArcLt Dw) (LaurentSeries K₁)) :
    arcNum (algebraMap _ (ArcS Dw K₁) P) = P := by
  unfold arcNum
  split
  · rename_i h
    first
      | exact algebraMap_arcS_injective Dw K₁ h.choose_spec
      | exact (algebraMap_arcS_injective Dw K₁ h.choose_spec).symm
      | exact algebraMap_arcS_injective Dw K₁ h.choose_spec.symm
  · rename_i h
    exact absurd ⟨P, rfl⟩ h
end Formalism.L2.Pj.QAt.FinPf
