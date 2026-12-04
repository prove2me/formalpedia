-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.DeltaC.isIntegral_zl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:28.751084+00:00
-- url     : https://prove2.me/submissions/1cf19df9-4530-482e-b2d8-7fd318a34825

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_08.hex_04.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaA_oint_isIntegral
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM Formalism.L2.SG.Pf.LocModel.LM.DeltaC
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaC
theorem _root_.solution (L : LocAt F E sig p) {s : L.Fp} (hs : s ∈ 𝒪[L.Fp]) :
    haveI := L.ellPrime
    letI := ((algebraMap ℚ_[resChar p] L.Fp).comp (algebraMap ℤ_[resChar p] ℚ_[resChar p])).toAlgebra
    IsIntegral ℤ_[resChar p] s := by
  haveI := L.ellPrime
  letI := ((algebraMap ℚ_[resChar p] L.Fp).comp (algebraMap ℤ_[resChar p] ℚ_[resChar p])).toAlgebra
  haveI : IsScalarTower ℤ_[resChar p] ℚ_[resChar p] L.Fp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := L.lf
  haveI := L.qlFin
  exact DeltaA.oint_isIntegral L.qlCont hs
end Formalism.L2.SG.Pf.LocModel.LM.DeltaC
