-- Prove2me | solution 1 for GlobalTheory.PY.LocAlgCrys.Good.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:06.52147+00:00
-- url     : https://prove2.me/submissions/ada581eb-37b7-47cd-96b4-322387358d8d

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EqNegOneOfJumpAt
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_7d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNeg
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFil
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6b.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsAlgebraicVectorSpanningSubspace
import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AinfActionTiltFixedOfFrobeniusRelation
import Definitions.hex_5c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NarrowLemmaOfCrystallineLubinTate
import Theorems.hex_f6.hex_00.Thm_GlobalTheory_PY_LocAlgCrys_Gen_eig_inv
import Theorems.hex_00.hex_f9.Thm_GlobalTheory_PY_LocAlgCrys_Eig_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_be.hex_8e.Thm_GlobalTheory_Adopt_isCrys_inv_and_hodgeTate_jumps_neg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.PY GlobalTheory.PY.LocAlgCrys
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L : FinExt l}
variable {P} {f : ℕ} {χ χ' : ↥(GK K) →* (↥L.1)ˣ} {c c' : (↥L.1)ˣ}
variable {AI : LocAinf l P} (T : LocTied l P AI) (h1 : Eig P f (1 : ↥(GK K) →* (↥L.1)ˣ) 1)
  {a a' : (↥K.1 →ₐ[ℚ_[l]] ↥L.1) → ℤ}
include T h1
namespace GlobalTheory.PY.LocAlgCrys
namespace Good
theorem _root_.solution (h : Good P f χ a c) : Good P f χ⁻¹ (-a) c⁻¹ :=
  ⟨(GlobalTheory.Adopt.isCrys_inv_and_hodgeTate_jumps_neg l P AI T K L χ a h.1 h.2.1).1, (GlobalTheory.Adopt.isCrys_inv_and_hodgeTate_jumps_neg l P AI T K L χ a h.1 h.2.1).2,
    (h.2.2.gen T h.1).eig_inv h1⟩
end Good
end GlobalTheory.PY.LocAlgCrys
