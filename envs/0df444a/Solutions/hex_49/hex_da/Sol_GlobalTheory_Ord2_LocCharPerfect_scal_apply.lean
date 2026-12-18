-- Prove2me | solution 1 for GlobalTheory.Ord2.LocCharPerfect.scal_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:26:40.362816+00:00
-- url     : https://prove2.me/submissions/5b40a063-fe8d-4e43-b857-ae8f0737a700

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_6c.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualGen
import Definitions.hex_f7.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoAdicCont
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_cd.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfOrthogonalDualCharacterModPrimePow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_50.hex_88.Thm_Formalism_InvariantFactorPaths_G7_C2_scal
import Theorems.hex_64.hex_7d.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_scal
import Theorems.hex_19.hex_97.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_scal
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
import Theorems.hex_fe.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_scal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocCharPerfect
open UpperTheory.V.X
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] levZMod
namespace GlobalTheory.Ord2.LocCharPerfect
theorem _root_.solution (c : Coef l) (n : ℕ) {Γ : Type} [Group Γ] (χ : Γ →* c.Oˣ) (g : Γ) (m : Lev ((l : c.O) ^ n)) :
    scal c n χ g m = ((χ g : c.Oˣ) : c.O) • m := rfl
end GlobalTheory.Ord2.LocCharPerfect
