-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:47:53.900481+00:00
-- url     : https://prove2.me/submissions/0cccda86-d62c-4738-8e66-9e6df017db83

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftLowestKTypeCompatibility
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_FlagAction_finiteGroupAction_preserves_principalFlagMultiplicity
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_mult_value_left_cont_level
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainLiftEquiv
variable {D : D7} {V W : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.ChainLiftEquiv
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) (M : DSModel V S) (β : GL (Fin V.rank) (Lev.EAf D))
    (L : LevDat D.host.E ℂ V.rank) (g0 : G0 L.Pg L.r) (κ : GA D V) (hκ : IsLevelLift V β L g0 κ)
    (u : MultT θ M (levG V β (flag1L L) : Set (GA D V)) (levChi V β (flag1L L))) :
    ∃ u' : MultT θ M (levG V β (flag1L L) : Set (GA D V)) (levChi V β (flag1L L)), ∀ v g,
      (u' : SmT M →ₗ[ℂ] (GA D V → ℂ)) v g = (levChi V β (flagL L) κ)⁻¹ * (u : SmT M →ₗ[ℂ] (GA D V → ℂ)) v (g * κ) := by
  have h1 := (mem_multT θ M _ _ u.1).1 u.2
  refine ⟨⟨((levChi V β (flagL L) κ)⁻¹ • LinearMap.funLeft ℂ ℂ (fun g : GA D V => g * κ)) ∘ₗ u.1, ?_⟩, fun v g => rfl⟩
  rw [mem_multT]
  refine GlobalTheory.FlagAction.finiteGroupAction_preserves_principalFlagMultiplicity θ M hθ β L g0 _ h1 _ fun v => funext fun g => ?_
  have hT : HasType V β (flag1L L) (PiTensorProduct.lift.symm u.1 v) := fun k hk h =>
    (GlobalTheory.mult_value_left_cont_level θ M _ _ _ h1 v).2.2 k hk h
  exact (level_action_spec hT ⟨κ, hκ⟩ κ hκ g).symm
end GlobalTheory.ChainLiftEquiv
