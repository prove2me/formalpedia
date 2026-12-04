-- Prove2me | solution 1 for GlobalTheory.Ker.OmRat.om_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:40:06.759271+00:00
-- url     : https://prove2.me/submissions/897abbee-9bb1-4ac1-973c-6be283463f49

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructureStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFock
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_Ker_OmRat_actO_inv_cancel
import Theorems.hex_f1.hex_e5.Thm_GlobalTheory_Ker_OmRat_heisO_at_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_T_thetaFunction_space_heisenberg_laws
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.OmRat
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.OmRat
theorem _root_.solution (C : Ctx S T) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (H : IsWeak C.ψ S T om)
    (γ : GA D S) (hγ : γ ∈ GQ S) (γ' : GA D T) (hγ' : γ' ∈ GQ T) (f : WO S T → ℂ) (hf : C.IsTh f) (w : WO S T) :
    om (γ, γ') f w = f (actO S T γ⁻¹ γ'⁻¹ w) := by
  have h1 := H.om_heis γ γ' (actO S T γ⁻¹ γ'⁻¹ w) f hf
  have h2 := H.om_aut γ hγ γ' hγ' _ (((GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C).2.2 f hf).2.1 (actO S T γ⁻¹ γ'⁻¹ w))
  rw [actO_inv_cancel] at h1
  rw [← heisO_at_zero C.ψ w (om (γ, γ') f), ← h1]
  exact h2.trans (heisO_at_zero _ _ _)
end GlobalTheory.Ker.OmRat
