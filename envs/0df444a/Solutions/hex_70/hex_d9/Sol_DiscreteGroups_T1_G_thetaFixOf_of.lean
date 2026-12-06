-- Prove2me | solution 1 for DiscreteGroups.T1.G.thetaFixOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:29:03.261507+00:00
-- url     : https://prove2.me/submissions/e280e82a-6428-4343-95ec-aef7362425d9

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_a6.hex_b2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaAMulPhiU
import Theorems.hex_89.hex_ad.Thm_DiscreteGroups_T1_G_ratGL_PhiU
import Theorems.hex_0f.hex_cf.Thm_DiscreteGroups_T1_G_PhiU_Ad
import Theorems.hex_fe.hex_b6.Thm_DiscreteGroups_T1_G_thetaA_mul_PhiU
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_92.Thm_GlobalTheory_BcSpehCompare_isNormalised_of_isCsd
import Theorems.hex_18.hex_32.Thm_GlobalTheory_CsdBack_isCsd_of_paired
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.ContraPair
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution (hG : GlobalTheory.Published.GelfandKazhdanDual) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    (hM : GlobalTheory.Published.CuspidalMultiplicityOne) : PositivityTheory.Rg.BcB.Desc.ThetaFixOf := by
  intro E _ _ _ n _ π hd
  unfold PositivityTheory.Rg.BcB.Desc.ThetaFix
  have hc : π.IsCsd := GlobalTheory.CsdBack.isCsd_of_paired hF E n π (hG E n π) hd
  refine ⟨GlobalTheory.BcSpehCompare.isNormalised_of_isCsd hc, fun ψ hψ => ?_⟩
  obtain ⟨T, hT⟩ := hc
  have hiso : (GlobalTheory.ThetaPull.thetaSub π).Iso π := by
    refine ⟨((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V).symm.trans T, fun o φ => ?_⟩
    obtain ⟨χ, rfl⟩ := ((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V).surjective φ
    have e : (GlobalTheory.ThetaPull.thetaSub π).op o ((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V χ) =
        (GlobalTheory.ThetaPull.pull E n).submoduleMap π.V (π.op (thetaOp o) χ) :=
      Subtype.ext (GlobalTheory.ThetaPull.act_pull o χ.1)
    change T (((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V).symm ((GlobalTheory.ThetaPull.thetaSub π).op o
        ((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V χ))) = π.op o (T (((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V).symm
        ((GlobalTheory.ThetaPull.pull E n).submoduleMap π.V χ)))
    erw [e, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hT]
  have hV : (GlobalTheory.ThetaPull.thetaSub π).V = π.V := hM E n _ _ (Quotient.sound hiso)
  have hχ : act (.fin (PhiU n (Af E))) (act (.cpt (PhiK E n)) ψ) ∈ π.V := π.stable _ _ (π.stable _ _ hψ)
  have hp : GlobalTheory.ThetaPull.pull E n (act (.fin (PhiU n (Af E))) (act (.cpt (PhiK E n)) ψ)) ∈
      (GlobalTheory.ThetaPull.thetaSub π).V := Submodule.mem_map_of_mem hχ
  refine ⟨_, hV ▸ hp, fun g => ?_⟩
  have hK : Unitary.toUnits (PhiK E n) = PhiU n (Cinf E) := Units.ext rfl
  have h1 : (GlobalTheory.ThetaPull.pull E n (act (.fin (PhiU n (Af E))) (act (.cpt (PhiK E n)) ψ))).1 g =
      ψ.1 (GlobalTheory.ThetaPull.thetaA E n g * PhiU n (Ad E)) := by
    change ψ.1 (GlobalTheory.ThetaPull.thetaA E n g * finGL E n (PhiU n (Af E)) * infGL E n (Unitary.toUnits (PhiK E n))) = _
    rw [hK, mul_assoc, ← PhiU_Ad]
  rw [h1, thetaA_mul_PhiU, ← ratGL_PhiU]
  exact (π.cusp ψ hψ).1.left _ _
end DiscreteGroups.T1.G
