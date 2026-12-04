-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.inImg_of_Nimg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:49:07.215862+00:00
-- url     : https://prove2.me/submissions/58a382df-ee3e-4a71-989d-57675745ee74

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Theorems.hex_8c.hex_e4.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea
import Theorems.hex_4c.hex_3f.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_Nl___78affb5a84cc
import Theorems.hex_6d.hex_2f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_Nl_le_N
import Theorems.hex_42.hex_10.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_sum_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (i : ZMod n) {z : W.DD T₂} (hz : z ∈ Formalism.MainNotions.LiftingTheory.Nimg W F i)
    (hzΔ : ∀ δ ∈ W.DelF, W.γD T₂ δ z = z) : InImg W F i z := by
  simp only [Formalism.MainNotions.LiftingTheory.Nimg, Submodule.mem_map, LinearMap.restrictScalars_apply] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨u, hu⟩ := hΔ
  have hSl : (∑ δ ∈ W.DelF, W.γD T₁ δ y) ∈ W.Nl T₁ i :=
    Submodule.sum_mem _ (fun δ _ => lemGB_Nl_γ W T₁ i δ hy)
  refine (lemGB_inImg_iff W).mpr ⟨(↑u⁻¹ : O) • ∑ δ ∈ W.DelF, W.γD T₁ δ y, ?_, ?_⟩
  · exact inNΔi_smulO W T₁ i _ ((lemGB_inNΔi_iff W).mpr ⟨(lemGB_memNΔ W).mpr
      ⟨lemGB_Nl_le_N W T₁ i hSl, fun δ' hδ' => lemGB_sum_inv W T₁ y δ' hδ'⟩, hSl⟩)
  · have hfix : ∀ δ ∈ W.DelF, W.map F (W.γD T₁ δ y) = W.map F y := by
      intro δ hδ
      first
        | (rw [W.map_γ]; exact hzΔ δ hδ)
        | exact W.map_γ
    have hmapS : W.map F (∑ δ ∈ W.DelF, W.γD T₁ δ y) = ((W.DelF.card : ℕ) : O) • W.map F y := by
      rw [map_sum, Finset.sum_congr rfl hfix, Finset.sum_const]
      exact (Nat.cast_smul_eq_nsmul O _ _).symm
    have hc : W.map F ((↑u⁻¹ : O) • ∑ δ ∈ W.DelF, W.γD T₁ δ y) =
        (↑u⁻¹ : O) • W.map F (∑ δ ∈ W.DelF, W.γD T₁ δ y) := by
      first
        | exact LinearMap.map_smul_of_tower _ _ _
        | exact map_smul _ _ _
    rw [hc, hmapS, smul_smul, ← hu, Units.inv_mul, one_smul]
end Formalism.MainNotions.N.FrobeniusPowerSeries
