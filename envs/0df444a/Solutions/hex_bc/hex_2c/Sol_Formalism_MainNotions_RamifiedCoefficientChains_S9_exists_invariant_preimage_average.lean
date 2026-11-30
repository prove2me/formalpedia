-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.exists_invariant_preimage_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:43.253667+00:00
-- url     : https://prove2.me/submissions/6f400e0b-68a4-449c-9cac-8c60e9174c75

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_6e.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInvariantPreimageAverage
import Theorems.hex_db.hex_47.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_map_letA_smul_comm
import Theorems.hex_92.hex_a7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_gammaD_smul_letA
import Theorems.hex_e0.hex_89.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_gammaD_idempotent_smul__3d310c7b5f4d
import Theorems.hex_64.hex_7f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_mem_invariantLetter_iff
import Theorems.hex_72.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_smul_of_mem_letter
import Theorems.hex_8e.hex_2b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_mem_letter_of_idempotent_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (i : ZMod n) {y₀ : W.DD T₁} (hy₀ : y₀ ∈ W.Nl T₁ i) {t : W.DD T₂}
    (ht : ∀ δ ∈ W.DelF, W.γD T₂ δ t = t) (hF : W.map F y₀ = t) :
    ∃ y ∈ invariantLetter W T₁ i, W.map F y = t := by
  obtain ⟨uc, huc⟩ := hΔ
  have hNγ : ∀ g : W.Gam, ∀ z ∈ W.N T₁, W.γD T₁ g z ∈ W.N T₁ := fun g z hz => W.N_Γ T₁ g z hz
  have hmγ : ∀ (g : W.Gam) (z : W.DD T₁), W.map F (W.γD T₁ g z) = W.γD T₂ g (W.map F z) :=
    fun g z => W.map_γ F g z
  have hclos : ∀ a ∈ W.DelF, ∀ b ∈ W.DelF, a * b ∈ W.DelF := by
    intro a ha b hb
    obtain ⟨k, hk, hak⟩ := (W.DelF_def a).mp ha
    obtain ⟨m, hm, hbm⟩ := (W.DelF_def b).mp hb
    refine (W.DelF_def _).mpr ⟨k * m, Nat.mul_pos hk hm, ?_⟩
    rw [mul_pow, pow_mul, hak, one_pow, Nat.mul_comm k m, pow_mul, hbm, one_pow, one_mul]
  have hinv : ∀ a ∈ W.DelF, a⁻¹ ∈ W.DelF := by
    intro a ha
    obtain ⟨k, hk, hak⟩ := (W.DelF_def a).mp ha
    exact (W.DelF_def _).mpr ⟨k, hk, by rw [inv_pow, hak, inv_one]⟩
  set r : LetA O n := algebraMap O (LetA O n) ((uc⁻¹ : Oˣ) : O) with hr
  set s : W.DD T₁ := ∑ δ ∈ W.DelF, W.γD T₁ δ y₀ with hs
  have hy₀N : y₀ ∈ W.N T₁ := by
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy₀
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact (W.N T₁).smul_mem _ hz
  have hey₀ : (letE i : LetA O n) • y₀ = y₀ := idempotent_smul_of_mem_letter W hy₀
  have hsN : s ∈ W.N T₁ := (W.N T₁).sum_mem (fun δ _ => hNγ δ y₀ hy₀N)
  have hyN : r • s ∈ W.N T₁ := (W.N T₁).smul_mem r hsN
  have hsΔ : ∀ δ' ∈ W.DelF, W.γD T₁ δ' s = s := by
    intro δ' hδ'
    rw [hs, map_sum]
    refine Finset.sum_nbij' (δ' * ·) (δ'⁻¹ * ·) (fun a ha => hclos _ hδ' _ ha)
      (fun a ha => hclos _ (hinv _ hδ') _ ha) (fun a _ => by simp) (fun a _ => by simp) ?_
    intro a _
    exact (W.γD_mul T₁ δ' a y₀).symm
  have hyΔ : ∀ δ' ∈ W.DelF, W.γD T₁ δ' (r • s) = r • s := by
    intro δ' hδ'
    rw [gammaD_smul_letA W T₁ δ' r s, hsΔ δ' hδ', hr, AlgHom.commutes]
  have hyl : r • s ∈ W.Nl T₁ i := by
    refine mem_letter_of_idempotent_smul W hyN ?_
    rw [smul_comm, hs, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    rw [← gammaD_idempotent_smul' W T₁ δ i y₀, hey₀]
  refine ⟨r • s, (mem_invariantLetter_iff W).mpr
    (show Formalism.MainNotions.LiftingTheory.InNΔi W T₁ i (r • s) from ⟨⟨hyN, hyΔ⟩, hyl⟩), ?_⟩
  have hterm : ∀ δ ∈ W.DelF, W.map F (W.γD T₁ δ y₀) = t := by
    intro δ hδ
    rw [hmγ, hF, ht δ hδ]
  rw [map_letA_smul_comm W F r s, hs, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul (LetA O n), smul_smul, hr, ← map_natCast (algebraMap O (LetA O n)),
    ← map_mul, ← huc, Units.inv_mul, map_one, one_smul]
end Formalism.MainNotions.RamifiedCoefficientChains.S9
