-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobpin_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:11:22.051865+00:00
-- url     : https://prove2.me/submissions/474151fd-3f83-422e-82fb-f1814eb5ccb3

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Theorems.hex_fa.hex_46.Thm_Formalism_MainNotions_N_Ln34_frobpin_geom
import Theorems.hex_06.hex_48.Thm_P2M_Formalism_MainNotions_N_Ln34_frobpin__D_smul_e9558b2cb8fd
import Theorems.hex_0e.hex_76.Thm_P2M_Formalism_MainNotions_N_Ln34_frobpin__D_smul_377b6e0d9428
import Theorems.hex_94.hex_c5.Thm_P2M_Formalism_MainNotions_N_Ln34_frobpin__A_pow_0f6c54ce8bc5
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f4.hex_2d.Thm_Formalism_MainNotions_N_Ln34_mem_PiNS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (I : Ideal (LetA O n)) (hI : IsAdicComplete I ↥(W.N T))
    (hφI : ∀ a ∈ I, W.φA a ∈ I) (π' Ep : LetA O n) (u : (LetA O n)ˣ) (s' h' M : ℕ)
    (hφπ : W.φA π' = (u : LetA O n) * π' * Ep ^ s') (hEI : Ep ∈ I) (hsM : h' + 1 ≤ s' * M)
    (hN : ∀ y ∈ W.N T, Ep ^ h' • W.φD T y ∈ W.N T)
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (hunit : IsUnit (algebraMap (LetA O n) W.EE π')) : FrobPiN W T π' M := by
  classical
  have := hI
  obtain ⟨c, hcdef⟩ : ∃ c : LetA O n, c = (u : LetA O n) ^ M * Ep ^ (s' * M) := ⟨_, rfl⟩
  have hφx : ∀ y : W.DD T, W.φD T (π' ^ M • y) = π' ^ M • (c • W.φD T y) := by
    intro y
    rw [frobpin_φD_smul, map_pow, hφπ, smul_smul, hcdef, mul_pow, mul_pow, ← pow_mul]
    congr 1
    ring
  obtain ⟨r, hr⟩ : ∃ r, s' * M = r + 1 + h' := ⟨s' * M - (h' + 1), by omega⟩
  have hcI : ∀ z ∈ W.N T, c • W.φD T z ∈ (I • W.N T : Submodule (LetA O n) (W.DD T)) := by
    intro z hz
    have e : c • W.φD T z = Ep • (((u : LetA O n) ^ M * Ep ^ r) • (Ep ^ h' • W.φD T z)) := by
      rw [smul_smul, smul_smul, hcdef, hr]
      congr 1
      ring
    rw [e]
    exact Submodule.smul_mem_smul hEI ((W.N T).smul_mem _ (hN z hz))
  have hcN : ∀ z ∈ W.N T, c • W.φD T z ∈ W.N T := fun z hz => Submodule.smul_le_right (hcI z hz)
  have hlev : ∀ k : ℕ, ∀ y ∈ (I ^ k • W.N T : Submodule (LetA O n) (W.DD T)),
      c • W.φD T y ∈ (I ^ (k + 1) • W.N T : Submodule (LetA O n) (W.DD T)) := by
    intro k y hy
    refine Submodule.smul_induction_on hy (fun a ha z hz => ?_) (fun x y hx hy => ?_)
    · rw [frobpin_φD_smul, smul_comm c (W.φA a), pow_succ, Submodule.mul_smul]
      exact Submodule.smul_mem_smul (frobpin_φA_pow W I hφI k a ha) (hcI z hz)
    · rw [map_add, smul_add]
      exact Submodule.add_mem _ hx hy
  let f : ↥(W.N T) →+ ↥(W.N T) :=
    { toFun := fun y => ⟨c • W.φD T y, hcN y y.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [map_add, smul_add] }
  have hf : ∀ k : ℕ, ∀ y ∈ (I ^ k • ⊤ : Submodule (LetA O n) ↥(W.N T)),
      f y ∈ (I ^ (k + 1) • ⊤ : Submodule (LetA O n) ↥(W.N T)) := by
    intro k y hy
    rw [Submodule.mem_smul_top_iff] at hy ⊢
    exact hlev k y hy
  have huniq0 : ∀ z ∈ W.N T, c • W.φD T z = z → z = 0 := by
    intro z hz h
    have h1 : f ⟨z, hz⟩ - ⟨z, hz⟩ = 0 :=
      Subtype.ext (show c • W.φD T z - z = (0 : W.DD T) by rw [h, sub_self])
    have h2 : f 0 - 0 = (0 : ↥(W.N T)) := by rw [map_zero, sub_zero]
    exact congrArg Subtype.val ((frobpin_geom I f hf 0).unique h1 h2)
  have hcancel : ∀ a b : W.DD T, π' ^ M • a = π' ^ M • b → a = b := by
    have hu : IsUnit (algebraMap (LetA O n) W.EE (π' ^ M)) := by
      rw [map_pow]
      exact hunit.pow M
    intro a b h
    rw [← algebraMap_smul W.EE (π' ^ M) a, ← algebraMap_smul W.EE (π' ^ M) b] at h
    exact hu.smul_left_cancel.1 h
  have huniq : ∀ z ∈ W.N T, W.φD T (π' ^ M • z) = π' ^ M • z → z = 0 := by
    intro z hz h
    rw [hφx] at h
    exact huniq0 z hz (hcancel _ _ h)
  have huniq2 : ∀ x₁ x₂ : W.DD T, (∃ z ∈ W.N T, π' ^ M • z = x₁) →
      (∃ z ∈ W.N T, π' ^ M • z = x₂) → W.φD T x₁ - x₁ = W.φD T x₂ - x₂ → x₁ = x₂ := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ h
    rw [sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← smul_sub] at h
    have := huniq (z₁ - z₂) (Submodule.sub_mem _ hz₁ hz₂) h
    rw [sub_eq_zero.1 this]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨⟨y, hy, rfl⟩, hΔ⟩ := (mem_PiNS W T π' M x).1 hx
    refine (mem_PiNS W T π' M _).2 ⟨⟨c • W.φD T y, hcN y hy, (hφx y).symm⟩, fun δ hδ => ?_⟩
    rw [← W.φγ_comm, hΔ δ hδ]
  · intro b hb
    obtain ⟨⟨yb, hyb, rfl⟩, hbΔ⟩ := (mem_PiNS W T π' M b).1 hb
    obtain ⟨y, hy, -⟩ := frobpin_geom I f hf ⟨yb, hyb⟩
    have hyv : c • W.φD T (y : W.DD T) - (y : W.DD T) = yb := congrArg Subtype.val hy
    have hsol : W.φD T (π' ^ M • (y : W.DD T)) - π' ^ M • (y : W.DD T) = π' ^ M • yb := by
      rw [hφx, ← smul_sub, hyv]
    refine ⟨π' ^ M • (y : W.DD T), ⟨(mem_PiNS W T π' M _).2 ⟨⟨y, y.2, rfl⟩, fun δ hδ => ?_⟩, hsol⟩, ?_⟩
    · exact huniq2 _ _
        ⟨W.γD T δ y, W.N_Γ T δ y y.2, by rw [frobpin_γD_smul, map_pow, hπΔ δ hδ]⟩ ⟨y, y.2, rfl⟩
        (by rw [W.φγ_comm, ← map_sub, hsol, hbΔ δ hδ])
    · rintro x' ⟨hx', hx'sol⟩
      exact huniq2 _ _ ((mem_PiNS W T π' M x').1 hx').1 ⟨y, y.2, rfl⟩ (by rw [hx'sol, hsol])
end Formalism.MainNotions.N.Ln34
