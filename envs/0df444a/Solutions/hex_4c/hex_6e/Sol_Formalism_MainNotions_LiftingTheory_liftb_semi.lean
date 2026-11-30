-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_semi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:39.492132+00:00
-- url     : https://prove2.me/submissions/30d93d3a-4fd4-42b5-914d-83b195f3c623

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_04.hex_26.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_mem
import Theorems.hex_49.hex_93.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_res
import Theorems.hex_98.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_zero_notMem_JSet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ
attribute [local instance] liftb_towZO liftb_towZA
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T₀ : LocLat G Qp LL O) (M : ℕ)
    (g₀ : liftb_Good W T₀ M) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O)) (jumps : Finset ℤ)
    (hj : ∀ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, a ∈ jumps)
    (hss : 1 ≤ M → Formalism.MainNotions.DeltaInvariantLattices.SSEig W T₀ (Formalism.MainNotions.DeltaInvariantLattices.invN W T₀ (W.Q ^ M)) (W.N T₀)
      {c | ∃ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧
        c = (Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-(a + j))}) :
    ∀ y, (liftb_wach (ℓ := ℓ) W T₀ M g₀).QInv y →
      Polynomial.aeval (liftb_wach (ℓ := ℓ) W T₀ M g₀).γ ((Polynomial.X - 1) *
        ∏ j ∈ JSet jumps M, (Polynomial.X - Polynomial.C (((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))) y ∈
        (liftb_wach (ℓ := ℓ) W T₀ M g₀).N := by
  classical
  intro y hy
  change Polynomial.aeval ((W.γ T₀).restrictScalars ℤ_[ℓ]) _ y ∈ W.N T₀
  rw [liftb_aeval_res]
  have hy' : W.Q ^ M • y ∈ W.N T₀ := hy
  have stab : ∀ x ∈ (W.N T₀).restrictScalars O, W.γ T₀ x ∈ (W.N T₀).restrictScalars O := by
    intro x hx
    obtain ⟨x', hx', h⟩ := g₀.γN x hx
    have : W.γ T₀ x = x + W.X • x' := by rw [← h]; abel
    rw [this]
    exact (W.N T₀).add_mem hx ((W.N T₀).smul_mem _ hx')
  by_cases hM : M = 0
  · subst hM
    exact liftb_aeval_mem _ _ stab _ y (by simpa using hy')
  obtain ⟨_, _, F, hF, hkill, _⟩ := hss (Nat.one_le_iff_ne_zero.2 hM)
  have hU : Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom u = Formalism.MainNotions.DeltaInvariantLattices.uU W := Units.ext hu
  have hz : ∀ j : ℤ, algebraMap ℤ_[ℓ] O (((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) =
      (((Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-j) : Oˣ) : O) := by
    intro j
    rw [← hU, ← map_zpow]
    rfl
  have hP : ((Polynomial.X - 1) * ∏ j ∈ JSet jumps M,
      (Polynomial.X - Polynomial.C (((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))).map (algebraMap ℤ_[ℓ] O) =
      ∏ j ∈ insert 0 (JSet jumps M),
        (Polynomial.X - Polynomial.C ((((Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-j) : Oˣ) : O))) := by
    rw [Finset.prod_insert (liftb_zero_notMem_JSet jumps M), Polynomial.map_mul,
      Polynomial.map_prod]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hz]
  have hsub : F ⊆ (insert 0 (JSet jumps M)).image (fun j : ℤ => (Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-j)) := by
    intro c hc
    have hc' : c ∈ (F : Set Oˣ) := hc
    rw [hF] at hc'
    obtain ⟨a, ha, j, hj1, hjM, rfl⟩ := hc'
    refine Finset.mem_image.2 ⟨a + j, ?_, rfl⟩
    by_cases h0 : a + (j : ℤ) = 0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, (j : ℤ)), ?_, rfl⟩, h0⟩
      exact Finset.mem_product.2 ⟨hj a ha, Finset.mem_Icc.2
        ⟨by show (1 : ℤ) ≤ (j : ℤ); exact_mod_cast hj1, by show (j : ℤ) ≤ (M : ℤ); exact_mod_cast hjM⟩⟩
  have hdvd : (∏ c ∈ F, (Polynomial.X - Polynomial.C (c : O))) ∣
      ∏ j ∈ insert 0 (JSet jumps M),
        (Polynomial.X - Polynomial.C ((((Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-j) : Oˣ) : O))) := by
    rw [Finset.prod_comp (fun c : Oˣ => (Polynomial.X - Polynomial.C (c : O)))
      (fun j : ℤ => (Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-j))]
    refine (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans ?_
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun c hc => dvd_pow_self _ ?_)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    have hne : (Finset.filter (fun a : ℤ => Formalism.MainNotions.DeltaInvariantLattices.uU W ^ (-a) = Formalism.MainNotions.DeltaInvariantLattices.uU W ^ (-j))
        (insert 0 (JSet jumps M))).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
    exact (Finset.card_pos.2 hne).ne'
  obtain ⟨R, hR⟩ := hdvd
  rw [hP, hR, mul_comm, map_mul, Module.End.mul_apply]
  exact liftb_aeval_mem _ _ stab R _ (hkill y hy')
end Formalism.MainNotions.LiftingTheory
