-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:53.834456+00:00
-- url     : https://prove2.me/submissions/efcc4792-4b3f-418f-bb28-7a450a0b8929

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_02.hex_da.Thm_Formalism_MainNotions_G_LatticeSystems_jm_count
import Theorems.hex_3f.hex_56.Thm_Formalism_MainNotions_G_LatticeSystems_jm_basis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {I : Type} [Finite I] (b0 : Module.Basis I Kf V) (c : O) (hc : c ≠ 0) (P : Submodule O V)
    (hPH : P ≤ Submodule.span O (Set.range b0)) (hHP : ∀ x ∈ Submodule.span O (Set.range b0), c • x ∈ P)
    (N' : Submodule O (Module.Dual Kf V))
    (hpair : ∀ φ ∈ N', ∀ x ∈ P, φ x ∈ Set.range (algebraMap O Kf))
    {K n : ℕ} (f : Fin K → V) (hf : ∀ k, f k ∈ P) (q : O) (hq : q ≠ 0)
    (u : (Fin n → O) →ₗ[O] N') (M : Matrix (Fin n) (Fin K) O)
    (hu : ∀ (x : Fin n → O) (j : Fin n),
      ∑ i, algebraMap O Kf (M j i) * (u x : Module.Dual Kf V) (f i) = algebraMap O Kf (q * x j)) :
    ∃ (b : Fin (Module.finrank Kf V) → V) (bad : Finset (Fin (Module.finrank Kf V))),
      P = Submodule.span O (Set.range b) ∧ bad.card + n ≤ Module.finrank Kf V ∧
      ∀ a, a ∉ bad → q • b a ∈ Submodule.span O (Set.range f) := by
  classical
  obtain ⟨bP⟩ := jm_basis b0 c hc P hPH hHP
  let fP : Fin K → P := fun k => ⟨f k, hf k⟩
  obtain ⟨nS, snf⟩ := Submodule.smithNormalForm bP (Submodule.span O (Set.range fP))
  have hmapS : (Submodule.span O (Set.range fP)).map P.subtype = Submodule.span O (Set.range f) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl

  have hFj : ∀ j : Fin n, ∑ i, M j i • fP i ∈ Submodule.span O (Set.range fP) := fun j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let cc : Fin n → Fin nS → O := fun j i => snf.bN.repr ⟨∑ i, M j i • fP i, hFj j⟩ i
  have hcc : ∀ j, ∑ i, M j i • f i = ∑ i, cc j i • (snf.a i • ((snf.bM (snf.f i) : P) : V)) := by
    intro j
    have e1 := snf.bN.sum_repr ⟨∑ i, M j i • fP i, hFj j⟩
    have e2 := congrArg (fun z : (Submodule.span O (Set.range fP)) => ((z : P) : V)) e1
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, snf.snf] at e2
    rw [← e2]
  have hX : ∀ (i : Fin nS) (k : Fin n), ∃ z : O, algebraMap O Kf z =
      (u (Pi.single k 1) : Module.Dual Kf V) ((snf.bM (snf.f i) : P) : V) := fun i k =>
    hpair _ (u (Pi.single k 1)).2 _ (snf.bM (snf.f i)).2
  choose X hXe using hX
  have hid : ∀ j k, ∑ i, cc j i * snf.a i * X i k = if j = k then q else 0 := by
    intro j k
    apply IsFractionRing.injective O Kf
    have e1 := hu (Pi.single k 1) j
    have e2 : ∑ i, algebraMap O Kf (M j i) * (u (Pi.single k 1) : Module.Dual Kf V) (f i) =
        (u (Pi.single k 1) : Module.Dual Kf V) (∑ i, M j i • f i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.map_smul_of_tower, Algebra.smul_def]
    rw [e2, hcc, map_sum] at e1
    rw [map_sum]
    have e3 : algebraMap O Kf (q * (Pi.single k (1 : O) : Fin n → O) j) =
        algebraMap O Kf (if j = k then q else 0) := by
      congr 1
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [← e3, ← e1]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Algebra.smul_def, Algebra.smul_def, ← hXe,
      map_mul, map_mul, mul_assoc]
  have hcount := jm_count q hq snf.a cc X hid
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount
  refine ⟨fun a => ((snf.bM a : P) : V), ((Finset.univ.filter fun i => snf.a i ∣ q).map snf.f)ᶜ, ?_, ?_, ?_⟩
  · have e1 : (⊤ : Submodule O P).map P.subtype = P := by
      rw [Submodule.map_top, Submodule.range_subtype]
    rw [← snf.bM.span_eq, Submodule.map_span, ← Set.range_comp] at e1
    exact e1.symm
  · rw [Finset.card_compl, Finset.card_map, Fintype.card_fin]
    have : (Finset.univ.filter fun i => snf.a i ∣ q).card ≤ Module.finrank Kf V := by
      have := Finset.card_le_univ ((Finset.univ.filter fun i => snf.a i ∣ q).map snf.f)
      rwa [Finset.card_map, Fintype.card_fin] at this
    omega
  · intro a ha
    rw [Finset.mem_compl, not_not, Finset.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨r, hr⟩ := (Finset.mem_filter.1 hi).2
    rw [← hmapS]
    refine ⟨r • (snf.bN i : P), Submodule.smul_mem _ _ (snf.bN i).2, ?_⟩
    rw [snf.snf, smul_smul, mul_comm r, ← hr]
    rfl
end Formalism.MainNotions.G.LatticeSystems
