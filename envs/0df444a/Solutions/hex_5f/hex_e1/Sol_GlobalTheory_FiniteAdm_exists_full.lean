-- Prove2me | solution 1 for GlobalTheory.FiniteAdm.exists_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:31.106325+00:00
-- url     : https://prove2.me/submissions/96ff79ba-3028-4055-9f7b-164d18ca4dfc

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_f9.hex_dd.Thm_GlobalTheory_FiniteAdm_isCrysChar_chi
import Theorems.hex_51.hex_9f.Thm_GlobalTheory_FiniteAdm_exists_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_AdmLoc_SameSS_congr_right
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_ab.hex_f0.Thm_GlobalTheory_AdmLoc_lattice_reduction_sameSS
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
namespace GlobalTheory.FiniteAdm
theorem _root_.solution (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Irreducible Γ.lam) {r : ℕ} (D : TopData n r) (hD : IsTopGal PD emb D Γ)
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (z : ↥(latticeCocycles (twLattice Γ.T₀.L Γ.χ₁⁻¹)))
    (hz : (z : G → Γ.T₀.V) ∈ finiteCocycles PD (twistRep Γ.T₀.ρ (chiLL LL Γ.χ₁⁻¹))) :
    ∃ T : LocLat G Qp LL O, Full PD emb Γ D.t D.Ut T ∧
      ∃ e : ↥T.L.T →ₗ[O] (↥Γ.T₀.L.T × O), Function.Surjective e ∧ ∀ g x, e (latRep T.L g x) =
        (Γ.W₀ g (e x).1 + ((Γ.χ₁ g : O) * (e x).2) • (evT (twLattice Γ.T₀.L Γ.χ₁⁻¹) g z : ↥Γ.T₀.L.T),
          (Γ.χ₁ g : O) * (e x).2) := by
  have hch := isCrysChar_chi (IsFractionRing.injective O LL) htw Γ hD.2.2.1 hε
  have key : ∀ s : ℕ, ∃ T : LocLat G Qp LL O, CrysWith PD emb T.ρ (fun i => D.U i + block (D.w i) (s + 1 : ℕ)) ∧
      SameSS (modRep (latRep T.L) Γ.lam) (Γ.refRep (s + 1)) ∧
      ∃ e : ↥T.L.T →ₗ[O] (↥Γ.T₀.L.T × O), Function.Surjective e ∧ ∀ g x, e (latRep T.L g x) =
        (Γ.W₀ g (e x).1 + ((Γ.χ₁ g : O) * (e x).2) • (evT (twLattice Γ.T₀.L Γ.χ₁⁻¹) g z : ↥Γ.T₀.L.T),
          (Γ.χ₁ g : O) * (e x).2) := by
    intro s
    induction s with
    | zero =>
      obtain ⟨T, h1, h2, e, he⟩ := exists_step hext htw Γ hlam.ne_zero (U := D.U) (w := D.w) (s := 0) Γ.T₀
        (by simpa [block] using hD.2.1)
        ((lattice_reduction_sameSS hlam Γ.T₀.L Γ.T₀.L).congr_right (LinearEquiv.prodUnique).symm
          fun g x => Prod.ext rfl (Subsingleton.elim _ _))
        (χ := Γ.χ₁) (Γ.chi_one).symm (by simpa using hD.2.2.1) z hz
      exact ⟨T, h1, h2, e, e.surjective, he⟩
    | succ s ih =>
      obtain ⟨T, h1, h2, p, hp, hg⟩ := ih
      obtain ⟨T', h3, h4, e, he⟩ := exists_step hext htw Γ hlam.ne_zero T h1 h2 rfl (hch (s + 1)) 0
        (Submodule.zero_mem _)
      refine ⟨T', h3, h4, p ∘ₗ LinearMap.fst O _ _ ∘ₗ e.toLinearMap,
        hp.comp (Prod.fst_surjective.comp e.surjective), fun g x => ?_⟩
      change p (e (latRep T'.L g x)).1 = _
      rw [he, map_zero, smul_zero, add_zero]
      exact hg g _
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' D.one_le_letterBlockLength
  obtain ⟨T, h1, h2, h3⟩ := key s
  rw [← hs] at h1 h2
  exact ⟨T, ⟨h1, fun L => (lattice_reduction_sameSS hlam L T.L).trans h2⟩, h3⟩
end GlobalTheory.FiniteAdm
