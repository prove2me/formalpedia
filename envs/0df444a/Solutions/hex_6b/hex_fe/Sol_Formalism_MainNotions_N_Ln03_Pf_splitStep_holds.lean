-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.splitStep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:13.032947+00:00
-- url     : https://prove2.me/submissions/d3dfe6ef-6f0e-4d16-8b6e-a8a7f30b0687

import Definitions.hex_79.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ExistsInvariantLiftAverage
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_f1.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfSplit
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dd.hex_6f.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_coefficients_unique
import Theorems.hex_b5.hex_49.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_repr_gamma
import Theorems.hex_c9.hex_2d.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_basis_Delta_fixed_mem_N
import Theorems.hex_3f.hex_3f.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_basis_of_surjective
import Theorems.hex_83.hex_8f.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_invariant_lift_average
import Theorems.hex_a1.hex_10.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_lift_of_onto
import Theorems.hex_3f.hex_f9.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_preimage_letter_ring
import Theorems.hex_9d.hex_07.Thm_Formalism_MainNotions_N_Ln03_Pf_idempotent_smul_eq_mul
import Theorems.hex_01.hex_a5.Thm_Formalism_MainNotions_N_Ln03_Pf_isUnit_card_finiteDelta
import Theorems.hex_9a.hex_43.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_isLocalRing
import Theorems.hex_3b.hex_79.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_mul_idempotent
import Theorems.hex_45.hex_45.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_injective
import Theorems.hex_6c.hex_0b.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_mul
import Theorems.hex_2e.hex_ef.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_one
import Theorems.hex_9a.hex_ac.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_surjective
import Theorems.hex_2d.hex_a3.Thm_Formalism_MainNotions_N_Ln03_Pf_letter_invariants_basis
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hOloc : IsLocalRing O)
    (hOnil : ∀ c ∈ IsLocalRing.maximalIdeal O, ∃ (N : ℕ) (d : O), c ^ N = ((PD.p : ℕ) : O) * d)
    (hs : W.s = 1) (hp2 : PD.p ≠ 2) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hLem3 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeLengthLemma W)
    (hJ : ∀ T : LocLat G Qp LL O, CrysLat PD T → ∃ M h : ZMod n → ℕ, Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h) :
    SplitStep W := by
  intro T₁ T₂ F hc₁ hc₂ hon
  obtain ⟨m₁, B₁, hB₁, -⟩ := exists_basis_Delta_fixed_mem_N hP9 hs hp2 T₁ hc₁.2.2.2
  obtain ⟨m₂, B₂, hB₂, hB₂N⟩ := exists_basis_Delta_fixed_mem_N hP9 hs hp2 T₂ hc₂.2.2.2
  have hcu := isUnit_card_finiteDelta hP9 hs hp2 T₁ hc₁.2.2.2
  have hlift : ∀ k, ∃ w : W.DD T₁, (∀ δ ∈ W.DelF, W.γD T₁ δ w = w) ∧ W.map F w = B₂ k := by
    intro k
    obtain ⟨w₀, hw₀⟩ := exists_lift_of_onto hs hLem3 hJ F hc₁ hc₂ hon (B₂ k) (hB₂N k)
    exact exists_invariant_lift_average hcu F w₀ (B₂ k) (hB₂ k) hw₀
  choose w hwΔ hwF using hlift
  refine ⟨m₂, m₁ - m₂, fun i => ?_⟩
  have hloc := letterRing_isLocalRing (W := W) hOloc hOnil i
  set M : Fin m₁ → Fin m₂ → W.EE := fun l k => B₂.repr (W.map F (B₁ l)) k with hMdef
  have hMγ : ∀ l k, ∀ δ ∈ W.DelF, W.γE δ (M l k) = M l k := by
    intro l k δ hδ
    rw [hMdef, ← basis_repr_gamma B₂ hB₂ _ δ hδ, ← W.map_γ, hB₁ l δ hδ]
  have hM : ∀ l k, k17e W i * M l k ∈ EEl W i := by
    intro l k
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [idempotent_smul_eq_mul, ← mul_assoc, idempotent_mul_self_bis]
    · rw [map_mul, idempotent_gamma_invariant, hMγ l k δ hδ]
  choose μ hμ using fun l k => letterRing_val_surjective i _ (hM l k)
  have hcoef : ∀ (u : Fin m₁ → k17R W i) (k : Fin m₂),
      letterRingVal W i (k17f μ u k) = ∑ l, letterRingVal W i (u l) * M l k := by
    intro u k
    change letterRingVal W i (∑ l, u l * μ l k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [letterRing_val_mul, hμ, ← mul_assoc, letterRing_mul_idempotent]
  have hmap : ∀ u : Fin m₁ → k17R W i, W.map F (∑ l, letterRingVal W i (u l) • B₁ l) =
      ∑ k, letterRingVal W i (k17f μ u k) • B₂ k := by
    intro u
    simp only [hcoef, Finset.sum_smul, map_sum, map_smul]
    have h1 : ∀ l, W.map F (B₁ l) = ∑ k, M l k • B₂ k := fun l => (B₂.sum_repr _).symm
    simp only [h1, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hstd : ∀ k, ∃ u : Fin m₁ → k17R W i, k17f μ u = Pi.single k 1 := by
    intro k
    have hd : ∀ l, k17e W i * B₁.repr (w k) l ∈ EEl W i := by
      intro l
      refine ⟨?_, fun δ hδ => ?_⟩
      · rw [idempotent_smul_eq_mul, ← mul_assoc, idempotent_mul_self_bis]
      · rw [map_mul, idempotent_gamma_invariant, ← basis_repr_gamma B₁ hB₁ _ δ hδ, hwΔ k δ hδ]
    obtain ⟨u, hu⟩ := exists_preimage_letter_ring i _ hd
    refine ⟨u, funext fun k' => letterRing_val_injective i ?_⟩
    have h1 : ∑ l, letterRingVal W i (u l) • B₁ l = k17e W i • w k := by
      simp only [hu, ← smul_smul, ← Finset.smul_sum, B₁.sum_repr]
    have h2 := hmap u
    rw [h1, map_smul, hwF] at h2
    have h3 : k17e W i • B₂ k = ∑ k', letterRingVal W i ((Pi.single k 1 : Fin m₂ → k17R W i) k') • B₂ k' := by
      simp only [Pi.single_apply]
      simp only [apply_ite (letterRingVal W i), map_zero, letterRing_val_one, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp
    rw [h3] at h2
    exact congrFun (basis_coefficients_unique B₂ h2.symm) k'
  choose ν hν using hstd
  have hsurj : Function.Surjective (k17f μ) := by
    intro y
    refine ⟨∑ k, y k • ν k, ?_⟩
    rw [map_sum]
    simp only [map_smul, hν]
    funext k'
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨C, hCl, hCr⟩ := exists_basis_of_surjective (k17f μ) hsurj
  refine ⟨fun t => ∑ l, letterRingVal W i (C t l) • B₁ l,
    fun j => ∑ l, letterRingVal W i (Pi.basisFun (k17R W i) (Fin m₂) j l) • B₂ l,
    letter_invariants_basis B₁ hB₁ i C, letter_invariants_basis B₂ hB₂ i (Pi.basisFun _ _), fun j => ?_, fun j => ?_⟩
  · rw [hmap, hCl]
    simp only [Pi.basisFun_apply]
  · rw [hmap, hCr]
    simp
end Formalism.MainNotions.N.Ln03.Pf
