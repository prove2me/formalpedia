-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.len_le_gaussC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:40.777397+00:00
-- url     : https://prove2.me/submissions/4383a7f7-d929-4d1c-ad49-373cde1053f6

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_e8.hex_0f.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_polyOf_eq_sum
import Theorems.hex_20.hex_81.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gc_det_mem
import Theorems.hex_99.hex_9b.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_len_sat_le
import Theorems.hex_8c.hex_22.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_br_nonempty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {M : Submodule (𝓞 K) V} (hfgM : M.FG) {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V}
    (hz : ∀ k β, z k β ∈ M) (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0) (la : HeightOneSpectrum (𝓞 K))
    {R F : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (jF : MvPolynomial ι K →+* F)
    (hint : ∀ a : K, la.valuation K a ≤ 1 → jF (MvPolynomial.C a) ∈ Set.range (algebraMap R F))
    (hmon : ∀ β : ι →₀ ℕ, jF (MvPolynomial.monomial β 1) ∈ Set.range (algebraMap R F))
    (hgv : ∀ (p : MvPolynomial ι K) (β : ι →₀ ℕ) (r : R), p.coeff β ≠ 0 → algebraMap R F r = jF p →
      IsDiscreteValuationRing.addVal R r ≤ ((vAdd la (p.coeff β)).toNat : ℕ∞))
    {V1 : Type} [AddCommGroup V1] [Module F V1] [Module R V1] [IsScalarTower R F V1]
    (u : V →+ V1) (hu : ∀ (a : K) f, u (a • f) = jF (MvPolynomial.C a) • u f)
    (hext : ∀ φ : V →ₗ[K] K, ∃ φ1 : V1 →ₗ[F] F, ∀ f, φ1 (u f) = jF (MvPolynomial.C (φ f)))
    (Z : Submodule R V1)
    (hZ : Submodule.span R (Set.range fun k => ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β)) ≤ Z) :
    Module.length R (↥(Submodule.span R (u '' (M : Set V)) ⊓ (Submodule.span F (Set.range fun k =>
        ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β))).restrictScalars R) ⧸
      Z.comap (Submodule.span R (u '' (M : Set V)) ⊓ (Submodule.span F (Set.range fun k =>
        ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β))).restrictScalars R).subtype) ≤
      (gaussC M z la : ℕ∞) := by
  classical
  obtain ⟨φ, β, hφ, hβ, hv⟩ := br_nonempty hfgM hz hW la
  set z1 : Fin ρ → V1 := fun k => ∑ β ∈ (z k).support, jF (MvPolynomial.monomial β 1) • u (z k β) with hz1def
  set M1 : Submodule R V1 := Submodule.span R (u '' (M : Set V)) with hM1
  choose φ1 hφ1 using fun i => hext (φ i)

  have hφ1M : ∀ i, ∀ f ∈ M1, φ1 i f ∈ Set.range (algebraMap R F) := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [hφ1]; exact hint _ (hφ i m hm)
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨r * a, by rw [← IsScalarTower.algebraMap_smul F r x, map_smul, smul_eq_mul, map_mul, ha]⟩

  have hz1 : ∀ k, z1 k ∈ M1 := by
    intro k
    refine Submodule.sum_mem _ fun γ _ => ?_
    obtain ⟨r, hr⟩ := hmon γ
    rw [← hr, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hz k γ, rfl⟩)

  have hent : ∀ i k, φ1 i (z1 k) = jF (polyOf (φ i) (z k)) := by
    intro i k
    rw [hz1def, polyOf_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, smul_eq_mul, hφ1, ← map_mul, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  have hdet : (Matrix.of fun i k => φ1 i (z1 k)).det = jF (detPoly φ z) := by
    unfold detPoly
    rw [RingHom.map_det]
    congr 1
    funext i k
    simp [hent]
  have hdetR : (Matrix.of fun i k => φ1 i (z1 k)).det ∈ (algebraMap R F).range :=
    gc_det_mem _ _ fun i k => hφ1M i _ (hz1 k)
  obtain ⟨r, hr⟩ := hdetR
  have hle := hgv (detPoly φ z) β r hβ (hr.trans hdet)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [IsDiscreteValuationRing.addVal_zero] at hle
    exact absurd hle (by simp)
  have hdet0 : (Matrix.of fun i k => φ1 i (z1 k)).det ≠ 0 := by
    rw [← hr]; exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr0
  have hli : LinearIndependent F z1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : (Matrix.of fun i k => φ1 i (z1 k)).mulVec g = 0 := by
      funext i
      have := congrArg (φ1 i) hg
      rw [map_sum, map_zero] at this
      simp only [map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hmv
    exact fun k => congrFun this k

  have hfg1 : M1.FG := by
    obtain ⟨S, hS⟩ := hfgM
    have hsub : M1 = Submodule.span R (u '' (S : Set V)) := by
      apply le_antisymm
      · rw [hM1, Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rw [SetLike.mem_coe, ← hS] at hm
        induction hm using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul o x _ hx =>
          obtain ⟨r', hr'⟩ := hint (algebraMap (𝓞 K) K o) (la.valuation_le_one o)
          rw [← IsScalarTower.algebraMap_smul K o x, hu, ← hr', SetLike.mem_coe, IsScalarTower.algebraMap_smul]
          exact Submodule.smul_mem _ _ hx
      · refine Submodule.span_mono (Set.image_mono ?_)
        rw [← hS]; exact Submodule.subset_span
    rw [hsub]
    exact Submodule.fg_span ((Finset.finite_toSet S).image _)
  refine (len_sat_le M1 hfg1 z1 hz1 hli Z hZ φ1 hφ1M r hr).trans (hle.trans (le_of_eq ?_))
  rw [hv, Int.toNat_natCast]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
