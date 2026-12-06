-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.tensorFin_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:53.540517+00:00
-- url     : https://prove2.me/submissions/464969e0-31c2-49ce-9e8a-d1b69b7cb295

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Theorems.hex_5b.hex_1a.Thm_GroundTheory_Automorphic_GJMatrix_mem_finiteSchwartzBruhatPi
import Theorems.hex_8a.hex_e1.Thm_GroundTheory_Automorphic_GJStandardL_continuous_entriesAt
import Theorems.hex_86.hex_cd.Thm_GroundTheory_Automorphic_GJStandardL_isClopen_awayBoxN
import Theorems.hex_2d.hex_7c.Thm_GroundTheory_Automorphic_GJStandardL_tensorFin_eq_indicator
import Theorems.hex_17.hex_42.Thm_GroundTheory_Automorphic_GodementSection_valued_le_exp_of_norm_le
import Theorems.hex_19.hex_f3.Thm_GroundTheory_Automorphic_GodementSectionLocal_isLocallyConstant_indicator
import Theorems.hex_fe.hex_1f.Thm_GroundTheory_Global_isCompact_idealFiniteAdeles
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero FractionalIdeal
open scoped NumberField.AdeleRing nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero FractionalIdeal
open scoped NumberField.AdeleRing nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (hS : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (h0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) :
    tensorFin Φ ∈ finiteSchwartzBruhatPi K := by
  rw [tensorFin_eq_indicator S Φ h0]
  refine (mem_finiteSchwartzBruhatPi K).2 ⟨?_, ?_⟩
  · refine GodementSectionLocal.isLocallyConstant_indicator (isClopen_awayBoxN S) ?_
    have heq : (fun y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K ↦ ∏ v ∈ S, Φ v (entriesAt v y)) =
        ∏ v ∈ S, fun y ↦ Φ v (entriesAt v y) := by
      funext y
      simp [Finset.prod_apply]
    rw [heq]
    exact Finset.prod_induction _ IsLocallyConstant (fun a b ha hb ↦ ha.mul hb)
      (IsLocallyConstant.const 1) fun v hv ↦ (hS v hv).1.comp_continuous (continuous_entriesAt v)
  ·
    have hb : ∀ v ∈ S, ∃ N : ℕ, ∀ x, Φ v x ≠ 0 → ∀ i j,
        ‖x i j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ N := by
      intro v hv
      obtain ⟨C, hC⟩ := (hS v hv).2.isCompact.exists_bound_of_continuousOn
        (f := fun x : Matrix (Fin n) (Fin n) (v.adicCompletion K) ↦ ∑ i, ∑ j, ‖x i j‖)
        (Continuous.continuousOn (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (continuous_apply j |>.comp (continuous_apply i)).norm))
      have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C hN
      refine ⟨N, fun x hx i j ↦ ?_⟩
      have hxC := hC x (subset_tsupport _ hx)
      rw [Real.norm_eq_abs] at hxC
      have h1 : ‖x i j‖ ≤ ∑ j, ‖x i j‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖x i j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j, ‖x i j‖ ≤ ∑ i, ∑ j, ‖x i j‖ :=
        Finset.single_le_sum (f := fun i ↦ ∑ j, ‖x i j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact (h1.trans h2).trans ((le_abs_self _).trans hxC) |>.trans hN.le
    choose! N hN using hb
    set m : HeightOneSpectrum (𝓞 K) → ℤ := fun w ↦ if w ∈ S then -(N w : ℤ) else 0 with hm
    have hmfin : ∀ᶠ w in Filter.cofinite, m w = 0 := by
      rw [Filter.eventually_cofinite]
      refine S.finite_toSet.subset fun w hw ↦ ?_
      by_contra hwS
      exact hw (by simp only [hm, if_neg (fun h ↦ hwS (Finset.mem_coe.2 h))])
    set L : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ᶠ w, primeIdealUnit w ^ m w with hL
    have hcount : ∀ w, FractionalIdeal.count K w (L : FractionalIdeal (𝓞 K)⁰ K) = m w :=
      count_finprod_primeIdealUnit_zpow m hmfin
    refine HasCompactSupport.intro
      (isCompact_univ_pi fun _ : Fin n × Fin n ↦ isCompact_idealFiniteAdeles L) fun y hy ↦ ?_
    by_contra hne
    apply hy
    intro ij _
    rw [SetLike.mem_coe, mem_idealFiniteAdeles]
    intro w
    rw [hcount w]
    have hyB : y ∈ awayBoxN S := by
      by_contra h
      exact hne (Set.indicator_of_notMem h _)
    by_cases hw : w ∈ S
    · have hprod : ∏ v ∈ S, Φ v (entriesAt v y) ≠ 0 := by
        rwa [Set.indicator_of_mem hyB] at hne
      have hΦw : Φ w (entriesAt w y) ≠ 0 := Finset.prod_ne_zero_iff.1 hprod w hw
      have := GodementSection.valued_le_exp_of_norm_le (hN w hw (entriesAt w y) hΦw ij.1 ij.2)
      simp only [hm, if_pos hw, neg_neg]
      exact this
    · have hint : y ij w ∈ w.adicCompletionIntegers K := hyB ij w hw
      simp only [hm, if_neg hw, neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hint
