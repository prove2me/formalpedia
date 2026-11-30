-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.crit_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:18:35.483577+00:00
-- url     : https://prove2.me/submissions/05758b84-f459-495a-bc0b-ba92ef79cc8e

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_ae.hex_9c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_mem_Pol
import Theorems.hex_b0.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_mem_supported
import Theorems.hex_ee.hex_1a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_le_polComp
import Theorems.hex_27.hex_57.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_compose_le
import Theorems.hex_12.hex_d3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_sum_polComp
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_1b.hex_3f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segVar_injective
import Theorems.hex_49.hex_9b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_segRen
import Theorems.hex_c2.hex_01.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_seg_val
import Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segRen_mul
import Theorems.hex_13.hex_8a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_span_standard_of_bounds
import Theorems.hex_8e.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_span_mul_mem
import Theorems.hex_85.hex_cb.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_vars_rename_inj
import Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pol_deg_zero
import Theorems.hex_c4.hex_f4.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_ceil_le_of_geR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (R : Type) [CommRing R] [IsDomain R]
    (hA3 : ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ) (th M : Fin N → ℤ), A3at R N n LL B th M)
    (m : ℤ → ℤ) (th : ℤ → ℝ)
    (A : MvPolynomial (ℤ × Fin r) R) (G : MvPolynomial (ℤ × Fin K) R) (M : ℤ → ℤ)
    (hA : A ∈ supported R {v : ℤ × Fin r | v.1 ∈ F.letters j})
    (hG : G ∈ supported R {v : ℤ × Fin K | v.1 ∈ F.letters j ∧ ¬ F.IsW j v.1})
    (hc : ∀ x ∈ F.letters j, ¬ F.IsW j x →
      (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
      (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
      geR (valS LZ {y | y < x} A) (th x)) :
    plEmb R r K A * nmEmb R r K G ∈
      Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs0 F j K m th)) := by
  classical
  obtain ⟨A₀, rfl⟩ := exists_segRen F j A hA
  obtain ⟨G₀, rfl⟩ := exists_segRen F j G (supported_mono (fun v hv => hv.1) hG)
  have hG₀ : ∀ u ∈ G₀.vars, ¬ F.IsW j (segE F j u.1) := fun u hu =>
    ((mem_supported.mp hG) (Finset.mem_coe.mpr (mem_vars_rename_inj _ (segVar_injective F j K) G₀ hu))).2
  rw [← segRen_mul]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨T', hT'⟩ := exists_sum_polComp R r A₀
  obtain ⟨T'', hT''⟩ := exists_sum_polComp R K G₀
  have hsum : rename (plVar (K := K)) A₀ * rename (tanVar (r := r)) G₀ = ∑ d' ∈ T', ∑ d'' ∈ T'',
      rename (plVar (K := K)) (polComp R r d' A₀) * rename (tanVar (r := r)) (polComp R K d'' G₀) := by
    conv_lhs => rw [hT', hT'']
    rw [map_sum, map_sum, Finset.sum_mul_sum]
  rw [SetLike.mem_coe, hsum]
  refine Submodule.sum_mem _ fun b' _ => Submodule.sum_mem _ fun b'' _ => ?_
  by_cases hg0 : polComp R K b'' G₀ = 0
  · rw [hg0, map_zero, mul_zero]; exact Submodule.zero_mem _
  let Bv : Finset ℤ := (Finset.univ.image fun i => M (segE F j i) + m (segE F j i)) ∪
    Finset.univ.image fun i => ⌈th (segE F j i)⌉
  let Bl : Finset ℤ := Finset.univ.image fun i => M (segE F j i)
  have ha := mem_span_standard_of_bounds (segLL F j) b' (hA3 _ r _ b') (polComp R r b' A₀) (polComp_mem_Pol R r b' A₀) Bv ∅
  have hg := mem_span_standard_of_bounds (segLL F j) b'' (hA3 _ K _ b'') (polComp R K b'' G₀) (polComp_mem_Pol R K b'' G₀) ∅ Bl
  refine span_mul_mem (rename (plVar (K := K))) (rename (tanVar (r := r))) _ _ _ ?_ ha hg
  rintro _ ⟨P1, I', hI', h1, rfl⟩ _ ⟨P2, I'', hI'', h2, rfl⟩
  refine Submodule.subset_span ⟨(P1.mu, P2.mu), ⟨b', b'', ⟨P1, rfl⟩, ⟨P2, rfl⟩, fun i => ⟨fun hW => ?_, fun hW => ?_⟩⟩,
    I', I'', hI', hI'', rfl⟩
  · refine pol_deg_zero (polComp_mem_Pol R K b'' G₀) hg0 i fun c hcv => ?_
    have hs : polComp R K b'' G₀ ∈ supported R (G₀.vars : Set _) :=
      polComp_mem_supported R K b'' G₀ _ (mem_supported.mpr (le_refl _))
    exact hG₀ _ (Finset.mem_coe.mp ((mem_supported.mp hs) (Finset.mem_coe.mpr hcv))) hW
  · obtain ⟨hE, hO, hR⟩ := hc (segE F j i) (segE_mem F j i) hW
    obtain ⟨sA1, sA2, -, -⟩ := seg_val F j A₀ i
    obtain ⟨-, -, sG3, sG4⟩ := seg_val F j G₀ i
    rw [sA2, sG3] at hE
    rw [sA1, sG4] at hO
    rw [sA2] at hR
    have mem1 : M (segE F j i) + m (segE F j i) ∈ Bv :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have mem2 : ⌈th (segE F j i)⌉ ∈ Bv :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => ⌈th (segE F j i)⌉) (Finset.mem_univ i))
    have mem3 : M (segE F j i) ∈ Bl := Finset.mem_image_of_mem (fun i => M (segE F j i)) (Finset.mem_univ i)
    refine ⟨fun he => ?_, fun ho => ?_, ?_⟩
    · have l := (h2 i.succ).2 _ mem3 ((lowest_degree_compose_le _ _ b'' G₀).trans (hE he).1)
      have v := (h1 i.castSucc).1 _ mem1 ((hE he).2.trans (valS_le_polComp _ _ b' A₀))
      show P2.mu i.succ 0 + m _ ≤ P1.mu i.castSucc _
      linarith
    · have l := (h2 i.castSucc).2 _ mem3 ((lowest_degree_compose_le _ _ b'' G₀).trans (hO ho).1)
      have v := (h1 i.succ).1 _ mem1 ((hO ho).2.trans (valS_le_polComp _ _ b' A₀))
      show P2.mu i.castSucc 0 + m _ ≤ P1.mu i.succ _
      linarith
    · have v := (h1 i.castSucc).1 _ mem2 ((ceil_le_of_geR hR).trans (valS_le_polComp _ _ b' A₀))
      show th _ ≤ ((P1.mu i.castSucc _ : ℤ) : ℝ)
      exact (Int.le_ceil _).trans (by exact_mod_cast v)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
