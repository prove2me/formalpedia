-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mem_projB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:38:17.191042+00:00
-- url     : https://prove2.me/submissions/4b6e04fc-abf4-4eb4-92fa-5474aaa1feab

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_73.hex_0e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LogResStC
import Definitions.hex_af.hex_23.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_49.hex_60.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypStalk
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypB
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_d3.hex_86.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHyp
import Theorems.hex_f7.hex_92.Thm_ReciprocityTheory_AnForm_R_away_eq_mk_of_val
import Theorems.hex_4e.hex_93.Thm_ReciprocityTheory_AnForm_R_evaluation_awayToSection_eq_zero_iff
import Theorems.hex_71.hex_d9.Thm_ReciprocityTheory_AnForm_R_isHomogeneous_of_isMultiHomog
import Theorems.hex_b1.hex_0e.Thm_ReciprocityTheory_AnForm_R_segre_rename_chartUpd
import Theorems.hex_18.hex_34.Thm_ReciprocityTheory_AnForm_R_val_polyToAway_mul_pow
import Theorems.hex_e3.hex_31.Thm_ReciprocityTheory_AnForm_R_val_polyToAway_segre_mul_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P)
    (hD : IsMultiHomogIdeal D) (p : (k : K) → ι k) (x : projX P hP) (hx : x ∈ (chartOpen hP p).1) :
    x ∈ projB P D hP ↔
      ∀ f ∈ D, (projX P hP).evaluation _ x hx ((gammaChart hP p).symm (Ideal.Quotient.mk _ f)) = 0 := by
  letI := segreGraded hP
  have hsec : ∀ f, (gammaChart hP p).symm (Ideal.Quotient.mk _ f) =
      Proj.awayToSection (segreGrading P) (segreW P p) (polyToAway hP p f) := fun f => rfl
  show (Ideal.Quotient.mk (segreIdeal P) '' (segreIdeal D : Set _)) ⊆
    (ProjectiveSpectrum.asHomogeneousIdeal (𝒜 := segreGrading P) x : Set _) ↔ _
  constructor
  · intro hx'
    obtain ⟨S, hS, rfl⟩ := hD
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, ha⟩ := hS f hf
      have hrn : rename (chartUpd p) f ∈ segreIdeal (Ideal.span S) := by
        show segreMap (rename (chartUpd p) f) ∈ Ideal.span S
        rw [segre_rename_chartUpd p ha]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span hf)
      have hhom := (isHomogeneous_of_isMultiHomog ha).rename_isHomogeneous (f := chartUpd p)
      rw [hsec, away_eq_mk_of_val hP p _ hhom _ (val_polyToAway_mul_pow hP p ha)]
      exact (evaluation_awayToSection_eq_zero_iff _ _ x hx _).mpr (hx' ⟨_, hrn, rfl⟩)
    | zero => simp
    | add f g _ _ h1 h2 => simp only [map_add, h1, h2, add_zero]
    | smul a f _ h1 => simp only [smul_eq_mul, map_mul, h1, mul_zero]
  · intro h g hg
    obtain ⟨g, hg, rfl⟩ := hg
    rw [← sum_homogeneousComponent g, map_sum]
    show _ ∈ (ProjectiveSpectrum.asHomogeneousIdeal (𝒜 := segreGrading P) x).toIdeal
    refine Ideal.sum_mem _ fun d _ => ?_
    have hgd : homogeneousComponent d g ∈ segreIdeal D :=
      homogeneousComponent_mem_of_mem (segreIdeal_isHomogeneous hD) hg d
    have hv := h _ hgd
    rw [hsec, away_eq_mk_of_val hP p _ (homogeneousComponent_isHomogeneous d g) _
      (val_polyToAway_segre_mul_pow hP p (homogeneousComponent_isHomogeneous d g))] at hv
    exact (evaluation_awayToSection_eq_zero_iff _ _ x hx _).mp hv
end ReciprocityTheory.AnForm.R
