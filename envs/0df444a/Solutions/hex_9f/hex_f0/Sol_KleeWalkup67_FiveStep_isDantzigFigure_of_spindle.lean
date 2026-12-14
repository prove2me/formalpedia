-- Prove2me | solution 1 for KleeWalkup67.FiveStep.isDantzigFigure_of_spindle
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:06:40.874391+00:00
-- url     : https://prove2.me/submissions/13408eb8-576f-4b2e-8af9-2fb703564d87

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_0e.hex_bb.Def_SantosHirsch_Counter_Setting
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- At a vertex of a presentation in `ℝ^d` with `2d` rows, at least `d` rows are tight:
the tight normals span `ℝ^d` (`Hirsch.vertex_tight_rows_span`). -/
lemma tight_rows_ge_of_vertex {d : ℕ} (a : Fin (2 * d) → EuclideanSpace ℝ (Fin d))
    (b : Fin (2 * d) → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b)) :
    d ≤ (TightSet a b w).ncard := by
  classical
  set F : Finset (Fin (2 * d)) := Finset.univ.filter (fun i => ⟪a i, w⟫ = b i) with hF
  have hT_eq : TightSet a b w = (F : Set (Fin (2 * d))) := by
    ext i
    simp [hF, TightSet]
  rw [hT_eq, Set.ncard_coe_finset]
  by_contra hlt
  push_neg at hlt
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((F.image a : Finset (EuclideanSpace ℝ (Fin d))) : Set _) with hSdef
  have hfr : Module.finrank ℝ S ≤ (F.image a).card := by
    rw [hSdef]
    exact finrank_span_finset_le_card (R := ℝ) (F.image a)
  have hle_card : (F.image a).card ≤ F.card := Finset.card_image_le
  have hproper : S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : Module.finrank ℝ S = d := by
      rw [htop]
      simp
    omega
  obtain ⟨e, he_mem, he_ne⟩ : ∃ e ∈ Sᗮ, e ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hbot : Sᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact hcon x hx
    exact hproper.ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  refine he_ne (Hirsch.vertex_tight_rows_span d (2 * d) a b w hw e ?_)
  intro j hj
  have hmem : a j ∈ S := by
    rw [hSdef]
    refine Submodule.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨j, by simpa [hF] using hj, rfl⟩
  exact (Submodule.mem_orthogonal (K := S) e).mp he_mem (a j) hmem

/-- **A spindle with `2d` facets is a Dantzig figure.** -/
theorem isDantzigFigure_of_spindle_aux {d : ℕ}
    (a : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (b : Fin (2 * d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d))
    (hfp : SantosHirsch.Counter.IsFacetPresentation a b)
    (hsp : SantosHirsch.Counter.IsSpindle a b u v) :
    IsDantzigFigure a b u v := by
  classical
  obtain ⟨huv, hu, hv, hsep⟩ := hsp
  have hdisj : Disjoint (TightSet a b u) (TightSet a b v) := by
    rw [Set.disjoint_iff]
    intro i hi
    obtain ⟨hiu, hiv⟩ := hi
    exact (hsep i).mp hiu hiv
  have hcov : TightSet a b u ∪ TightSet a b v = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro i
    by_cases h : ⟪a i, u⟫ = b i
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra h'
      exact h ((hsep i).mpr h')
  have hsum : (TightSet a b u).ncard + (TightSet a b v).ncard = 2 * d := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _), hcov, Set.ncard_univ]
    simp
  have hge_u : d ≤ (TightSet a b u).ncard := tight_rows_ge_of_vertex a b u hu
  have hge_v : d ≤ (TightSet a b v).ncard := tight_rows_ge_of_vertex a b v hv
  refine ⟨hfp, hu, hv, ?_, ?_, hdisj⟩
  · omega
  · omega

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **A spindle with `2d` facets is a `d`-dimensional Dantzig figure.**  If `a, b` is a
facet presentation with `2d` rows and `u, v` are vertices with each row tight at exactly
one of them, then `(a, b, u, v)` is a Dantzig figure: each of `u, v` carries exactly `d`
tight rows and the two tight sets are disjoint.  Glue lemma for the spindle branch of
`H(8,4) ≤ 4`, reducing `IsSpindle` to the Klee–Walkup `IsDantzigFigure` interface. -/
theorem solution {d : ℕ}
    (a : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (b : Fin (2 * d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d))
    (hfp : SantosHirsch.Counter.IsFacetPresentation a b)
    (hsp : SantosHirsch.Counter.IsSpindle a b u v) :
    KleeWalkup67.FiveStep.IsDantzigFigure a b u v :=
  isDantzigFigure_of_spindle_aux a b u v hfp hsp