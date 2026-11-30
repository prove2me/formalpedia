-- Prove2me | solution 1 for CondConvexRisk.Representation.FS.ks_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:56.297779+00:00
-- url     : https://prove2.me/submissions/04e46c42-4b46-4f38-9e15-e7b92fff4a25

import Mathlib
import Theorems.hex_fa.hex_a0.Thm_CondConvexRisk_Representation_FS_l2_sep_ball
import Theorems.hex_e7.hex_85.Thm_CondConvexRisk_Representation_FS_ks_combine

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS.AuxKSSEP

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- The `L∞`-ball of radius `R`, as a subset of `L²`. -/
def BInf (R : ℝ) : Set (Lp ℝ 2 P) := {g | ∀ᵐ ω ∂P, |g ω| ≤ R}

open Classical in
/-- One step of the Krein–Šmulian iteration. -/
noncomputable def step (C : Set (Lp ℝ 2 P)) (δ : ℝ) (n : ℕ) (S : Set (Lp ℝ 2 P)) :
    Lp ℝ 2 P :=
  if h : ∃ z : Lp ℝ 2 P, (∀ q ∈ C ∩ BInf P (((n : ℝ) + 2) * δ) ∩ S, 2 ≤ inner ℝ z q) ∧
      ((n : ℝ) + 1) * δ * ∫ ω, |z ω| ∂P ≤ 2 then h.choose else 0

/-- The polar state `S_n`. -/
noncomputable def state (C : Set (Lp ℝ 2 P)) (δ : ℝ) : ℕ → Set (Lp ℝ 2 P)
  | 0 => Set.univ
  | n + 1 => state C δ n ∩ {g | inner ℝ (step P C δ n (state C δ n)) g ≤ 1}

lemma convex_BInf (R : ℝ) : Convex ℝ (BInf P R) := by
  intro x hx y hy a b ha hb hab
  simp only [BInf, Set.mem_ofPred_eq] at *
  filter_upwards [hx, hy, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x,
    Lp.coeFn_smul b y] with ω h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc |a * x ω + b * y ω| ≤ |a * x ω| + |b * y ω| := abs_add_le _ _
    _ = a * |x ω| + b * |y ω| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := by gcongr
    _ = R := by rw [← add_mul, hab, one_mul]

lemma convex_half (z : Lp ℝ 2 P) : Convex ℝ {g : Lp ℝ 2 P | inner ℝ z g ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

lemma closed_half (z : Lp ℝ 2 P) : IsClosed {g : Lp ℝ 2 P | inner ℝ z g ≤ 1} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma state_convex_closed (C : Set (Lp ℝ 2 P)) (δ : ℝ) (n : ℕ) :
    Convex ℝ (state P C δ n) ∧ IsClosed (state P C δ n) := by
  induction n with
  | zero => exact ⟨convex_univ, isClosed_univ⟩
  | succ n ih =>
    exact ⟨ih.1.inter (convex_half P _), ih.2.inter (closed_half P _)⟩

lemma not_mem_state (C : Set (Lp ℝ 2 P)) (δ : ℝ) (g : Lp ℝ 2 P) :
    ∀ n, g ∉ state P C δ n → ∃ j, 1 < inner ℝ (step P C δ j (state P C δ j)) g := by
  intro n
  induction n with
  | zero => intro h; exact absurd (Set.mem_univ g) h
  | succ n ih =>
    intro h
    by_cases hg : g ∈ state P C δ n
    · refine ⟨n, ?_⟩
      by_contra hc
      exact h ⟨hg, le_of_not_gt hc⟩
    · exact ih hg

lemma invariant [IsProbabilityMeasure P] (C : Set (Lp ℝ 2 P)) (hC : Convex ℝ C)
    (hcl : ∀ R : ℝ, IsClosed (C ∩ {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ R}))
    (δ : ℝ) (hδ : 0 < δ) (hdisj : ∀ g ∈ C, ¬ ∀ᵐ ω ∂P, |g ω| ≤ δ) :
    ∀ n : ℕ, (C ∩ BInf P (((n : ℝ) + 1) * δ) ∩ state P C δ n = ∅) ∧
      (∀ q ∈ C ∩ BInf P (((n : ℝ) + 2) * δ) ∩ state P C δ n,
          2 ≤ inner ℝ (step P C δ n (state P C δ n)) q) ∧
      ((n : ℝ) + 1) * δ * ∫ ω, |step P C δ n (state P C δ n) ω| ∂P ≤ 2 := by
  -- spec from the emptiness invariant
  have spec : ∀ n : ℕ, C ∩ BInf P (((n : ℝ) + 1) * δ) ∩ state P C δ n = ∅ →
      (∀ q ∈ C ∩ BInf P (((n : ℝ) + 2) * δ) ∩ state P C δ n,
          2 ≤ inner ℝ (step P C δ n (state P C δ n)) q) ∧
      ((n : ℝ) + 1) * δ * ∫ ω, |step P C δ n (state P C δ n) ω| ∂P ≤ 2 := by
    intro n hn
    have hex : ∃ z : Lp ℝ 2 P,
        (∀ q ∈ C ∩ BInf P (((n : ℝ) + 2) * δ) ∩ state P C δ n, 2 ≤ inner ℝ z q) ∧
        ((n : ℝ) + 1) * δ * ∫ ω, |z ω| ∂P ≤ 2 := by
      have hsc := state_convex_closed P C δ n
      refine l2_sep_ball P (C ∩ BInf P (((n : ℝ) + 2) * δ) ∩ state P C δ n)
        ((hC.inter (convex_BInf P _)).inter hsc.1) ((hcl _).inter hsc.2)
        (((n : ℝ) + 2) * δ) (((n : ℝ) + 1) * δ) ?_ ?_ ?_
      · intro q hq; exact hq.1.2
      · positivity
      · intro q hq hqb
        have : q ∈ C ∩ BInf P (((n : ℝ) + 1) * δ) ∩ state P C δ n :=
          ⟨⟨hq.1.1, hqb⟩, hq.2⟩
        rw [hn] at this
        exact this
    unfold step
    rw [dif_pos hex]
    exact hex.choose_spec
  have inv : ∀ n : ℕ, C ∩ BInf P (((n : ℝ) + 1) * δ) ∩ state P C δ n = ∅ := by
    intro n
    induction n with
    | zero =>
      ext g
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hg, hb⟩ _
      apply hdisj g hg
      simpa [BInf] using hb
    | succ n ih =>
      have hs := spec n ih
      ext g
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hg, hb⟩ hst
      have hst' : g ∈ state P C δ n ∩
          {g | inner ℝ (step P C δ n (state P C δ n)) g ≤ 1} := hst
      have h2 := hs.1 g ⟨⟨hg, by
        have : ((↑(n + 1) : ℝ) + 1) * δ = ((n : ℝ) + 2) * δ := by push_cast; ring
        rw [← this]; exact hb⟩, hst'.1⟩
      have h1 : inner ℝ (step P C δ n (state P C δ n)) g ≤ 1 := hst'.2
      linarith
  intro n
  exact ⟨inv n, spec n (inv n)⟩

end CondConvexRisk.Representation.FS.AuxKSSEP

open CondConvexRisk.Representation.FS CondConvexRisk.Representation.FS.AuxKSSEP in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Set (Lp ℝ 2 P)) (hC : Convex ℝ C)
    (hcl : ∀ R : ℝ, IsClosed (C ∩ {g : Lp ℝ 2 P | ∀ᵐ ω ∂P, |g ω| ≤ R}))
    (hbdd : ∀ g ∈ C, ∃ R : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ R)
    (δ : ℝ) (hδ : 0 < δ) (hdisj : ∀ g ∈ C, ¬ ∀ᵐ ω ∂P, |g ω| ≤ δ) :
    ∃ z : Ω → ℝ, Integrable z P ∧ ∀ g ∈ C, 1 ≤ ∫ ω, z ω * g ω ∂P := by
  have hinv := invariant P C hC hcl δ hδ hdisj
  refine ks_combine P C hC hbdd (fun j => step P C δ j (state P C δ j)) (2 / δ) ?_ ?_
  · intro j
    rw [le_div_iff₀ hδ]
    have := (hinv j).2.2
    linarith
  · intro g hg
    obtain ⟨R, hR⟩ := hbdd g hg
    obtain ⟨n, hn⟩ := exists_nat_gt (R / δ)
    apply not_mem_state P C δ g n
    intro hst
    have hb : g ∈ BInf P (((n : ℝ) + 1) * δ) := by
      have : R ≤ ((n : ℝ) + 1) * δ := by
        rw [div_lt_iff₀ hδ] at hn; nlinarith
      filter_upwards [hR] with ω hω
      linarith
    have : g ∈ C ∩ BInf P (((n : ℝ) + 1) * δ) ∩ state P C δ n := ⟨⟨hg, hb⟩, hst⟩
    rw [(hinv n).1] at this
    exact this
