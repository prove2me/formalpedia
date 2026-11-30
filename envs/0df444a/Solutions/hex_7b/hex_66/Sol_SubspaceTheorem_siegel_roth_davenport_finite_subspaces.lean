-- Prove2me | solution 1 for SubspaceTheorem.siegel_roth_davenport_finite_subspaces
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-28T16:11:02.684894+00:00
-- url     : https://prove2.me/submissions/82359ab3-712e-4d40-b680-a8ebdc167d24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice
import Theorems.hex_7e.hex_14.Thm_SubspaceTheorem_compound_matrix_plucker_duality
import Theorems.hex_04.hex_25.Thm_SubspaceTheorem_compound_lattice_penultimate_gap
import Theorems.hex_95.hex_2e.Thm_SubspaceTheorem_davenport_compound_weight_shifting
import Theorems.hex_7f.hex_ff.Thm_SubspaceTheorem_shifted_weight_grid_discretization
import Theorems.hex_fd.hex_7c.Thm_SubspaceTheorem_bounded_scale_gap_subspaces_finite
import Theorems.hex_e9.hex_75.Thm_SubspaceTheorem_fixed_weight_penultimate_hyperplanes_finite

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

private lemma per_rank_gap_subspaces_aux
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (Q_k : ℕ) (T_k : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_k, V ≠ ⊤) ∧
      ∀ (Q : ℕ), Q_k ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ V ∈ T_k, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  classical
  let r : ℕ := n - k
  let N : ℕ := Fintype.card (Fin r ↪o Fin n)
  let L_inf_r : Matrix (Fin N) (Fin N) ℝ := compoundMatrixFin (r := r) L_inf
  let L_p_r : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p] :=
    fun p => compoundMatrixFin (r := r) (L_p p)
  let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
  let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
  obtain ⟨hN_ge, hL_inf_r_det, hL_inf_r_alg, hL_p_r_prop, recover, hrecover⟩ :=
    compound_matrix_plucker_duality n hn k hk1 hkn S hS L_inf hL_inf_alg hL_inf_det L_p hL_p_alg hL_p_det
  have hL_p_r_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p_r p).det = 1 :=
    fun p _ hp => (hL_p_r_prop p hp).1
  have hL_p_r_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p_r p i j) :=
    fun p _ hp => (hL_p_r_prop p hp).2
  obtain ⟨hcomp_sum, _, Q_sep, C0', c1', hQ_sep, hC0', hc1', hcomp⟩ :=
    compound_lattice_penultimate_gap n hn k hk1 hkn S hS L_inf hL_inf_det L_p hL_p_det
      e_tilde e_p htilde_sum C0 c1 δ1 hC0 hc1 hδ1
  obtain ⟨Q_shift, C3, hQ_shift, hC3, hshift⟩ :=
    davenport_compound_weight_shifting N hN_ge S hS L_inf_r hL_inf_r_det L_p_r hL_p_r_det
      E_inf E_p hcomp_sum C0' c1' δ1 hC0' hc1' hδ1
  obtain ⟨Q_grid, δ', Grid, hQ_grid, hδ', hGrid_sum, hgrid⟩ :=
    shifted_weight_grid_discretization N hN_ge S hS L_inf_r hL_inf_r_det L_p_r hL_p_r_det
      E_inf E_p hcomp_sum C0' C3 δ1 hC0' hC3 hδ1
  have hhyp : ∀ q : {q : Fin N → ℚ // q ∈ Grid},
      ∃ (Q0_q : ℕ) (ℋ_q : Finset (Submodule ℚ (Fin N → ℚ))),
        2 ≤ Q0_q ∧
        (∀ H ∈ ℋ_q, H ≠ ⊤) ∧
        ∀ (Q : ℕ), Q0_q ≤ Q → ∀ (w' : Fin (N - 1) → Fin N → ℚ),
          LinearIndependent ℚ w' →
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) →
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf_r.mulVec (fun s => (w' j s : ℝ)) i| ≤ (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q.1 i : ℝ)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p_r p).mulVec (fun s => (w' j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
          Submodule.span ℚ (Set.range w') ∈ ℋ_q := by
    intro q
    exact fixed_weight_penultimate_hyperplanes_finite N hN_ge S hS L_inf_r hL_inf_r_alg hL_inf_r_det
      L_p_r hL_p_r_alg hL_p_r_det q.1 E_p (hGrid_sum q.1 q.2) δ' hδ'
  choose Q0_q ℋ_q hQ0_q hℋ_q_prop hℋ_q_mem using hhyp
  let Q_k : ℕ := max (max Q_sep (max Q_shift Q_grid)) (Grid.attach.sup Q0_q)
  let T_k : Finset (Submodule ℚ (Fin n → ℚ)) :=
    (Grid.attach.biUnion (fun q => (ℋ_q q).image recover)).filter (· ≠ ⊤)
  refine ⟨Q_k, T_k, ?_, ?_⟩
  · intro V hV
    exact (Finset.mem_filter.mp hV).2
  · intro Q hQ v lam hv_ind hlam_pos hlam_mono hprod hgap hv_sint hv_inf hv_p
    have hQ_sep' : Q_sep ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
    have hQ_shift' : Q_shift ≤ Q :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hQ)
    have hQ_grid' : Q_grid ≤ Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hQ)
    obtain ⟨w, μ, hw_ind, hμ_pos, hμ_mono, hμ_prod, hμ_gap, hw_sint, hw_inf, hw_p, hw_span⟩ :=
      hcomp Q hQ_sep' v lam hv_ind hlam_pos hlam_mono hprod hgap hv_sint hv_inf hv_p
    obtain ⟨ρ, w', hρ_pos, hρ_prod, hρ_bounds, hw'_ind, hw'_span, hw'_sint, hw'_inf, hw'_p⟩ :=
      hshift Q hQ_shift' w μ hw_ind hμ_pos hμ_mono hμ_prod hμ_gap hw_sint hw_inf hw_p
    have hw0_ne : w ⟨0, by omega⟩ ≠ 0 := hw_ind.ne_zero ⟨0, by omega⟩
    obtain ⟨q, hq_mem, hq_le⟩ :=
      hgrid Q hQ_grid' (w ⟨0, by omega⟩) (μ ⟨0, by omega⟩) ρ hw0_ne (hμ_pos ⟨0, by omega⟩)
        (hw_sint ⟨0, by omega⟩) (hw_inf ⟨0, by omega⟩)
        (fun p hp => hw_p p hp ⟨0, by omega⟩) hρ_bounds
    have hQ0_le : Q0_q ⟨q, hq_mem⟩ ≤ Q :=
      le_trans (le_trans (Finset.le_sup (Finset.mem_attach Grid ⟨q, hq_mem⟩)) (le_max_right _ _)) hQ
    have hw'_inf_q : ∀ j : Fin (N - 1), ∀ i : Fin N,
        |L_inf_r.mulVec (fun s => (w' j s : ℝ)) i| ≤ (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q i : ℝ) :=
      fun j i => le_trans (hw'_inf j i) (hq_le i)
    have hspan_mem : Submodule.span ℚ (Set.range w') ∈ ℋ_q ⟨q, hq_mem⟩ :=
      hℋ_q_mem ⟨q, hq_mem⟩ Q hQ0_le w' hw'_ind hw'_sint hw'_inf_q hw'_p
    have hrec_eq : recover (Submodule.span ℚ (Set.range w')) =
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) := by
      rw [hw'_span, hw_span]
      exact (hrecover v hv_ind).1
    have hne_top : Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤ := (hrecover v hv_ind).2
    refine ⟨Submodule.span ℚ (v '' {j : Fin n | j.1 < k}), ?_, le_rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨⟨q, hq_mem⟩, Finset.mem_attach Grid ⟨q, hq_mem⟩, ?_⟩, hne_top⟩
    exact Finset.mem_image.mpr ⟨Submodule.span ℚ (Set.range w'), hspan_mem, hrec_eq⟩

theorem siegel_roth_davenport_finite_subspaces_proof
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  classical
  intro e_tilde
  have htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [e_tilde, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hn0]
    ring
  have hrank : ∀ x : {k : ℕ // k ∈ Finset.Ico 1 n},
      ∃ (Q_k : ℕ) (T_k : Finset (Submodule ℚ (Fin n → ℚ))),
        (∀ V ∈ T_k, V ≠ ⊤) ∧
        ∀ (Q : ℕ), Q_k ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ /
            lam ⟨x.1 - 1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩) →
          (∀ j : Fin n, IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_k, Submodule.span ℚ (v '' {j : Fin n | j.1 < x.1}) ≤ V := by
    intro x
    have hx := Finset.mem_Ico.mp x.2
    exact per_rank_gap_subspaces_aux n hn S hS L_inf hL_inf_alg hL_inf_det L_p hL_p_alg hL_p_det
      e_tilde e_p htilde_sum C0 c1 δ1 hC0 hc1 hδ1 x.1 hx.1 hx.2
  choose Q_k T_k hT_k_prop hT_k_cov using hrank
  let Q_max : ℕ := max H1 ((Finset.Ico 1 n).attach.sup Q_k)
  obtain ⟨T_small, hT_small_prop, hT_small_cov⟩ :=
    bounded_scale_gap_subspaces_finite n hn S hS L_inf hL_inf_det L_p hL_p_det
      e_inf e_p η hη hsum H1 Q_max hH1 C0 c1 δ1 hC0 hc1 hδ1
  let T : Finset (Submodule ℚ (Fin n → ℚ)) := T_small ∪ (Finset.Ico 1 n).attach.biUnion T_k
  refine ⟨T, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_union.mp hV with hVs | hVl
    · exact hT_small_prop V hVs
    · obtain ⟨x, _, hVx⟩ := Finset.mem_biUnion.mp hVl
      exact hT_k_prop x V hVx
  · intro Q hQ v lam k hk1 hkn hv_ind hlam_pos hlam_mono hprod hlam_gt hgap hv_sint hv_inf hv_p _htrap
    by_cases hQ_lt : Q < Q_max
    · obtain ⟨V, hV, hle⟩ :=
        hT_small_cov Q hQ hQ_lt v lam k hk1 hkn hv_ind hlam_pos hlam_mono hprod hlam_gt hgap
          hv_sint hv_inf hv_p
      exact ⟨V, Finset.mem_union_left _ hV, hle⟩
    · have hQ_ge : Q_max ≤ Q := Nat.le_of_not_lt hQ_lt
      have hk_mem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk1, hkn⟩
      have hQ_k_le : Q_k ⟨k, hk_mem⟩ ≤ Q :=
        le_trans (le_trans (Finset.le_sup (Finset.mem_attach (Finset.Ico 1 n) ⟨k, hk_mem⟩)) (le_max_right _ _)) hQ_ge
      obtain ⟨V, hV, hle⟩ :=
        hT_k_cov ⟨k, hk_mem⟩ Q hQ_k_le v lam hv_ind hlam_pos hlam_mono hprod hgap hv_sint hv_inf hv_p
      exact ⟨V, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨k, hk_mem⟩, Finset.mem_attach _ ⟨k, hk_mem⟩, hV⟩), hle⟩

end SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  exact SubspaceTheorem.siegel_roth_davenport_finite_subspaces_proof n hn S hS L_inf hL_inf_alg
    hL_inf_det L_p hL_p_alg hL_p_det e_inf e_p η hη hsum H1 hH1 C0 c1 δ1 hC0 hc1 hδ1
