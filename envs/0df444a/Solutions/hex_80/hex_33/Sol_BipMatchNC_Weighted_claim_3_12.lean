-- Prove2me | solution 1 for BipMatchNC.Weighted.claim_3_12
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:15:09.975217+00:00
-- url     : https://prove2.me/submissions/26019102-f24f-4435-9ae3-a2e255d7a922

import Mathlib
import Definitions.hex_5e.hex_a4.Def_BipMatchNC_Weighted_Folded
import Definitions.hex_45.hex_9c.Def_BipMatchNC_Weighted_Bipartite
import Definitions.hex_79.hex_78.Def_BipMatchNC_Weighted_Graph
import Definitions.hex_fd.hex_18.Def_BipMatchNC_Weighted_MatchingMatrix
import Definitions.hex_24.hex_05.Def_BipMatchNC_Weighted_BlowUp

set_option autoImplicit false

namespace BMW311
open BipMatchNC.Weighted

section generic
variable {L R : Type*} [Fintype L] [Fintype R]

theorem weak (E : L → R → Bool) (w : L → R → ℕ) (y' : L → ℝ) (z' : R → ℝ)
    (hfeas : IsBalancedDualFeasible E w y' z') (T : L ≃ R) (hT : ∀ a, E a (T a) = true) :
    (matchingWeight w T : ℝ) ≤ dualValue y' z' := by
  unfold matchingWeight dualValue
  push_cast
  rw [← Equiv.sum_comp T z', ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _ => hfeas a (T a) (hT a))

variable [DecidableEq L] [DecidableEq R]

theorem le_maxPM (E : L → R → Bool) (w : L → R → ℕ) (T : L ≃ R) (hT : ∀ a, E a (T a) = true) :
    matchingWeight w T ≤ maxPerfectMatchingWeight E w := by
  unfold maxPerfectMatchingWeight
  apply Finset.le_sup (f := fun e : L ≃ R => matchingWeight w e) (b := T)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hT

theorem maxPM_le_dual (E : L → R → Bool) (w : L → R → ℕ) (y' : L → ℝ) (z' : R → ℝ)
    (hfeas : IsBalancedDualFeasible E w y' z') (T : L ≃ R) (hT : ∀ a, E a (T a) = true) :
    (maxPerfectMatchingWeight E w : ℝ) ≤ dualValue y' z' := by
  unfold maxPerfectMatchingWeight
  have hmem : T ∈ (Finset.univ.filter fun e : L ≃ R => ∀ u, E u (e u) = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hT
  obtain ⟨T', hT'mem, heq⟩ :=
    Finset.exists_mem_eq_sup _ ⟨T, hmem⟩ (fun e : L ≃ R => matchingWeight w e)
  rw [heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT'mem
  exact weak E w y' z' hfeas T' hT'mem

end generic

theorem priv_unique {n : ℕ} (G G' : BipGraph n) (i i' : Fin n) (b : Fin (n * n))
    (hb : ¬ (b : ℕ) < n) (h1 : extAdj G i b = true) (h2 : extAdj G' i' b = true) : i = i' := by
  unfold extAdj at h1 h2
  rw [dif_neg hb, decide_eq_true_iff] at h1 h2
  apply Fin.ext
  rcases lt_trichotomy (i : ℕ) i' with hlt | heq | hgt
  · exfalso
    have : ((i : ℕ) + 1) * (n - 1) ≤ (i' : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hlt
    omega
  · exact heq
  · exfalso
    have : ((i' : ℕ) + 1) * (n - 1) ≤ (i : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hgt
    omega

theorem liftZ_priv {n r : ℕ} (G : BipGraph n) (y z : Fin n → ℝ) (i : Fin n)
    (b : Fin (n * n) × Fin r) (hb : ¬ (b.1 : ℕ) < n) (h : extAdj G i b.1 = true) :
    liftZ G r y z b = - y i := by
  unfold liftZ
  rw [dif_neg hb, Finset.sum_eq_single i]
  · rw [if_pos h]
  · intro i' _ hi'
    rw [if_neg]
    intro h'
    exact hi' (priv_unique G G i' i b.1 hb h' h)
  · intro hc; exact absurd (Finset.mem_univ i) hc

theorem extAdj_tight {n : ℕ} (G : BipGraph n) (w : Fin n → Fin n → ℕ) (y z : Fin n → ℝ)
    (i : Fin n) (b : Fin (n * n)) (h : extAdj (G.tightSubgraph w y z) i b = true) :
    extAdj G i b = true ∧ ∀ hb : (b : ℕ) < n, y i + z ⟨b, hb⟩ = w i ⟨b, hb⟩ := by
  by_cases hb : (b : ℕ) < n
  · unfold extAdj at h ⊢
    rw [dif_pos hb] at h ⊢
    simp only [BipGraph.tightSubgraph, decide_eq_true_eq] at h
    exact ⟨h.1, fun _ => h.2⟩
  · unfold extAdj at h ⊢
    rw [dif_neg hb] at h ⊢
    exact ⟨h, fun h' => absurd h' hb⟩

theorem main {F : Type*} [Field F] (n r D : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ)
    (γ : F) (α : Fin (n * n) → F)
    (y z : Fin n → ℝ) (hfeas : IsBalancedDualFeasible G.adj w y z)
    (S : Finset (Fin (n * n) × Fin r)) (e : Fin n × Fin D ≃ ↥S)
    (hdet : (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z)) S e).det ≠ 0) :
    IsBalancedDualFeasible (blowUpAdjOn G r D S) (blowUpWeightOn w r D S)
        (liftY D y) (fun b : ↥S => liftZ G r y z b.1) ∧
      (∀ (y' : Fin n × Fin D → ℝ) (z' : ↥S → ℝ),
        IsBalancedDualFeasible (blowUpAdjOn G r D S) (blowUpWeightOn w r D S) y' z' →
        dualValue (liftY D y) (fun b : ↥S => liftZ G r y z b.1) ≤ dualValue y' z') ∧
      dualValue (liftY D y) (fun b : ↥S => liftZ G r y z b.1) =
        (blowUpPMWeight G w r D S : ℝ) := by
  classical
  set H := G.tightSubgraph w y z with hH
  -- lifted feasibility
  have hlift : IsBalancedDualFeasible (blowUpAdjOn G r D S) (blowUpWeightOn w r D S)
      (liftY D y) (fun b : ↥S => liftZ G r y z b.1) := by
    intro a b hab
    simp only [blowUpAdjOn, blowUpAdj] at hab
    by_cases hb : ((b.1.1 : Fin (n * n)) : ℕ) < n
    · have hadj : G.adj a.1 ⟨b.1.1, hb⟩ = true := by
        unfold extAdj at hab; rw [dif_pos hb] at hab; exact hab
      have := hfeas a.1 ⟨b.1.1, hb⟩ hadj
      simp only [blowUpWeightOn, blowUpWeight, dif_pos hb, liftY, liftZ]
      exact this
    · show ((blowUpWeightOn w r D S a b : ℕ) : ℝ) ≤ liftY D y a + liftZ G r y z b.1
      rw [liftZ_priv G y z a.1 b.1 hb hab]
      simp only [blowUpWeightOn, blowUpWeight, dif_neg hb, liftY]
      simp
  -- a perfect matching of H^{r,δ}[S] from the nonzero determinant
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n × Fin D),
      ∀ c, (colSubmatrix (matchingMatrix γ α r D H) S e) (σ c) c ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hdet
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨c, hc⟩ := hc σ
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ c) hc)
  let T : Fin n × Fin D ≃ ↥S := σ.symm.trans e
  have hTH : ∀ a, extAdj H a.1 (T a).1.1 = true := by
    intro a
    have h := hσ (σ.symm a)
    simp only [colSubmatrix, Matrix.submatrix_apply, id, Equiv.apply_symm_apply,
      matchingMatrix] at h
    by_contra hne
    exact h (if_neg hne)
  have hTG : ∀ a, blowUpAdjOn G r D S a (T a) = true := by
    intro a
    exact (extAdj_tight G w y z a.1 (T a).1.1 (hTH a)).1
  have hTw : (matchingWeight (blowUpWeightOn w r D S) T : ℝ) =
      dualValue (liftY D y) (fun b : ↥S => liftZ G r y z b.1) := by
    unfold matchingWeight dualValue
    push_cast
    rw [← Equiv.sum_comp T (fun b : ↥S => liftZ G r y z b.1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    obtain ⟨hG, htight⟩ := extAdj_tight G w y z a.1 (T a).1.1 (hTH a)
    by_cases hb : (((T a).1.1 : Fin (n * n)) : ℕ) < n
    · have := htight hb
      simp only [blowUpWeightOn, blowUpWeight, dif_pos hb, liftY, liftZ]
      linarith
    · rw [liftZ_priv G y z a.1 (T a).1 hb hG]
      simp only [blowUpWeightOn, blowUpWeight, dif_neg hb, liftY]
      simp
  refine ⟨hlift, ?_, ?_⟩
  · intro y' z' hfeas'
    rw [← hTw]
    exact weak _ _ y' z' hfeas' T hTG
  · apply le_antisymm
    · rw [← hTw]
      exact_mod_cast le_maxPM _ _ T hTG
    · exact maxPM_le_dual _ _ _ _ hlift T hTG

end BMW311


namespace BMW312
open Polynomial BipMatchNC.Weighted BMW311

variable {F : Type*} [Field F]

theorem entry_w (n r D : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ) (γ : F)
    (α : Fin (n * n) → F) (a : Fin n × Fin D) (b : Fin (n * n) × Fin r) :
    weightedMatchingMatrix γ α r D G w a b =
      if extAdj G a.1 b.1 = true then
        C (foldedVandermonde γ (α b.1) D r a.2 b.2) * X ^ (blowUpWeight w r D a b) else 0 := by
  unfold weightedMatchingMatrix
  by_cases h : (b.1 : ℕ) < n
  · have he : extAdj G a.1 b.1 = G.adj a.1 ⟨b.1, h⟩ := by unfold extAdj; rw [dif_pos h]
    rw [dif_pos h, he]
    simp only [blowUpWeight, dif_pos h]
    split_ifs <;> ring
  · rw [dif_neg h]
    simp only [blowUpWeight, dif_neg h, pow_zero, mul_one]

theorem coeff_sign {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) (p : F[X]) (k : ℕ) :
    (Equiv.Perm.sign σ • p).coeff k = Equiv.Perm.sign σ • p.coeff k := by
  simp [Units.smul_def]

theorem main (n r D : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ) (γ : F)
    (α : Fin (n * n) → F) (y z : Fin n → ℝ) (hfeas : IsBalancedDualFeasible G.adj w y z)
    (S : Finset (Fin (n * n) × Fin r)) (e : Fin n × Fin D ≃ ↥S)
    (hdet : (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z)) S e).det ≠ 0) :
    (colSubmatrix (weightedMatchingMatrix γ α r D G w) S e).det.coeff
        (blowUpPMWeight G w r D S) =
      (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z)) S e).det ∧
    (colSubmatrix (weightedMatchingMatrix γ α r D G w) S e).det.natDegree =
      blowUpPMWeight G w r D S := by
  classical
  obtain ⟨hlift, -, hval⟩ := BMW311.main n r D G w γ α y z hfeas S e hdet
  let V : Equiv.Perm (Fin n × Fin D) → F := fun σ =>
    ∏ c, foldedVandermonde γ (α (e c).1.1) D r (σ c).2 (e c).1.2
  let s : Equiv.Perm (Fin n × Fin D) → ℕ := fun σ => ∑ c, blowUpWeight w r D (σ c) (e c).1
  have hdual : ∀ σ : Equiv.Perm (Fin n × Fin D),
      ∑ c, (liftY D y (σ c) + liftZ G r y z (e c).1) = (blowUpPMWeight G w r D S : ℝ) := by
    intro σ
    have h1 : ∑ c, liftY D y (σ c) = ∑ a, liftY D y a := Equiv.sum_comp σ _
    have h2 : ∑ c, liftZ G r y z (e c).1 = ∑ b : ↥S, liftZ G r y z b.1 :=
      Equiv.sum_comp e (fun b : ↥S => liftZ G r y z b.1)
    rw [Finset.sum_add_distrib, h1, h2, ← hval]
    rfl
  have hle : ∀ σ : Equiv.Perm (Fin n × Fin D), (∀ c, extAdj G (σ c).1 (e c).1.1 = true) →
      (s σ : ℝ) ≤ blowUpPMWeight G w r D S := by
    intro σ hσ
    rw [← hdual σ]
    simp only [s]
    push_cast
    exact Finset.sum_le_sum (fun c _ => hlift (σ c) (e c) (hσ c))
  have hPw : ∀ σ : Equiv.Perm (Fin n × Fin D),
      ∏ c, (colSubmatrix (weightedMatchingMatrix γ α r D G w) S e) (σ c) c =
        if ∀ c, extAdj G (σ c).1 (e c).1.1 = true then C (V σ) * X ^ s σ else 0 := by
    intro σ
    simp only [colSubmatrix, Matrix.submatrix_apply, id, entry_w]
    split_ifs with h
    · rw [Finset.prod_congr rfl (fun c _ => if_pos (h c)), Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    · push_neg at h
      obtain ⟨c, hc⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
  have hPh : ∀ σ : Equiv.Perm (Fin n × Fin D),
      ∏ c, (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z)) S e) (σ c) c =
        if ∀ c, extAdj (G.tightSubgraph w y z) (σ c).1 (e c).1.1 = true then V σ else 0 := by
    intro σ
    simp only [colSubmatrix, Matrix.submatrix_apply, id, matchingMatrix]
    split_ifs with h
    · exact Finset.prod_congr rfl (fun c _ => if_pos (h c))
    · push_neg at h
      obtain ⟨c, hc⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
  have hcoeff : ∀ σ : Equiv.Perm (Fin n × Fin D),
      (Equiv.Perm.sign σ • ∏ c, (colSubmatrix (weightedMatchingMatrix γ α r D G w) S e)
          (σ c) c).coeff (blowUpPMWeight G w r D S) =
        Equiv.Perm.sign σ • ∏ c, (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z))
          S e) (σ c) c := by
    intro σ
    rw [coeff_sign, hPw, hPh]
    congr 1
    by_cases hHall : ∀ c, extAdj (G.tightSubgraph w y z) (σ c).1 (e c).1.1 = true
    · have hGall : ∀ c, extAdj G (σ c).1 (e c).1.1 = true :=
        fun c => (extAdj_tight G w y z _ _ (hHall c)).1
      have hsN : s σ = blowUpPMWeight G w r D S := by
        have : (s σ : ℝ) = blowUpPMWeight G w r D S := by
          rw [← hdual σ]
          simp only [s]
          push_cast
          refine Finset.sum_congr rfl (fun c _ => ?_)
          obtain ⟨hG, htight⟩ := extAdj_tight G w y z (σ c).1 (e c).1.1 (hHall c)
          by_cases hb : (((e c).1.1 : Fin (n * n)) : ℕ) < n
          · have := htight hb
            simp only [blowUpWeight, dif_pos hb, liftY, liftZ]
            linarith
          · rw [liftZ_priv G y z (σ c).1 (e c).1 hb hG]
            simp only [blowUpWeight, dif_neg hb, liftY]
            simp
        exact_mod_cast this
      rw [if_pos hGall, if_pos hHall, hsN, coeff_C_mul_X_pow, if_pos rfl]
    · rw [if_neg hHall]
      by_cases hGall : ∀ c, extAdj G (σ c).1 (e c).1.1 = true
      · rw [if_pos hGall, coeff_C_mul_X_pow, if_neg]
        intro hNs
        have hlt : (s σ : ℝ) < blowUpPMWeight G w r D S := by
          push_neg at hHall
          obtain ⟨c0, hc0⟩ := hHall
          rw [← hdual σ]
          simp only [s]
          push_cast
          refine Finset.sum_lt_sum (fun c _ => hlift (σ c) (e c) (hGall c))
            ⟨c0, Finset.mem_univ _, ?_⟩
          have hG0 := hGall c0
          have hb : (((e c0).1.1 : Fin (n * n)) : ℕ) < n := by
            by_contra hb
            apply hc0
            unfold extAdj at hG0 ⊢
            rw [dif_neg hb] at hG0 ⊢
            exact hG0
          have hadj : G.adj (σ c0).1 ⟨_, hb⟩ = true := by
            unfold extAdj at hG0; rw [dif_pos hb] at hG0; exact hG0
          have hnt : y (σ c0).1 + z ⟨_, hb⟩ ≠ w (σ c0).1 ⟨_, hb⟩ := by
            intro heq
            apply hc0
            unfold extAdj
            rw [dif_pos hb]
            simp only [BipGraph.tightSubgraph, decide_eq_true_eq]
            exact ⟨hadj, heq⟩
          have hle0 := hfeas (σ c0).1 ⟨_, hb⟩ hadj
          show ((blowUpWeight w r D (σ c0) (e c0).1 : ℕ) : ℝ) <
            liftY D y (σ c0) + liftZ G r y z (e c0).1
          simp only [blowUpWeight, dif_pos hb, liftY, liftZ]
          exact lt_of_le_of_ne hle0 (fun h => hnt h.symm)
        rw [hNs] at hlt
        exact lt_irrefl _ hlt
      · rw [if_neg hGall, coeff_zero]
  have hfirst : (colSubmatrix (weightedMatchingMatrix γ α r D G w) S e).det.coeff
        (blowUpPMWeight G w r D S) =
      (colSubmatrix (matchingMatrix γ α r D (G.tightSubgraph w y z)) S e).det := by
    rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finset_sum_coeff]
    exact Finset.sum_congr rfl (fun σ _ => hcoeff σ)
  refine ⟨hfirst, ?_⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_smul_le _ _).trans ?_
    rw [hPw σ]
    split_ifs with hGall
    · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := hle σ hGall
      exact_mod_cast this
    · simp
  · rw [hfirst]
    exact hdet

end BMW312

open Polynomial in
open BipMatchNC.Weighted in
theorem solution (n r δ : ℕ) (G : BipGraph n) (w : Fin n → Fin n → ℕ) (hPM : G.HasPM)
    (γ : ℚ) (α : Fin (n * n) → ℚ) (hγ : OrderAtLeast γ (n * r))
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hδ : n ≤ δ) (hr : 4 * n ^ 3 * δ * G.maxEdgeWeight w < r)
    (y z : Fin n → ℝ) (hfeas : IsBalancedDualFeasible G.adj w y z)
    (S : Finset (Fin (n * n) × Fin r)) (e : Fin n × Fin (n * (r - δ)) ≃ ↥S)
    (hdet : (colSubmatrix (matchingMatrix γ α r (n * (r - δ)) (G.tightSubgraph w y z)) S e).det
      ≠ 0) :
    (colSubmatrix (weightedMatchingMatrix γ α r (n * (r - δ)) G w) S e).det.coeff
        (blowUpPMWeight G w r (n * (r - δ)) S) =
      (colSubmatrix (matchingMatrix γ α r (n * (r - δ)) (G.tightSubgraph w y z)) S e).det ∧
    (colSubmatrix (weightedMatchingMatrix γ α r (n * (r - δ)) G w) S e).det.natDegree =
      blowUpPMWeight G w r (n * (r - δ)) S :=
  BMW312.main n r (n * (r - δ)) G w γ α y z hfeas S e hdet

#print axioms solution
