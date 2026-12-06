-- Prove2me | solution 1 for CombOpt.MatroidIntersectionPolytope.corollary_8_22
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:23.847504+00:00
-- url     : https://prove2.me/submissions/12731c9b-4df7-4670-90d2-e287431334bd

import Mathlib
import Definitions.hex_33.hex_34.Def_CombOpt_MatroidIntersectionPolytope_FinMatroid
import Definitions.hex_56.hex_7b.Def_CombOpt_MatroidIntersectionPolytope_IsWeightOptimal
import Theorems.hex_ab.hex_e8.Thm_LinearOptimization_farkas_inequality_form_fintype
import Theorems.hex_c4.hex_ae.Thm_CombOpt_MatroidIntersectionPolytope_theorem_8_19
import Definitions.hex_85.hex_63.Def_CombOpt_MatroidIntersectionPolytope_matroidLP
open Set CombOpt.MatroidIntersectionPolytope
open scoped Matrix

private lemma split_objective {S R : Type*} [Fintype S] [Fintype R]
    (A : R → S → ℝ) (b₁ b₂ : R → ℝ) (x c : S → ℝ)
    (h₁ : ∀ r, A r ⬝ᵥ x ≤ b₁ r) (h₂ : ∀ r, A r ⬝ᵥ x ≤ b₂ r)
    (opt : ∀ z, (∀ r, A r ⬝ᵥ z ≤ b₁ r) → (∀ r, A r ⬝ᵥ z ≤ b₂ r) → c ⬝ᵥ z ≤ c ⬝ᵥ x) :
    ∃ u v : S → ℝ, c = u+v ∧ (∀ z, (∀ r, A r ⬝ᵥ z ≤ b₁ r) → u ⬝ᵥ z ≤ u ⬝ᵥ x) ∧
      (∀ z, (∀ r, A r ⬝ᵥ z ≤ b₂ r) → v ⬝ᵥ z ≤ v ⬝ᵥ x) := by
  classical
  let e := Fintype.equivFin S
  let B : Matrix (R ⊕ R) (Fin (Fintype.card S)) ℝ := fun r j => A (Sum.elim id id r) (e.symm j)
  let d := Sum.elim b₁ b₂
  have row (z : Fin (Fintype.card S) → ℝ) (r : R ⊕ R) : B.mulVec z r = A (Sum.elim id id r) ⬝ᵥ (fun i => z (e i)) := by
    simpa [dotProduct,B,Matrix.mulVec] using (e.sum_comp (fun j => A (Sum.elim id id r) (e.symm j)*z j)).symm
  have feas : ∃ z, B.mulVec z ≤ d := by
    refine ⟨fun j => x (e.symm j),?_⟩; rintro (r|r) <;> rw [row] <;> simpa [d] using (by first | exact h₁ r | exact h₂ r : A r ⬝ᵥ x ≤ _)
  obtain ⟨y,hy,coef,bound⟩ := (LinearOptimization.farkas_inequality_form_fintype B d (fun j => c (e.symm j)) (c ⬝ᵥ x) feas).mp (by
    intro z hz
    have hh := opt (fun i => z (e i)) (fun r => row z (.inl r) ▸ hz (.inl r)) (fun r => row z (.inr r) ▸ hz (.inr r))
    simpa [dotProduct,← e.sum_comp (fun j => c (e.symm j)*z j)] using hh)
  let wt (p : R → ℝ) (i : S) := ∑ r, p r*A r i
  let p (r : R) := y (.inl r)
  let q (r : R) := y (.inr r)
  have he : c = wt p + wt q := by
    ext i; have hh := congrFun coef (e i)
    change (∑ r, A (Sum.elim id id r) (e.symm (e i)) * y r) = c (e.symm (e i)) at hh
    simpa [wt,p,q,Fintype.sum_sum_type,mul_comm] using hh.symm
  have up (z : S → ℝ) (u g : R → ℝ) (hu : 0 ≤ u) (hg : ∀ r, A r ⬝ᵥ z ≤ g r) : wt u ⬝ᵥ z ≤ u ⬝ᵥ g := by
    calc wt u ⬝ᵥ z = ∑ r, u r * (A r ⬝ᵥ z) := by simp only [wt,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]; rw [Finset.sum_comm]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hu i)
  have hp : 0 ≤ p := fun r => hy (.inl r); have hq : 0 ≤ q := fun r => hy (.inr r)
  have hb : p ⬝ᵥ b₁ + q ⬝ᵥ b₂ ≤ wt p ⬝ᵥ x + wt q ⬝ᵥ x := by
    rw [← add_dotProduct,← he]; simpa only [dotProduct,Fintype.sum_sum_type,p,q,d,Sum.elim_inl,Sum.elim_inr] using bound
  exact ⟨wt p,wt q,he,fun z hz => (up z p b₁ hp hz).trans (by linarith [up x q b₂ hq h₂]),fun z hz => (up z q b₂ hq hz).trans (by linarith [up x p b₁ hp h₁])⟩

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (M₁ M₂ : FinMatroid S) (c : S → ℝ) :
    ∃ (J : Finset S) (c₁ c₂ : S → ℝ), M₁.Indep J ∧ M₂.Indep J ∧ c = c₁ + c₂ ∧
      IsWeightOptimal M₁ c₁ J ∧ IsWeightOptimal M₂ c₂ J := by
  classical
  let A : Finset S ⊕ S → S → ℝ := Sum.elim CombOpt.TJoin.charVec (fun i => Pi.single i (-1))
  let b (M : FinMatroid S) : Finset S ⊕ S → ℝ := Sum.elim (fun T => (rank M T : ℝ)) (fun _ => 0)
  have char (d : S → ℝ) (T : Finset S) : d ⬝ᵥ CombOpt.TJoin.charVec T = ∑ i ∈ T, d i := by simp [dotProduct,CombOpt.TJoin.charVec,mul_ite]
  have rows (x : S → ℝ) (M : FinMatroid S) : (∀ r, A r ⬝ᵥ x ≤ b M r) ↔ x ∈ matroidLP M := by
    constructor
    · intro h; refine ⟨fun T => ?_,fun i => ?_⟩
      · simpa [A,b,dotProduct_comm (CombOpt.TJoin.charVec T) x,char] using h (.inl T)
      · simpa [A,b,single_dotProduct] using h (.inr i)
    · rintro ⟨h,h'⟩ (T|i)
      · simpa [A,b,dotProduct_comm (CombOpt.TJoin.charVec T) x,char] using h T
      · simpa [A,b,single_dotProduct] using h' i
  have point (M : FinMatroid S) (J : Finset S) (hJ : M.Indep J) : CombOpt.TJoin.charVec J ∈ matroidLP M := by
    refine ⟨fun T => ?_,fun e => by simp [CombOpt.TJoin.charVec]; split_ifs <;> norm_num⟩
    have hj : J ∩ T ∈ T.powerset.filter M.Indep := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,(M.indep_subset _ _ Finset.inter_subset_left hJ)⟩
    have hcard : (J ∩ T).card ≤ rank M T := Finset.le_sup (f := Finset.card) hj
    simpa [CombOpt.TJoin.charVec,Finset.sum_ite_mem,Finset.inter_comm] using (show ((J ∩ T).card : ℝ) ≤ rank M T by exact_mod_cast hcard)
  obtain ⟨J,h₁,h₂,hx,opt⟩ := theorem_8_19 M₁ M₂ c
  obtain ⟨u,v,he,hu,hv⟩ := split_objective A (b M₁) (b M₂) (CombOpt.TJoin.charVec J) c ((rows _ _).mpr (point _ _ h₁)) ((rows _ _).mpr (point _ _ h₂)) (fun z h h' => opt z ⟨((rows _ _).mp h).1,((rows _ _).mp h').1,((rows _ _).mp h).2⟩)
  refine ⟨J,u,v,h₁,h₂,he,⟨h₁,fun T hT => ?_⟩,⟨h₂,fun T hT => ?_⟩⟩
  · simpa only [char] using hu _ ((rows _ _).mpr (point _ _ hT))
  · simpa only [char] using hv _ ((rows _ _).mpr (point _ _ hT))
