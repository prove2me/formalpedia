-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.soc_claim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:49:20.971405+00:00
-- url     : https://prove2.me/submissions/1875e611-c521-4228-865c-ca3778e745a8

import Definitions.hex_77.hex_90.Def_IdentityTesting39_ExactRadius_SecondOrderCone
import Theorems.hex_7a.hex_e7.Thm_IdentityTesting39_ExactRadius_eq_2_moment_region
import Theorems.hex_f3.hex_ca.Thm_IdentityTesting39_ExactRadius_eq_3_scaling


open IdentityTesting39.ExactRadius

namespace SOCW

variable {V : Type} [Fintype V]

@[simp] lemma eval_const (c : ℝ) (x : V → ℝ) : (AffineExpr.const c : AffineExpr V).eval x = c := by
  simp [AffineExpr.eval, AffineExpr.const]
@[simp] lemma eval_coord (v : V) (x : V → ℝ) : (AffineExpr.coord v).eval x = x v := by
  classical
  simp [AffineExpr.eval, AffineExpr.coord]
@[simp] lemma eval_add (a b : AffineExpr V) (x : V → ℝ) : (a.add b).eval x = a.eval x + b.eval x := by
  simp [AffineExpr.eval, AffineExpr.add, add_mul, Finset.sum_add_distrib]; ring
@[simp] lemma eval_scale (c : ℝ) (a : AffineExpr V) (x : V → ℝ) : (a.scale c).eval x = c * a.eval x := by
  simp [AffineExpr.eval, AffineExpr.scale, mul_add, Finset.mul_sum, mul_assoc]
@[simp] lemma eval_sub (a b : AffineExpr V) (x : V → ℝ) : (a.sub b).eval x = a.eval x - b.eval x := by
  simp [AffineExpr.sub]; ring
@[simp] lemma eval_sum {I : Type} (s : Finset I) (a : I → AffineExpr V) (x : V → ℝ) :
    (AffineExpr.sum s a).eval x = ∑ i ∈ s, (a i).eval x := by
  simp [AffineExpr.eval, AffineExpr.sum, Finset.sum_mul, Finset.sum_add_distrib]
  exact Finset.sum_comm

lemma holds_nonneg (a : AffineExpr V) (x : V → ℝ) :
    (SOCConstraint.nonnegative a).Holds x ↔ 0 ≤ a.eval x := by
  change Real.sqrt (∑ j : Fin 0, ((Fin.elim0 j : AffineExpr V).eval x)^2) ≤ a.eval x ↔ _
  rw [Fin.sum_univ_zero]; simp

lemma holds_rotated (a b c : AffineExpr V) (x : V → ℝ) :
    (SOCConstraint.rotated a b c).Holds x ↔
      (a.eval x)^2 ≤ b.eval x * c.eval x ∧ 0 ≤ b.eval x ∧ 0 ≤ c.eval x := by
  change Real.sqrt (∑ j : Fin 2, (((![a.scale 2, b.sub c] : Fin 2 → AffineExpr V) j).eval x)^2)
    ≤ (b.add c).eval x ↔ _
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eval_scale, eval_sub,
    eval_add]
  set A := a.eval x; set B := b.eval x; set C := c.eval x
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hBC : A^2 ≤ B*C := by nlinarith
    refine ⟨hBC, ?_, ?_⟩
    · by_contra hB; push_neg at hB; nlinarith [sq_nonneg A]
    · by_contra hC; push_neg at hC; nlinarith [sq_nonneg A]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith⟩
end SOCW

namespace SOCW
open IdentityTesting39.ExactRadius

def ConeBody (q r w e z s₁ s₂ : ℝ) : Prop :=
    z ∈ Set.Icc 0 1 ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧
    q*z ≤ e + q*z ∧ e + q*z ≤ z ∧
    0 ≤ r - e - q*z ∧ r - e - q*z ≤ q*(1-z) ∧
    (e + q*z)^2 ≤ z*s₁ ∧ (r-e-q*z)^2 ≤ (1-z)*s₂ ∧
    s₁+s₂ ≤ w+2*q*r-q^2 ∧ w+2*q*r-q^2 ≤ q*r+e

lemma scalarCone_iff (q r w e : ℝ) : ScalarCone q r w e ↔
    (if q = 0 then e = r ∧ r^2 ≤ w ∧ w ≤ r else ∃ z s₁ s₂ : ℝ, ConeBody q r w e z s₁ s₂) :=
  Iff.rfl

@[simp] lemma eval_slot {ι : Type} [Fintype ι] (i : ι) (j : Fin 8) (x : ConeVariables ι → ℝ) :
    (coneSlot i j).eval x = x (some (i, j)) := by
  simp [coneSlot]

lemma scalar_holds {ι : Type} [Fintype ι] (q : ℝ) (i : ι) (x : ConeVariables ι → ℝ) :
    (∀ C ∈ scalarConstraints q i, C.Holds x) ↔
    (if q = 0 then x (some (i,2)) = x (some (i,0)) ∧ x (some (i,0))^2 ≤ x (some (i,1)) ∧
        x (some (i,1)) ≤ x (some (i,0))
      else ConeBody q (x (some (i,0))) (x (some (i,1))) (x (some (i,2))) (x (some (i,3)))
        (x (some (i,4))) (x (some (i,5)))) := by
  unfold scalarConstraints
  dsimp only
  split_ifs with hq
  · simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq,
      holds_nonneg, holds_rotated, eval_sub, eval_slot, eval_const, mul_one]
    constructor
    · rintro ⟨h1, h2, ⟨h3, -, -⟩, h4⟩
      exact ⟨by linarith, h3, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, ⟨h2, by nlinarith, by norm_num⟩, by linarith⟩
  · simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq,
      holds_nonneg, holds_rotated, eval_sub, eval_slot, eval_const, eval_add, eval_scale, ConeBody,
      Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, -, h7'⟩, ⟨h8, -, h8'⟩, h9, h10⟩
      refine ⟨⟨by linarith, by linarith⟩, h7', h8', by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        ⟨by linarith, h1, h3⟩, ⟨by linarith, by linarith, h4⟩, by linarith, by linarith⟩

end SOCW

open IdentityTesting39.ExactRadius

namespace SOCW

lemma flatMap_len_le {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length ≤ c) : (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith [h a]

lemma flatMap_sum_le {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) (c : ℕ)
    (h : ∀ a, ((f a).map g).sum ≤ c) : ((l.flatMap f).map g).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]; nlinarith [h a]

lemma soc_sizes {ι : Type} [Fintype ι] [DecidableEq ι] (hne : 1 ≤ Fintype.card ι)
    (q : ι → ℝ) (ε n : ℝ) (B : Branch ι) :
    (Fintype.card (ConeVariables ι) : ℝ) ≤ 24 * Fintype.card ι ∧
    ((explicitSOC q ε n B).constraintCount : ℝ) ≤ 24 * Fintype.card ι ∧
    ((explicitSOC q ε n B).coneDimension : ℝ) ≤ 24 * Fintype.card ι := by
  have hk : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hne
  refine ⟨?_, ?_, ?_⟩
  · simp only [ConeVariables, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast; linarith
  · suffices h : (explicitSOC q ε n B).constraintCount ≤ 24 * Fintype.card ι by exact_mod_cast h
    unfold SOCProgram.constraintCount explicitSOC
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    have := flatMap_len_le (Finset.univ : Finset ι).toList (fun i =>
            [SOCConstraint.nonnegative (coneSlot i 0),
                SOCConstraint.rotated ((coneSlot i 0).sub (AffineExpr.const (q i)))
                  ((coneSlot i 0).add (AffineExpr.const (q i))) (coneSlot i 6)] ++
              if i ∈ quadraticCoords B then
                scalarConstraints (q i) i ++
                  [SOCConstraint.rotated (coneSlot i 1) ((AffineExpr.const (q i ^ 2)).add (coneSlot i 1))
                      (coneSlot i 7)]
              else []) 13 (fun i => by
        split_ifs
        · unfold scalarConstraints; dsimp only; split_ifs <;> simp
        · simp)
    rw [Finset.length_toList, Finset.card_univ] at this
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, SOCConstraint.nonnegative] at this ⊢
    omega
  · suffices h : (explicitSOC q ε n B).coneDimension ≤ 24 * Fintype.card ι by exact_mod_cast h
    unfold SOCProgram.coneDimension explicitSOC
    dsimp only
    have := flatMap_sum_le (Finset.univ : Finset ι).toList (fun i =>
            [SOCConstraint.nonnegative (coneSlot i 0),
                SOCConstraint.rotated ((coneSlot i 0).sub (AffineExpr.const (q i)))
                  ((coneSlot i 0).add (AffineExpr.const (q i))) (coneSlot i 6)] ++
              if i ∈ quadraticCoords B then
                scalarConstraints (q i) i ++
                  [SOCConstraint.rotated (coneSlot i 1) ((AffineExpr.const (q i ^ 2)).add (coneSlot i 1))
                      (coneSlot i 7)]
              else []) (fun C => C.dimension + 1) 21 (fun i => by
        split_ifs
        · unfold scalarConstraints; dsimp only
          split_ifs <;> simp [SOCConstraint.nonnegative, SOCConstraint.rotated]
        · simp [SOCConstraint.nonnegative, SOCConstraint.rotated])
    rw [Finset.length_toList, Finset.card_univ] at this
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, SOCConstraint.nonnegative] at this ⊢
    omega

end SOCW

open IdentityTesting39.ExactRadius

namespace SOCW

noncomputable def radiusVal {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (B : Branch ι)
    (x : ConeVariables ι → ℝ) : ℝ :=
  match B with
  | .excess _ => ∑ i ∈ quadraticCoords B, x (some (i,2))
  | _ => ∑ i ∈ quadraticCoords B, (x (some (i,2)) - x (some (i,0)) + q i)

lemma radius_eval {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (B : Branch ι)
    (x : ConeVariables ι → ℝ) :
    (match B with
      | .excess _ => AffineExpr.sum (quadraticCoords B) fun i => coneSlot i 2
      | _ => AffineExpr.sum (quadraticCoords B) fun i =>
          ((coneSlot i 2).sub (coneSlot i 0)).add (AffineExpr.const (q i))).eval x
      = radiusVal q B x := by
  cases B <;> simp [radiusVal]

def FeasFacts {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (x : ConeVariables ι → ℝ) : Prop :=
  (∑ i, x (some (i,0)) = 1) ∧
  (∀ i, 0 ≤ x (some (i,0)) ∧ (x (some (i,0)) - q i)^2 ≤ (x (some (i,0)) + q i) * x (some (i,6)) ∧
      0 ≤ x (some (i,0)) + q i ∧ 0 ≤ x (some (i,6))) ∧
  (∀ i ∈ quadraticCoords B, (∀ C ∈ scalarConstraints (q i) i, C.Holds x) ∧
      x (some (i,1))^2 ≤ (q i^2 + x (some (i,1))) * x (some (i,7)) ∧
      0 ≤ q i^2 + x (some (i,1)) ∧ 0 ≤ x (some (i,7))) ∧
  ε ≤ radiusVal q B x ∧ n * ∑ i, x (some (i,6)) ≤ x none ∧
  n^2 * ∑ i ∈ quadraticCoords B, x (some (i,7)) ≤ x none

lemma feasible_iff {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (x : ConeVariables ι → ℝ) :
    (explicitSOC q ε n B).Feasible x ↔ FeasFacts q ε n B x := by
  unfold SOCProgram.Feasible explicitSOC FeasFacts
  dsimp only
  simp only [List.mem_singleton, forall_eq, eval_sub, eval_sum, eval_slot, eval_const,
    List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨heq, hc⟩
    refine ⟨by linarith, fun i => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    · have h1 := hc _ (Or.inl ⟨i, Or.inl (Or.inl rfl)⟩)
      have h2 := hc _ (Or.inl ⟨i, Or.inl (Or.inr rfl)⟩)
      rw [holds_nonneg] at h1; rw [holds_rotated] at h2
      simp only [eval_slot, eval_sub, eval_add, eval_const] at h1 h2
      exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
    · refine ⟨fun C hC => hc C (Or.inl ⟨i, Or.inr (by simp [hi, hC])⟩), ?_⟩
      have h2 := hc (SOCConstraint.rotated (coneSlot i 1)
        ((AffineExpr.const (q i ^ 2)).add (coneSlot i 1)) (coneSlot i 7))
        (Or.inl ⟨i, Or.inr (by simp [hi])⟩)
      rw [holds_rotated] at h2
      simp only [eval_slot, eval_add, eval_const] at h2
      exact h2
    · have h := hc _ (Or.inr (Or.inl rfl))
      rw [holds_nonneg] at h
      clear hc heq
      cases B <;> simp [radiusVal] at h ⊢ <;> linarith
    · have h := hc _ (Or.inr (Or.inr (Or.inl rfl)))
      rw [holds_nonneg] at h; simp only [eval_sub, eval_coord, eval_scale, eval_sum, eval_slot] at h
      linarith
    · have h := hc _ (Or.inr (Or.inr (Or.inr rfl)))
      rw [holds_nonneg] at h; simp only [eval_sub, eval_coord, eval_scale, eval_sum, eval_slot] at h
      linarith
  · rintro ⟨hm, hi1, hi2, hr, hu1, hu2⟩
    refine ⟨by linarith, ?_⟩
    rintro C (⟨i, (rfl | rfl) | hC⟩ | rfl | rfl | rfl)
    · rw [holds_nonneg]; simp only [eval_slot]; exact (hi1 i).1
    · rw [holds_rotated]; simp only [eval_slot, eval_sub, eval_add, eval_const]
      exact (hi1 i).2
    · split_ifs at hC with hI
      · rcases List.mem_append.1 hC with hC | hC
        · exact (hi2 i hI).1 C hC
        · rw [List.mem_singleton] at hC; subst hC
          rw [holds_rotated]; simp only [eval_slot, eval_add, eval_const]
          exact (hi2 i hI).2
      · simp at hC
    · rw [holds_nonneg]
      clear hi1 hi2 hu1 hu2
      cases B <;> simp [radiusVal] at hr ⊢ <;> linarith
    · rw [holds_nonneg]; simp only [eval_sub, eval_coord, eval_scale, eval_sum, eval_slot]
      linarith
    · rw [holds_nonneg]; simp only [eval_sub, eval_coord, eval_scale, eval_sum, eval_slot]
      linarith

end SOCW


open IdentityTesting39.ExactRadius MeasureTheory

namespace SOCW

lemma T_le (q r t : ℝ) (h : (r-q)^2 ≤ (r+q)*t) (h1 : 0 ≤ r+q) (h2 : 0 ≤ t) :
    triangularCost q r ≤ t := by
  unfold triangularCost
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact h2
  · rw [div_le_iff₀ h0]; linarith

lemma Phi_le (q w f : ℝ) (h : w^2 ≤ (q^2+w)*f) (h1 : 0 ≤ q^2+w) (h2 : 0 ≤ f) :
    collisionCost q w ≤ f := by
  unfold collisionCost
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact h2
  · rw [div_le_iff₀ h0]; linarith

lemma T_spec (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (r-q)^2 ≤ (r+q) * triangularCost q r ∧ 0 ≤ triangularCost q r := by
  unfold triangularCost
  refine ⟨?_, div_nonneg (sq_nonneg _) (by linarith)⟩
  rcases (show 0 ≤ r + q by linarith).eq_or_lt with h0 | h0
  · have : r = 0 := by linarith
    have : q = 0 := by linarith
    subst_vars; simp
  · rw [mul_div_cancel₀ _ h0.ne']

lemma Phi_spec (q w : ℝ) (hw : 0 ≤ w) :
    w^2 ≤ (q^2+w) * collisionCost q w ∧ 0 ≤ collisionCost q w := by
  unfold collisionCost
  refine ⟨?_, div_nonneg (sq_nonneg _) (by positivity)⟩
  rcases (show 0 ≤ q^2 + w by positivity).eq_or_lt with h0 | h0
  · have : w = 0 := by nlinarith [sq_nonneg q]
    subst_vars; simp
  · rw [mul_div_cancel₀ _ h0.ne']

lemma meanCost_nonneg {ι : Type} [Fintype ι] (q : ι → ℝ) (x : MomentFamily ι)
    (hq : ∀ i, 0 ≤ q i) (hx : ∀ i, 0 ≤ x i 0) : 0 ≤ meanCost q x :=
  Finset.sum_nonneg fun i _ => (T_spec (q i) (x i 0) (hq i) (hx i)).2

lemma pv_le {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (hq : ∀ i, 0 ≤ q i) (hn : 0 < n) (y : MomentFamily ι) (hy : y ∈ feasibleMoments q ε B) :
    programValue q ε n B ≤ objective q B n y := by
  unfold programValue
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hy)
  rintro v ⟨y', hy', rfl⟩
  exact le_trans (mul_nonneg hn.le (meanCost_nonneg q y' hq hy'.2.1)) (le_max_left _ _)

lemma wnonneg (q r w e d : ℝ) (h : ScalarMoments q r w e d) : 0 ≤ w := by
  obtain ⟨μ, -, -, -, hw, -⟩ := h
  rw [hw]; exact integral_nonneg fun u => sq_nonneg _

lemma lower {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hn : 0 < n) (x : ConeVariables ι → ℝ)
    (hx : FeasFacts q ε n B x) : programValue q ε n B ≤ x none := by
  classical
  obtain ⟨hm, hi1, hi2, hr, hu1, hu2⟩ := hx
  set I := quadraticCoords B with hI
  let y : MomentFamily ι := fun i => ![x (some (i,0)), if i ∈ I then x (some (i,1)) else 0,
    if i ∈ I then x (some (i,2)) else 0,
    if i ∈ I then x (some (i,2)) - x (some (i,0)) + q i else 0]
  have y0 : ∀ i, y i 0 = x (some (i,0)) := fun i => rfl
  have yI : ∀ i ∈ I, y i 1 = x (some (i,1)) ∧ y i 2 = x (some (i,2)) ∧
      y i 3 = x (some (i,2)) - x (some (i,0)) + q i := fun i hi => by
    simp [y, hi]
  have yN : ∀ i ∉ I, y i 1 = 0 ∧ y i 2 = 0 ∧ y i 3 = 0 := fun i hi => by
    simp [y, hi]
  have hy : y ∈ feasibleMoments q ε B := by
    refine ⟨fun i hi => ?_, fun i => (hi1 i).1, hm, fun i hi => yN i hi, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := yI i hi
      rw [y0, h1, h2, h3]
      have hc := (hi2 i hi).1
      rw [scalar_holds] at hc
      have hcone : ScalarCone (q i) (x (some (i,0))) (x (some (i,1))) (x (some (i,2))) := by
        rw [scalarCone_iff]
        split_ifs at hc ⊢ with h0
        · exact hc
        · exact ⟨_, _, _, hc⟩
      have := ((eq_2_moment_region (q i) _ _ _ ⟨(hq i).1, (hq i).2⟩).2.1).2 hcone
      convert this using 1; ring
    · have hs1 : ∑ i ∈ I, y i 2 = ∑ i ∈ I, x (some (i,2)) :=
        Finset.sum_congr rfl fun i hi => (yI i hi).2.1
      have hs2 : ∑ i ∈ I, y i 3 = ∑ i ∈ I, (x (some (i,2)) - x (some (i,0)) + q i) :=
        Finset.sum_congr rfl fun i hi => (yI i hi).2.2
      clear_value y
      cases B <;> simp only [radiusVal] at hr <;> dsimp only <;>
        first | (rw [hs2]; exact hr) | (rw [hs1]; exact hr)
  refine le_trans (pv_le q ε n B (fun i => (hq i).1) hn y hy) ?_
  unfold objective meanCost quadraticCost
  refine max_le ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn.le) hu1
    rw [y0]; exact T_le _ _ _ (hi1 i).2.1 (hi1 i).2.2.1 (hi1 i).2.2.2
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)) hu2
    rw [(yI i hi).1]; exact Phi_le _ _ _ (hi2 i hi).2.1 (hi2 i hi).2.2.1 (hi2 i hi).2.2.2

end SOCW


open IdentityTesting39.ExactRadius MeasureTheory

namespace SOCW

lemma attain {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hn : 0 < n) (y : MomentFamily ι)
    (hy : y ∈ feasibleMoments q ε B) (hobj : objective q B n y = programValue q ε n B) :
    ∃ x : ConeVariables ι → ℝ, FeasFacts q ε n B x ∧ x none = programValue q ε n B := by
  classical
  set I := quadraticCoords B with hI
  obtain ⟨hmom, hy0, hsum, hout, hrad⟩ := hy
  have hd : ∀ i ∈ I, y i 3 = q i - y i 0 + y i 2 := fun i hi =>
    (eq_2_moment_region (q i) (y i 0) (y i 1) (y i 2) ⟨(hq i).1, (hq i).2⟩).2.2.1 _ (hmom i hi)
  have hcone : ∀ i ∈ I, ScalarCone (q i) (y i 0) (y i 1) (y i 2) := fun i hi => by
    have h := hmom i hi
    rw [hd i hi] at h
    exact ((eq_2_moment_region (q i) _ _ _ ⟨(hq i).1, (hq i).2⟩).2.1).1 h
  have hw0 : ∀ i ∈ I, 0 ≤ y i 1 := fun i hi => wnonneg _ _ _ _ _ (hmom i hi)
  have hex : ∀ i, ∃ t : ℝ × ℝ × ℝ, i ∈ I → q i ≠ 0 →
      ConeBody (q i) (y i 0) (y i 1) (y i 2) t.1 t.2.1 t.2.2 := by
    intro i
    by_cases hi : i ∈ I
    · by_cases h0 : q i = 0
      · exact ⟨(0,0,0), fun _ h => absurd h0 h⟩
      · have h := hcone i hi
        rw [scalarCone_iff, if_neg h0] at h
        obtain ⟨z, s₁, s₂, hb⟩ := h
        exact ⟨(z, s₁, s₂), fun _ _ => hb⟩
    · exact ⟨(0,0,0), fun h => absurd h hi⟩
  choose t ht using hex
  let x : ConeVariables ι → ℝ := fun v => Option.elim v (programValue q ε n B)
    (fun p => (![y p.1 0, y p.1 1, y p.1 2, (t p.1).1, (t p.1).2.1, (t p.1).2.2,
      triangularCost (q p.1) (y p.1 0), collisionCost (q p.1) (y p.1 1)] : Fin 8 → ℝ) p.2)
  have x0 : ∀ i, x (some (i,0)) = y i 0 := fun i => rfl
  have x1 : ∀ i, x (some (i,1)) = y i 1 := fun i => rfl
  have x2 : ∀ i, x (some (i,2)) = y i 2 := fun i => rfl
  have x3 : ∀ i, x (some (i,3)) = (t i).1 := fun i => rfl
  have x4 : ∀ i, x (some (i,4)) = (t i).2.1 := fun i => rfl
  have x5 : ∀ i, x (some (i,5)) = (t i).2.2 := fun i => rfl
  have x6 : ∀ i, x (some (i,6)) = triangularCost (q i) (y i 0) := fun i => rfl
  have x7 : ∀ i, x (some (i,7)) = collisionCost (q i) (y i 1) := fun i => rfl
  have xn : x none = programValue q ε n B := rfl
  refine ⟨x, ⟨?_, fun i => ?_, fun i hi => ?_, ?_, ?_, ?_⟩, xn⟩
  · simp only [x0]; exact hsum
  · rw [x0, x6]
    have := T_spec (q i) (y i 0) (hq i).1 (hy0 i)
    exact ⟨hy0 i, this.1, by linarith [(hq i).1, hy0 i], this.2⟩
  · refine ⟨?_, ?_⟩
    · rw [scalar_holds, x0, x1, x2, x3, x4, x5]
      split_ifs with h0
      · have h := hcone i hi
        rw [scalarCone_iff, if_pos h0] at h
        exact h
      · exact ht i hi h0
    · rw [x1, x7]
      have := Phi_spec (q i) (y i 1) (hw0 i hi)
      exact ⟨this.1, by nlinarith [hw0 i hi, sq_nonneg (q i)], this.2⟩
  · have hs1 : ∑ i ∈ I, x (some (i,2)) = ∑ i ∈ I, y i 2 := by simp only [x2]
    have hs2 : ∑ i ∈ I, (x (some (i,2)) - x (some (i,0)) + q i) = ∑ i ∈ I, y i 3 :=
      Finset.sum_congr rfl fun i hi => by rw [x0, x2, hd i hi]; ring
    clear_value x
    cases B <;> simp only [radiusVal] <;> dsimp only at hrad <;>
      first | (rw [hs2]; exact hrad) | (rw [hs1]; exact hrad)
  · rw [xn, ← hobj]; unfold objective meanCost
    simp only [x6]; exact le_max_left _ _
  · rw [xn, ← hobj]; unfold objective quadraticCost
    simp only [x7]; exact le_max_right _ _

lemma regime_of_app {ι : Type} (q : ι → ℝ) (ε : ℝ) (i₀ : ι) (B : Branch ι)
    (hL : Largest q i₀) (hB : Applicable q ε i₀ B) : InRegime q B := by
  cases B with
  | all => exact fun i => lt_of_le_of_lt (hL i) hB
  | excess h => obtain ⟨rfl, h1, h2⟩ := hB; exact ⟨hL, h1, h2⟩
  | deficit h => obtain ⟨rfl, h1, h2, -⟩ := hB; exact ⟨hL, h1, h2⟩

end SOCW


open IdentityTesting39.ExactRadius MeasureTheory

namespace SOCW

lemma det_moments (q p : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ScalarMoments q p ((p - q)^2) (max (p - q) 0) (max (q - p) 0) := by
  have hmem : ![p, (p-q)^2, max (p-q) 0] ∈ convexHull ℝ (momentCurve q '' Set.Icc (0 : ℝ) 1) :=
    subset_convexHull ℝ _ ⟨p, hp, rfl⟩
  have := ((eq_2_moment_region q p ((p-q)^2) (max (p-q) 0) hq).1).2 hmem
  have e : q - p + max (p - q) 0 = max (q - p) 0 := by
    rcases le_total p q with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rwa [e] at this

lemma pv_bounds {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ProbabilityVector p) (i : ι) :
    0 ≤ p i ∧ p i ≤ 1 := by
  refine ⟨hp.1 i, ?_⟩
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

lemma det_mem {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → ℝ) (ε : ℝ) (B : Branch ι)
    (hq : ProbabilityVector q) (hp : ProbabilityVector p)
    (hrad : match B with
      | .excess _ => ε ≤ ∑ i ∈ quadraticCoords B, max (p i - q i) 0
      | _ => ε ≤ ∑ i ∈ quadraticCoords B, max (q i - p i) 0) :
    deterministicTuple q p B ∈ feasibleMoments q ε B := by
  classical
  have v : ∀ i, deterministicTuple q p B i = ![p i,
      if i ∈ quadraticCoords B then (p i-q i)^2 else 0,
      if i ∈ quadraticCoords B then max (p i-q i) 0 else 0,
      if i ∈ quadraticCoords B then max (q i-p i) 0 else 0] := by
    intro i; unfold deterministicTuple; congr 1 <;> simp
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [v]; simp only [hi, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact det_moments _ _ ⟨(pv_bounds q hq i).1, (pv_bounds q hq i).2⟩
      ⟨(pv_bounds p hp i).1, (pv_bounds p hp i).2⟩
  · rw [v]; exact hp.1 i
  · simp only [v, Matrix.cons_val_zero]; exact hp.2
  · rw [v]; simp [hi]
  · have h2 : ∑ i ∈ quadraticCoords B, deterministicTuple q p B i 2 =
        ∑ i ∈ quadraticCoords B, max (p i - q i) 0 :=
      Finset.sum_congr rfl fun i hi => by rw [v]; simp [hi]
    have h3 : ∑ i ∈ quadraticCoords B, deterministicTuple q p B i 3 =
        ∑ i ∈ quadraticCoords B, max (q i - p i) 0 :=
      Finset.sum_congr rfl fun i hi => by rw [v]; simp [hi]
    cases B <;> dsimp only at hrad ⊢ <;> first | (rw [h3]; exact hrad) | (rw [h2]; exact hrad)

lemma tv_eq {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ProbabilityVector p)
    (hq : ProbabilityVector q) :
    FoundationsRL.GeneralDM.totalVariationDiscrete p q = ∑ i, max (q i - p i) 0 := by
  unfold FoundationsRL.GeneralDM.totalVariationDiscrete
  have : ∀ i, |p i - q i| = 2 * max (q i - p i) 0 + (p i - q i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

lemma vertex_pv {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    ProbabilityVector (fun i : ι => if i = j then (1:ℝ) else 0) := by
  refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

lemma nonempty_of_app {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (B : Branch ι) (hq : ProbabilityVector q) (hε : StrictRadius q ε) (hL : Largest q i₀)
    (hB : Applicable q ε i₀ B) : (feasibleMoments q ε B).Nonempty := by
  classical
  obtain ⟨-, p, hp, htv⟩ := hε
  cases B with
  | all =>
    refine ⟨_, det_mem q p ε .all hq hp ?_⟩
    dsimp only
    rw [tv_eq p q hp hq] at htv
    simpa [quadraticCoords] using htv.le
  | excess h =>
    obtain ⟨rfl, -, h2⟩ := hB
    -- a tail label exists
    have hne : (Finset.univ.erase h).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have := hq.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), hc, Finset.sum_empty] at this
      linarith
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ q hne
    have hjall : ∀ i, q j ≤ q i := by
      intro i
      by_cases hi : i = h
      · rw [hi]; exact hL j
      · exact hjmin i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    -- TV(p,q) ≤ 1 - q j
    have htv2 : FoundationsRL.GeneralDM.totalVariationDiscrete p q ≤ 1 - q j := by
      have e : FoundationsRL.GeneralDM.totalVariationDiscrete p q = ∑ i, max (p i - q i) 0 := by
        rw [tv_eq p q hp hq]
        have : ∀ i, max (q i - p i) 0 = max (p i - q i) 0 - (p i - q i) := by
          intro i
          rcases le_total (p i) (q i) with h' | h'
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        simp only [this, Finset.sum_sub_distrib, hp.2, hq.2]; ring
      rw [e]
      by_cases hex : ∃ i₁, q i₁ < p i₁
      · obtain ⟨i₁, hi₁⟩ := hex
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), max_eq_left (by linarith)]
        have : ∑ i ∈ Finset.univ.erase i₁, max (p i - q i) 0 ≤ ∑ i ∈ Finset.univ.erase i₁, p i :=
          Finset.sum_le_sum fun i _ => max_le (by linarith [hq.1 i]) (hp.1 i)
        have hs := hp.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hs
        linarith [hjall i₁]
      · push_neg at hex
        rw [Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hex i])]
        linarith [(pv_bounds q hq j).2]
    refine ⟨_, det_mem q (fun i => if i = j then 1 else 0) ε (.excess h) hq (vertex_pv j) ?_⟩
    dsimp only
    have hjI : j ∈ quadraticCoords (Branch.excess h) := hj
    refine le_trans (le_trans htv.le htv2) (le_trans ?_ (Finset.single_le_sum
      (f := fun i => max ((if i = j then (1:ℝ) else 0) - q i) 0)
      (fun i _ => le_max_right _ _) hjI))
    simp
  | deficit h =>
    obtain ⟨rfl, -, -, h3⟩ := hB
    refine ⟨_, det_mem q (fun i => if i = h then 1 else 0) ε (.deficit h) hq (vertex_pv h) ?_⟩
    dsimp only
    have : ∑ i ∈ quadraticCoords (Branch.deficit h), max (q i - if i = h then 1 else 0) 0 =
        ∑ i ∈ Finset.univ.erase h, q i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≠ h := (Finset.mem_erase.1 hi).1
      rw [if_neg this, sub_zero, max_eq_left (hq.1 i)]
    rw [this]
    have hs := hq.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hs
    linarith

end SOCW

theorem solution :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      ∀ n : ℝ, 0 < n → ∀ B : Branch ι, Applicable q ε i₀ B → SOCClaim K q ε n B := by
  refine ⟨24, by norm_num, ?_⟩
  intro ι _ _ q ε i₀ hq hε hL n hn B hB
  have hqb : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := SOCW.pv_bounds q hq
  have hcard : 1 ≤ Fintype.card ι := by
    have : Nonempty ι := ⟨i₀⟩
    exact Fintype.card_pos
  obtain ⟨h1, h2, h3⟩ := SOCW.soc_sizes hcard q ε n B
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have hreg := SOCW.regime_of_app q ε i₀ B hL hB
    have hne := SOCW.nonempty_of_app q ε i₀ B hq hε hL hB
    obtain ⟨y, hy, hobj⟩ := ((eq_3_scaling.2.1 ι q ε B hq hε hreg hne).2.2.2 n hn).1
    obtain ⟨x, hx, hxn⟩ := SOCW.attain q ε n B hqb hn y hy hobj
    refine ⟨x, (SOCW.feasible_iff q ε n B x).2 hx, ?_⟩
    have : (explicitSOC q ε n B).objective = AffineExpr.coord none := by
      unfold explicitSOC; rfl
    rw [this, SOCW.eval_coord, hxn]
  · intro x hx
    have : (explicitSOC q ε n B).objective = AffineExpr.coord none := by
      unfold explicitSOC; rfl
    rw [this, SOCW.eval_coord]
    exact SOCW.lower q ε n B hqb hn x ((SOCW.feasible_iff q ε n B x).1 hx)
