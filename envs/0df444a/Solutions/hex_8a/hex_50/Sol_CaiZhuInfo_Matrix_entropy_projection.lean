-- Prove2me | solution 1 for CaiZhuInfo.Matrix.entropy_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:54.351707+00:00
-- url     : https://prove2.me/submissions/eed8a5cc-871f-4140-bf43-efba21b3c59c

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open scoped Classical
open CaiZhuInfo.Matrix

namespace CZ_PROJ

theorem mass_nonneg {α : Type} (p : PMF α) (a : α) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem mass_map_eq {α β : Type} [Fintype α] (p : PMF α) (f : α → β) (b : β) :
    mass (p.map f) b = ∑ a, if f a = b then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
    split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · simp [h]
  · have h' : ¬ b = f a := fun e => h e.symm
    simp [h, h']

theorem sum_mass {α : Type} [Fintype α] (p : PMF α) : ∑ a, mass p a = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
  simp

theorem entropy_map_inj {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (hf : Function.Injective f) : finiteEntropy (p.map f) = finiteEntropy p := by
  unfold finiteEntropy FuchsVdGraaf.entropy
  congr 1
  symm
  apply Fintype.sum_of_injective f hf
  · intro b hb
    have : mass (p.map f) b = 0 := by
      rw [mass_map_eq]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : f a ≠ b := fun e => hb ⟨a, e⟩
      simp [this]
    simp [this]
  · intro a
    have : mass (p.map f) (f a) = mass p a := by
      rw [mass_map_eq]
      have : ∀ a', (f a' = f a) ↔ a' = a := fun a' => hf.eq_iff
      simp only [this]
      simp
    rw [this]

theorem entropy_map_comp_inj {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : PMF α)
    (f : α → β) (φ : β → γ) (hφ : Function.Injective φ) :
    finiteEntropy (p.map (φ ∘ f)) = finiteEntropy (p.map f) := by
  rw [← PMF.map_comp]; exact entropy_map_inj _ _ hφ

theorem entropy_eq_log {α : Type} [Fintype α] (v : α → ℝ) :
    FuchsVdGraaf.entropy v = -(∑ a, v a * Real.log (v a)) / Real.log 2 := by
  unfold FuchsVdGraaf.entropy
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.logb]; ring

/-- pointwise Gibbs-type bound -/
theorem key_pt (r rA rAB rAC : ℝ) (hr : 0 ≤ r) (hA : r ≤ rA) (hAB : r ≤ rAB) (hAC : r ≤ rAC) :
    r - rAB * rAC / rA ≤ r * (Real.log r + Real.log rA - Real.log rAB - Real.log rAC) := by
  rcases hr.lt_or_eq with hpos | h0
  · have h1 : 0 < rA := lt_of_lt_of_le hpos hA
    have h2 : 0 < rAB := lt_of_lt_of_le hpos hAB
    have h3 : 0 < rAC := lt_of_lt_of_le hpos hAC
    have hx : 0 < r * rA / (rAB * rAC) := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos hx
    have heq : Real.log (r * rA / (rAB * rAC)) =
        Real.log r + Real.log rA - Real.log rAB - Real.log rAC := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hpos.ne' h1.ne',
        Real.log_mul h2.ne' h3.ne']; ring
    rw [heq] at hl
    have : r * (1 - (r * rA / (rAB * rAC))⁻¹) = r - rAB * rAC / rA := by
      field_simp
    nlinarith
  · subst h0
    have : 0 ≤ rAB * rAC / rA := by
      apply div_nonneg (mul_nonneg hAB hAC) hA
    simp; linarith

theorem submod_real {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (r : A → B → C → ℝ) (hr : ∀ a b c, 0 ≤ r a b c) (hs : ∑ a, ∑ b, ∑ c, r a b c = 1) :
    (∑ a, ∑ b, (∑ c, r a b c) * Real.log (∑ c, r a b c)) +
      (∑ a, ∑ c, (∑ b, r a b c) * Real.log (∑ b, r a b c)) ≤
    (∑ a, ∑ b, ∑ c, r a b c * Real.log (r a b c)) +
      (∑ a, (∑ b, ∑ c, r a b c) * Real.log (∑ b, ∑ c, r a b c)) := by
  set rA : A → ℝ := fun a => ∑ b, ∑ c, r a b c with hrA
  set rAB : A → B → ℝ := fun a b => ∑ c, r a b c with hrAB
  set rAC : A → C → ℝ := fun a c => ∑ b, r a b c with hrAC
  have e1 : (∑ a, ∑ b, rAB a b * Real.log (rAB a b)) =
      ∑ a, ∑ b, ∑ c, r a b c * Real.log (rAB a b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hrAB, Finset.sum_mul]
  have e2 : (∑ a, ∑ c, rAC a c * Real.log (rAC a c)) =
      ∑ a, ∑ b, ∑ c, r a b c * Real.log (rAC a c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hrAC, Finset.sum_mul]
  have e3 : (∑ a, rA a * Real.log (rA a)) =
      ∑ a, ∑ b, ∑ c, r a b c * Real.log (rA a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hrA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hAB_le : ∀ a b c, r a b c ≤ rAB a b := fun a b c =>
    Finset.single_le_sum (f := fun c => r a b c) (fun c _ => hr a b c) (Finset.mem_univ c)
  have hAC_le : ∀ a b c, r a b c ≤ rAC a c := fun a b c =>
    Finset.single_le_sum (f := fun b => r a b c) (fun b _ => hr a b c) (Finset.mem_univ b)
  have hA_le : ∀ a b c, r a b c ≤ rA a := fun a b c =>
    (hAB_le a b c).trans (Finset.single_le_sum (f := fun b => rAB a b)
      (fun b _ => Finset.sum_nonneg fun c _ => hr a b c) (Finset.mem_univ b))
  have hpt : ∀ a b c, r a b c - rAB a b * rAC a c / rA a ≤
      r a b c * (Real.log (r a b c) + Real.log (rA a) - Real.log (rAB a b) -
        Real.log (rAC a c)) := fun a b c =>
    key_pt _ _ _ _ (hr a b c) (hA_le a b c) (hAB_le a b c) (hAC_le a b c)
  have hsum2 : ∑ a, ∑ b, ∑ c, rAB a b * rAC a c / rA a = 1 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ b, ∑ c, rAB a b * rAC a c / rA a = (∑ b, rAB a b) * (∑ c, rAC a c) / rA a := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    rw [this]
    have h1 : ∑ b, rAB a b = rA a := rfl
    have h2 : ∑ c, rAC a c = rA a := by rw [hrA, hrAC]; exact Finset.sum_comm
    rw [h1, h2]
    by_cases h : rA a = 0
    · rw [h]; simp
    · field_simp
  have tot : (1 : ℝ) - 1 ≤ ∑ a, ∑ b, ∑ c, r a b c * (Real.log (r a b c) + Real.log (rA a) -
      Real.log (rAB a b) - Real.log (rAC a c)) := by
    calc (1 : ℝ) - 1 = (∑ a, rA a) - ∑ a, ∑ b, ∑ c, rAB a b * rAC a c / rA a := by
          rw [hs, hsum2]
      _ = ∑ a, ∑ b, ∑ c, (r a b c - rAB a b * rAC a c / rA a) := by
          simp only [Finset.sum_sub_distrib, hrA]
      _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => hpt a b c
  have expand : ∑ a, ∑ b, ∑ c, r a b c * (Real.log (r a b c) + Real.log (rA a) -
      Real.log (rAB a b) - Real.log (rAC a c)) =
      (∑ a, ∑ b, ∑ c, r a b c * Real.log (r a b c)) +
      (∑ a, ∑ b, ∑ c, r a b c * Real.log (rA a)) -
      (∑ a, ∑ b, ∑ c, r a b c * Real.log (rAB a b)) -
      (∑ a, ∑ b, ∑ c, r a b c * Real.log (rAC a c)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∑ a, ∑ b, rAB a b * Real.log (rAB a b)) + (∑ a, ∑ c, rAC a c * Real.log (rAC a c)) ≤
    (∑ a, ∑ b, ∑ c, r a b c * Real.log (r a b c)) + (∑ a, rA a * Real.log (rA a))
  rw [e1, e2, e3]
  linarith


theorem entropy_submod {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (P : PMF (A × B × C)) :
    finiteEntropy P + finiteEntropy (P.map Prod.fst) ≤
      finiteEntropy (P.map fun w => (w.1, w.2.1)) + finiteEntropy (P.map fun w => (w.1, w.2.2)) := by
  set r : A → B → C → ℝ := fun a b c => mass P (a, b, c) with hr
  have m1 : ∀ a, mass (P.map Prod.fst) a = ∑ b, ∑ c, r a b c := by
    intro a
    rw [mass_map_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Fintype.sum_prod_type, hr]
  have m2 : ∀ a b, mass (P.map fun w => (w.1, w.2.1)) (a, b) = ∑ c, r a b c := by
    intro a b
    rw [mass_map_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    rw [Finset.sum_eq_single b (fun b' _ h => by simp [h]) (by simp)]
    simp [hr]
  have m3 : ∀ a c, mass (P.map fun w => (w.1, w.2.2)) (a, c) = ∑ b, r a b c := by
    intro a c
    rw [mass_map_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [hr]
  have hP : finiteEntropy P = -(∑ a, ∑ b, ∑ c, r a b c * Real.log (r a b c)) / Real.log 2 := by
    unfold finiteEntropy; rw [entropy_eq_log, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rfl
  have hA : finiteEntropy (P.map Prod.fst) =
      -(∑ a, (∑ b, ∑ c, r a b c) * Real.log (∑ b, ∑ c, r a b c)) / Real.log 2 := by
    unfold finiteEntropy; rw [entropy_eq_log]; simp only [m1]
  have hAB : finiteEntropy (P.map fun w => (w.1, w.2.1)) =
      -(∑ a, ∑ b, (∑ c, r a b c) * Real.log (∑ c, r a b c)) / Real.log 2 := by
    unfold finiteEntropy; rw [entropy_eq_log, Fintype.sum_prod_type]; simp only [m2]
  have hAC : finiteEntropy (P.map fun w => (w.1, w.2.2)) =
      -(∑ a, ∑ c, (∑ b, r a b c) * Real.log (∑ b, r a b c)) / Real.log 2 := by
    unfold finiteEntropy; rw [entropy_eq_log, Fintype.sum_prod_type]; simp only [m3]
  have hs : ∑ a, ∑ b, ∑ c, r a b c = 1 := by
    have := sum_mass P
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_prod_type] at this
    exact this
  have key := submod_real r (fun a b c => mass_nonneg P _) hs
  rw [hP, hA, hAB, hAC]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hl]
  linarith

variable {F : Type} [Field F] [Fintype F]

def topRows (k t : ℕ) (g : Mat F t t) : Mat F k t :=
  fun i j => if h : (i : ℕ) < t then g ⟨i, h⟩ j else 0

def rowv (k t : ℕ) (g : Mat F t t) : Fin t → F :=
  fun j => if h : k < t then g ⟨k, h⟩ j else 0

def snocM {k t : ℕ} (M : Mat F k t) (v : Fin t → F) : Mat F (k + 1) t :=
  Fin.snoc (α := fun _ => Fin t → F) M v

@[simp] theorem snocM_last {k t : ℕ} (M : Mat F k t) (v : Fin t → F) :
    snocM M v (Fin.last k) = v := by
  unfold snocM; exact Fin.snoc_last (α := fun _ => Fin t → F) _ _

@[simp] theorem snocM_castSucc {k t : ℕ} (M : Mat F k t) (v : Fin t → F) (i : Fin k) :
    snocM M v i.castSucc = M i := by
  unfold snocM; exact Fin.snoc_castSucc (α := fun _ => Fin t → F) _ _ _

theorem snocM_injective {k t : ℕ} :
    Function.Injective (fun w : Mat F k t × (Fin t → F) => snocM w.1 w.2) := by
  intro a b h
  have h2 := Fin.snoc_injective2 (α := fun _ => Fin t → F) (show _ = _ from h)
  exact Prod.ext h2.1 h2.2

theorem topRows_succ (k t : ℕ) (g : Mat F t t) :
    topRows (k + 1) t g = snocM (topRows k t g) (rowv k t g) := by
  funext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snocM_last]; simp [topRows, rowv]
  · rw [snocM_castSucc]; simp [topRows]

theorem mul_snoc {k t m : ℕ} (M : Mat F k t) (v : Fin t → F) (Z : Mat F t m) :
    snocM M v * Z = snocM (M * Z) (Matrix.vecMul v Z) := by
  funext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Matrix.mul_apply, snocM_last]
    simp only [snocM_last]
    simp [Matrix.vecMul, dotProduct]
  · rw [Matrix.mul_apply, snocM_castSucc]
    simp only [snocM_castSucc]
    rw [Matrix.mul_apply]

theorem mem_frr {d t : ℕ} (T : Mat F d t) : T ∈ fullRowRankMatrices F d t ↔ T.rank = d := by
  simp [fullRowRankMatrices]

theorem rank_eq_iff_li {d t : ℕ} (T : Mat F d t) : T.rank = d ↔ LinearIndependent F T.row := by
  rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  constructor <;> intro h <;> exact h.symm

theorem isUnit_of_frr {t : ℕ} (g : Mat F t t) (h : g ∈ fullRowRankMatrices F t t) : IsUnit g :=
  Matrix.linearIndependent_rows_iff_isUnit.1 ((rank_eq_iff_li g).1 ((mem_frr g).1 h))

theorem frr_of_isUnit {t : ℕ} (g : Mat F t t) (h : IsUnit g) : g ∈ fullRowRankMatrices F t t := by
  rw [mem_frr, Matrix.rank_of_isUnit g h, Fintype.card_fin]

theorem topRows_row {d t : ℕ} (hdt : d ≤ t) (g : Mat F t t) :
    (topRows d t g).row = g.row ∘ Fin.castLE hdt := by
  funext i j
  simp [topRows, Matrix.row, lt_of_lt_of_le i.2 hdt]
  rfl

theorem top_mem {d t : ℕ} (hdt : d ≤ t) (g : Mat F t t) (hg : g ∈ fullRowRankMatrices F t t) :
    topRows d t g ∈ fullRowRankMatrices F d t := by
  rw [mem_frr, rank_eq_iff_li, topRows_row hdt]
  exact ((rank_eq_iff_li g).1 ((mem_frr g).1 hg)).comp _ (Fin.castLE_injective hdt)

theorem extend_li {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (t : ℕ)
    (ht : Module.finrank F V = t) : ∀ n k, k + n = t → ∀ v : Fin k → V, LinearIndependent F v →
      ∃ w : Fin t → V, LinearIndependent F w ∧ ∀ i : Fin k, ∀ h : (i : ℕ) < t, w ⟨i, h⟩ = v i := by
  intro n
  induction n with
  | zero =>
    intro k hk v hv
    simp at hk
    subst hk
    exact ⟨v, hv, fun i h => rfl⟩
  | succ n ih =>
    intro k hk v hv
    have hspan : Submodule.span F (Set.range v) ≠ ⊤ := by
      intro htop
      have h1 := finrank_span_eq_card hv
      rw [htop, finrank_top, ht, Fintype.card_fin] at h1
      omega
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span F (Set.range v) := by
      by_contra hc
      push Not at hc
      exact hspan (Submodule.eq_top_iff'.2 hc)
    have hv' : LinearIndependent F (Fin.snoc (α := fun _ => V) v x) :=
      linearIndependent_finSnoc.2 ⟨hv, hx⟩
    obtain ⟨w, hw, hw'⟩ := ih (k + 1) (by omega) _ hv'
    refine ⟨w, hw, fun i h => ?_⟩
    have := hw' (Fin.castSucc i) h
    simpa using this

theorem top_surj {d t : ℕ} (hdt : d ≤ t) (T : Mat F d t) (hT : T ∈ fullRowRankMatrices F d t) :
    ∃ g ∈ fullRowRankMatrices F t t, topRows d t g = T := by
  have hli := (rank_eq_iff_li T).1 ((mem_frr T).1 hT)
  obtain ⟨w, hw, hw'⟩ := extend_li (V := Fin t → F) t
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]) (t - d) d (by omega) T.row hli
  refine ⟨w, frr_of_isUnit _ (Matrix.linearIndependent_rows_iff_isUnit.1 hw), ?_⟩
  funext i j
  have := hw' i (lt_of_lt_of_le i.2 hdt)
  simp [topRows, lt_of_lt_of_le i.2 hdt, this, Matrix.row]


theorem topRows_mul {d t : ℕ} (g u : Mat F t t) : topRows d t (g * u) = topRows d t g * u := by
  funext i j
  by_cases h : (i : ℕ) < t
  · simp [topRows, h, Matrix.mul_apply]
  · simp [topRows, h, Matrix.mul_apply]

theorem fiber_le {d t : ℕ} (hdt : d ≤ t) (T T' : Mat F d t)
    (hT : T ∈ fullRowRankMatrices F d t) (hT' : T' ∈ fullRowRankMatrices F d t) :
    ((fullRowRankMatrices F t t).filter fun g => topRows d t g = T).card ≤
      ((fullRowRankMatrices F t t).filter fun g => topRows d t g = T').card := by
  obtain ⟨g0, hg0, hg0T⟩ := top_surj hdt T hT
  obtain ⟨g1, hg1, hg1T⟩ := top_surj hdt T' hT'
  have u0 := isUnit_of_frr g0 hg0
  have u1 := isUnit_of_frr g1 hg1
  have hdet0 : IsUnit g0.det := (Matrix.isUnit_iff_isUnit_det g0).1 u0
  set u := g0⁻¹ * g1 with hu
  have uu : IsUnit u := (Matrix.isUnit_nonsing_inv_iff.2 u0).mul u1
  have hgu : g0 * u = g1 := by
    rw [hu, ← mul_assoc, Matrix.mul_nonsing_inv g0 hdet0, one_mul]
  apply Finset.card_le_card_of_injOn (fun g => g * u)
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg ⊢
    refine ⟨frr_of_isUnit _ ((isUnit_of_frr g hg.1).mul uu), ?_⟩
    rw [topRows_mul, hg.2, ← hg0T, ← topRows_mul, hgu, hg1T]
  · intro a _ b _ hab
    exact uu.mul_right_cancel hab

theorem mean_top {d t : ℕ} (hdt : d ≤ t) (ψ : Mat F d t → ℝ) :
    projectionMean (d := d) (t := t) ψ =
      projectionMean (d := t) (t := t) (fun g => ψ (topRows d t g)) := by
  unfold projectionMean
  simp only
  set GLs := fullRowRankMatrices F t t
  set FR := fullRowRankMatrices F d t
  have h1 : (1 : Mat F t t) ∈ GLs := frr_of_isUnit _ isUnit_one
  set T0 := topRows d t (1 : Mat F t t)
  have hT0 : T0 ∈ FR := top_mem hdt _ h1
  set N := (GLs.filter fun g => topRows d t g = T0).card
  have hN : ∀ T ∈ FR, (GLs.filter fun g => topRows d t g = T).card = N := fun T hT =>
    le_antisymm (fiber_le hdt T T0 hT hT0) (fiber_le hdt T0 T hT0 hT)
  have hNpos : 0 < N := Finset.card_pos.2 ⟨1, by simp [h1, T0]⟩
  have hmaps : ∀ g ∈ GLs, topRows d t g ∈ FR := fun g hg => top_mem hdt g hg
  have hsum : ∑ g ∈ GLs, ψ (topRows d t g) = N * ∑ T ∈ FR, ψ T := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ T) (fun g hg => by
      rw [(Finset.mem_filter.1 hg).2]), Finset.sum_const, hN T hT, nsmul_eq_mul]
  have hcard : GLs.card = N * FR.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hN, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hsum, hcard]
  push_cast
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  rw [mul_div_mul_left _ _ this]


def swapG {t : ℕ} (n : ℕ) (h : n + 1 < t) (g : Mat F t t) : Mat F t t :=
  g.submatrix (Equiv.swap (⟨n, by omega⟩ : Fin t) ⟨n + 1, h⟩) id

theorem swapG_mem {t n : ℕ} (h : n + 1 < t) (g : Mat F t t) :
    swapG n h g ∈ fullRowRankMatrices F t t ↔ g ∈ fullRowRankMatrices F t t := by
  simp only [mem_frr, swapG]
  rw [show g.submatrix (Equiv.swap (⟨n, by omega⟩ : Fin t) ⟨n + 1, h⟩) id =
    g.submatrix (Equiv.swap (⟨n, by omega⟩ : Fin t) ⟨n + 1, h⟩) (Equiv.refl (Fin t)) from rfl,
    Matrix.rank_submatrix]

theorem swapG_swapG {t n : ℕ} (h : n + 1 < t) (g : Mat F t t) : swapG n h (swapG n h g) = g := by
  unfold swapG
  funext i j
  simp [Matrix.submatrix]

theorem topRows_swapG {t n : ℕ} (h : n + 1 < t) (g : Mat F t t) :
    topRows n t (swapG n h g) = topRows n t g := by
  funext i j
  have hi : (i : ℕ) < t := by omega
  simp only [topRows, swapG, hi, dif_pos, Matrix.submatrix_apply, id]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro e; have := congrArg Fin.val e; simp at this; omega
  · intro e; have := congrArg Fin.val e; simp at this; omega

theorem rowv_swapG {t n : ℕ} (h : n + 1 < t) (g : Mat F t t) :
    rowv n t (swapG n h g) = rowv (n + 1) t g := by
  funext j
  have hn : n < t := by omega
  simp only [rowv, swapG, hn, h, dif_pos, Matrix.submatrix_apply, id, Equiv.swap_apply_left]

theorem snoc2_injective {k m : ℕ} :
    Function.Injective (fun w : Mat F k m × (Fin m → F) × (Fin m → F) =>
      snocM (snocM w.1 w.2.1) w.2.2) := by
  intro a b hab
  have h1 := snocM_injective (F := F) (k := k + 1) (t := m) (a₁ := (snocM a.1 a.2.1, a.2.2))
    (a₂ := (snocM b.1 b.2.1, b.2.2)) hab
  simp only [Prod.mk.injEq] at h1
  have h2 := snocM_injective (F := F) (k := k) (t := m) (a₁ := (a.1, a.2.1)) (a₂ := (b.1, b.2.1)) h1.1
  simp only [Prod.mk.injEq] at h2
  exact Prod.ext h2.1 (Prod.ext h2.2 h1.2)

theorem per_g {n t m : ℕ} (h : n + 1 < t) (g : Mat F t t) (p : PMF (Mat F t m)) :
    finiteEntropy (projectedLaw (topRows (n + 2) t g) p) +
        finiteEntropy (projectedLaw (topRows n t g) p) ≤
      finiteEntropy (projectedLaw (topRows (n + 1) t g) p) +
        finiteEntropy (projectedLaw (topRows (n + 1) t (swapG n h g)) p) := by
  let τ : Mat F t m → Mat F n m × (Fin m → F) × (Fin m → F) := fun Z =>
    (topRows n t g * Z, Matrix.vecMul (rowv n t g) Z, Matrix.vecMul (rowv (n + 1) t g) Z)
  have key := entropy_submod (p.map τ)
  have e1 : projectedLaw (topRows (n + 2) t g) p =
      p.map ((fun w : Mat F n m × (Fin m → F) × (Fin m → F) => snocM (snocM w.1 w.2.1) w.2.2) ∘ τ) := by
    unfold projectedLaw; congr 1; funext Z
    simp only [Function.comp, τ]
    rw [topRows_succ (n + 1), mul_snoc, topRows_succ n, mul_snoc]
  have e0 : projectedLaw (topRows n t g) p = (p.map τ).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have e2 : projectedLaw (topRows (n + 1) t g) p =
      ((p.map τ).map (fun w => (w.1, w.2.1))).map (fun w => snocM w.1 w.2) := by
    rw [PMF.map_comp, PMF.map_comp]
    unfold projectedLaw; congr 1; funext Z
    simp only [Function.comp, τ]
    rw [topRows_succ n, mul_snoc]
  have e3 : projectedLaw (topRows (n + 1) t (swapG n h g)) p =
      ((p.map τ).map (fun w => (w.1, w.2.2))).map (fun w => snocM w.1 w.2) := by
    rw [PMF.map_comp, PMF.map_comp]
    unfold projectedLaw; congr 1; funext Z
    simp only [Function.comp, τ]
    rw [topRows_succ n, mul_snoc, topRows_swapG, rowv_swapG]
  rw [e1, entropy_map_comp_inj _ _ _ snoc2_injective, e0, e2, e3,
    entropy_map_inj _ _ snocM_injective, entropy_map_inj _ _ snocM_injective]
  linarith

noncomputable def aSeq (t m : ℕ) (p : PMF (Mat F t m)) (k : ℕ) : ℝ :=
  projectionMean (d := t) (t := t) (fun g => finiteEntropy (projectedLaw (topRows k t g) p))

theorem aSeq_concave {t m : ℕ} (p : PMF (Mat F t m)) (n : ℕ) (h : n + 2 ≤ t) :
    aSeq t m p (n + 2) + aSeq t m p n ≤ 2 * aSeq t m p (n + 1) := by
  have h' : n + 1 < t := by omega
  unfold aSeq projectionMean
  simp only
  set GLs := fullRowRankMatrices F t t
  have hsw : ∑ g ∈ GLs, finiteEntropy (projectedLaw (topRows (n + 1) t (swapG n h' g)) p) =
      ∑ g ∈ GLs, finiteEntropy (projectedLaw (topRows (n + 1) t g) p) := by
    apply Finset.sum_nbij' (swapG n h') (swapG n h')
    · intro g hg; exact (swapG_mem h' g).2 hg
    · intro g hg; exact (swapG_mem h' g).2 hg
    · intro g _; exact swapG_swapG h' g
    · intro g _; exact swapG_swapG h' g
    · intro g _; rfl
  have hle : ∑ g ∈ GLs, finiteEntropy (projectedLaw (topRows (n + 2) t g) p) +
      ∑ g ∈ GLs, finiteEntropy (projectedLaw (topRows n t g) p) ≤
      2 * ∑ g ∈ GLs, finiteEntropy (projectedLaw (topRows (n + 1) t g) p) := by
    rw [← Finset.sum_add_distrib, two_mul]
    nth_rewrite 2 [← hsw]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => per_g h' g p
  rw [← add_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

theorem entropy_unique {α : Type} [Fintype α] [Unique α] (q : PMF α) : finiteEntropy q = 0 := by
  have h := sum_mass q
  rw [Fintype.sum_unique] at h
  unfold finiteEntropy FuchsVdGraaf.entropy
  rw [Fintype.sum_unique, h]
  simp

theorem aSeq_zero {t m : ℕ} (p : PMF (Mat F t m)) : aSeq t m p 0 = 0 := by
  haveI : Unique (Mat F 0 m) := Pi.uniqueOfIsEmpty _
  unfold aSeq projectionMean
  simp [entropy_unique]

theorem one_mem_GL (t : ℕ) : (1 : Mat F t t) ∈ fullRowRankMatrices F t t :=
  frr_of_isUnit _ isUnit_one

theorem aSeq_top {t m : ℕ} (p : PMF (Mat F t m)) : aSeq t m p t = finiteEntropy p := by
  unfold aSeq projectionMean
  simp only
  have hc : ∀ g ∈ fullRowRankMatrices F t t,
      finiteEntropy (projectedLaw (topRows t t g) p) = finiteEntropy p := by
    intro g hg
    have htop : topRows t t g = g := by funext i j; simp [topRows]
    rw [htop]
    have hdet : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 (isUnit_of_frr g hg)
    unfold projectedLaw
    apply entropy_map_inj
    intro Z1 Z2 hZ
    have hZ' : g * Z1 = g * Z2 := hZ
    have := congrArg (fun W : Mat F t m => g⁻¹ * W) hZ'
    simpa [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] using this
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have : ((fullRowRankMatrices F t t).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨1, one_mem_GL t⟩).ne'
  field_simp

theorem concave_ratio (a : ℕ → ℝ) (t d : ℕ) (h0 : a 0 = 0)
    (hc : ∀ n, n + 2 ≤ t → a (n + 2) + a n ≤ 2 * a (n + 1)) (hd : 1 ≤ d) (hdt : d ≤ t) :
    (d : ℝ) * a t ≤ t * a d := by
  have anti : ∀ k j, k ≤ j → j + 1 ≤ t → a (j + 1) - a j ≤ a (k + 1) - a k := by
    intro k j hkj hj
    induction j, hkj using Nat.le_induction with
    | base => exact le_refl _
    | succ j hkj ih =>
      have := hc j (by omega)
      have := ih (by omega)
      linarith
  set c := a (d - 1 + 1) - a (d - 1)
  have low : ∀ j, j ≤ d → (j : ℝ) * c ≤ a j := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := anti j (d - 1) (by omega) (by omega)
      push_cast
      linarith
  have high : ∀ j, d ≤ j → j ≤ t → a j - a d ≤ ((j : ℝ) - d) * c := by
    intro j hdj
    induction j, hdj using Nat.le_induction with
    | base => intro _; simp
    | succ j hdj ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := anti (d - 1) j (by omega) (by omega)
      push_cast
      linarith
  have hl := low d le_rfl
  have hh := high t hdt le_rfl
  have htd : (0 : ℝ) ≤ (t : ℝ) - d := by
    have : (d : ℝ) ≤ t := by exact_mod_cast hdt
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hh hd0, mul_le_mul_of_nonneg_left hl htd]

theorem first_conj {d t m : ℕ} (hd : 0 < d) (hdt : d ≤ t) (p : PMF (Mat F t m)) :
    ((d : ℝ) / t) * finiteEntropy p ≤
      projectionMean (fun T : Mat F d t => finiteEntropy (projectedLaw T p)) := by
  rw [mean_top hdt]
  have hc := concave_ratio (aSeq t m p) t d (aSeq_zero p) (aSeq_concave p) hd hdt
  rw [aSeq_top] at hc
  have ht : (0 : ℝ) < t := by exact_mod_cast (lt_of_lt_of_le hd hdt)
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  change _ ≤ aSeq t m p d * t
  linarith

theorem card_mat (d m : ℕ) : (Fintype.card (Mat F d m) : ℝ) = (Fintype.card F : ℝ) ^ (d * m) := by
  rw [show Fintype.card (Mat F d m) = Fintype.card (Fin d → Fin m → F) from rfl]
  simp [Fintype.card_fun, pow_mul]
  ring

theorem logTwo_card_mat (d m : ℕ) :
    logTwo (Fintype.card (Mat F d m) : ℝ) = (d * m : ℝ) * logTwo (Fintype.card F) := by
  rw [card_mat]; unfold logTwo; rw [Real.logb_pow]; push_cast; ring

theorem second_conj {d t m : ℕ} (hd : 0 < d) (hdt : d ≤ t) (p : PMF (Mat F t m)) :
    projectionMean (fun T : Mat F d t => uniformDivergence (projectedLaw T p)) ≤
      ((d : ℝ) / t) * uniformDivergence p := by
  have h1 := first_conj hd hdt p
  have hne : ((fullRowRankMatrices F d t).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨_, top_mem hdt _ (one_mem_GL t)⟩).ne'
  have hlin : projectionMean (fun T : Mat F d t => uniformDivergence (projectedLaw T p)) =
      (d * m : ℝ) * logTwo (Fintype.card F) -
        projectionMean (fun T : Mat F d t => finiteEntropy (projectedLaw T p)) := by
    unfold projectionMean uniformDivergence
    simp only [logTwo_card_mat, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hlin]
  unfold uniformDivergence
  rw [logTwo_card_mat]
  have ht : (0 : ℝ) < t := by exact_mod_cast (lt_of_lt_of_le hd hdt)
  have : (d : ℝ) / t * ((t * m : ℝ) * logTwo (Fintype.card F)) = (d * m : ℝ) * logTwo (Fintype.card F) := by
    field_simp
  rw [mul_sub, this]
  linarith

end CZ_PROJ

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (d t m : ℕ) (hd : 0 < d) (hdt : d ≤ t) (p : PMF (Mat F t m)) :
    ((d : ℝ) / t) * finiteEntropy p ≤
      projectionMean (fun T : Mat F d t => finiteEntropy (projectedLaw T p)) ∧
    projectionMean (fun T : Mat F d t => uniformDivergence (projectedLaw T p)) ≤
      ((d : ℝ) / t) * uniformDivergence p :=
  ⟨CZ_PROJ.first_conj hd hdt p, CZ_PROJ.second_conj hd hdt p⟩
