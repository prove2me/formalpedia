-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.transition_rep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:15:09.845414+00:00
-- url     : https://prove2.me/submissions/ccb7e6ed-c457-4bd7-bdad-283d26a9c8d4

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_87.hex_38.Thm_WeightedSpectralSketch_LowerBound_minNormCoeff_spec
import Theorems.hex_a3.hex_bb.Thm_WeightedSpectralSketch_LowerBound_lev_attained

open Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace WeightedSpectralSketch.LowerBound.TRNAux
open WeightedSpectralSketch.LowerBound

theorem lev_ne_top_exists {ι m : Type*} [Fintype ι] {U : ι → m → ℝ} {v : m → ℝ}
    (h : lev U v ≠ ⊤) : ∃ c : ι → ℝ, ∑ i, c i • U i = v := by
  by_contra hc
  push Not at hc
  apply h
  simp only [lev]
  exact iInf_eq_top.2 fun c => iInf_eq_top.2 fun hc' => absurd hc' (hc c)

theorem lev_le_one_rep {ι m : Type*} [Fintype ι] {U : ι → m → ℝ} {v : m → ℝ}
    (h : lev U v ≤ 1) : ∃ c : ι → ℝ, ∑ i, c i • U i = v ∧ ∑ i, c i ^ 2 ≤ 1 := by
  obtain ⟨c, hc, hl⟩ :=
    lev_attained U v (lev_ne_top_exists (ne_top_of_le_ne_top ENNReal.one_ne_top h))
  refine ⟨c, hc, ?_⟩
  rw [hl] at h
  exact ENNReal.ofReal_le_one.1 h

theorem minNorm_le_one {ι m : Type*} [Fintype ι] {U : ι → m → ℝ} {v : m → ℝ}
    (h : lev U v ≤ 1) :
    ∑ i, minNormCoeff U v i • U i = v ∧ ∑ i, minNormCoeff U v i ^ 2 ≤ 1 := by
  have := minNormCoeff_spec U v (lev_ne_top_exists (ne_top_of_le_ne_top ENNReal.one_ne_top h))
  refine ⟨this.1, ?_⟩
  rw [this.2] at h
  exact ENNReal.ofReal_le_one.1 h

theorem sum_subtype_eq_dite {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (g : {x // P x} → M) :
    ∑ x, g x = ∑ a, if h : P a then g ⟨a, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun a => if h : P a then g ⟨a, h⟩ else 0)]
  have h2 : ∑ x : {x // ¬ P x}, (if h : P x.1 then g ⟨x.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => dif_neg x.2
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]

theorem sq_sum_of_unique {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (h : ∀ v w, g v ≠ 0 → g w ≠ 0 → v = w) : (∑ v, g v) ^ 2 = ∑ v, g v ^ 2 := by
  by_cases hex : ∃ v, g v ≠ 0
  · obtain ⟨v, hv⟩ := hex
    have h1 : ∑ w, g w = g v := Finset.sum_eq_single v (fun w _ hw => by
      by_contra hc; exact hw (h w v hc hv)) (by simp)
    have h2 : ∑ w, g w ^ 2 = g v ^ 2 := Finset.sum_eq_single v (fun w _ hw => by
      by_contra hc; exact hw (h w v (by intro h0; apply hc; simp [h0]) hv)) (by simp)
    rw [h1, h2]
  · push Not at hex
    simp [hex]

/-- Extended coefficients of the non-root part of the minimum-norm representation (7). -/
noncomputable def aco {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (k : Fin ℓ) (v : R)
    (e : EdgeSlot R) : ℝ :=
  open Classical in
  if h : IsReserveCol (reserveSet σ k) v (spareY σ) e then
    (if spareY σ ∈ e.1 then 0 else
      minNormCoeff (reserveColFamily B (reserveSet σ k) v (spareY σ))
        (colS B s(v, spareY σ)) ⟨e, h⟩)
  else 0

section
open Classical
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
  (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R)

theorem aco_ne_zero {k : Fin ℓ} {v : R} {e : EdgeSlot R} (h : aco B σ k v e ≠ 0) :
    IsReserveCol (reserveSet σ k) v (spareY σ) e ∧ spareY σ ∉ e.1 := by
  classical
  unfold aco at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · exact ⟨h1, h2⟩
  · exact absurd rfl h

theorem rootStar_eq {k : Fin ℓ} {v : R} (hg : ReserveGood B σ k v) :
    rootStar B σ k v = colS B s(v, spareY σ) - ∑ e, aco B σ k v e • Bᵀ e := by
  classical
  have hrep := (minNorm_le_one hg.2.2).1
  set α := minNormCoeff (reserveColFamily B (reserveSet σ k) v (spareY σ))
    (colS B s(v, spareY σ)) with hα
  have hsum : ∑ e, aco B σ k v e • Bᵀ e =
      ∑ x : {e : EdgeSlot R // IsReserveCol (reserveSet σ k) v (spareY σ) e},
        (if spareY σ ∈ x.1.1 then 0 else α x) • Bᵀ x.1 := by
    rw [sum_subtype_eq_dite (fun e => IsReserveCol (reserveSet σ k) v (spareY σ) e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold aco
    split_ifs <;> simp_all
  rw [hsum, eq_sub_iff_add_eq]
  unfold rootStar
  rw [if_pos hg, ← Finset.sum_add_distrib]
  conv_rhs => rw [← hrep]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reserveColFamily]
  rw [← add_smul]
  congr 1
  split_ifs <;> simp [hα]

theorem aco_sq_le {k : Fin ℓ} {v : R} (hg : ReserveGood B σ k v) :
    ∑ e, aco B σ k v e ^ 2 ≤ 1 := by
  classical
  have hn := (minNorm_le_one hg.2.2).2
  set α := minNormCoeff (reserveColFamily B (reserveSet σ k) v (spareY σ))
    (colS B s(v, spareY σ)) with hα
  have hsum : ∑ e, aco B σ k v e ^ 2 =
      ∑ x : {e : EdgeSlot R // IsReserveCol (reserveSet σ k) v (spareY σ) e},
        (if spareY σ ∈ x.1.1 then 0 else α x) ^ 2 := by
    rw [sum_subtype_eq_dite (fun e => IsReserveCol (reserveSet σ k) v (spareY σ) e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold aco
    split_ifs <;> simp_all
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hn
  split_ifs <;> simp [sq_nonneg]

theorem mem_reserveSet_iff {k : Fin ℓ} {v : R} :
    v ∈ reserveSet σ k ↔ (σ.symm v).1 = k ∧ ((σ.symm v).2 : ℕ) < t := by
  simp [reserveSet]

theorem mem_auxSet_iff {k : Fin ℓ} {v : R} :
    v ∈ auxSet σ k ↔
      (σ.symm v).1 = k ∧ t ≤ ((σ.symm v).2 : ℕ) ∧ ((σ.symm v).2 : ℕ) < t + s := by
  simp [auxSet]

theorem spareY_not_reserve (k : Fin ℓ) : spareY σ ∉ reserveSet σ k := by
  rw [mem_reserveSet_iff]; simp [spareY]

theorem spareY_not_aux (k : Fin ℓ) : spareY σ ∉ auxSet σ k := by
  rw [mem_auxSet_iff]; simp [spareY]

theorem aux_not_reserve {k k' : Fin ℓ} {v : R} (h : v ∈ auxSet σ k) : v ∉ reserveSet σ k' := by
  rw [mem_auxSet_iff] at h; rw [mem_reserveSet_iff]; omega

theorem reserve_disj {i j : Fin ℓ} (hij : i ≠ j) {v : R} (h : v ∈ reserveSet σ i) :
    v ∉ reserveSet σ j := by
  rw [mem_reserveSet_iff] at h ⊢
  intro h'; exact hij (h.1.symm.trans h'.1)

theorem card_aux_le (i : Fin ℓ) : Fintype.card (auxSet σ i) ≤ s := by
  have : Function.Injective (fun v : auxSet σ i =>
      (⟨((σ.symm v.1).2 : ℕ) - t, by
        have := (mem_auxSet_iff σ).1 v.2; omega⟩ : Fin s)) := by
    intro v w hvw
    have hv := (mem_auxSet_iff σ).1 v.2
    have hw := (mem_auxSet_iff σ).1 w.2
    simp only [Fin.mk.injEq] at hvw
    apply Subtype.ext
    apply σ.symm.injective
    apply Prod.ext (hv.1.trans hw.1.symm)
    apply Fin.ext; omega
  simpa using Fintype.card_le_of_injective _ this

theorem sym2_cases {T : Finset R} {v y : R} {z : Sym2 R} (h1 : ∃ u ∈ z, u ∈ T)
    (h2 : ∀ u ∈ z, u ∈ T ∨ u = v ∨ u = y) (hy : y ∉ z) :
    (∀ u ∈ z, u ∈ T) ∨ ∃ u, z = s(v, u) ∧ u ∈ T := by
  induction z using Sym2.ind with
  | h a b =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      at h1 h2 hy ⊢
    push Not at hy
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · exact Or.inl ⟨ha, hb⟩
    · have : b = v := by rcases h2.2 with h | h | h <;> [exact absurd h hb; exact h; exact absurd h.symm hy.2]
      exact Or.inr ⟨a, by rw [this, Sym2.eq_swap], ha⟩
    · have : a = v := by rcases h2.1 with h | h | h <;> [exact absurd h ha; exact h; exact absurd h.symm hy.1]
      exact Or.inr ⟨b, by rw [this], hb⟩
    · exact absurd h1 (by tauto)

end

end WeightedSpectralSketch.LowerBound.TRNAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.TRNAux

open Classical in
theorem solution {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (i j : Fin ℓ)
    (htr : IsTransition B σ i j) :
    ∃ f : {e : EdgeSlot R // e.1 ≠ querySym σ} → ℝ,
      rootStar B σ i (spareX σ) - rootStar B σ j (spareX σ) = ∑ e, f e • Bᵀ e.1 ∧
      (∀ e, f e ≠ 0 → IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1 ∨
        IsBetween (auxSet σ i) (reserveSet σ i ∪ reserveSet σ j) e.1) ∧
      (∑ e, if IsBetween (auxSet σ i) (reserveSet σ j) e.1 then f e ^ 2 else 0) ≤ 1 ∧
      (∑ e, if IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1
          then f e ^ 2 else 0) +
        (∑ e, if IsBetween (auxSet σ i) (reserveSet σ i) e.1 then f e ^ 2 else 0) ≤
        2 * (s : ℝ) + 1 := by
  obtain rfl : ‹DecidableEq R› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain ⟨hij, hgi, hgj, hlev⟩ := htr
  set y := spareY σ with hy
  -- coefficients for β^x in terms of β^v
  obtain ⟨c, hc, hcn⟩ := lev_le_one_rep hlev
  let RGb : R → Prop := fun v => ReserveGood B σ i v ∧ ReserveGood B σ j v
  let c' : auxSet σ i → ℝ := fun v => if RGb v.1 then c v else 0
  let d' : auxSet σ i → EdgeSlot R → ℝ := fun v e =>
    if RGb v.1 then aco B σ j v.1 e - aco B σ i v.1 e else 0
  let F : EdgeSlot R → ℝ := fun e => ∑ v, c' v * d' v e
  have hc'n : ∑ v, c' v ^ 2 ≤ 1 := le_trans (Finset.sum_le_sum fun v _ => by
    simp only [c']; split_ifs <;> simp [sq_nonneg]) hcn
  -- basic support facts
  have aco_y : ∀ k v e, spareY σ ∈ e.1 → aco B σ k v e = 0 := fun k v e he => by
    by_contra h; exact (aco_ne_zero B σ h).2 he
  have prod0 : ∀ (v : auxSet σ i) e, aco B σ j v.1 e * aco B σ i v.1 e = 0 := by
    intro v e
    by_contra h
    have h1 := aco_ne_zero B σ (left_ne_zero_of_mul h)
    have h2 := aco_ne_zero B σ (right_ne_zero_of_mul h)
    obtain ⟨u, hu, huT⟩ := h2.1.1
    rcases h1.1.2 u hu with h | h | h
    · exact reserve_disj σ hij huT h
    · exact aux_not_reserve σ (k' := i) (h ▸ v.2) huT
    · exact spareY_not_reserve σ i (h ▸ huT)
  have hd'sq : ∀ v, ∑ e, d' v e ^ 2 ≤ 2 := by
    intro v
    simp only [d']
    split_ifs with hv
    · have : ∀ e, (aco B σ j v.1 e - aco B σ i v.1 e) ^ 2 =
          aco B σ j v.1 e ^ 2 + aco B σ i v.1 e ^ 2 := fun e => by
        have := prod0 v e; nlinarith
      simp only [this, Finset.sum_add_distrib]
      linarith [aco_sq_le B σ hv.2, aco_sq_le B σ hv.1]
    · simp
  -- the representation
  have hβx : betaVec B σ i j (spareX σ) = ∑ e, F e • Bᵀ e := by
    rw [← hc]
    have : ∀ v : auxSet σ i, c v • betaVec B σ i j v.1 = ∑ e, (c' v * d' v e) • Bᵀ e := by
      intro v
      simp only [c', d']
      by_cases hv : RGb v.1
      · simp only [if_pos hv]
        have hb : betaVec B σ i j v.1 = ∑ e, (aco B σ j v.1 e - aco B σ i v.1 e) • Bᵀ e := by
          unfold betaVec
          rw [if_pos hv, rootStar_eq B σ hv.1, rootStar_eq B σ hv.2]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        rw [hb, Finset.smul_sum]
        simp [smul_smul]
      · simp only [if_neg hv, zero_mul, zero_smul, Finset.sum_const_zero]
        unfold betaVec
        rw [if_neg hv, smul_zero]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
    simp only [F, Finset.sum_smul]
  have hFy : ∀ e, spareY σ ∈ e.1 → F e = 0 := by
    intro e he
    simp [F, d', aco_y _ _ e he]
  refine ⟨fun e => F e.1, ?_, ?_, ?_, ?_⟩
  · -- equation
    have hb : betaVec B σ i j (spareX σ) =
        rootStar B σ i (spareX σ) - rootStar B σ j (spareX σ) := by
      unfold betaVec; rw [if_pos ⟨hgi, hgj⟩]
    rw [← hb, hβx]
    rw [sum_subtype_eq_dite (fun e : EdgeSlot R => e.1 ≠ querySym σ)
      (fun e => F e.1 • Bᵀ e.1)]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [hFy e (by rw [h]; simp [querySym]), zero_smul]
  · -- support
    intro e he
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hd : d' v e.1 ≠ 0 := right_ne_zero_of_mul hv
    simp only [d'] at hd
    by_cases hR : RGb v.1
    swap
    · simp [hR] at hd
    rw [if_pos hR] at hd
    have hor : aco B σ j v.1 e.1 ≠ 0 ∨ aco B σ i v.1 e.1 ≠ 0 := by
      by_contra h; push Not at h; apply hd; rw [h.1, h.2, sub_zero]
    rcases hor with h | h
    · obtain ⟨hc1, hc2⟩ := aco_ne_zero B σ h
      rcases sym2_cases hc1.1 hc1.2 hc2 with hw | ⟨u, hu, huT⟩
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨v.1, u, hu, v.2, Finset.mem_union_right _ huT⟩)
    · obtain ⟨hc1, hc2⟩ := aco_ne_zero B σ h
      rcases sym2_cases hc1.1 hc1.2 hc2 with hw | ⟨u, hu, huT⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inr ⟨v.1, u, hu, v.2, Finset.mem_union_left _ huT⟩)
  · -- (9)
    have key : ∀ e : EdgeSlot R, IsBetween (auxSet σ i) (reserveSet σ j) e →
        F e ^ 2 ≤ ∑ v, c' v ^ 2 * (if RGb v.1 then aco B σ j v.1 e ^ 2 else 0) := by
      intro e he
      obtain ⟨u0, w0, he1, hu0, hw0⟩ := he
      -- aco i vanishes on such edges
      have hai : ∀ v : auxSet σ i, aco B σ i v.1 e = 0 := by
        intro v; by_contra h
        have := (aco_ne_zero B σ h).1.2 w0 (by rw [he1]; simp)
        rcases this with h' | h' | h'
        · exact reserve_disj σ hij h' hw0
        · exact aux_not_reserve σ (k' := j) (h' ▸ v.2) hw0
        · exact spareY_not_reserve σ j (h' ▸ hw0)
      have huniq : ∀ v w : auxSet σ i, c' v * d' v e ≠ 0 → c' w * d' w e ≠ 0 → v = w := by
        have hcontr : ∀ v : auxSet σ i, c' v * d' v e ≠ 0 → v.1 = u0 := by
          intro v hv
          have hd := right_ne_zero_of_mul hv
          simp only [d'] at hd
          by_cases hR : RGb v.1
          swap
          · simp [hR] at hd
          rw [if_pos hR, hai v, sub_zero] at hd
          have := (aco_ne_zero B σ hd).1.2 u0 (by rw [he1]; simp)
          rcases this with h' | h' | h'
          · exact absurd h' (aux_not_reserve σ hu0)
          · exact h'.symm
          · exact absurd (h' ▸ hu0) (spareY_not_aux σ i)
        intro v w hv hw
        exact Subtype.ext ((hcontr v hv).trans (hcontr w hw).symm)
      simp only [F]
      rw [sq_sum_of_unique _ huniq]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [d', hai v, sub_zero]
      split_ifs <;> ring
    calc (∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ},
          if IsBetween (auxSet σ i) (reserveSet σ j) e.1 then F e.1 ^ 2 else 0)
        ≤ ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ},
            ∑ v, c' v ^ 2 * (if RGb v.1 then aco B σ j v.1 e.1 ^ 2 else 0) := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with h
          · exact key e.1 h
          · exact Finset.sum_nonneg fun v _ => by
              split_ifs <;> simp [sq_nonneg, mul_nonneg]
      _ ≤ ∑ e : EdgeSlot R,
            ∑ v, c' v ^ 2 * (if RGb v.1 then aco B σ j v.1 e ^ 2 else 0) := by
          rw [sum_subtype_eq_dite (fun e : EdgeSlot R => e.1 ≠ querySym σ)
            (fun e => ∑ v, c' v ^ 2 * (if RGb v.1 then aco B σ j v.1 e.1 ^ 2 else 0))]
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun v _ => by
              split_ifs <;> simp [sq_nonneg, mul_nonneg]
      _ = ∑ v, c' v ^ 2 * (if RGb v.1 then ∑ e, aco B σ j v.1 e ^ 2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
          split_ifs <;> simp
      _ ≤ ∑ v, c' v ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with hv
          · exact mul_le_of_le_one_right (sq_nonneg _) (aco_sq_le B σ hv.2)
          · simp [sq_nonneg]
      _ ≤ 1 := hc'n
  · -- (10)
    have hCS : ∀ e, F e ^ 2 ≤ ∑ v, d' v e ^ 2 := by
      intro e
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c' (fun v => d' v e)
      calc F e ^ 2 ≤ (∑ v, c' v ^ 2) * ∑ v, d' v e ^ 2 := this
        _ ≤ 1 * ∑ v, d' v e ^ 2 :=
          mul_le_mul_of_nonneg_right hc'n (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = _ := one_mul _
    have hdisj : ∀ e : EdgeSlot R, (IsWithin (reserveSet σ i) e ∨ IsWithin (reserveSet σ j) e) →
        ¬ IsBetween (auxSet σ i) (reserveSet σ i) e := by
      intro e hw ⟨u, w, he1, hu, _⟩
      have hue : u ∈ e.1 := by rw [he1]; simp
      rcases hw with hw | hw
      · exact aux_not_reserve σ hu (hw u hue)
      · exact aux_not_reserve σ hu (hw u hue)
    rw [← Finset.sum_add_distrib]
    calc (∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ},
          ((if IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1
            then F e.1 ^ 2 else 0) +
          (if IsBetween (auxSet σ i) (reserveSet σ i) e.1 then F e.1 ^ 2 else 0)))
        ≤ ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, ∑ v, d' v e.1 ^ 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h0 : 0 ≤ ∑ v, d' v e.1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          by_cases h1 : IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1
          · rw [if_pos h1, if_neg (hdisj e.1 h1), add_zero]; exact hCS _
          · rw [if_neg h1, zero_add]; split_ifs
            · exact hCS _
            · exact h0
      _ ≤ ∑ e : EdgeSlot R, ∑ v, d' v e ^ 2 := by
          rw [sum_subtype_eq_dite (fun e : EdgeSlot R => e.1 ≠ querySym σ)
            (fun e => ∑ v, d' v e.1 ^ 2)]
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ v, ∑ e, d' v e ^ 2 := Finset.sum_comm
      _ ≤ ∑ _v : auxSet σ i, (2 : ℝ) := Finset.sum_le_sum fun v _ => hd'sq v
      _ ≤ 2 * (s : ℝ) + 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have := card_aux_le σ i
          have h' : (Fintype.card (auxSet σ i) : ℝ) ≤ s := by exact_mod_cast this
          linarith
