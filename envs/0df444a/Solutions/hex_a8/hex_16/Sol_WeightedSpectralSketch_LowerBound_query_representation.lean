-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.query_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:30.005343+00:00
-- url     : https://prove2.me/submissions/c639d490-8793-4c21-be2b-ad49d10de083

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_ff.hex_ea.Def_WeightedSpectralSketch_LowerBound_Ring
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_39.hex_53.Thm_WeightedSpectralSketch_LowerBound_routing
import Theorems.hex_60.hex_a5.Thm_WeightedSpectralSketch_LowerBound_transition_rep
import Theorems.hex_87.hex_38.Thm_WeightedSpectralSketch_LowerBound_minNormCoeff_spec

open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WeightedSpectralSketch.LowerBound.QRPAux
open WeightedSpectralSketch.LowerBound

open Classical in
/-- Extension by zero of a function on a subtype. -/
noncomputable def ext0 {α : Type*} (P : α → Prop) (c : {a // P a} → ℝ) (a : α) : ℝ :=
  if h : P a then c ⟨a, h⟩ else 0

lemma ext0_ne {α : Type*} {P : α → Prop} {c : {a // P a} → ℝ} {a : α} (h : ext0 P c a ≠ 0) :
    P a := by
  by_contra hP; unfold ext0 at h; simp [hP] at h

lemma sum_sub_eq {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [Fintype {a // P a}] (c : {a // P a} → ℝ) (G : α → ℝ → M) (hG : ∀ a, G a 0 = 0) :
    ∑ a : {a // P a}, G a.1 (c a) = ∑ a, G a (ext0 P c a) := by
  classical
  have h1 : ∀ a, G a (ext0 P c a) = if h : P a then G a (c ⟨a, h⟩) else 0 := by
    intro a; unfold ext0; split_ifs <;> simp [hG]
  simp_rw [h1]
  rw [← Finset.sum_filter_of_ne (p := P) (fun a _ hne => by
    by_contra hP; simp [hP] at hne)]
  rw [Finset.sum_subtype (p := P) (univ.filter P) (by simp)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [a.2]

lemma lev_rep {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ) (h : lev U v ≤ 1) :
    ∃ c : ι → ℝ, ∑ i, c i • U i = v := by
  by_contra hc
  push Not at hc
  have : lev U v = ⊤ := by unfold lev; simp [hc]
  rw [this] at h; exact absurd h (by simp)

lemma isDiag_map_of {α β : Type*} (f : α → β) (z : Sym2 α) (b : β) (h : ∀ v ∈ z, f v = b) :
    (z.map f).IsDiag := by
  induction z using Sym2.ind with
  | _ u v => simp [h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)]

section Struct
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] (σ : Fin ℓ × Fin (t + s + 1) ≃ R)

lemma mem_reserveSet {i : Fin ℓ} {v : R} :
    v ∈ reserveSet σ i ↔ (σ.symm v).1 = i ∧ ((σ.symm v).2 : ℕ) < t := by
  unfold reserveSet; simp

lemma mem_auxSet {i : Fin ℓ} {v : R} :
    v ∈ auxSet σ i ↔ (σ.symm v).1 = i ∧ t ≤ ((σ.symm v).2 : ℕ) ∧ ((σ.symm v).2 : ℕ) < t + s := by
  unfold auxSet; simp

lemma block_reserve {i : Fin ℓ} {v : R} (h : v ∈ reserveSet σ i) : blockOf σ v = i :=
  ((mem_reserveSet σ).1 h).1

lemma block_aux {i : Fin ℓ} {v : R} (h : v ∈ auxSet σ i) : blockOf σ v = i :=
  ((mem_auxSet σ).1 h).1

lemma blockOf_spareX : blockOf σ (spareX σ) = 0 := by simp [blockOf, spareX]
lemma blockOf_spareY : blockOf σ (spareY σ) = halfBlock ℓ := by simp [blockOf, spareY]

lemma spareX_not_reserve (i : Fin ℓ) : spareX σ ∉ reserveSet σ i := by
  rw [mem_reserveSet]; simp [spareX]
lemma spareY_not_reserve (i : Fin ℓ) : spareY σ ∉ reserveSet σ i := by
  rw [mem_reserveSet]; simp [spareY]
lemma spareX_not_aux (i : Fin ℓ) : spareX σ ∉ auxSet σ i := by
  rw [mem_auxSet]; simp [spareX]
lemma spareY_not_aux (i : Fin ℓ) : spareY σ ∉ auxSet σ i := by
  rw [mem_auxSet]; simp [spareY]

lemma halfBlock_val : ((halfBlock ℓ : Fin ℓ) : ℕ) = ℓ / 2 := by
  have : ℓ / 2 < ℓ := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne ℓ)) (by norm_num)
  simp [halfBlock, Fin.val_ofNat, Nat.mod_eq_of_lt this]

lemma halfBlock_ne_zero (hℓ : 2 ≤ ℓ) : halfBlock ℓ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [halfBlock_val] at this
  simp at this; omega

lemma spareX_ne_spareY (hℓ : 2 ≤ ℓ) : spareX σ ≠ spareY σ := by
  intro h
  have := congrArg (blockOf σ) h
  rw [blockOf_spareX, blockOf_spareY] at this
  exact halfBlock_ne_zero hℓ this.symm

end Struct

section Pieces
open Classical
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
  (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R)

/-- The minimum-norm reserve coefficients, extended by zero to all edges. -/
noncomputable def resA (i : Fin ℓ) : EdgeSlot R → ℝ :=
  ext0 (IsReserveCol (reserveSet σ i) (spareX σ) (spareY σ))
    (minNormCoeff (reserveColFamily B (reserveSet σ i) (spareX σ) (spareY σ))
      (colS B s(spareX σ, spareY σ)))

lemma resA_spec (i : Fin ℓ) (hRG : ReserveGood B σ i (spareX σ)) :
    (∑ e, resA B σ i e • Bᵀ e = colS B s(spareX σ, spareY σ)) ∧
    ∑ e, resA B σ i e ^ 2 ≤ 1 ∧
    rootStar B σ i (spareX σ) =
      ∑ e, (if spareY σ ∈ e.1 then resA B σ i e else 0) • Bᵀ e := by
  classical
  obtain ⟨_, _, hlev⟩ := hRG
  have hrep := lev_rep _ _ hlev
  obtain ⟨h1, h2⟩ := minNormCoeff_spec _ _ hrep
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]
    unfold resA
    exact (sum_sub_eq _ _ (fun (a : EdgeSlot R) (r : ℝ) => r • (Bᵀ a : Fin N → ℝ)) (by simp)).symm
  · have h3 : ENNReal.ofReal (∑ j, minNormCoeff (reserveColFamily B (reserveSet σ i) (spareX σ)
        (spareY σ)) (colS B s(spareX σ, spareY σ)) j ^ 2) ≤ 1 := h2 ▸ hlev
    rw [ENNReal.ofReal_le_one] at h3
    unfold resA
    rw [← sum_sub_eq _ _ (fun (_ : EdgeSlot R) (r : ℝ) => r ^ 2) (by simp)]
    exact h3
  · unfold rootStar
    rw [if_pos ⟨by assumption, by assumption, hlev⟩]
    unfold resA
    exact sum_sub_eq _ _ (fun (a : EdgeSlot R) (r : ℝ) =>
      (if spareY σ ∈ a.1 then r else 0) • (Bᵀ a : Fin N → ℝ)) (by simp)

lemma resA_supp {i : Fin ℓ} {e : EdgeSlot R} (h : resA B σ i e ≠ 0) :
    IsReserveCol (reserveSet σ i) (spareX σ) (spareY σ) e := ext0_ne h

/-- Endpoint term at block `0`: `b_xy` minus the root-star term. -/
noncomputable def N0 : EdgeSlot R → ℝ := fun e =>
  if spareY σ ∈ e.1 then 0 else resA B σ 0 e

/-- Endpoint term at block `ℓ/2`: the root-star term itself. -/
noncomputable def Yh : EdgeSlot R → ℝ := fun e =>
  if spareY σ ∈ e.1 then resA B σ (halfBlock ℓ) e else 0

lemma N0_sum (hRG : ReserveGood B σ 0 (spareX σ)) :
    ∑ e, N0 B σ e • Bᵀ e = colS B s(spareX σ, spareY σ) - rootStar B σ 0 (spareX σ) := by
  obtain ⟨h1, -, h3⟩ := resA_spec B σ 0 hRG
  rw [h3, ← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold N0; split_ifs <;> simp

lemma Yh_sum (hRG : ReserveGood B σ (halfBlock ℓ) (spareX σ)) :
    ∑ e, Yh B σ e • Bᵀ e = rootStar B σ (halfBlock ℓ) (spareX σ) := by
  obtain ⟨-, -, h3⟩ := resA_spec B σ _ hRG
  rw [h3]; rfl

lemma N0_sq (hRG : ReserveGood B σ 0 (spareX σ)) : ∑ e, N0 B σ e ^ 2 ≤ 1 := by
  obtain ⟨-, h2, -⟩ := resA_spec B σ 0 hRG
  refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) h2
  unfold N0; split_ifs <;> simp [sq_nonneg]

lemma Yh_sq (hRG : ReserveGood B σ (halfBlock ℓ) (spareX σ)) : ∑ e, Yh B σ e ^ 2 ≤ 1 := by
  obtain ⟨-, h2, -⟩ := resA_spec B σ _ hRG
  refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) h2
  unfold Yh; split_ifs <;> simp [sq_nonneg]

lemma N0_block {e : EdgeSlot R} (h : N0 B σ e ≠ 0) : ∀ v ∈ e.1, blockOf σ v = 0 := by
  unfold N0 at h
  by_cases hy : spareY σ ∈ e.1
  · simp [hy] at h
  rw [if_neg hy] at h
  have hc := (resA_supp B σ h).2
  intro v hv
  rcases hc v hv with h' | h' | h'
  · exact block_reserve σ h'
  · rw [h', blockOf_spareX]
  · exact absurd (h' ▸ hv) hy

lemma N0_q {e : EdgeSlot R} (he : e.1 = querySym σ) : N0 B σ e = 0 := by
  unfold N0; rw [if_pos]; rw [he]; simp [querySym]

lemma Yh_mem {e : EdgeSlot R} (h : Yh B σ e ≠ 0) : ∀ v ∈ e.1, v ∈ reserveSet σ (halfBlock ℓ) ∨ v = spareY σ := by
  unfold Yh at h
  by_cases hy : spareY σ ∈ e.1
  swap
  · simp [hy] at h
  rw [if_pos hy] at h
  obtain ⟨⟨u, hu, huT⟩, -⟩ := resA_supp B σ h
  have hne : u ≠ spareY σ := fun h' => spareY_not_reserve σ _ (h' ▸ huT)
  have he : e.1 = s(u, spareY σ) := (Sym2.mem_and_mem_iff hne).1 ⟨hu, hy⟩
  intro v hv
  rw [he, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact Or.inl huT
  · exact Or.inr rfl

lemma Yh_block {e : EdgeSlot R} (h : Yh B σ e ≠ 0) : ∀ v ∈ e.1, blockOf σ v = halfBlock ℓ := by
  intro v hv
  rcases Yh_mem B σ h v hv with h' | h'
  · exact block_reserve σ h'
  · rw [h', blockOf_spareY]

lemma Yh_q (hℓ : 2 ≤ ℓ) {e : EdgeSlot R} (he : e.1 = querySym σ) : Yh B σ e = 0 := by
  by_contra h
  have hx : spareX σ ∈ e.1 := by rw [he]; simp [querySym]
  rcases Yh_mem B σ h _ hx with h' | h'
  · exact spareX_not_reserve σ _ h'
  · exact spareX_ne_spareY σ hℓ h'

end Pieces

section Trans
open Classical
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
  (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R)

/-- The weight of an edge in the routing cost: `0` within a block, `L(i,j)⁸` across blocks. -/
noncomputable def costW (e : EdgeSlot R) : ℝ :=
  if (e.1.map (blockOf σ)).IsDiag then 0 else ((symDist ℓ (e.1.map (blockOf σ)) : ℕ) : ℝ) ^ 8

lemma costW_nonneg (e : EdgeSlot R) : 0 ≤ costW σ e := by
  unfold costW; split_ifs <;> positivity

lemma costW_zero_of_block {e : EdgeSlot R} (β : Fin ℓ) (h : ∀ v ∈ e.1, blockOf σ v = β) :
    costW σ e = 0 := by
  unfold costW; rw [if_pos (isDiag_map_of _ _ β h)]

/-- The transition coefficients of `transition_rep`, extended by zero (zero if no transition). -/
noncomputable def Ftr (hℓ : 2 ≤ ℓ) (a c : Fin ℓ) : EdgeSlot R → ℝ :=
  if h : IsTransition B σ a c then
    ext0 (fun e : EdgeSlot R => e.1 ≠ querySym σ) (Classical.choose (transition_rep hℓ B σ a c h))
  else 0

lemma Ftr_supp (hℓ : 2 ≤ ℓ) (a c : Fin ℓ) {e : EdgeSlot R} (he : Ftr B σ hℓ a c e ≠ 0) :
    IsTransition B σ a c ∧ e.1 ≠ querySym σ ∧
      (IsWithin (reserveSet σ a) e ∨ IsWithin (reserveSet σ c) e ∨
        IsBetween (auxSet σ a) (reserveSet σ a ∪ reserveSet σ c) e) := by
  by_cases h : IsTransition B σ a c
  swap
  · unfold Ftr at he; rw [dif_neg h] at he; simp at he
  obtain ⟨-, h2, -, -⟩ := Classical.choose_spec (transition_rep hℓ B σ a c h)
  unfold Ftr at he; rw [dif_pos h] at he
  have hP := ext0_ne he
  refine ⟨h, hP, h2 ⟨e, hP⟩ ?_⟩
  unfold ext0 at he; rwa [dif_pos hP] at he

lemma Ftr_block (hℓ : 2 ≤ ℓ) (a c : Fin ℓ) {e : EdgeSlot R} (he : Ftr B σ hℓ a c e ≠ 0) :
    ∀ v ∈ e.1, blockOf σ v = a ∨ blockOf σ v = c := by
  obtain ⟨-, -, h⟩ := Ftr_supp B σ hℓ a c he
  intro v hv
  rcases h with h | h | ⟨u, w, he', hu, hw⟩
  · exact Or.inl (block_reserve σ (h v hv))
  · exact Or.inr (block_reserve σ (h v hv))
  · rw [he', Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (block_aux σ hu)
    · rcases Finset.mem_union.1 hw with h' | h'
      · exact Or.inl (block_reserve σ h')
      · exact Or.inr (block_reserve σ h')

lemma Ftr_spec (hℓ : 2 ≤ ℓ) (a c : Fin ℓ) (h : IsTransition B σ a c) :
    (∑ e, Ftr B σ hℓ a c e • Bᵀ e = rootStar B σ a (spareX σ) - rootStar B σ c (spareX σ)) ∧
    ∑ e, Ftr B σ hℓ a c e ^ 2 ≤ 2 * s + 2 ∧
    ∑ e, costW σ e * Ftr B σ hℓ a c e ^ 2 ≤ ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 := by
  obtain ⟨h1, -, h3, h4⟩ := Classical.choose_spec (transition_rep hℓ B σ a c h)
  set f := Classical.choose (transition_rep hℓ B σ a c h) with hf
  have hF : Ftr B σ hℓ a c = ext0 (fun e : EdgeSlot R => e.1 ≠ querySym σ) f := by
    unfold Ftr; rw [dif_pos h]
  -- conversion of indicator sums
  have conv : ∀ (P : EdgeSlot R → Prop) [DecidablePred P],
      ∑ e, (if P e then Ftr B σ hℓ a c e ^ 2 else 0) =
        ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, (if P e.1 then f e ^ 2 else 0) := by
    intro P _
    rw [hF]
    exact (sum_sub_eq _ f (fun (x : EdgeSlot R) (r : ℝ) => if P x then r ^ 2 else 0)
      (by simp)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hF, h1]
    exact (sum_sub_eq _ f (fun (x : EdgeSlot R) (r : ℝ) => r • (Bᵀ x : Fin N → ℝ))
      (by simp)).symm
  · have hpt : ∀ e : EdgeSlot R, Ftr B σ hℓ a c e ^ 2 ≤
        (if IsBetween (auxSet σ a) (reserveSet σ c) e then Ftr B σ hℓ a c e ^ 2 else 0) +
        (if IsWithin (reserveSet σ a) e ∨ IsWithin (reserveSet σ c) e
          then Ftr B σ hℓ a c e ^ 2 else 0) +
        (if IsBetween (auxSet σ a) (reserveSet σ a) e then Ftr B σ hℓ a c e ^ 2 else 0) := by
      intro e
      have hX : 0 ≤ (if IsBetween (auxSet σ a) (reserveSet σ c) e then
          Ftr B σ hℓ a c e ^ 2 else 0) := by split_ifs <;> positivity
      have hY : 0 ≤ (if IsWithin (reserveSet σ a) e ∨ IsWithin (reserveSet σ c) e
          then Ftr B σ hℓ a c e ^ 2 else 0) := by split_ifs <;> positivity
      have hZ : 0 ≤ (if IsBetween (auxSet σ a) (reserveSet σ a) e then
          Ftr B σ hℓ a c e ^ 2 else 0) := by split_ifs <;> positivity
      by_cases hz : Ftr B σ hℓ a c e = 0
      · simp [hz]
      obtain ⟨-, -, hs⟩ := Ftr_supp B σ hℓ a c hz
      rcases hs with hs | hs | ⟨u, w, he', hu, hw⟩
      · rw [if_pos (Or.inl hs)] at hY ⊢; linarith
      · rw [if_pos (Or.inr hs)] at hY ⊢; linarith
      · rcases Finset.mem_union.1 hw with h' | h'
        · have hb : IsBetween (auxSet σ a) (reserveSet σ a) e := ⟨u, w, he', hu, h'⟩
          rw [if_pos hb] at hZ ⊢; linarith
        · have hb : IsBetween (auxSet σ a) (reserveSet σ c) e := ⟨u, w, he', hu, h'⟩
          rw [if_pos hb] at hX ⊢; linarith
    calc ∑ e, Ftr B σ hℓ a c e ^ 2 ≤ ∑ e, ((if IsBetween (auxSet σ a) (reserveSet σ c) e then
          Ftr B σ hℓ a c e ^ 2 else 0) +
        (if IsWithin (reserveSet σ a) e ∨ IsWithin (reserveSet σ c) e
          then Ftr B σ hℓ a c e ^ 2 else 0) +
        (if IsBetween (auxSet σ a) (reserveSet σ a) e then Ftr B σ hℓ a c e ^ 2 else 0)) :=
          Finset.sum_le_sum (fun e _ => hpt e)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, conv, conv, conv]
      _ ≤ 1 + (2 * s + 1) := by linarith
      _ = 2 * s + 2 := by ring
  · have hpt : ∀ e : EdgeSlot R, costW σ e * Ftr B σ hℓ a c e ^ 2 ≤
        ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 *
          (if IsBetween (auxSet σ a) (reserveSet σ c) e then Ftr B σ hℓ a c e ^ 2 else 0) := by
      intro e
      have hR : 0 ≤ ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 *
          (if IsBetween (auxSet σ a) (reserveSet σ c) e then Ftr B σ hℓ a c e ^ 2 else 0) := by
        split_ifs <;> positivity
      by_cases hz : Ftr B σ hℓ a c e = 0
      · rw [hz]; simpa using hR
      obtain ⟨-, -, hs⟩ := Ftr_supp B σ hℓ a c hz
      have hdiag : ∀ β : Fin ℓ, (∀ v ∈ e.1, blockOf σ v = β) →
          costW σ e * Ftr B σ hℓ a c e ^ 2 ≤ ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 *
          (if IsBetween (auxSet σ a) (reserveSet σ c) e then Ftr B σ hℓ a c e ^ 2 else 0) := by
        intro β hβ; rw [costW_zero_of_block σ β hβ, zero_mul]; exact hR
      rcases hs with hs | hs | ⟨u, w, he', hu, hw⟩
      · exact hdiag a (fun v hv => block_reserve σ (hs v hv))
      · exact hdiag c (fun v hv => block_reserve σ (hs v hv))
      · rcases Finset.mem_union.1 hw with h' | h'
        · refine hdiag a (fun v hv => ?_)
          rw [he', Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact block_aux σ hu
          · exact block_reserve σ h'
        · have hb : IsBetween (auxSet σ a) (reserveSet σ c) e := ⟨u, w, he', hu, h'⟩
          rw [if_pos hb]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hm : e.1.map (blockOf σ) = s(a, c) := by
            rw [he', Sym2.map_pair_eq, block_aux σ hu, block_reserve σ h']
          unfold costW
          rw [hm]
          split_ifs
          · positivity
          · simp [symDist]
    calc ∑ e, costW σ e * Ftr B σ hℓ a c e ^ 2 ≤ ∑ e, ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 *
          (if IsBetween (auxSet σ a) (reserveSet σ c) e then Ftr B σ hℓ a c e ^ 2 else 0) :=
          Finset.sum_le_sum (fun e _ => hpt e)
      _ = ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 * ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ},
          (if IsBetween (auxSet σ a) (reserveSet σ c) e.1 then f e ^ 2 else 0) := by
          rw [← Finset.mul_sum, conv]
      _ ≤ ((cycDist ℓ a c : ℕ) : ℝ) ^ 8 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := mul_one _

end Trans

section Combin

lemma chain_getD {α : Type*} (Rel : α → α → Prop) (d : α) :
    ∀ (l : List α), l.IsChain Rel → ∀ k, k + 1 < l.length → Rel (l.getD k d) (l.getD (k + 1) d)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | a :: b :: l, h, k, hk => by
    rw [List.isChain_cons_cons] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := chain_getD Rel d (b :: l) h.2 k (by simp at hk ⊢; omega)
      simpa using this

lemma sum_zip_tail {α : Type*} (φ : α × α → ℕ) (d : α) :
    ∀ l : List α, ((l.zip l.tail).map φ).sum =
      ∑ k ∈ range (l.length - 1), φ (l.getD k d, l.getD (k + 1) d)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    have ih := sum_zip_tail φ d (b :: l)
    simp only [List.tail_cons, List.length_cons] at ih ⊢
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

lemma exists_pair {α : Type*} (z : Sym2 α) : ∃ u v, z = s(u, v) := by
  induction z using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl⟩

lemma strict_of_succ {ℓ : ℕ} (i : ℕ → Fin ℓ) (m : ℕ) (h : ∀ k < m, i k < i (k + 1)) :
    ∀ p q, p < q → q ≤ m → i p < i q := by
  intro p q
  induction q with
  | zero => intro hpq; omega
  | succ q ih =>
    intro hpq hq
    rcases Nat.lt_succ_iff_lt_or_eq.1 hpq with h' | h'
    · exact lt_trans (ih h' (by omega)) (h q (by omega))
    · subst h'; exact h p (by omega)

lemma inj_of_succ {ℓ : ℕ} (i : ℕ → Fin ℓ) (m : ℕ) (h : ∀ k < m, i k < i (k + 1)) :
    ∀ p q, p ≤ m → q ≤ m → i p = i q → p = q := by
  intro p q hp hq hpq
  rcases lt_trichotomy p q with h' | h' | h'
  · exact absurd hpq (ne_of_lt (strict_of_succ i m h p q h' hq))
  · exact h'
  · exact absurd hpq.symm (ne_of_lt (strict_of_succ i m h q p h' hp))

lemma le_val_of_succ {ℓ : ℕ} (i : ℕ → Fin ℓ) (m : ℕ) (h : ∀ k < m, i k < i (k + 1)) :
    ∀ k ≤ m, k ≤ (i k : ℕ) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : (i k : ℕ) < (i (k + 1) : ℕ) := h k (by omega)
    omega

lemma card_le_two {ℓ : ℕ} (i : ℕ → Fin ℓ) (m : ℕ)
    (hinj : ∀ p q, p ≤ m → q ≤ m → i p = i q → p = q) (β : Fin ℓ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ m + 1 ∧ (β = i (j - 1) ∨ β = i (min j m))) : J.card ≤ 2 := by
  rcases J.eq_empty_or_nonempty with h | ⟨j0, hj0⟩
  · simp [h]
  obtain ⟨q, hqm, hq⟩ : ∃ q, q ≤ m ∧ β = i q := by
    obtain ⟨h1, h2⟩ := hJ j0 hj0
    rcases h2 with h2 | h2
    · exact ⟨j0 - 1, by omega, h2⟩
    · exact ⟨min j0 m, by omega, h2⟩
  have hsub : J ⊆ {q, q + 1} := by
    intro j hj
    obtain ⟨h1, h2⟩ := hJ j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h2 with h2 | h2
    · have := hinj q (j - 1) hqm (by omega) (hq ▸ h2)
      omega
    · have := hinj q (min j m) hqm (by omega) (hq ▸ h2)
      omega
  exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

lemma card_le_one' {ℓ : ℕ} (i : ℕ → Fin ℓ) (m : ℕ)
    (hinj : ∀ p q, p ≤ m → q ≤ m → i p = i q → p = q) (β₁ β₂ : Fin ℓ) (hne : β₁ ≠ β₂)
    (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ m + 1 ∧ (β₁ = i (j - 1) ∨ β₁ = i (min j m)) ∧
      (β₂ = i (j - 1) ∨ β₂ = i (min j m))) : J.card ≤ 1 := by
  rcases J.eq_empty_or_nonempty with h | ⟨j0, hj0⟩
  · simp [h]
  have pick : ∀ β : Fin ℓ, (β = i (j0 - 1) ∨ β = i (min j0 m)) → ∃ q, q ≤ m ∧ β = i q := by
    intro β h2
    have h1 := (hJ j0 hj0).1
    rcases h2 with h2 | h2
    · exact ⟨j0 - 1, by omega, h2⟩
    · exact ⟨min j0 m, by omega, h2⟩
  obtain ⟨q₁, hq₁m, hq₁⟩ := pick β₁ (hJ j0 hj0).2.1
  obtain ⟨q₂, hq₂m, hq₂⟩ := pick β₂ (hJ j0 hj0).2.2
  have hq12 : q₁ ≠ q₂ := by rintro rfl; exact hne (hq₁.trans hq₂.symm)
  have hsub : J ⊆ {max q₁ q₂} := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hJ j hj
    simp only [Finset.mem_singleton]
    have e1 : q₁ = j - 1 ∨ q₁ = min j m := by
      rcases h2 with h2 | h2
      · exact Or.inl (hinj _ _ hq₁m (by omega) (hq₁ ▸ h2))
      · exact Or.inr (hinj _ _ hq₁m (by omega) (hq₁ ▸ h2))
    have e2 : q₂ = j - 1 ∨ q₂ = min j m := by
      rcases h3 with h3 | h3
      · exact Or.inl (hinj _ _ hq₂m (by omega) (hq₂ ▸ h3))
      · exact Or.inr (hinj _ _ hq₂m (by omega) (hq₂ ▸ h3))
    omega
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma sq_sum_le_of_card (s : Finset ℕ) (F : ℕ → ℝ) (K : ℕ)
    (hK : (s.filter (fun j => F j ≠ 0)).card ≤ K) :
    (∑ j ∈ s, F j) ^ 2 ≤ K * ∑ j ∈ s, F j ^ 2 := by
  rw [← Finset.sum_filter_of_ne (p := fun j => F j ≠ 0) (fun j _ h => h)]
  rw [← Finset.sum_filter_of_ne (s := s) (f := fun j => F j ^ 2) (p := fun j => F j ≠ 0)
    (fun j _ h => by intro h'; exact h (by rw [h']; ring))]
  refine le_trans sq_sum_le_card_mul_sum_sq ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma sum_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (m + 2), F j = F 0 + ∑ k ∈ range m, F (k + 1) + F (m + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  abel

end Combin

section Main
open Classical
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
  (B : Matrix (Fin N) (EdgeSlot R) ℝ) (σ : Fin ℓ × Fin (t + s + 1) ≃ R)

lemma path_facts (hℓ : 2 ≤ ℓ) (l : List (Fin ℓ)) (hl : IsTransitionPath B σ l) :
    l.getD 0 0 = 0 ∧ l.getD (l.length - 1) 0 = halfBlock ℓ ∧ 1 ≤ l.length - 1 ∧
      ∀ k < l.length - 1, l.getD k 0 < l.getD (k + 1) 0 ∧
        IsTransition B σ (l.getD k 0) (l.getD (k + 1) 0) := by
  obtain ⟨hh, hl', hc⟩ := hl
  have h0 : l.getD 0 0 = 0 := by
    rw [List.head?_eq_getElem?] at hh
    simp [List.getD_eq_getElem?_getD, hh]
  have hm : l.getD (l.length - 1) 0 = halfBlock ℓ := by
    rw [List.getLast?_eq_getElem?] at hl'
    simp [List.getD_eq_getElem?_getD, hl']
  refine ⟨h0, hm, ?_, fun k hk => chain_getD _ 0 l hc k (by omega)⟩
  by_contra h1
  have : l.length - 1 = 0 := by omega
  rw [this, h0] at hm
  exact halfBlock_ne_zero hℓ hm.symm

/-- The pieces of the telescoping decomposition (8). -/
noncomputable def piece (hℓ : 2 ≤ ℓ) (l : List (Fin ℓ)) (j : ℕ) : EdgeSlot R → ℝ :=
  if j = 0 then N0 B σ else if j ≤ l.length - 1 then
    Ftr B σ hℓ (l.getD (j - 1) 0) (l.getD j 0) else Yh B σ

lemma piece_q (hℓ : 2 ≤ ℓ) (l : List (Fin ℓ)) (j : ℕ) {e : EdgeSlot R}
    (he : e.1 = querySym σ) : piece B σ hℓ l j e = 0 := by
  unfold piece
  split_ifs
  · exact N0_q B σ he
  · by_contra h
    exact (Ftr_supp B σ hℓ _ _ h).2.1 he
  · exact Yh_q B σ hℓ he

lemma main_rep (hℓ : 10 ≤ ℓ) (ht : 0 < t) (l : List (Fin ℓ)) (hl : IsTransitionPath B σ l) :
    ∃ g : EdgeSlot R → ℝ, (∑ e, g e • Bᵀ e = colS B (querySym σ)) ∧
      (∀ e : EdgeSlot R, e.1 = querySym σ → g e = 0) ∧
      ∑ e, g e ^ 2 ≤ 2 * (ℓ : ℝ) * (t + s + 1 : ℕ) ∧
      ∑ e, costW σ e * g e ^ 2 ≤ (pathCost ℓ l : ℝ) := by
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨hi0, him, hm1, hch⟩ := path_facts B σ hℓ2 l hl
  set m := l.length - 1 with hm
  set i : ℕ → Fin ℓ := fun k => l.getD k 0 with hi
  have hmono : ∀ k < m, i k < i (k + 1) := fun k hk => (hch k hk).1
  have hinj := inj_of_succ i m hmono
  have hRG0 : ReserveGood B σ 0 (spareX σ) := by
    have := (hch 0 (by omega)).2; rw [hi0] at this; exact this.2.1
  have hRGh : ReserveGood B σ (halfBlock ℓ) (spareX σ) := by
    have := (hch (m - 1) (by omega)).2
    rw [show m - 1 + 1 = m by omega, him] at this; exact this.2.2.1
  set h : ℕ → EdgeSlot R → ℝ := piece B σ hℓ2 l with hh
  have hp0 : h 0 = N0 B σ := by simp [hh, piece]
  have hpk : ∀ k < m, h (k + 1) = Ftr B σ hℓ2 (i k) (i (k + 1)) := by
    intro k hk
    simp only [hh, piece, hi]
    rw [if_neg (by omega), if_pos (by omega)]
    simp
  have hpl : h (m + 1) = Yh B σ := by
    simp only [hh, piece]
    rw [if_neg (by omega), if_neg (by omega)]
  have hblock : ∀ j < m + 2, ∀ e : EdgeSlot R, h j e ≠ 0 →
      ∀ v ∈ e.1, blockOf σ v = i (j - 1) ∨ blockOf σ v = i (min j m) := by
    intro j hj e hne v hv
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hp0] at hne
      left; rw [N0_block B σ hne v hv]; simp only [hi, Nat.zero_sub]; exact hi0.symm
    rcases Nat.lt_or_ge m j with hjm | hjm
    · have : j = m + 1 := by omega
      subst this
      rw [hpl] at hne
      left; rw [Yh_block B σ hne v hv]; simp only [Nat.add_sub_cancel]; exact him.symm
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [hpk k (by omega)] at hne
      rcases Ftr_block B σ hℓ2 _ _ hne v hv with h' | h'
      · left; rw [h']; simp
      · right; rw [h', min_eq_left hjm]
  refine ⟨fun e => ∑ j ∈ range (m + 2), h j e, ?_, ?_, ?_, ?_⟩
  · -- representation
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm, sum_split (fun j => ∑ e, h j e • Bᵀ e) m, hp0, hpl,
      N0_sum B σ hRG0, Yh_sum B σ hRGh]
    have hmid : ∑ k ∈ range m, ∑ e, h (k + 1) e • Bᵀ e =
        ∑ k ∈ range m, (rootStar B σ (i k) (spareX σ) - rootStar B σ (i (k + 1)) (spareX σ)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hpk k (Finset.mem_range.1 hk)]
      exact (Ftr_spec B σ hℓ2 _ _ (hch k (Finset.mem_range.1 hk)).2).1
    rw [hmid, Finset.sum_range_sub' (fun k => rootStar B σ (i k) (spareX σ))]
    simp only [hi]
    rw [hi0, him]
    simp only [querySym]
    abel
  · intro e he
    exact Finset.sum_eq_zero (fun j _ => piece_q B σ hℓ2 l j he)
  · -- squared norm
    have hpt : ∀ e : EdgeSlot R, (∑ j ∈ range (m + 2), h j e) ^ 2 ≤
        2 * ∑ j ∈ range (m + 2), h j e ^ 2 := by
      intro e
      obtain ⟨u, v, huv⟩ := exists_pair e.1
      have hu : u ∈ e.1 := by rw [huv]; exact Sym2.mem_mk_left u v
      have := sq_sum_le_of_card (range (m + 2)) (fun j => h j e) 2
        (card_le_two i m hinj (blockOf σ u) _ (fun j hj => by
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, hblock j hj.1 e hj.2 u hu⟩))
      exact_mod_cast this
    have hsq : ∀ j ∈ range (m + 2), ∑ e, h j e ^ 2 ≤
        if j = 0 ∨ j = m + 1 then 1 else 2 * (s : ℝ) + 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [if_pos (Or.inl rfl), hp0]; exact N0_sq B σ hRG0
      rcases Nat.lt_or_ge m j with hjm | hjm
      · have : j = m + 1 := by omega
        subst this
        rw [if_pos (Or.inr rfl), hpl]; exact Yh_sq B σ hRGh
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [if_neg (by omega), hpk k (by omega)]
        exact (Ftr_spec B σ hℓ2 _ _ (hch k (by omega)).2).2.1
    have hm2 : 2 * m ≤ ℓ := by
      have := le_val_of_succ i m hmono m le_rfl
      have h2 : (i m : ℕ) = ℓ / 2 := by simp only [hi]; rw [him, halfBlock_val]
      omega
    calc ∑ e, (∑ j ∈ range (m + 2), h j e) ^ 2
        ≤ ∑ e, 2 * ∑ j ∈ range (m + 2), h j e ^ 2 := Finset.sum_le_sum (fun e _ => hpt e)
      _ = 2 * ∑ j ∈ range (m + 2), ∑ e, h j e ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * ∑ j ∈ range (m + 2), (if j = 0 ∨ j = m + 1 then 1 else 2 * (s : ℝ) + 2) := by
          gcongr with j hj; exact hsq j hj
      _ = 2 * (1 + m * (2 * (s : ℝ) + 2) + 1) := by
          rw [sum_split (fun j => if j = 0 ∨ j = m + 1 then (1 : ℝ) else 2 * (s : ℝ) + 2) m]
          rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
          rw [Finset.sum_congr rfl (g := fun _ => 2 * (s : ℝ) + 2) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [if_neg (by omega)])]
          simp [mul_add]
      _ ≤ 2 * (ℓ : ℝ) * (t + s + 1 : ℕ) := by
          have h1 : (2 * m : ℝ) ≤ ℓ := by exact_mod_cast hm2
          have h2 : (10 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
          have h3 : (1 : ℝ) ≤ t := by exact_mod_cast ht
          have hs0 : (0 : ℝ) ≤ s := by positivity
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 2 * s + 2)]
  · -- distance-weighted cost
    have hpt : ∀ e : EdgeSlot R, costW σ e * (∑ j ∈ range (m + 2), h j e) ^ 2 ≤
        costW σ e * ∑ j ∈ range (m + 2), h j e ^ 2 := by
      intro e
      by_cases hc : costW σ e = 0
      · simp [hc]
      obtain ⟨u, v, huv⟩ := exists_pair e.1
      have hu : u ∈ e.1 := by rw [huv]; exact Sym2.mem_mk_left u v
      have hv : v ∈ e.1 := by rw [huv]; exact Sym2.mem_mk_right u v
      have hne : blockOf σ u ≠ blockOf σ v := by
        intro hbe; apply hc; unfold costW
        rw [if_pos]; rw [huv, Sym2.map_pair_eq, hbe]; exact Sym2.mk_isDiag_iff.2 rfl
      have := sq_sum_le_of_card (range (m + 2)) (fun j => h j e) 1
        (card_le_one' i m hinj (blockOf σ u) (blockOf σ v) hne _ (fun j hj => by
          rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, hblock j hj.1 e hj.2 u hu, hblock j hj.1 e hj.2 v hv⟩))
      refine mul_le_mul_of_nonneg_left ?_ (costW_nonneg σ e)
      simpa using this
    have hzero : ∀ (H : EdgeSlot R → ℝ) (β : Fin ℓ),
        (∀ e, H e ≠ 0 → ∀ v ∈ e.1, blockOf σ v = β) → ∑ e, costW σ e * H e ^ 2 = 0 := by
      intro H β hH
      refine Finset.sum_eq_zero (fun e _ => ?_)
      by_cases hz : H e = 0
      · simp [hz]
      · rw [costW_zero_of_block σ β (hH e hz), zero_mul]
    have hcostpath : (pathCost ℓ l : ℝ) =
        ∑ k ∈ range m, ((cycDist ℓ (i k) (i (k + 1)) : ℕ) : ℝ) ^ 8 := by
      unfold pathCost
      rw [sum_zip_tail _ (0 : Fin ℓ) l]
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [cycDist_comm]
    calc ∑ e, costW σ e * (∑ j ∈ range (m + 2), h j e) ^ 2
        ≤ ∑ e, costW σ e * ∑ j ∈ range (m + 2), h j e ^ 2 :=
          Finset.sum_le_sum (fun e _ => hpt e)
      _ = ∑ j ∈ range (m + 2), ∑ e, costW σ e * h j e ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ e, costW σ e * h 0 e ^ 2 + ∑ k ∈ range m, ∑ e, costW σ e * h (k + 1) e ^ 2 +
          ∑ e, costW σ e * h (m + 1) e ^ 2 :=
          sum_split (fun j => ∑ e, costW σ e * h j e ^ 2) m
      _ ≤ 0 + ∑ k ∈ range m, ((cycDist ℓ (i k) (i (k + 1)) : ℕ) : ℝ) ^ 8 + 0 := by
          rw [hp0, hpl, hzero (N0 B σ) 0 (fun e he => N0_block B σ he),
            hzero (Yh B σ) (halfBlock ℓ) (fun e he => Yh_block B σ he)]
          gcongr with k hk
          rw [hpk k (Finset.mem_range.1 hk)]
          exact (Ftr_spec B σ hℓ2 _ _ (hch k (Finset.mem_range.1 hk)).2).2.2
      _ = (pathCost ℓ l : ℝ) := by rw [hcostpath]; ring

end Main

lemma ext0_eq_of {R : Type*} (q : Sym2 R) (G : EdgeSlot R → ℝ) (hG : ∀ e : EdgeSlot R, e.1 = q → G e = 0) :
    ext0 (fun e : EdgeSlot R => e.1 ≠ q) (fun e => G e.1) = G := by
  funext e
  unfold ext0
  split_ifs with h
  · rfl
  · push Not at h; rw [hG e h]

lemma sum_inst_eq {α M : Type*} [AddCommMonoid M] (i1 i2 : Fintype α) (f : α → M) :
    @Finset.sum α M _ (@Finset.univ α i1) f = @Finset.sum α M _ (@Finset.univ α i2) f := by
  congr; exact Subsingleton.elim _ _

end WeightedSpectralSketch.LowerBound.QRPAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.QRPAux

theorem solution {ℓ t : ℕ} [NeZero ℓ] (hℓ : 10 ≤ ℓ) (hℓe : Even ℓ) (ht : 0 < t)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * (t + 10 ^ 8 * t + 1))
    {N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ) (hB : IsIncidence B)
    (hN : (N : ℝ) ≤ (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ) * t / 10 ^ 9) :
    ∃ (E : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) → Prop)
      (f : ∀ σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R, {e : EdgeSlot R // e.1 ≠ querySym σ} → ℝ),
      999 / 1000 ≤ prob E ∧
      (∀ σ, ¬ E σ → ∀ e, f σ e = 0) ∧
      (∀ σ, E σ → colS B (querySym σ) = ∑ e, f σ e • Bᵀ e.1) ∧
      (∀ σ e, Bᵀ e.1 = 0 → f σ e = 0) ∧
      (∀ σ, ∑ e, f σ e ^ 2 ≤ 2 * (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ)) ∧
      condAvg E (fun σ => ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, if (e.1.1.map (blockOf σ)).IsDiag then 0 else
        ((symDist ℓ (e.1.1.map (blockOf σ)) : ℝ) ^ 8 * f σ e ^ 2)) ≤ 25 * ℓ := by
  classical
  obtain ⟨E, path, hE, hpath, hcost⟩ := routing hℓ hℓe ht hR B hB hN
  choose! G hG using (fun σ (hσ : E σ) =>
    main_rep (s := 10 ^ 8 * t) B σ hℓ ht (path σ) (hpath σ hσ))
  have hfG : ∀ σ (e : {e : EdgeSlot R // e.1 ≠ querySym σ}),
      (if E σ then (if Bᵀ e.1 = 0 then 0 else G σ e.1) else 0) ^ 2 ≤ G σ e.1 ^ 2 := by
    intro σ e; split_ifs <;> simp [sq_nonneg]
  refine ⟨E, fun σ e => if E σ then (if Bᵀ e.1 = 0 then 0 else G σ e.1) else 0, hE,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ e; simp [hσ]
  · intro σ hσ
    obtain ⟨h1, h2, -, -⟩ := hG σ hσ
    have e1 : ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ},
        (if E σ then (if Bᵀ e.1 = 0 then 0 else G σ e.1) else 0) • Bᵀ e.1 =
        ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, G σ e.1 • Bᵀ e.1 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [if_pos hσ]; split_ifs with hb
      · rw [hb]; simp
      · rfl
    have e2 : ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, G σ e.1 • Bᵀ e.1 =
        ∑ e : EdgeSlot R, G σ e • Bᵀ e := by
      rw [sum_sub_eq (fun e : EdgeSlot R => e.1 ≠ querySym σ) (fun e => G σ e.1)
        (fun (a : EdgeSlot R) (r : ℝ) => r • (Bᵀ a : Fin N → ℝ)) (by simp),
        ext0_eq_of _ _ h2]
    rw [e1, e2]
    convert h1.symm
  · intro σ e hb; simp [hb]
  · intro σ
    by_cases hσ : E σ
    · obtain ⟨-, h2, h3, -⟩ := hG σ hσ
      refine le_trans (Finset.sum_le_sum (fun e _ => hfG σ e)) ?_
      have e2 : ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, G σ e.1 ^ 2 =
          ∑ e : EdgeSlot R, G σ e ^ 2 := by
        rw [sum_sub_eq (fun e : EdgeSlot R => e.1 ≠ querySym σ) (fun e => G σ e.1)
          (fun (_ : EdgeSlot R) (r : ℝ) => r ^ 2) (by simp), ext0_eq_of _ _ h2]
      rw [e2]
      exact (sum_inst_eq _ _ _).trans_le h3
    · simp only [hσ, if_false]; simp; positivity
  · have hpt : ∀ σ ∈ Finset.univ.filter E,
        (∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, if (e.1.1.map (blockOf σ)).IsDiag then 0 else
          ((symDist ℓ (e.1.1.map (blockOf σ)) : ℝ) ^ 8 *
            (if E σ then (if Bᵀ e.1 = 0 then 0 else G σ e.1) else 0) ^ 2)) ≤
          (pathCost ℓ (path σ) : ℝ) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨-, h2, -, h4⟩ := hG σ hσ.2
      have e3 : ∑ e : {e : EdgeSlot R // e.1 ≠ querySym σ}, costW σ e.1 * G σ e.1 ^ 2 =
          ∑ e : EdgeSlot R, costW σ e * G σ e ^ 2 := by
        rw [sum_sub_eq (fun e : EdgeSlot R => e.1 ≠ querySym σ) (fun e => G σ e.1)
          (fun (a : EdgeSlot R) (r : ℝ) => costW σ a * r ^ 2) (by simp), ext0_eq_of _ _ h2]
      refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) (le_of_eq_of_le e3 ?_)
      · by_cases hd : (e.1.1.map (blockOf σ)).IsDiag
        · simp [costW, hd]
        · simp only [costW, hd, if_false]
          exact mul_le_mul_of_nonneg_left (hfG σ e) (by positivity)
      · exact (sum_inst_eq _ _ _).trans_le h4
    calc _ ≤ condAvg E (fun σ => (pathCost ℓ (path σ) : ℝ)) := by
          unfold condAvg
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
      _ ≤ 25 * ℓ := hcost
