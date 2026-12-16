-- Prove2me | solution 1 for Prove2MeSteinerSailSupersaturation.monochromatic_sail_bound
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:24:23.786801+00:00
-- url     : https://prove2.me/submissions/53d4c4fd-5c2d-4725-8b0b-34243002ba12

import Definitions.hex_c1.hex_6a.Def_Prove2MeSteinerSailSupersaturation
import Mathlib

namespace SailSol

open Prove2MeSteinerSailSupersaturation Finset

variable {n : ℕ} {blocks : Finset (Finset (Fin n))} {color : Finset (Fin n) → Bool}

theorem blk_eq (h : SteinerSystem blocks) {x y : Fin n} (hxy : x ≠ y) {C C' : Finset (Fin n)}
    (hC : C ∈ blocks) (hxC : x ∈ C) (hyC : y ∈ C) (hC' : C' ∈ blocks) (hxC' : x ∈ C')
    (hyC' : y ∈ C') : C = C' := by
  obtain ⟨D, -, hD⟩ := h.2 x y hxy
  exact (hD C ⟨hC, hxC, hyC⟩).trans (hD C' ⟨hC', hxC', hyC'⟩).symm

/-- The colour of the pair `pq`: the colour of its block. -/
noncomputable def pc (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p q : Fin n) : Bool := by
  classical
  exact decide (∃ C ∈ blocks, p ∈ C ∧ q ∈ C ∧ color C = true)

theorem pc_eq (h : SteinerSystem blocks) {p q : Fin n} (hpq : p ≠ q) {C : Finset (Fin n)}
    (hC : C ∈ blocks) (hp : p ∈ C) (hq : q ∈ C) : pc blocks color p q = color C := by
  unfold pc
  cases hc : color C
  · rw [decide_eq_false_iff_not]
    rintro ⟨C', hC', hp', hq', hc'⟩
    rw [blk_eq h hpq hC' hp' hq' hC hp hq, hc] at hc'
    exact Bool.false_ne_true hc'
  · rw [decide_eq_true_iff]; exact ⟨C, hC, hp, hq, hc⟩

theorem pc_symm (p q : Fin n) : pc blocks color p q = pc blocks color q p := by
  unfold pc
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨C, hC, hp, hq, hc⟩; exact ⟨C, hC, hq, hp, hc⟩
  · rintro ⟨C, hC, hp, hq, hc⟩; exact ⟨C, hC, hq, hp, hc⟩

theorem exists_iff_pc (h : SteinerSystem blocks) {p q : Fin n} (hpq : p ≠ q) (c : Bool) :
    (∃ C ∈ blocks, p ∈ C ∧ q ∈ C ∧ color C = c) ↔ pc blocks color p q = c := by
  constructor
  · rintro ⟨C, hC, hp, hq, hc⟩; rw [pc_eq h hpq hC hp hq, hc]
  · intro hc
    obtain ⟨C, ⟨hC, hp, hq⟩, -⟩ := h.2 p q hpq
    exact ⟨C, hC, hp, hq, by rw [← pc_eq (color := color) h hpq hC hp hq, hc]⟩

/-- Red/blue block degree of a point. -/
def bdeg (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool) (x : Fin n)
    (c : Bool) : ℕ := (blocks.filter (fun C => x ∈ C ∧ color C = c)).card

/-- Neighbours of `x` joined by a pair of colour `c`. -/
noncomputable def nbr (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (x : Fin n) (c : Bool) : Finset (Fin n) :=
  univ.filter (fun y => y ≠ x ∧ pc blocks color x y = c)

theorem nbr_card (h : SteinerSystem blocks) (x : Fin n) (c : Bool) :
    (nbr blocks color x c).card = 2 * bdeg blocks color x c := by
  classical
  have hcover : nbr blocks color x c =
      (blocks.filter (fun C => x ∈ C ∧ color C = c)).biUnion (fun C => C.erase x) := by
    ext y
    simp only [nbr, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨hy, hc⟩
      obtain ⟨C, ⟨hC, hx, hyC⟩, -⟩ := h.2 x y (Ne.symm hy)
      exact ⟨C, ⟨hC, hx, by rw [← pc_eq (color := color) h (Ne.symm hy) hC hx hyC, hc]⟩, hy, hyC⟩
    · rintro ⟨C, ⟨hC, hx, hc⟩, hy, hyC⟩
      exact ⟨hy, by rw [pc_eq h (Ne.symm hy) hC hx hyC, hc]⟩
  have hdisj : (↑(blocks.filter (fun C => x ∈ C ∧ color C = c)) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun C => C.erase x) := by
    intro C1 hC1 C2 hC2 hne
    simp only [coe_filter, Set.mem_setOf_eq] at hC1 hC2
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_erase] at hz1 hz2
    exact hne (blk_eq h (Ne.symm hz1.1) hC1.1 hC1.2.1 hz1.2 hC2.1 hC2.2.1 hz2.2)
  rw [hcover, card_biUnion hdisj, bdeg, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun C hC => ?_
  rw [mem_filter] at hC
  rw [card_erase_of_mem hC.2.1, h.1 C hC.1]

theorem nbr_total (x : Fin n) :
    (nbr blocks color x true).card + (nbr blocks color x false).card = n - 1 := by
  classical
  have hu : nbr blocks color x true ∪ nbr blocks color x false = univ.erase x := by
    ext y; simp only [nbr, mem_union, mem_filter, mem_univ, true_and, mem_erase]
    cases pc blocks color x y <;> simp
  have hd : Disjoint (nbr blocks color x true) (nbr blocks color x false) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [nbr, mem_filter] at h1 h2
    rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
  rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]

theorem bdeg_total (h : SteinerSystem blocks) (x : Fin n) :
    2 * (bdeg blocks color x true + bdeg blocks color x false) = n - 1 := by
  rw [mul_add, ← nbr_card h, ← nbr_card h, nbr_total]

/-- Number of points `q ∈ T` whose pair `pq` has the colour of `T`. -/
noncomputable def jj (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p : Fin n) (T : Finset (Fin n)) : ℕ :=
  ∑ q ∈ T, if pc blocks color p q = color T then 1 else 0

theorem count_outside (h : SteinerSystem blocks) {T : Finset (Fin n)} (hT : T ∈ blocks) {q : Fin n}
    (hq : q ∈ T) :
    (univ.filter (fun p => p ∉ T ∧ pc blocks color p q = color T)).card + 2 =
      (nbr blocks color q (color T)).card := by
  classical
  have hu : univ.filter (fun p => p ∉ T ∧ pc blocks color p q = color T) ∪ T.erase q =
      nbr blocks color q (color T) := by
    ext p
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, nbr]
    constructor
    · rintro (⟨hp, hc⟩ | ⟨hpq, hpT⟩)
      · exact ⟨fun e => hp (e ▸ hq), by rw [pc_symm]; exact hc⟩
      · exact ⟨hpq, pc_eq h (Ne.symm hpq) hT hq hpT⟩
    · rintro ⟨hpq, hc⟩
      by_cases hpT : p ∈ T
      · exact Or.inr ⟨hpq, hpT⟩
      · exact Or.inl ⟨hpT, by rw [pc_symm]; exact hc⟩
  have hd : Disjoint (univ.filter (fun p => p ∉ T ∧ pc blocks color p q = color T)) (T.erase q) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [mem_filter] at h1; exact h1.2.1 (mem_of_mem_erase h2)
  rw [← hu, card_union_of_disjoint hd, card_erase_of_mem hq, h.1 T hT]

theorem swap_sum (G : Fin n → Finset (Fin n) → ℤ) :
    ∑ T ∈ blocks, ∑ q ∈ T, G q T = ∑ q, ∑ T ∈ blocks.filter (q ∈ ·), G q T := by
  classical
  have : ∀ T : Finset (Fin n), ∑ q ∈ T, G q T = ∑ q, if q ∈ T then G q T else 0 := by
    intro T; rw [← sum_filter]; congr 1; ext; simp
  rw [sum_congr rfl fun T _ => this T, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter]

theorem color_split (q : Fin n) (g : Bool → ℤ) :
    ∑ T ∈ blocks.filter (q ∈ ·), g (color T) =
      (bdeg blocks color q true : ℤ) * g true + (bdeg blocks color q false : ℤ) * g false := by
  classical
  rw [← sum_filter_add_sum_filter_not _ (fun T => color T = true), filter_filter, filter_filter]
  have e2 : blocks.filter (fun T => q ∈ T ∧ ¬ color T = true) =
      blocks.filter (fun T => q ∈ T ∧ color T = false) := filter_congr fun T _ => by simp
  rw [e2]
  have e1 : ∑ T ∈ blocks.filter (fun T => q ∈ T ∧ color T = true), g (color T) =
      ∑ T ∈ blocks.filter (fun T => q ∈ T ∧ color T = true), g true :=
    sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2.2]
  have e3 : ∑ T ∈ blocks.filter (fun T => q ∈ T ∧ color T = false), g (color T) =
      ∑ T ∈ blocks.filter (fun T => q ∈ T ∧ color T = false), g false :=
    sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2.2]
  rw [e1, e3, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rfl

/-- `J = Σ_{p ∉ T} j(p,T)`. -/
noncomputable def jz (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p : Fin n) (T : Finset (Fin n)) : ℤ :=
  if p ∈ T then 0 else (jj blocks color p T : ℤ)

theorem J_eq (h : SteinerSystem blocks) :
    ∑ p, ∑ T ∈ blocks, jz blocks color p T =
      ∑ q, ((bdeg blocks color q true : ℤ) * (2 * bdeg blocks color q true - 2) +
        (bdeg blocks color q false : ℤ) * (2 * bdeg blocks color q false - 2)) := by
  classical
  rw [sum_comm]
  have step1 : ∀ T ∈ blocks, ∑ p, jz blocks color p T =
      ∑ q ∈ T, (2 * (bdeg blocks color q (color T) : ℤ) - 2) := by
    intro T hT
    have : ∀ p, jz blocks color p T =
        ∑ q ∈ T, (if p ∉ T ∧ pc blocks color p q = color T then (1 : ℤ) else 0) := by
      intro p; unfold jz jj
      by_cases hp : p ∈ T
      · simp [hp]
      · simp [hp]
    rw [sum_congr rfl fun p _ => this p, sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_boole]
    have := count_outside (color := color) h hT hq
    rw [nbr_card h] at this
    have : ((univ.filter (fun p => p ∉ T ∧ pc blocks color p q = color T)).card : ℤ) + 2 =
        2 * (bdeg blocks color q (color T) : ℤ) := by exact_mod_cast this
    linarith
  rw [sum_congr rfl step1, swap_sum (fun q T => 2 * (bdeg blocks color q (color T) : ℤ) - 2)]
  refine sum_congr rfl fun q _ => ?_
  exact color_split (color := color) q (fun c => 2 * (bdeg blocks color q c : ℤ) - 2)

def ind (y : Fin n) (T : Finset (Fin n)) : ℤ := if y ∈ T then 1 else 0

theorem pair_out (h : SteinerSystem blocks) (p : Fin n) {x y : Fin n}
    (hx : x ∈ nbr blocks color p true) (hy : y ∈ nbr blocks color p false) :
    ∑ T ∈ blocks, (if p ∈ T then 0 else 1) * (ind x T * ind y T) = 1 := by
  simp only [nbr, mem_filter, mem_univ, true_and] at hx hy
  have hxy : x ≠ y := by
    rintro rfl; rw [hx.2] at hy; exact Bool.noConfusion hy.2
  obtain ⟨C, ⟨hC, hxC, hyC⟩, huniq⟩ := h.2 x y hxy
  have hpC : p ∉ C := by
    intro hpC
    have e1 := pc_eq (color := color) h (Ne.symm hx.1) hC hpC hxC
    have e2 := pc_eq (color := color) h (Ne.symm hy.1) hC hpC hyC
    rw [hx.2] at e1; rw [hy.2, ← e1] at e2; exact Bool.noConfusion e2
  rw [sum_eq_single C]
  · simp [ind, hpC, hxC, hyC]
  · intro T hT hne
    unfold ind
    by_cases hxT : x ∈ T
    · by_cases hyT : y ∈ T
      · exact absurd (huniq T ⟨hT, hxT, hyT⟩) hne
      · simp [hyT]
    · simp [hxT]
  · intro h'; exact absurd hC h'

noncomputable def mz (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p : Fin n) (T : Finset (Fin n)) : ℤ :=
  (if p ∈ T then 0 else 1) *
    ((∑ x ∈ nbr blocks color p true, ind x T) * (∑ y ∈ nbr blocks color p false, ind y T))

theorem M_eq (h : SteinerSystem blocks) (p : Fin n) :
    ∑ T ∈ blocks, mz blocks color p T =
      ((nbr blocks color p true).card : ℤ) * (nbr blocks color p false).card := by
  have e : ∀ T, mz blocks color p T = ∑ x ∈ nbr blocks color p true,
      ∑ y ∈ nbr blocks color p false, (if p ∈ T then 0 else 1) * (ind x T * ind y T) := by
    intro T; unfold mz; rw [sum_mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]
  rw [sum_congr rfl fun T _ => e T, sum_comm]
  have hx' : ∀ x ∈ nbr blocks color p true, ∑ T ∈ blocks, ∑ y ∈ nbr blocks color p false,
      (if p ∈ T then 0 else 1) * (ind x T * ind y T) = ∑ y ∈ nbr blocks color p false, (1 : ℤ) := by
    intro x hx; rw [sum_comm]; exact sum_congr rfl fun y hy => pair_out h p hx hy
  rw [sum_congr rfl hx']
  simp

noncomputable def sind (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p : Fin n) (T : Finset (Fin n)) : ℤ :=
  if p ∈ T then 0 else if jj blocks color p T = 1 then 1 else 0

noncomputable def lind (blocks : Finset (Finset (Fin n))) (color : Finset (Fin n) → Bool)
    (p : Fin n) (T : Finset (Fin n)) : ℤ :=
  if p ∈ T then 0 else if jj blocks color p T = 3 then 1 else 0

theorem sum_ind_eq (S T : Finset (Fin n)) :
    ∑ x ∈ S, ind x T = ∑ x ∈ T, if x ∈ S then (1 : ℤ) else 0 := by
  classical
  unfold ind
  rw [sum_boole, sum_boole]
  congr 2
  ext x; simp [and_comm]

theorem bool_id (x y z c : Bool) :
    ((if (if x = c then 1 else 0) + ((if y = c then 1 else 0) + (if z = c then 1 else 0)) = 1
        then 1 else 0 : ℤ) -
      3 * (if (if x = c then 1 else 0) + ((if y = c then 1 else 0) + (if z = c then 1 else 0)) = 3
        then 1 else 0)) =
    ((if x = true then 1 else 0) + ((if y = true then 1 else 0) + (if z = true then 1 else 0))) *
      ((if x = false then 1 else 0) + ((if y = false then 1 else 0) + (if z = false then 1 else 0))) -
      (((if x = c then 1 else 0) + ((if y = c then 1 else 0) + (if z = c then 1 else 0)) : ℕ) : ℤ) := by
  cases x <;> cases y <;> cases z <;> cases c <;> decide

theorem local_id (h : SteinerSystem blocks) {T : Finset (Fin n)} (hT : T ∈ blocks) (p : Fin n) :
    sind blocks color p T - 3 * lind blocks color p T = mz blocks color p T - jz blocks color p T := by
  classical
  by_cases hp : p ∈ T
  · simp [sind, lind, mz, jz, hp]
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (h.1 T hT)
  have hpa : a ≠ p := fun e => hp (by simp [e])
  have hpb : b ≠ p := fun e => hp (by simp [e])
  have hpc : c ≠ p := fun e => hp (by simp [e])
  unfold sind lind mz jz jj
  simp only [hp, if_false, one_mul]
  rw [sum_ind_eq, sum_ind_eq]
  have ha : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  rw [sum_insert ha, sum_insert hb, sum_singleton, sum_insert ha, sum_insert hb, sum_singleton,
    sum_insert ha, sum_insert hb, sum_singleton]
  simp only [nbr, mem_filter, mem_univ, true_and, hpa, hpb, hpc, ne_eq, not_false_eq_true]
  exact bool_id _ _ _ _

theorem jj_le (h : SteinerSystem blocks) {T : Finset (Fin n)} (hT : T ∈ blocks) (p : Fin n) :
    jj blocks color p T ≤ 3 := by
  unfold jj
  calc _ ≤ ∑ q ∈ T, 1 := sum_le_sum fun q _ => by split_ifs <;> simp
    _ = 3 := by rw [sum_const, h.1 T hT]; rfl

theorem all_iff (h : SteinerSystem blocks) {T : Finset (Fin n)} (hT : T ∈ blocks) {p : Fin n}
    (hp : p ∉ T) :
    (∀ q ∈ T, ∃ C ∈ blocks, p ∈ C ∧ q ∈ C ∧ color C = color T) ↔ jj blocks color p T = 3 := by
  classical
  have e : jj blocks color p T = (T.filter (fun q => pc blocks color p q = color T)).card := by
    unfold jj; rw [card_filter]
  rw [e, ← h.1 T hT, card_filter_eq_iff]
  refine forall₂_congr fun q hq => ?_
  exact exists_iff_pc h (fun e => hp (by rw [e]; exact hq)) _

theorem sail_eq (h : SteinerSystem blocks) :
    (sailCount blocks color : ℤ) = ∑ p, ∑ T ∈ blocks, lind blocks color p T := by
  classical
  unfold sailCount
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun T hT => ?_
  unfold lind
  by_cases hp : p ∈ T
  · simp [hp]
  · rw [if_neg hp]
    by_cases hj : jj blocks color p T = 3
    · rw [if_pos hj, if_pos ⟨hp, (all_iff h hT hp).2 hj⟩]
    · rw [if_neg hj, if_neg (fun hc => hj ((all_iff h hT hp).1 hc.2))]

theorem parity9 : ∀ x11 x12 x13 x21 x22 x23 x31 x32 x33 : Bool,
    ((if x11 = true then 1 else 0) + ((if x12 = true then 1 else 0) + (if x13 = true then 1 else 0))) % 2 = 1 ∨
    ((if x21 = true then 1 else 0) + ((if x22 = true then 1 else 0) + (if x23 = true then 1 else 0))) % 2 = 1 ∨
    ((if x31 = true then 1 else 0) + ((if x32 = true then 1 else 0) + (if x33 = true then 1 else 0))) % 2 = 1 ∨
    ((if x11 = false then 1 else 0) + ((if x21 = false then 1 else 0) + (if x31 = false then 1 else 0))) % 2 = 1 ∨
    ((if x12 = false then 1 else 0) + ((if x22 = false then 1 else 0) + (if x32 = false then 1 else 0))) % 2 = 1 ∨
    ((if x13 = false then 1 else 0) + ((if x23 = false then 1 else 0) + (if x33 = false then 1 else 0))) % 2 = 1 := by
  decide

theorem parity (h : SteinerSystem blocks) {T U : Finset (Fin n)} (hT : T ∈ blocks) (hU : U ∈ blocks)
    (hcT : color T = true) (hcU : color U = false) :
    (∃ p ∈ U, jj blocks color p T % 2 = 1) ∨ (∃ q ∈ T, jj blocks color q U % 2 = 1) := by
  classical
  obtain ⟨t1, t2, t3, h12, h13, h23, rfl⟩ := card_eq_three.1 (h.1 T hT)
  obtain ⟨u1, u2, u3, g12, g13, g23, rfl⟩ := card_eq_three.1 (h.1 U hU)
  have ht : t1 ∉ ({t2, t3} : Finset (Fin n)) := by simp [h12, h13]
  have ht' : t2 ∉ ({t3} : Finset (Fin n)) := by simp [h23]
  have hu : u1 ∉ ({u2, u3} : Finset (Fin n)) := by simp [g12, g13]
  have hu' : u2 ∉ ({u3} : Finset (Fin n)) := by simp [g23]
  unfold jj
  simp only [sum_insert ht, sum_insert ht', sum_singleton, sum_insert hu, sum_insert hu', hcT, hcU,
    exists_mem_insert, mem_singleton, exists_eq_left]
  simp only [pc_symm (blocks := blocks) (color := color) t1, pc_symm (blocks := blocks) (color := color) t2,
    pc_symm (blocks := blocks) (color := color) t3]
  rcases parity9 (pc blocks color u1 t1) (pc blocks color u1 t2) (pc blocks color u1 t3)
    (pc blocks color u2 t1) (pc blocks color u2 t2) (pc blocks color u2 t3)
    (pc blocks color u3 t1) (pc blocks color u3 t2) (pc blocks color u3 t3) with
    e | e | e | e | e | e
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inr e))
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))

theorem sind_lind_nonneg (p : Fin n) (T : Finset (Fin n)) :
    0 ≤ sind blocks color p T ∧ 0 ≤ lind blocks color p T := by
  unfold sind lind; constructor <;> split_ifs <;> simp

theorem pairs_bound (h : SteinerSystem blocks) (hn : 1 ≤ n) :
    2 * (((blocks.filter (fun C => color C = true)).card : ℤ) *
        (blocks.filter (fun C => color C = false)).card) ≤
      2 * ∑ q, (bdeg blocks color q true : ℤ) * bdeg blocks color q false +
        ((n : ℤ) - 1) * ∑ p, ∑ T ∈ blocks, (sind blocks color p T + lind blocks color p T) := by
  classical
  set RB := (blocks.filter (fun C => color C = true)) ×ˢ (blocks.filter (fun C => color C = false))
    with hRB
  set O := (univ ×ˢ blocks).filter
    (fun pX : Fin n × Finset (Fin n) => pX.1 ∉ pX.2 ∧ jj blocks color pX.1 pX.2 % 2 = 1) with hO
  have hOcard : (O.card : ℤ) = ∑ p, ∑ T ∈ blocks, (sind blocks color p T + lind blocks color p T) := by
    rw [hO, card_filter, sum_product]; push_cast
    refine sum_congr rfl fun p _ => sum_congr rfl fun T hT => ?_
    unfold sind lind
    by_cases hp : p ∈ T
    · simp [hp]
    · have := jj_le (color := color) h hT p
      simp only [hp, not_false_eq_true, true_and, if_false]
      interval_cases (jj blocks color p T) <;> simp
  have hsplit := card_filter_add_card_filter_not (s := RB)
    (fun TU : Finset (Fin n) × Finset (Fin n) => Disjoint TU.1 TU.2)
  have hF1 : (RB.filter (fun TU => ¬ Disjoint TU.1 TU.2)).card ≤
      ∑ q, bdeg blocks color q true * bdeg blocks color q false := by
    calc _ ≤ (univ.biUnion (fun q => (blocks.filter (fun C => q ∈ C ∧ color C = true)) ×ˢ
          (blocks.filter (fun C => q ∈ C ∧ color C = false)))).card := by
          apply card_le_card
          intro TU hTU
          rw [mem_filter, hRB, mem_product, mem_filter, mem_filter] at hTU
          obtain ⟨⟨⟨hT, hcT⟩, hU, hcU⟩, hnd⟩ := hTU
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨q, hqT, hqU⟩ := hnd
          rw [mem_biUnion]
          exact ⟨q, mem_univ _, mem_product.2 ⟨mem_filter.2 ⟨hT, hqT, hcT⟩, mem_filter.2 ⟨hU, hqU, hcU⟩⟩⟩
      _ ≤ ∑ q, ((blocks.filter (fun C => q ∈ C ∧ color C = true)) ×ˢ
          (blocks.filter (fun C => q ∈ C ∧ color C = false))).card := card_biUnion_le
      _ = _ := by simp only [card_product, bdeg]
  have hF2 : 2 * (RB.filter (fun TU => Disjoint TU.1 TU.2)).card ≤ O.card * (n - 1) := by
    set fib : Fin n × Finset (Fin n) → Finset (Finset (Fin n) × Finset (Fin n)) := fun pX =>
      ({pX.2} ×ˢ blocks.filter (fun C => pX.1 ∈ C ∧ color C = false)) ∪
        (blocks.filter (fun C => pX.1 ∈ C ∧ color C = true) ×ˢ {pX.2}) with hfib
    have hsub : RB.filter (fun TU => Disjoint TU.1 TU.2) ⊆ O.biUnion fib := by
      intro TU hTU
      rw [mem_filter, hRB, mem_product, mem_filter, mem_filter] at hTU
      obtain ⟨⟨⟨hT, hcT⟩, hU, hcU⟩, hd⟩ := hTU
      rw [mem_biUnion]
      rcases parity h hT hU hcT hcU with ⟨p, hpU, hodd⟩ | ⟨q, hqT, hodd⟩
      · refine ⟨(p, TU.1), ?_, ?_⟩
        · rw [hO, mem_filter, mem_product]
          exact ⟨⟨mem_univ _, hT⟩, fun hpT => Finset.disjoint_left.1 hd hpT hpU, hodd⟩
        · rw [hfib, mem_union]; left
          rw [mem_product, mem_singleton, mem_filter]
          exact ⟨rfl, hU, hpU, hcU⟩
      · refine ⟨(q, TU.2), ?_, ?_⟩
        · rw [hO, mem_filter, mem_product]
          exact ⟨⟨mem_univ _, hU⟩, fun hqU => Finset.disjoint_left.1 hd hqT hqU, hodd⟩
        · rw [hfib, mem_union]; right
          rw [mem_product, mem_singleton, mem_filter]
          exact ⟨⟨hT, hqT, hcT⟩, rfl⟩
    have hfibc : ∀ pX ∈ O, 2 * (fib pX).card ≤ n - 1 := by
      intro pX _
      have h1 := card_union_le ({pX.2} ×ˢ blocks.filter (fun C => pX.1 ∈ C ∧ color C = false))
        (blocks.filter (fun C => pX.1 ∈ C ∧ color C = true) ×ˢ {pX.2})
      rw [card_product, card_product, card_singleton] at h1
      have h2 := bdeg_total (color := color) h pX.1
      unfold bdeg at h2
      simp only [hfib]
      omega
    calc 2 * (RB.filter (fun TU => Disjoint TU.1 TU.2)).card ≤ 2 * (O.biUnion fib).card := by
          have := card_le_card hsub; omega
      _ ≤ 2 * ∑ pX ∈ O, (fib pX).card := by
          have := card_biUnion_le (s := O) (t := fib); omega
      _ = ∑ pX ∈ O, 2 * (fib pX).card := by rw [mul_sum]
      _ ≤ ∑ pX ∈ O, (n - 1) := sum_le_sum hfibc
      _ = O.card * (n - 1) := by rw [sum_const, smul_eq_mul]
  have hRBc : RB.card = (blocks.filter (fun C => color C = true)).card *
      (blocks.filter (fun C => color C = false)).card := card_product _ _
  have key : 2 * RB.card ≤ 2 * ∑ q, bdeg blocks color q true * bdeg blocks color q false +
      O.card * (n - 1) := by omega
  rw [hRBc] at key
  have key' := (Nat.cast_le (α := ℤ)).2 key
  push_cast [Nat.cast_sub hn] at key'
  rw [← hOcard]
  linarith

theorem bsum (h : SteinerSystem blocks) (c : Bool) :
    ∑ q, (bdeg blocks color q c : ℤ) = 3 * (blocks.filter (fun C => color C = c)).card := by
  classical
  unfold bdeg
  simp only [card_filter]
  push_cast
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  by_cases hc : color C = c
  · simp only [hc, and_true, if_true]
    rw [sum_boole, filter_mem_eq_inter, univ_inter, h.1 C hC]; simp
  · simp [hc]

theorem main (n : ℕ) (hn : 1 < n) (blocks : Finset (Finset (Fin n)))
    (h : SteinerSystem blocks) (color : Finset (Fin n) → Bool) :
    let N : ℤ := n
    (294*N-288) * (sailCount blocks color : ℤ) ≥ N*(N-1)*(N*(N-3)-81*(N-1)) := by
  intro N
  set r : Fin n → ℤ := fun q => bdeg blocks color q true with hr
  set b : Fin n → ℤ := fun q => bdeg blocks color q false with hb
  set S := ∑ p, ∑ T ∈ blocks, sind blocks color p T with hS
  set L := ∑ p, ∑ T ∈ blocks, lind blocks color p T with hL
  set Q := ∑ q, (r q - b q) ^ 2 with hQ
  set R : ℤ := ((blocks.filter (fun C => color C = true)).card : ℤ) with hR
  set Bl : ℤ := ((blocks.filter (fun C => color C = false)).card : ℤ) with hBl
  rw [sail_eq h]
  have hN : (2 : ℤ) ≤ N := by simp only [N]; exact_mod_cast hn
  have hrb : ∀ q, 2 * (r q + b q) = N - 1 := by
    intro q
    have := bdeg_total (color := color) h q
    simp only [hr, hb, N]
    have h' : ((2 * (bdeg blocks color q true + bdeg blocks color q false) : ℕ) : ℤ) =
        ((n - 1 : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h'
    exact h'
  have hSnn : 0 ≤ S := sum_nonneg fun p _ => sum_nonneg fun T _ => (sind_lind_nonneg p T).1
  have hLnn : 0 ≤ L := sum_nonneg fun p _ => sum_nonneg fun T _ => (sind_lind_nonneg p T).2
  have hid : S - 3 * L = N * (N - 1) - 2 * Q := by
    have e1 : S - 3 * L = ∑ p, ∑ T ∈ blocks, (mz blocks color p T - jz blocks color p T) := by
      rw [hS, hL, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun T hT => local_id h hT p
    rw [e1]
    simp only [sum_sub_distrib]
    rw [J_eq h, sum_congr rfl fun p _ => M_eq h p]
    simp only [nbr_card h]
    push_cast
    rw [← sum_sub_distrib]
    have e2 : ∀ q, (2 * (bdeg blocks color q true : ℤ)) * (2 * (bdeg blocks color q false : ℤ)) -
        ((bdeg blocks color q true : ℤ) * (2 * bdeg blocks color q true - 2) +
          (bdeg blocks color q false : ℤ) * (2 * bdeg blocks color q false - 2)) =
        (N - 1) - 2 * (r q - b q) ^ 2 := by
      intro q; have := hrb q; simp only [hr, hb] at this ⊢; nlinarith
    rw [sum_congr rfl fun q _ => e2 q, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← mul_sum, hQ]
    simp only [nsmul_eq_mul, N]
  have hsr : ∑ q, r q = 3 * R := bsum h true
  have hsb : ∑ q, b q = 3 * Bl := bsum h false
  have hRB6 : 6 * (R + Bl) = N * (N - 1) := by
    have : ∑ q, 2 * (r q + b q) = ∑ q : Fin n, (N - 1) := sum_congr rfl fun q _ => hrb q
    rw [← mul_sum, sum_add_distrib, hsr, hsb, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    simp only [N] at this ⊢
    linarith
  have hCS : 9 * (R - Bl) ^ 2 ≤ N * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun q => r q - b q)
    rw [sum_sub_distrib, hsr, hsb, card_univ, Fintype.card_fin] at this
    simp only [N, hQ]
    nlinarith
  have hpairs := pairs_bound (color := color) h (by omega)
  rw [← hR, ← hBl] at hpairs
  simp only [sum_add_distrib] at hpairs
  rw [← hS, ← hL] at hpairs
  have hrb16 : 16 * ∑ q, r q * b q ≤ N * (N - 1) ^ 2 := by
    have : ∀ q, 16 * (r q * b q) ≤ (N - 1) ^ 2 := by
      intro q; have := hrb q; nlinarith [sq_nonneg (r q - b q)]
    calc 16 * ∑ q, r q * b q = ∑ q, 16 * (r q * b q) := by rw [mul_sum]
      _ ≤ ∑ q : Fin n, (N - 1) ^ 2 := sum_le_sum fun q _ => this q
      _ = N * (N - 1) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpairs' : 2 * (R * Bl) ≤ 2 * ∑ q, r q * b q + (N - 1) * (S + L) := hpairs
  have hSL : S + L ≤ 4 * L + N * (N - 1) := by nlinarith [sum_nonneg (fun q (_ : q ∈ (univ : Finset (Fin n))) => sq_nonneg (r q - b q))]
  have hQ2 : 2 * Q ≤ N * (N - 1) + 3 * L := by linarith
  have h1 : (N - 1) * (S + L) ≤ (N - 1) * (4 * L + N * (N - 1)) :=
    mul_le_mul_of_nonneg_left hSL (by linarith)
  have h2 : 4 * (N * Q) ≤ 2 * N * (N * (N - 1) + 3 * L) := by nlinarith
  have h3 : 144 * (R * Bl) = 36 * (R + Bl) ^ 2 - 36 * (R - Bl) ^ 2 := by ring
  have h4 : 36 * (R + Bl) ^ 2 = (N * (N - 1)) ^ 2 := by rw [← hRB6]; ring
  nlinarith

end SailSol

theorem solution (n : ℕ) (hn : 1 < n) (blocks : Finset (Finset (Fin n)))
    (h : Prove2MeSteinerSailSupersaturation.SteinerSystem blocks) (color : Finset (Fin n) → Bool) :
    let N : ℤ := n
    (294*N-288) * (Prove2MeSteinerSailSupersaturation.sailCount blocks color : ℤ) ≥
      N*(N-1)*(N*(N-3)-81*(N-1)) :=
  SailSol.main n hn blocks h color
