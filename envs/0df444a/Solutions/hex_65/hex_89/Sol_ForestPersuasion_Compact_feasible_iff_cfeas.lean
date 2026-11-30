-- Prove2me | solution 1 for ForestPersuasion.Compact.feasible_iff_cfeas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:31:57.556648+00:00
-- url     : https://prove2.me/submissions/a4581ae8-a913-478d-8edf-f7ccbb82d31c

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP

namespace ForestPersuasion.Compact.FIAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

theorem fi_sum_ite_irrel {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (d : ι → Decidable p)
    (f : ι → ℝ) : ∑ i, @ite _ p (d i) (f i) 0 = if p then ∑ i, f i else 0 := by
  by_cases hp : p <;> simp [hp]

variable (R : RawInstance) (x : Var R.n → ℝ)

theorem ev_start (j : Fin (R.n+1)) (a : St R.n) (c : Fin (R.n+1)) :
    ∑ v, (coefZ R (.start j a c) v : ℝ) * x v = if c ≠ 0 then x (vW j 0 a c) else 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and]

theorem ev_finish (j : Fin (R.n+1)) (a : St R.n) (c : Fin (R.n+1)) :
    ∑ v, (coefZ R (.finish j a c) v : ℝ) * x v =
      x (vW j (Fin.last R.n) a c) - (if c = a.2 then x (vW j 0 a 0) else 0) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, sub_mul,
    Finset.sum_sub_distrib]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

theorem ev_out_child (j : Fin (R.n+1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n+1))
    (h : parentNode R ξ = j) :
    ∑ v, (coefZ R (.out j ξ a c) v : ℝ) * x v =
      (∑ b, x (vY j ξ a c b)) - x (vW j ξ.castSucc a c) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, h]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

theorem ev_out_skip (j : Fin (R.n+1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n+1))
    (h : parentNode R ξ ≠ j) :
    ∑ v, (coefZ R (.out j ξ a c) v : ℝ) * x v =
      x (vW j ξ.succ a c) - x (vW j ξ.castSucc a c) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, h, sub_mul,
    Finset.sum_sub_distrib]

theorem ev_inn_child (j : Fin (R.n+1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n+1))
    (h : parentNode R ξ = j) :
    ∑ v, (coefZ R (.inn j ξ a c) v : ℝ) * x v =
      x (vW j ξ.succ a c) -
        ∑ c', ∑ b, (if c'.val + betaZ R ξ b = c.val then x (vY j ξ a c' b) else 0) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, h]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

theorem ev_inn_skip (j : Fin (R.n+1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n+1))
    (h : parentNode R ξ ≠ j) :
    ∑ v, (coefZ R (.inn j ξ a c) v : ℝ) * x v = 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, h]

theorem ev_ovf (j : Fin (R.n+1)) (ξ : Fin R.n) (a : St R.n) (c : Fin (R.n+1)) (b : St R.n) :
    ∑ v, (coefZ R (.ovf j ξ a c b) v : ℝ) * x v =
      if parentNode R ξ = j ∧ R.n < c.val + betaZ R ξ b then x (vY j ξ a c b) else 0 := by
  by_cases hc : parentNode R ξ = j ∧ R.n < c.val + betaZ R ξ b
  · obtain ⟨h1, h2⟩ := hc
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, h1, h2]
    try simp only [fi_sum_ite_irrel]
    try simp
    try ring
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro v _
    rcases v with _ | _ | ⟨j', ζ, a', c', b'⟩
    · simp [coefZ]
    · simp [coefZ]
    · simp only [coefZ, ind]
      rw [if_neg (by tauto)]
      simp

theorem ev_law (ξ : Fin R.n) (b : St R.n) :
    ∑ v, (coefZ R (.law ξ b) v : ℝ) * x v =
      x (vW ξ.castSucc 0 b 0) - ∑ a, ∑ c, x (vY (parentNode R ξ) ξ a c b) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

theorem ev_mart (ξ : Fin R.n) (b : St R.n) :
    ∑ v, (coefZ R (.mart ξ b) v : ℝ) * x v =
      ∑ a, ∑ c, ((tauN R a.1 : ℝ) - tauN R b.1) * x (vY (parentNode R ξ) ξ a c b) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

theorem ev_rootGrid (a : St R.n) :
    ∑ v, (coefZ R (.rootGrid a) v : ℝ) * x v =
      if 2 ≤ a.1.val then x (vW (Fin.last R.n) 0 a 0) else 0 := by
  by_cases h : 2 ≤ a.1.val
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, h]
    try simp only [fi_sum_ite_irrel]
    try simp
    try ring
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, h]

theorem fin_val_eq_one {n : ℕ} (g : Fin (n + 2)) : g.val = 1 ↔ g = 1 := by
  constructor
  · intro h; ext; simp [h]
  · rintro rfl; simp

theorem ev_prior (w : Bool) :
    ∑ v, (coefZ R (.prior w) v : ℝ) * x v =
      (R.prior.den : ℝ) * ∑ κ, x (vW (Fin.last R.n) 0 ((if w then 1 else 0), κ) 0) := by
  cases w
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, Finset.mul_sum]
    try simp only [fi_sum_ite_irrel]
    try simp
    try ring
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and, fin_val_eq_one,
      Finset.mul_sum]
    try simp only [fi_sum_ite_irrel]
    try simp
    try ring

theorem ev_obj :
    ∑ v, (coefZ R .obj v : ℝ) * x v =
      (bigF R : ℝ) * x vVal - ∑ a, (fN R a.2 : ℝ) * x (vW (Fin.last R.n) 0 a 0) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefZ, ind, ite_and]
  try simp only [fi_sum_ite_irrel]
  try simp
  try ring

end ForestPersuasion.Compact.FIAux

namespace ForestPersuasion.Compact.FIAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

theorem num_eq (q : ℚ) : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm

theorem valid_payoff (I : Instance) (i : Fin I.val.n) :
    0 ≤ I.val.receiverUtility i true true - I.val.receiverUtility i true false ∧
    0 < I.val.receiverUtility i false false - I.val.receiverUtility i false true := by
  have h := I.property.1.2.2.2 i
  simp only [RawInstance.model] at h
  constructor
  · have := h.1
    have : ((I.val.receiverUtility i true true - I.val.receiverUtility i true false : ℚ) : ℝ) ≥ 0 := by
      push_cast; linarith
    exact_mod_cast this
  · have := h.2
    have : ((I.val.receiverUtility i false false - I.val.receiverUtility i false true : ℚ) : ℝ) > 0 := by
      push_cast; linarith
    exact_mod_cast this

theorem tden_eq (R : RawInstance) (i : Fin R.n) :
    (tden R i : ℚ) =
      ((R.receiverUtility i true true - R.receiverUtility i true false) +
        (R.receiverUtility i false false - R.receiverUtility i false true)) *
      (((R.receiverUtility i true true).den : ℚ) * (R.receiverUtility i true false).den) *
      (((R.receiverUtility i false false).den : ℚ) * (R.receiverUtility i false true).den) := by
  simp only [tden]
  push_cast
  simp only [num_eq]
  ring

theorem tnum_eq (R : RawInstance) (i : Fin R.n) :
    (tnum R i : ℚ) =
      (R.receiverUtility i false false - R.receiverUtility i false true) *
      (((R.receiverUtility i true true).den : ℚ) * (R.receiverUtility i true false).den) *
      (((R.receiverUtility i false false).den : ℚ) * (R.receiverUtility i false true).den) := by
  simp only [tnum]
  push_cast
  simp only [num_eq]
  ring

theorem tden_pos (I : Instance) (i : Fin I.val.n) : 0 < tden I.val i := by
  have h := valid_payoff I i
  have : (0 : ℚ) < tden I.val i := by
    rw [tden_eq]
    have d1 : (0 : ℚ) < (I.val.receiverUtility i true true).den := by exact_mod_cast Rat.den_pos _
    have d2 : (0 : ℚ) < (I.val.receiverUtility i true false).den := by exact_mod_cast Rat.den_pos _
    have d3 : (0 : ℚ) < (I.val.receiverUtility i false false).den := by exact_mod_cast Rat.den_pos _
    have d4 : (0 : ℚ) < (I.val.receiverUtility i false true).den := by exact_mod_cast Rat.den_pos _
    have : (0 : ℚ) < (I.val.receiverUtility i true true - I.val.receiverUtility i true false) +
        (I.val.receiverUtility i false false - I.val.receiverUtility i false true) := by linarith
    positivity
  exact_mod_cast this

theorem thr_eq (I : Instance) (i : Fin I.val.n) :
    thr I.val i = (tnum I.val i : ℚ) / tden I.val i := by
  have hpos := tden_pos I i
  have d1 : (0 : ℚ) < (I.val.receiverUtility i true true).den := by exact_mod_cast Rat.den_pos _
  have d2 : (0 : ℚ) < (I.val.receiverUtility i true false).den := by exact_mod_cast Rat.den_pos _
  have d3 : (0 : ℚ) < (I.val.receiverUtility i false false).den := by exact_mod_cast Rat.den_pos _
  have d4 : (0 : ℚ) < (I.val.receiverUtility i false true).den := by exact_mod_cast Rat.den_pos _
  rw [tnum_eq, tden_eq, thr]
  rw [mul_assoc, mul_assoc (_ + _)]
  rw [mul_div_mul_right]
  positivity

theorem prod_filter_ne {α : Type*} [DecidableEq α] (f : α → ℤ) :
    ∀ (l : List α), l.Nodup → ∀ i ∈ l,
      (l.map f).prod = f i * ((l.filter (fun x => x ≠ i)).map f).prod
  | [], _, i, hi => by simp at hi
  | x :: l, hnd, i, hi => by
    rw [List.nodup_cons] at hnd
    by_cases hx : x = i
    · subst hx
      have : l.filter (fun y => y ≠ x) = l := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact hnd.1 hy
      rw [List.filter_cons_of_neg (by simp), this]
      simp
    · have hi' : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.map_cons, List.prod_cons, prod_filter_ne f l hnd.2 i hi']
      rw [List.filter_cons_of_pos (by simpa using hx)]
      simp only [List.map_cons, List.prod_cons]
      ring

theorem bigL_pos (I : Instance) : 0 < bigL I.val := by
  unfold bigL
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨i, _, rfl⟩ := ha
  exact tden_pos I i

theorem bigF_pos (R : RawInstance) : 0 < bigF R := by
  unfold bigF
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨k, _, rfl⟩ := ha
  exact_mod_cast Rat.den_pos _

theorem tauN_eq (I : Instance) (g : Fin (I.val.n + 2)) :
    (tauN I.val g : ℝ) = (bigL I.val : ℝ) * tau I.val g := by
  unfold tauN tau
  by_cases h : g.val < 2
  · rw [dif_pos h, dif_pos h]
    split_ifs <;> simp
  · rw [dif_neg h, dif_neg h]
    set i : Fin I.val.n := ⟨g.val - 2, by omega⟩ with hi
    have hL : bigL I.val = tden I.val i *
        (((List.finRange I.val.n).filter (fun i' => i' ≠ i)).map (tden I.val)).prod := by
      unfold bigL
      exact prod_filter_ne _ _ (List.nodup_finRange _) i (List.mem_finRange i)
    rw [hL, thr_eq I i]
    have hpos := tden_pos I i
    have : (tden I.val i : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp

theorem tau_thrIdx (R : RawInstance) (ξ : Fin R.n) : tau R (thrIdx ξ) = (thr R ξ : ℝ) := by
  unfold tau thrIdx
  rw [dif_neg (by simp)]
  congr 2

theorem adoptZ_iff (I : Instance) (ξ : Fin I.val.n) (g : Fin (I.val.n + 2)) :
    adoptZ I.val ξ g = true ↔ (thr I.val ξ : ℝ) ≤ tau I.val g := by
  unfold adoptZ
  rw [decide_eq_true_iff]
  have hL : (0 : ℝ) < bigL I.val := by exact_mod_cast bigL_pos I
  rw [← Int.cast_le (R := ℝ), tauN_eq, tauN_eq, tau_thrIdx]
  exact mul_le_mul_iff_of_pos_left hL

theorem betaZ_eq (I : Instance) (ξ : Fin I.val.n) (b : St I.val.n) :
    betaZ I.val ξ b = beta I.val ξ b := by
  unfold betaZ beta
  by_cases h : (thr I.val ξ : ℝ) ≤ tau I.val b.1
  · rw [if_pos ((adoptZ_iff I ξ b.1).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((adoptZ_iff I ξ b.1).mp h')), if_neg h]

theorem fN_eq (R : RawInstance) (κ : Fin (R.n + 1)) :
    (fN R κ : ℝ) = (bigF R : ℝ) * ((R.senderUtility κ : ℚ) : ℝ) := by
  have hF : bigF R = ((R.senderUtility κ).den : ℤ) *
      (((List.finRange (R.n + 1)).filter (fun k => k ≠ κ)).map
        (fun k => ((R.senderUtility k).den : ℤ))).prod := by
    unfold bigF
    exact prod_filter_ne _ _ (List.nodup_finRange _) κ (List.mem_finRange κ)
  unfold fN
  rw [hF]
  have hq : ((R.senderUtility κ : ℚ) : ℝ) = ((R.senderUtility κ).num : ℝ) / (R.senderUtility κ).den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hq]
  have : ((R.senderUtility κ).den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  push_cast
  field_simp

theorem prior_num_eq (R : RawInstance) :
    (R.prior.num : ℝ) = (R.prior.den : ℝ) * (R.prior : ℝ) := by
  have := num_eq R.prior
  have h2 : ((R.prior.num : ℚ) : ℝ) = ((R.prior * R.prior.den : ℚ) : ℝ) := by rw [this]
  push_cast at h2
  rw [h2]; ring

end ForestPersuasion.Compact.FIAux

namespace ForestPersuasion.Compact.FIAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact

theorem mart_scale (I : Instance) (x : Var I.val.n → ℝ) (ξ : Fin I.val.n) (b : St I.val.n) :
    ∑ a, ∑ c, ((tauN I.val a.1 : ℝ) - tauN I.val b.1) * x (vY (parentNode I.val ξ) ξ a c b) =
      (bigL I.val : ℝ) *
        ∑ a, ∑ c, (tau I.val a.1 - tau I.val b.1) * x (vY (parentNode I.val ξ) ξ a c b) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [tauN_eq, tauN_eq]
  ring

theorem obj_scale (I : Instance) (x : Var I.val.n → ℝ) :
    ∑ a : St I.val.n, (fN I.val a.2 : ℝ) * x (vW (Fin.last I.val.n) 0 a 0) =
      (bigF I.val : ℝ) *
        ∑ a : St I.val.n, ((I.val.senderUtility a.2 : ℚ) : ℝ) * x (vW (Fin.last I.val.n) 0 a 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fN_eq]
  ring

end ForestPersuasion.Compact.FIAux

open ForestPersuasion.Symmetric ForestPersuasion.Compact ForestPersuasion.Compact.FIAux in
theorem solution (I : Instance) (x : Var I.val.n → ℝ) :
    Feasible I.val x ↔
      CFeas I.val (x vVal) (fun j ξ a c => x (vW j ξ a c)) (fun j ξ a c b => x (vY j ξ a c b)) := by
  have hL : (bigL I.val : ℝ) ≠ 0 := by exact_mod_cast (bigL_pos I).ne'
  have hF : (bigF I.val : ℝ) ≠ 0 := by exact_mod_cast (bigF_pos I.val).ne'
  have hD : (I.val.prior.den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  have hnum := prior_num_eq I.val
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx _, fun _ _ _ _ => hx _, fun _ _ _ _ _ => hx _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro j a c hc
      have h := he (.start j a c)
      rw [ev_start] at h
      simpa [hc, rhsZ] using h
    · intro j a c
      have h := he (.finish j a c)
      rw [ev_finish] at h
      simp only [rhsZ, Int.cast_zero] at h
      linarith
    · intro j ξ a c hj
      have h := he (.out j ξ a c)
      rw [ev_out_child _ _ _ _ _ _ hj] at h
      simp only [rhsZ, Int.cast_zero] at h
      linarith
    · intro j ξ a c hj
      have h := he (.out j ξ a c)
      rw [ev_out_skip _ _ _ _ _ _ hj] at h
      simp only [rhsZ, Int.cast_zero] at h
      linarith
    · intro j ξ a c hj
      have h := he (.inn j ξ a c)
      rw [ev_inn_child _ _ _ _ _ _ hj] at h
      simp only [rhsZ, Int.cast_zero] at h
      simp only [← betaZ_eq I]
      linarith
    · intro j ξ a c b hj hn
      have h := he (.ovf j ξ a c b)
      rw [ev_ovf, if_pos ⟨hj, by rw [betaZ_eq I]; exact hn⟩] at h
      simpa [rhsZ] using h
    · intro ξ b
      have h := he (.law ξ b)
      rw [ev_law] at h
      simp only [rhsZ, Int.cast_zero] at h
      linarith
    · intro ξ b
      have h := he (.mart ξ b)
      rw [ev_mart, mart_scale] at h
      simp only [rhsZ, Int.cast_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hL
    · intro a ha
      have h := he (.rootGrid a)
      rw [ev_rootGrid, if_pos ha] at h
      simpa [rhsZ] using h
    · have h := he (.prior true)
      rw [ev_prior] at h
      simp only [rhsZ, if_true] at h
      rw [hnum] at h
      exact mul_left_cancel₀ hD h
    · have h := he (.prior false)
      rw [ev_prior] at h
      simp only [rhsZ, Bool.false_eq_true, if_false] at h
      push_cast at h
      rw [hnum] at h
      apply mul_left_cancel₀ hD
      rw [h]; ring
    · have h := he .obj
      rw [ev_obj, obj_scale] at h
      simp only [rhsZ, Int.cast_zero] at h
      apply mul_left_cancel₀ hF
      linarith
  · rintro ⟨hval, hW, hY, hst, hfin, hout, hskip, hinn, hovf, hlaw, hmart, hroot, hp1, hp0, hobj⟩
    beta_reduce at hW hY hst hfin hout hskip hinn hovf hlaw hmart hroot hp1 hp0 hobj
    refine ⟨?_, ?_⟩
    · rintro (u | ⟨j, ξ, a, c⟩ | ⟨j, ξ, a, c, b⟩)
      · exact hval
      · exact hW j ξ a c
      · exact hY j ξ a c b
    · intro e
      cases e with
      | start j a c =>
        rw [ev_start]
        by_cases hc : c = 0
        · simp [hc, rhsZ]
        · simp only [hst j a c hc]; simp [rhsZ]
      | finish j a c =>
        rw [ev_finish]
        simp only [hfin j a c, rhsZ, Int.cast_zero]
        ring
      | out j ξ a c =>
        by_cases hj : parentNode I.val ξ = j
        · rw [ev_out_child _ _ _ _ _ _ hj, hout j ξ a c hj]; simp [rhsZ]
        · rw [ev_out_skip _ _ _ _ _ _ hj, hskip j ξ a c hj]; simp [rhsZ]
      | inn j ξ a c =>
        by_cases hj : parentNode I.val ξ = j
        · rw [ev_inn_child _ _ _ _ _ _ hj, hinn j ξ a c hj]
          simp only [betaZ_eq I, rhsZ, Int.cast_zero]
          ring
        · rw [ev_inn_skip _ _ _ _ _ _ hj]; simp [rhsZ]
      | ovf j ξ a c b =>
        rw [ev_ovf]
        split_ifs with h
        · rw [hovf j ξ a c b h.1 (by rw [← betaZ_eq I]; exact h.2)]; simp [rhsZ]
        · simp [rhsZ]
      | law ξ b =>
        rw [ev_law, hlaw ξ b]; simp [rhsZ]
      | mart ξ b =>
        rw [ev_mart, mart_scale, hmart ξ b]; simp [rhsZ]
      | rootGrid a =>
        rw [ev_rootGrid]
        split_ifs with h
        · rw [hroot a h]; simp [rhsZ]
        · simp [rhsZ]
      | prior w =>
        rw [ev_prior]
        cases w
        · simp only [Bool.false_eq_true, if_false, rhsZ]
          rw [hp0]; push_cast; rw [hnum]; ring
        · simp only [if_true, rhsZ]
          rw [hp1, hnum]
      | obj =>
        rw [ev_obj, obj_scale, ← hobj]
        simp [rhsZ]
