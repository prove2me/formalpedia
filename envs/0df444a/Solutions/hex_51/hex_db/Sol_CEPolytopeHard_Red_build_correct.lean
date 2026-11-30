-- Prove2me | solution 1 for CEPolytopeHard.Red.build_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:09:56.351368+00:00
-- url     : https://prove2.me/submissions/6a0a041b-6122-4124-b9d0-b73ead7b2ee6

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_4b.hex_ee.Def_CEPolytopeHard_MLGame_Valid
import Definitions.hex_49.hex_d8.Def_CEPolytopeHard_IsApproxCE
import Definitions.hex_f2.hex_f5.Def_CEPolytopeHard_liftedGame
import Definitions.hex_fb.hex_7a.Def_CEPolytopeHard_gateMap
import Definitions.hex_52.hex_89.Def_CEPolytopeHard_gtilde
set_option autoImplicit false
namespace CEPolytopeHard.Red.FA
open CEPolytopeHard CEPolytopeHard.Red
theorem bern_expand (w : ℕ → ℝ) : ∀ (U : Finset ℕ) (H : Finset ℕ → ℝ),
    ∑ ξ ∈ U.powerset, (∏ j ∈ ξ, w j) * (∏ j ∈ U \ ξ, (1 - w j)) * H ξ =
    ∑ T ∈ U.powerset, (∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card - ξ.card) * H ξ) * ∏ j ∈ T, w j := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro H; simp
  | insert a U ha ih =>
    intro H
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha]
    have e1 : ∀ ξ ∈ U.powerset, (∏ j ∈ ξ, w j) * (∏ j ∈ insert a U \ ξ, (1 - w j)) * H ξ
        = (1 - w a) * ((∏ j ∈ ξ, w j) * (∏ j ∈ U \ ξ, (1 - w j)) * H ξ) := by
      intro ξ hξ
      rw [Finset.mem_powerset] at hξ
      rw [Finset.insert_sdiff_of_notMem _ (fun h => ha (hξ h)),
        Finset.prod_insert (by simp [ha])]; ring
    have e2 : ∀ ξ ∈ U.powerset, (∏ j ∈ insert a ξ, w j) *
        (∏ j ∈ insert a U \ insert a ξ, (1 - w j)) * H (insert a ξ)
        = w a * ((∏ j ∈ ξ, w j) * (∏ j ∈ U \ ξ, (1 - w j)) * H (insert a ξ)) := by
      intro ξ hξ
      rw [Finset.mem_powerset] at hξ
      have hξa : a ∉ ξ := fun h => ha (hξ h)
      rw [Finset.prod_insert hξa, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
      ring
    have e3 : ∀ T ∈ U.powerset,
        (∑ ξ ∈ (insert a T).powerset, (-1 : ℝ) ^ ((insert a T).card - ξ.card) * H ξ) *
          ∏ j ∈ insert a T, w j
        = w a * ((∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card - ξ.card) * H (insert a ξ)) * ∏ j ∈ T, w j)
          - w a * ((∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card - ξ.card) * H ξ) * ∏ j ∈ T, w j) := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      have hTa : a ∉ T := fun h => ha (hT h)
      rw [Finset.sum_powerset_insert hTa, Finset.prod_insert hTa, Finset.card_insert_of_notMem hTa]
      have s1 : ∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card + 1 - ξ.card) * H ξ
          = - ∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card - ξ.card) * H ξ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ξ hξ => ?_
        rw [Finset.mem_powerset] at hξ
        have := Finset.card_le_card hξ
        rw [show T.card + 1 - ξ.card = (T.card - ξ.card) + 1 by omega, pow_succ]; ring
      have s2 : ∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card + 1 - (insert a ξ).card) * H (insert a ξ)
          = ∑ ξ ∈ T.powerset, (-1 : ℝ) ^ (T.card - ξ.card) * H (insert a ξ) := by
        refine Finset.sum_congr rfl fun ξ hξ => ?_
        rw [Finset.mem_powerset] at hξ
        rw [Finset.card_insert_of_notMem (fun h => hTa (hξ h))]
        congr 2; omega
      rw [s1, s2]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ih H, ih (fun ξ => H (insert a ξ))]
    ring
theorem sum_sublists'_eq : ∀ (l : List ℕ) (_ : l.Nodup) (F : List ℕ → ℝ) (G : Finset ℕ → ℝ)
    (_ : ∀ ξ, ξ.Sublist l → F ξ = G ξ.toFinset),
    (l.sublists'.map F).sum = ∑ S ∈ l.toFinset.powerset, G S := by
  intro l
  induction l with
  | nil => intro _ F G h; simp [h [] (List.Sublist.slnil)]
  | cons a l ih =>
    intro hl F G h
    have ha : a ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.toFinset_cons,
      Finset.sum_powerset_insert ha, List.map_map]
    congr 1
    · exact ih (List.nodup_cons.mp hl).2 F G (fun ξ hξ => h ξ (hξ.cons a))
    · refine ih (List.nodup_cons.mp hl).2 _ (fun S => G (insert a S)) (fun ξ hξ => ?_)
      simp only [Function.comp]
      rw [h _ (hξ.cons_cons a), List.toFinset_cons]
theorem sum_sublists_eq (l : List ℕ) (hl : l.Nodup) (F : List ℕ → ℝ) (G : Finset ℕ → ℝ)
    (h : ∀ ξ, ξ.Sublist l → F ξ = G ξ.toFinset) :
    (l.sublists.map F).sum = ∑ S ∈ l.toFinset.powerset, G S := by
  rw [((List.sublists_perm_sublists' l).map F).sum_eq]
  exact sum_sublists'_eq l hl F G h
theorem hQ_cast (τ : ℚ) (g : GGate) (u v : ℚ) :
    ((hQ τ g u v : ℚ) : ℝ) = gateMap (τ : ℝ) g (u : ℝ) (v : ℝ) := by
  cases g <;> simp [hQ, gateMap, clipQ, clip01]
noncomputable def Hg (τ : ℝ) (p : ℕ) (g : GGate) (ξ : Finset ℕ) : ℝ :=
  gateMap τ g (((ξ.filter (· < p)).card : ℝ) / p) (((ξ.filter (p ≤ ·)).card : ℝ) / p)
noncomputable def cF (τ : ℝ) (p : ℕ) (g : GGate) (S : Finset ℕ) : ℝ :=
  ∑ ξ ∈ S.powerset, (-1 : ℝ) ^ (S.card - ξ.card) * Hg τ p g ξ
theorem coefT_eq (τ : ℚ) (p : ℕ) (g : GGate) (T : List ℕ) (hT : T.Nodup) :
    ((coefT τ p g T : ℚ) : ℝ) = cF τ p g T.toFinset := by
  unfold coefT cF
  rw [Rat.cast_list_sum, List.map_map]
  apply sum_sublists_eq T hT
  intro ξ hξ
  have hξn : ξ.Nodup := hT.sublist hξ
  simp only [Function.comp, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, hQ_cast,
    Rat.cast_div, Rat.cast_natCast, Hg]
  rw [List.toFinset_card_of_nodup hT, List.toFinset_card_of_nodup hξn]
  congr 3
  · rw [← List.toFinset_card_of_nodup (hξn.filter _), List.toFinset_filter]; simp
  · rw [← List.toFinset_card_of_nodup (hξn.filter _), List.toFinset_filter]; simp
theorem ftilde_eq (τ : ℝ) (p : ℕ) (C : GCircuit) (zz : Fin (2 * p) → Fin C.d → ℝ) (i : Fin C.d) :
    ftilde τ p C zz i = ∑ ξ ∈ (Finset.range (2 * p)).powerset,
      (∏ j ∈ ξ, (fun j => if h : j < 2 * p then (if j < p then C.valO (zz ⟨j, h⟩) (C.gates.get i).argA
          else C.valO (zz ⟨j, h⟩) (C.gates.get i).argB) else 0) j) *
      (∏ j ∈ Finset.range (2 * p) \ ξ, (1 - (fun j => if h : j < 2 * p then (if j < p then
          C.valO (zz ⟨j, h⟩) (C.gates.get i).argA else C.valO (zz ⟨j, h⟩) (C.gates.get i).argB)
          else 0) j)) * Hg τ p (C.gates.get i) ξ := by
  set w : ℕ → ℝ := fun j => if h : j < 2 * p then (if j < p then C.valO (zz ⟨j, h⟩) (C.gates.get i).argA
          else C.valO (zz ⟨j, h⟩) (C.gates.get i).argB) else 0 with hw
  unfold ftilde
  refine Finset.sum_nbij' (fun ξ => (Finset.univ.filter fun j => ξ j = true).image Fin.val)
    (fun S => fun k => decide (k.val ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro ξ _
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨k, _, rfl⟩ := hx
    simp
  · intro S _; simp
  · intro ξ _
    funext k
    simp [Fin.val_injective.eq_iff]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx
      have := hS hx
      rw [Finset.mem_range] at this
      exact ⟨⟨x, this⟩, hx, rfl⟩
  · intro ξ _
    set S := (Finset.univ.filter fun j => ξ j = true).image Fin.val with hSdef
    have hSsub : S ⊆ Finset.range (2 * p) := by
      intro x hx
      simp only [hSdef, Finset.mem_image, Finset.mem_filter] at hx
      obtain ⟨k, _, rfl⟩ := hx
      simp
    have hmem : ∀ k : Fin (2 * p), k.val ∈ S ↔ ξ k = true := by
      intro k
      simp [hSdef, Fin.val_injective.eq_iff]
    have hprod : (∏ j : Fin (2 * p), (if ξ j then (if j.val < p then C.valO (zz j) (C.gates.get i).argA
          else C.valO (zz j) (C.gates.get i).argB)
        else 1 - (if j.val < p then C.valO (zz j) (C.gates.get i).argA
          else C.valO (zz j) (C.gates.get i).argB)))
        = ∏ j ∈ Finset.range (2 * p), (if j ∈ S then w j else 1 - w j) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => if j ∈ S then w j else 1 - w j)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hwk : w k.val = (if k.val < p then C.valO (zz k) (C.gates.get i).argA
          else C.valO (zz k) (C.gates.get i).argB) := by
        simp [hw, k.isLt]
      by_cases hk : ξ k = true
      · rw [if_pos hk, if_pos ((hmem k).2 hk), hwk]
      · rw [if_neg hk, if_neg (fun h => hk ((hmem k).1 h)), hwk]
    rw [hprod, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSsub,
      ← Finset.sdiff_eq_filter]
    unfold Hg
    have hc1 : (Finset.univ.filter fun j : Fin (2 * p) => j.val < p ∧ ξ j = true).card
        = (S.filter (· < p)).card := by
      rw [hSdef, Finset.filter_image, Finset.card_image_of_injective _ Fin.val_injective,
        Finset.filter_filter]
      congr 1; ext k; simp [and_comm]
    have hc2 : (Finset.univ.filter fun j : Fin (2 * p) => p ≤ j.val ∧ ξ j = true).card
        = (S.filter (p ≤ ·)).card := by
      rw [hSdef, Finset.filter_image, Finset.card_image_of_injective _ Fin.val_injective,
        Finset.filter_filter]
      congr 1; ext k; simp [and_comm]
    rw [hc1, hc2]
theorem sum_filter_map {α : Type} (l : List α) (P : α → Bool) (F : α → ℝ) :
    ((l.filter P).map F).sum = (l.map fun x => if P x then F x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a = true
    · simp [h, ih]
    · simp [h, ih]
theorem subset_sum (τ : ℚ) (p : ℕ) (g : GGate) (w u : ℕ → ℝ)
    (hw0 : ∀ j < 2 * p, ((decide (j < p) && g.argA.isSome) || (decide (p ≤ j) && g.argB.isSome)) = false →
      w j = 0)
    (hwu : ∀ j < 2 * p, ((decide (j < p) && g.argA.isSome) || (decide (p ≤ j) && g.argB.isSome)) = true →
      u j = w j) :
    ((subsetsFor p g).map (fun T => ((coefT τ p g T : ℚ) : ℝ) * (T.map u).prod)).sum
      = ∑ T ∈ (Finset.range (2 * p)).powerset, cF (τ : ℝ) p g T * ∏ j ∈ T, w j := by
  unfold subsetsFor
  rw [sum_filter_map, ← List.toFinset_range]
  have hcongr : ∀ T ∈ (List.range (2 * p)).sublists,
      (if (T.all fun j => (decide (j < p) && g.argA.isSome) || (decide (p ≤ j) && g.argB.isSome))
        then ((coefT τ p g T : ℚ) : ℝ) * (T.map u).prod else 0)
      = ((coefT τ p g T : ℚ) : ℝ) * (T.map w).prod := by
    intro T hT
    rw [List.mem_sublists] at hT
    have hlt : ∀ j ∈ T, j < 2 * p := fun j hj => List.mem_range.1 (hT.subset hj)
    split_ifs with hP
    · rw [List.all_eq_true] at hP
      congr 1
      exact congrArg List.prod (List.map_congr_left fun j hj => hwu j (hlt j hj) (hP j hj))
    · rw [List.all_eq_true] at hP
      push Not at hP
      obtain ⟨j, hj, hjP⟩ := hP
      have : w j = 0 := hw0 j (hlt j hj) (by simpa using hjP)
      rw [List.prod_eq_zero (List.mem_map.2 ⟨j, hj, this⟩), mul_zero]
  rw [List.map_congr_left hcongr]
  apply sum_sublists_eq _ List.nodup_range
  intro ξ hξ
  have hξn : ξ.Nodup := List.nodup_range.sublist hξ
  rw [coefT_eq τ p g ξ hξn, List.prod_toFinset _ hξn]
end CEPolytopeHard.Red.FA
namespace CEPolytopeHard.Red.FB
open CEPolytopeHard CEPolytopeHard.Red
def ext {dim : ℕ} (y : Fin dim → ℝ) (c : ℕ) : ℝ := if h : c < dim then y ⟨c, h⟩ else 0
theorem getD_denseRow (dim : ℕ) (g : ℕ → ℚ) (c : ℕ) (hc : c < dim) :
    (denseRow dim g).getD c 0 = g c := by
  unfold denseRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  rfl
theorem rowHolds_dense {dim : ℕ} (y : Fin dim → ℝ) (g : ℕ → ℚ) (β : ℚ) :
    MLGame.rowHolds (denseRow dim g, β) y ↔
      ∑ c ∈ Finset.range dim, (g c : ℝ) * ext y c ≤ β := by
  unfold MLGame.rowHolds
  rw [← Fin.sum_univ_eq_sum_range (fun c => (g c : ℝ) * ext y c)]
  have : ∀ c : Fin dim, (((denseRow dim g).getD c.val 0 : ℚ) : ℝ) * y c = (g c : ℝ) * ext y c := by
    intro c
    rw [getD_denseRow dim g c c.isLt]
    simp [ext, c.isLt]
  simp only [this]
theorem rowHolds_u {dim : ℕ} (y : Fin dim → ℝ) (c : ℕ) (v β : ℚ) :
    MLGame.rowHolds (denseRow dim (fun c' => if c' = c then v else 0), β) y ↔
      (v : ℝ) * ext y c ≤ β := by
  rw [rowHolds_dense]
  have : ∀ c' ∈ Finset.range dim, (((if c' = c then v else 0 : ℚ)) : ℝ) * ext y c'
      = if c' = c then (v : ℝ) * ext y c else 0 := by
    intro c' _; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range dim) c]
  split_ifs with hc
  · rfl
  · rw [Finset.mem_range] at hc; simp [ext, hc]
theorem rowHolds_two {dim : ℕ} (y : Fin dim → ℝ) (c₁ c₂ : ℕ) (v₁ v₂ β : ℚ) :
    MLGame.rowHolds (denseRow dim (fun c' => (if c' = c₁ then v₁ else 0) + (if c' = c₂ then v₂ else 0)), β) y ↔
      (v₁ : ℝ) * ext y c₁ + (v₂ : ℝ) * ext y c₂ ≤ β := by
  rw [rowHolds_dense]
  have : ∀ c' ∈ Finset.range dim,
      ((((if c' = c₁ then v₁ else 0) + (if c' = c₂ then v₂ else 0) : ℚ)) : ℝ) * ext y c'
      = (if c' = c₁ then (v₁ : ℝ) * ext y c₁ else 0) + (if c' = c₂ then (v₂ : ℝ) * ext y c₂ else 0) := by
    intro c' _
    push_cast
    rw [add_mul]
    congr 1 <;> split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range dim) c₁,
    Finset.sum_ite_eq' (Finset.range dim) c₂]
  have e1 : (if c₁ ∈ Finset.range dim then (v₁ : ℝ) * ext y c₁ else 0) = (v₁ : ℝ) * ext y c₁ := by
    split_ifs with hc
    · rfl
    · rw [Finset.mem_range] at hc; simp [ext, hc]
  have e2 : (if c₂ ∈ Finset.range dim then (v₂ : ℝ) * ext y c₂ else 0) = (v₂ : ℝ) * ext y c₂ := by
    split_ifs with hc
    · rfl
    · rw [Finset.mem_range] at hc; simp [ext, hc]
  rw [e1, e2]
theorem sum_range_mul (D : ℕ) (f : ℕ → ℝ) : ∀ K : ℕ,
    ∑ c ∈ Finset.range (D * K), f c = ∑ k ∈ Finset.range K, ∑ a ∈ Finset.range D, f (D * k + a) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem trow_sum (D m a : ℕ) (ha : a < D) (e : ℕ → ℝ) :
    ∑ c ∈ Finset.range (D * (m + 2)),
      (((if c % D ≠ a then 0 else
        if c / D = 0 then 1 else if c / D = 1 then -1 else -((1 : ℚ) / 4) ^ (c / D - 1) : ℚ)) : ℝ) * e c
    = e a - e (D + a) - ∑ j ∈ Finset.range m, ((1 : ℝ) / 4) ^ (j + 1) * e ((j + 2) * D + a) := by
  rw [sum_range_mul]
  have inner : ∀ k ∈ Finset.range (m + 2), ∑ a' ∈ Finset.range D,
      (((if (D * k + a') % D ≠ a then 0 else
        if (D * k + a') / D = 0 then 1 else if (D * k + a') / D = 1 then -1
        else -((1 : ℚ) / 4) ^ ((D * k + a') / D - 1) : ℚ)) : ℝ) * e (D * k + a')
      = (((if k = 0 then 1 else if k = 1 then -1 else -((1 : ℚ) / 4) ^ (k - 1) : ℚ)) : ℝ) * e (D * k + a) := by
    intro k _
    have hD : 0 < D := by omega
    have key : ∀ a' ∈ Finset.range D,
        (((if (D * k + a') % D ≠ a then 0 else
          if (D * k + a') / D = 0 then 1 else if (D * k + a') / D = 1 then -1
          else -((1 : ℚ) / 4) ^ ((D * k + a') / D - 1) : ℚ)) : ℝ) * e (D * k + a')
        = if a' = a then (((if k = 0 then 1 else if k = 1 then -1 else -((1 : ℚ) / 4) ^ (k - 1) : ℚ)) : ℝ)
            * e (D * k + a) else 0 := by
      intro a' ha'
      rw [Finset.mem_range] at ha'
      have h1 : (D * k + a') % D = a' := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
      have h2 : (D * k + a') / D = k := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ha', zero_add]
      rw [h1, h2]
      by_cases h : a' = a
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' (Finset.range D) a, if_pos (Finset.mem_range.2 ha)]
  rw [Finset.sum_congr rfl inner, Finset.sum_range_succ', Finset.sum_range_succ']
  have h3 : ∀ j ∈ Finset.range m, (((if j + 1 + 1 = 0 then 1 else if j + 1 + 1 = 1 then -1
      else -((1 : ℚ) / 4) ^ (j + 1 + 1 - 1) : ℚ)) : ℝ)
      * e (D * (j + 1 + 1) + a) = -(((1 : ℝ) / 4) ^ (j + 1) * e ((j + 2) * D + a)) := by
    intro j _
    rw [if_neg (by omega), if_neg (by omega), show j + 1 + 1 - 1 = j + 1 by omega,
      show D * (j + 1 + 1) = (j + 2) * D by ring]
    push_cast
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib]
  norm_num
  ring
theorem rowHolds_t (D m a : ℕ) (ha : a < D) (y : Fin (D * (m + 2)) → ℝ) :
    MLGame.rowHolds (denseRow (D * (m + 2)) (fun c' => if c' % D ≠ a then 0 else
      if c' / D = 0 then 1 else if c' / D = 1 then -1 else -((1 : ℚ) / 4) ^ (c' / D - 1)), 0) y ↔
    ext y a - ext y (D + a) - ∑ j ∈ Finset.range m, ((1 : ℝ) / 4) ^ (j + 1) * ext y ((j + 2) * D + a) ≤ 0 := by
  rw [rowHolds_dense, trow_sum D m a ha]
  simp
theorem quarter_zpow (j : ℕ) : (4 : ℝ) ^ (-((j : ℤ) + 1)) = ((1 : ℝ) / 4) ^ (j + 1) := by
  rw [show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  simp
theorem rowsFor_iff (D m a : ℕ) (ha : a < D) (y : Fin (D * (m + 2)) → ℝ) :
    (∀ row ∈ rowsFor D m a, MLGame.rowHolds row y) ↔
      InPoly13 m (ext y a) (ext y (D + a)) (fun j => ext y (wix D j.val a)) := by
  simp only [rowsFor, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap,
    List.mem_range, rowHolds_u, rowHolds_two, rowHolds_t D m a ha]
  simp only [List.mem_nil_iff, false_implies, forall_const, and_true]
  unfold InPoly13
  have hw0 : wix D 0 a = a := by simp [wix]
  have hws : ∀ j : ℕ, wix D (j + 1) a = (j + 2) * D + a := by intro j; simp [wix]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, hw0, hws]
  have hsum : ∑ j : Fin m, (4 : ℝ) ^ (-((j.val : ℤ) + 1)) * ext y ((j.val + 2) * D + a)
      = ∑ j ∈ Finset.range m, ((1 : ℝ) / 4) ^ (j + 1) * ext y ((j + 2) * D + a) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / 4) ^ (j + 1) * ext y ((j + 2) * D + a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quarter_zpow]
  rw [hsum]
  push_cast
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, hj⟩, ht⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, trivial, fun j => ?_, fun j => ?_, by linarith⟩
    · have := hj j.val j.isLt
      exact ⟨by linarith [this.1], by linarith [this.2.1]⟩
    · have := hj j.val j.isLt
      exact ⟨by linarith [this.2.2.1], by linarith [this.2.2.2]⟩
  · rintro ⟨h1, h2, h3, h4, -, hb, hc, ht⟩
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun j hj => ?_⟩, by linarith⟩
    have hb' := hb ⟨j, hj⟩
    have hc' := hc ⟨j, hj⟩
    simp only at hb' hc'
    exact ⟨by linarith [hb'.1], by linarith [hb'.2], by linarith [hc'.1], by linarith [hc'.2]⟩
theorem padRow_holds {dim : ℕ} (y : Fin dim → ℝ) (n : ℕ) :
    MLGame.rowHolds (List.replicate n (0 : ℚ), (1 : ℚ)) y := by
  unfold MLGame.rowHolds
  have : ∀ c : Fin dim, (((List.replicate n (0 : ℚ)).getD c.val 0 : ℚ) : ℝ) * y c = 0 := by
    intro c
    rw [List.getD_eq_getElem?_getD]
    by_cases hc : c.val < n
    · simp [hc]
    · simp [hc]
  simp only [this, Finset.sum_const_zero]
  norm_num
theorem playerRows_iff (D m pad : ℕ) (isX : Bool) (y : Fin (D * (m + 2)) → ℝ) :
    (∀ row ∈ playerRows D m pad isX, MLGame.rowHolds row y) ↔
      ∀ a < D, InPoly13 m (ext y a) (ext y (D + a)) (fun j => ext y (wix D j.val a)) := by
  simp only [playerRows, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range]
  have hpad : ∀ row ∈ (if isX then List.replicate pad (List.replicate (D * (m + 2)) (0 : ℚ), (1 : ℚ))
      else []), MLGame.rowHolds row y := by
    intro row hrow
    cases isX
    · simp at hrow
    · simp only [if_true, List.mem_replicate] at hrow
      rw [hrow.2]; exact padRow_holds y _
  constructor
  · rintro ⟨h, -⟩ a ha; exact (rowsFor_iff D m a ha y).1 (h a ha)
  · intro h; exact ⟨fun a ha => (rowsFor_iff D m a ha y).2 (h a ha), hpad⟩
theorem playerRows_iff' (D m pad : ℕ) (isX : Bool) {dim : ℕ} (hdim : dim = D * (m + 2))
    (y : Fin dim → ℝ) :
    (∀ row ∈ playerRows D m pad isX, MLGame.rowHolds row y) ↔
      ∀ a < D, InPoly13 m (ext y a) (ext y (D + a)) (fun j => ext y (wix D j.val a)) := by
  subst hdim; exact playerRows_iff D m pad isX y
theorem bounds_of_poly (D m : ℕ) {dim : ℕ} (hdim : dim = D * (m + 2)) (y : Fin dim → ℝ)
    (h : ∀ a < D, InPoly13 m (ext y a) (ext y (D + a)) (fun j => ext y (wix D j.val a))) :
    ∀ c : ℕ, 0 ≤ ext y c ∧ ext y c ≤ 1 := by
  intro c
  by_cases hc : c < dim
  · have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · subst h0; simp at hdim; omega
      · exact h0
    have ha : c % D < D := Nat.mod_lt _ hD
    have hsl : c / D < m + 2 := by
      rw [Nat.div_lt_iff_lt_mul hD]; rw [hdim] at hc; linarith [Nat.mul_comm D (m + 2)]
    have hcd : c = c / D * D + c % D := (Nat.div_add_mod' c D).symm
    obtain ⟨h1, h2, h3, h4, -, hb, -, -⟩ := h (c % D) ha
    rcases Nat.lt_or_ge (c / D) 2 with hs | hs
    · interval_cases hsd : c / D
      · rw [show c = c % D by omega]; exact ⟨h1, h2⟩
      · rw [show c = D + c % D by omega]; exact ⟨h3, h4⟩
    · have := hb ⟨c / D - 2, by omega⟩
      simp only [Fin.val_succ] at this
      have e : wix D (c / D - 2 + 1) (c % D) = c := by
        unfold wix; rw [if_neg (by omega)]
        rw [show c / D - 2 + 1 + 1 = c / D by omega]; exact hcd.symm
      rw [e] at this; exact this
  · simp [ext, hc]
def toLS (r d m : ℕ) (e : ℕ → ℝ) : LStrat (Fin r × Fin d) m :=
  fun q => (e (q.1.val * d + q.2.val), e (r * d + (q.1.val * d + q.2.val)),
    fun j => e (wix (r * d) j.val (q.1.val * d + q.2.val)))
theorem idx_lt {r d : ℕ} (q : Fin r × Fin d) : q.1.val * d + q.2.val < r * d := by
  have h1 := q.1.isLt; have h2 := q.2.isLt
  calc q.1.val * d + q.2.val < q.1.val * d + d := by omega
    _ = (q.1.val + 1) * d := by ring
    _ ≤ r * d := Nat.mul_le_mul_right _ h1
theorem toLS_mem (r d m : ℕ) (e : ℕ → ℝ)
    (h : ∀ a < r * d, InPoly13 m (e a) (e (r * d + a)) (fun j => e (wix (r * d) j.val a))) :
    toLS r d m e ∈ LStratSet (Fin r × Fin d) m := by
  intro q
  exact h _ (idx_lt q)
def coordOf (r d a : ℕ) (h : a < r * d) : Fin r × Fin d :=
  (⟨a / d, by
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at h
        · exact h0
      rw [Nat.div_lt_iff_lt_mul hd]; exact h⟩,
   ⟨a % d, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp at h
      · exact h0)⟩)
theorem coordOf_idx {r d : ℕ} (q : Fin r × Fin d) (h : q.1.val * d + q.2.val < r * d) :
    coordOf r d (q.1.val * d + q.2.val) h = q := by
  have hd : 0 < d := by have := q.2.isLt; omega
  have h2 := q.2.isLt
  ext
  · simp only [coordOf]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2, zero_add]
  · simp only [coordOf]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
noncomputable def sval (r d m : ℕ) (s : LStrat (Fin r × Fin d) m) (c : ℕ) : ℝ :=
  if h : c % (r * d) < r * d then
    if c / (r * d) = 0 then (s (coordOf r d _ h)).1
    else if c / (r * d) = 1 then (s (coordOf r d _ h)).2.1
    else (s (coordOf r d _ h)).2.2 ⟨(c / (r * d) - 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  else 0
theorem sval_at {r d m : ℕ} (s : LStrat (Fin r × Fin d) m) (q : Fin r × Fin d) (k : ℕ) :
    sval r d m s (k * (r * d) + (q.1.val * d + q.2.val)) =
      if k = 0 then (s q).1 else if k = 1 then (s q).2.1
      else (s q).2.2 ⟨(k - 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  have hq := idx_lt q
  have hD : 0 < r * d := by omega
  have hmod : (k * (r * d) + (q.1.val * d + q.2.val)) % (r * d) = q.1.val * d + q.2.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdiv : (k * (r * d) + (q.1.val * d + q.2.val)) / (r * d) = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hq, zero_add]
  unfold sval
  rw [dif_pos (Nat.mod_lt _ hD)]
  have hc : coordOf r d _ (Nat.mod_lt (k * (r * d) + (q.1.val * d + q.2.val)) hD) = q := by
    have key : ∀ a b (ha : a < r * d) (hb : b < r * d), a = b → coordOf r d a ha = coordOf r d b hb := by
      intro a b ha hb hab; subst hab; rfl
    rw [key _ _ _ hq hmod, coordOf_idx q hq]
  rw [hc]
  simp only [hdiv]
noncomputable def svec (r d m : ℕ) {dim : ℕ} (s : LStrat (Fin r × Fin d) m) : Fin dim → ℝ :=
  fun c => sval r d m s c.val
theorem svec_ext {r d m dim : ℕ} (hdim : dim = r * d * (m + 2)) (s : LStrat (Fin r × Fin d) m)
    (q : Fin r × Fin d) (k : ℕ) (hk : k ≤ m + 1) :
    ext (svec r d m (dim := dim) s) (k * (r * d) + (q.1.val * d + q.2.val)) =
      if k = 0 then (s q).1 else if k = 1 then (s q).2.1
      else (s q).2.2 ⟨(k - 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  have hq := idx_lt q
  have hlt : k * (r * d) + (q.1.val * d + q.2.val) < dim := by
    rw [hdim]
    calc k * (r * d) + (q.1.val * d + q.2.val) < k * (r * d) + r * d := by omega
      _ = (k + 1) * (r * d) := by ring
      _ ≤ (m + 2) * (r * d) := Nat.mul_le_mul_right _ (by omega)
      _ = r * d * (m + 2) := by ring
  unfold ext svec
  rw [dif_pos hlt]
  exact sval_at s q k
theorem toLS_svec {r d m dim : ℕ} (hdim : dim = r * d * (m + 2)) (s : LStrat (Fin r × Fin d) m)
    (hs : s ∈ LStratSet (Fin r × Fin d) m) :
    toLS r d m (ext (svec r d m (dim := dim) s)) = s := by
  funext q
  have h0 := svec_ext hdim s q 0 (by omega)
  have h1 := svec_ext hdim s q 1 (by omega)
  simp only [zero_mul, zero_add, one_mul, if_true, one_ne_zero, if_false] at h0 h1
  unfold toLS
  rw [h0, h1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  simp only
  unfold wix
  by_cases hj : j.val = 0
  · rw [if_pos hj, zero_mul, zero_add, h0]
    have : j = 0 := Fin.ext hj
    rw [this]; exact ((hs q).2.2.2.2.1).symm
  · rw [if_neg hj, svec_ext hdim s q (j.val + 1) (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show (⟨(j.val + 1 - 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 1)) = j from
      Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])]
theorem svec_poly {r d m dim : ℕ} (hdim : dim = r * d * (m + 2)) (s : LStrat (Fin r × Fin d) m)
    (hs : s ∈ LStratSet (Fin r × Fin d) m) :
    ∀ a < r * d, InPoly13 m (ext (svec r d m (dim := dim) s) a)
      (ext (svec r d m (dim := dim) s) (r * d + a))
      (fun j => ext (svec r d m (dim := dim) s) (wix (r * d) j.val a)) := by
  intro a ha
  have hq : (coordOf r d a ha).1.val * d + (coordOf r d a ha).2.val = a := by
    simp only [coordOf]; exact Nat.div_add_mod' a d
  have := hs (coordOf r d a ha)
  have e := congrFun (toLS_svec hdim s hs) (coordOf r d a ha)
  unfold toLS at e
  rw [hq] at e
  rw [← e] at this
  exact this
end CEPolytopeHard.Red.FB
namespace CEPolytopeHard.Red.FC
open CEPolytopeHard CEPolytopeHard.Red CEPolytopeHard.Red.FA CEPolytopeHard.Red.FB
def roleIdx {q : ℕ} : Role q → ℕ
  | none => 0
  | some none => 1
  | some (some j) => 2 + j.val
def evalMonos (V : ℕ × ℕ → ℝ) (L : List (ℚ × List (ℕ × ℕ))) : ℝ :=
  (L.map fun mo => (mo.1 : ℝ) * (mo.2.map V).prod).sum
theorem lsum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem sum_map_flatMap {α β : Type} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map fun a => ((F a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
theorem sum_pair (r d : ℕ) (f : ℕ → ℝ) :
    ∑ q : Fin r × Fin d, f (q.1.val * d + q.2.val) = ∑ a ∈ Finset.range (r * d), f a := by
  rw [Fintype.sum_prod_type, Nat.mul_comm, sum_range_mul d f r,
    ← Fin.sum_univ_eq_sum_range (fun k => ∑ a ∈ Finset.range d, f (d * k + a)) r]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun a => f (d * ℓ.val + a)) d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_comm]
theorem evalX (r d m q M : ℕ) (V : ℕ × ℕ → ℝ) (gt : (Fin q → Fin r × Fin d → ℝ) → Fin r × Fin d → ℝ) :
    evalMonos V (monosX (r * d) q M) =
      (1 + gameUtility m q (M : ℝ) gt none (fun i => toLS r d m (fun c => V (roleIdx i, c)))) / 3 := by
  unfold evalMonos monosX gameUtility
  simp only [List.map_cons, List.sum_cons, sum_map_flatMap, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, List.prod_cons, List.map_nil, List.prod_nil, List.sum_nil, lsum]
  unfold ip lcost projX toLS
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, roleIdx, Fintype.card_prod,
    Fintype.card_fin]
  rw [sum_pair r d (fun a => V (0, a) * (V (1, a) + (M : ℝ) * ∑ j : Fin q, V (2 + j.val, a))),
    sum_pair r d (fun a => V (0, r * d + a))]
  have hz : ∀ a, ∑ j : Fin q, V (2 + j.val, a) = ∑ j ∈ Finset.range q, V (2 + j, a) :=
    fun a => Fin.sum_univ_eq_sum_range (fun j => V (2 + j, a)) q
  simp only [hz, mul_one, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
  congr 1
  all_goals try norm_num
  · refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∑ x ∈ Finset.range q, 2 * (M : ℝ) / (3 * ((r : ℝ) * d) * (1 + q * M)) * (V (0, a) * V (2 + x, a))
        = 2 * (M : ℝ) / (3 * ((r : ℝ) * d) * (1 + q * M)) * V (0, a) * ∑ x ∈ Finset.range q, V (2 + x, a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [e]
    generalize (1 + (q : ℝ) * M) = K
    ring
theorem evalC (r d m q M j : ℕ) (hj : j < q) (V : ℕ × ℕ → ℝ)
    (gt : (Fin q → Fin r × Fin d → ℝ) → Fin r × Fin d → ℝ) :
    evalMonos V (monosCopy (r * d) j) =
      (1 + gameUtility m q (M : ℝ) gt (some (some ⟨j, hj⟩))
        (fun i => toLS r d m (fun c => V (roleIdx i, c)))) / 3 := by
  unfold evalMonos monosCopy gameUtility
  simp only [List.map_cons, List.sum_cons, sum_map_flatMap, List.map_map, Function.comp_def,
    List.prod_cons, List.map_nil, List.prod_nil, List.sum_nil, lsum]
  unfold ip lcost projX toLS
  simp only [roleIdx, Fintype.card_prod, Fintype.card_fin]
  rw [sum_pair r d (fun a => V (2 + j, a) * V (0, a)), sum_pair r d (fun a => V (2 + j, r * d + a))]
  simp only [mul_one, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
  congr 1
  all_goals try norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
theorem lmul {α : Type} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]
theorem gate_mem_inputs (C : GCircuit) (hwf : C.WellFormed) (i : Fin C.d) :
    (∀ a, (C.gates.get i).argA = some a → a < C.d) ∧ (∀ a, (C.gates.get i).argB = some a → a < C.d) := by
  have hg := (hwf _ (List.get_mem C.gates i)).1
  constructor
  · intro a ha; apply hg; unfold GGate.inputs; rw [ha]; simp
  · intro a ha; apply hg; unfold GGate.inputs; rw [ha]; simp
theorem subset_ftilde (τ : ℚ) (p r m : ℕ) (C : GCircuit) (hwf : C.WellFormed) (V : ℕ × ℕ → ℝ)
    (ℓ : Fin r) (i : Fin C.d) :
    ((subsetsFor p (C.gates.get i)).map (fun T => ((coefT τ p (C.gates.get i) T : ℚ) : ℝ) *
        (T.map fun j => V (2 + j, ℓ.val * C.d + inputOf p (C.gates.get i) j)).prod)).sum
      = ftilde (τ : ℝ) p C (fun j => layer ((fun j' : Fin (2 * p + 1) =>
          projX (toLS r C.d m (fun c => V (roleIdx (some (some j') : Role (2 * p + 1)), c))))
          (Fin.castSucc j)) ℓ) i := by
  rw [ftilde_eq, bern_expand]
  have hin := gate_mem_inputs C hwf i
  rw [subset_sum τ p (C.gates.get i)]
  · rfl
  · intro j hj hP
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
      not_le] at hP
    simp only [dif_pos hj]
    by_cases hjp : j < p
    · rw [if_pos hjp]
      rcases hP.1 with h | h
      · omega
      · cases hA : (C.gates.get i).argA with
        | none => rfl
        | some a => rw [hA] at h; simp at h
    · rw [if_neg hjp]
      rcases hP.2 with h | h
      · omega
      · cases hB : (C.gates.get i).argB with
        | none => rfl
        | some a => rw [hB] at h; simp at h
  · intro j hj hP
    simp only [dif_pos hj]
    by_cases hjp : j < p
    · rw [if_pos hjp]
      have hA : (C.gates.get i).argA.isSome = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
        rcases hP with h | h
        · exact h.2
        · omega
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hA
      have had := hin.1 a ha
      simp only [inputOf, if_pos hjp, ha, Option.getD_some, GCircuit.valO, GCircuit.val, dif_pos had,
        layer, projX, toLS, roleIdx, Fin.val_castSucc]
    · rw [if_neg hjp]
      have hB : (C.gates.get i).argB.isSome = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
        rcases hP with h | h
        · omega
        · exact h.2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hB
      have had := hin.2 a ha
      simp only [inputOf, if_neg hjp, ha, Option.getD_some, GCircuit.valO, GCircuit.val, dif_pos had,
        layer, projX, toLS, roleIdx, Fin.val_castSucc]
def innerY (τ : ℚ) (p r d b : ℕ) (gates : List GGate) (ℓ i : ℕ) : List (ℚ × List (ℕ × ℕ)) :=
  ((2 * (1 - 1 / (b : ℚ) ^ (ℓ + 1)) / (3 * ((r * d : ℕ) : ℚ)),
        [(1, ℓ * d + i), (2 + 2 * p, ℓ * d + i)]) ::
      (subsetsFor p (gates.getD i (.const 0))).map (fun T =>
        (2 * (1 / (b : ℚ) ^ (ℓ + 1)) * coefT τ p (gates.getD i (.const 0)) T /
            (3 * ((r * d : ℕ) : ℚ)),
          (1, ℓ * d + i) :: T.map fun j => (2 + j, ℓ * d + inputOf p (gates.getD i (.const 0)) j)))) ++
    [((-1 : ℚ) / (3 * ((r * d : ℕ) : ℚ)), [(1, r * d + (ℓ * d + i))])]
theorem monosY_eq (τ : ℚ) (p r d b : ℕ) (gates : List GGate) :
    monosY τ p r d b gates = ((1 : ℚ) / 3, []) :: (List.range r).flatMap fun ℓ =>
      (List.range d).flatMap fun i => innerY τ p r d b gates ℓ i := rfl
theorem zpow_b (b ℓ : ℕ) : (b : ℝ) ^ (-((ℓ : ℤ) + 1)) = 1 / (b : ℝ) ^ (ℓ + 1) := by
  rw [show -((ℓ : ℤ) + 1) = -((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div]
theorem termY (τ : ℚ) (p r m b : ℕ) (C : GCircuit) (hwf : C.WellFormed) (V : ℕ × ℕ → ℝ)
    (ℓ : Fin r) (i : Fin C.d) :
    evalMonos V (innerY τ p r C.d b C.gates ℓ.val i.val) =
      2 / (3 * ((r : ℝ) * C.d)) * (V (1, ℓ.val * C.d + i.val) *
        gtilde (τ : ℝ) p C b (fun j' : Fin (2 * p + 1) =>
          projX (toLS r C.d m (fun c => V (roleIdx (some (some j') : Role (2 * p + 1)), c)))) (ℓ, i))
      - 1 / (3 * ((r : ℝ) * C.d)) * V (1, r * C.d + (ℓ.val * C.d + i.val)) := by
  have hg : C.gates.getD i.val (.const 0) = C.gates.get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  have hsub := subset_ftilde τ p r m C hwf V ℓ i
  unfold innerY evalMonos
  rw [hg, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map]
  have e2 : ((subsetsFor p (C.gates.get i)).map ((fun mo : ℚ × List (ℕ × ℕ) => (mo.1 : ℝ) * (mo.2.map V).prod) ∘
      (fun T => (2 * (1 / (b : ℚ) ^ (ℓ.val + 1)) * coefT τ p (C.gates.get i) T / (3 * ((r * C.d : ℕ) : ℚ)),
        (1, ℓ.val * C.d + i.val) :: T.map fun j => (2 + j, ℓ.val * C.d + inputOf p (C.gates.get i) j))))).sum
      = (2 * (1 / (b : ℝ) ^ (ℓ.val + 1)) / (3 * ((r : ℝ) * C.d)) * V (1, ℓ.val * C.d + i.val)) *
        ((subsetsFor p (C.gates.get i)).map (fun T => ((coefT τ p (C.gates.get i) T : ℚ) : ℝ) *
          (T.map fun j => V (2 + j, ℓ.val * C.d + inputOf p (C.gates.get i) j)).prod)).sum := by
    rw [← lmul]
    congr 1
    apply List.map_congr_left
    intro T _
    simp only [Function.comp_def, List.map_cons, List.prod_cons, List.map_map]
    push_cast
    ring
  rw [e2, hsub]
  unfold gtilde
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    projX, toLS, roleIdx, Fin.val_last, zpow_b]
  push_cast
  ring
theorem evalMonos_cons (V : ℕ × ℕ → ℝ) (x : ℚ × List (ℕ × ℕ)) (L : List (ℚ × List (ℕ × ℕ))) :
    evalMonos V (x :: L) = (x.1 : ℝ) * (x.2.map V).prod + evalMonos V L := by
  simp [evalMonos]
theorem evalMonos_flatMap {α : Type} (V : ℕ × ℕ → ℝ) (L : List α) (F : α → List (ℚ × List (ℕ × ℕ))) :
    evalMonos V (L.flatMap F) = (L.map fun a => evalMonos V (F a)).sum := by
  unfold evalMonos; rw [sum_map_flatMap]
theorem evalY (τ : ℚ) (p r m b M : ℕ) (C : GCircuit) (hwf : C.WellFormed) (V : ℕ × ℕ → ℝ) :
    evalMonos V (monosY τ p r C.d b C.gates) =
      (1 + gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) (some none)
        (fun i => toLS r C.d m (fun c => V (roleIdx i, c)))) / 3 := by
  rw [monosY_eq, evalMonos_cons, evalMonos_flatMap, lsum, Finset.sum_range]
  simp only [evalMonos_flatMap, lsum, Finset.sum_range]
  simp only [termY τ p r m b C hwf V]
  unfold gameUtility ip lcost
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_fin, projX, toLS, roleIdx]
  push_cast
  simp only [List.map_nil, List.prod_nil, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end CEPolytopeHard.Red.FC
namespace CEPolytopeHard.Red.FD
open CEPolytopeHard CEPolytopeHard.Red CEPolytopeHard.Red.FA CEPolytopeHard.Red.FB CEPolytopeHard.Red.FC
section
variable (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate)
theorem bg_n : (buildGame τ p r d m b M pad gates).n = 2 * p + 3 := by
  simp [buildGame, MLGame.n]
theorem bg_player (k : Fin (buildGame τ p r d m b M pad gates).n) :
    (buildGame τ p r d m b M pad gates).player k =
      if k.val = 0 then MLPlayer.mk (r * d * (m + 2)) (playerRows (r * d) m pad true)
        (monosX (r * d) (2 * p + 1) M)
      else if k.val = 1 then MLPlayer.mk (r * d * (m + 2)) (playerRows (r * d) m pad false)
        (monosY τ p r d b gates)
      else MLPlayer.mk (r * d * (m + 2)) (playerRows (r * d) m pad false)
        (monosCopy (r * d) (k.val - 2)) := by
  obtain ⟨k, hk⟩ := k
  unfold MLGame.player
  match k, hk with
  | 0, hk => rfl
  | 1, hk => rfl
  | k + 2, hk =>
    have hk' : k < 2 * p + 1 := by rw [bg_n] at hk; omega
    show ((buildGame τ p r d m b M pad gates).players)[k + 2]'hk = _
    simp [buildGame]
theorem bg_dim (k : Fin (buildGame τ p r d m b M pad gates).n) :
    (buildGame τ p r d m b M pad gates).dim k = r * d * (m + 2) := by
  unfold MLGame.dim; rw [bg_player]; split_ifs <;> rfl
theorem bg_rows (k : Fin (buildGame τ p r d m b M pad gates).n) :
    ((buildGame τ p r d m b M pad gates).player k).rows = playerRows (r * d) m pad (decide (k.val = 0)) := by
  rw [bg_player]
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val = 1 <;> simp [h0, h1]
end
theorem coord_eq (G : MLGame) (x : G.Profile) (k : Fin G.n) (c : ℕ) :
    G.coord x (k.val, c) = ext (x k) c := by
  unfold MLGame.coord ext
  simp [k.isLt]
theorem coord_update (G : MLGame) (x : G.Profile) (k : Fin G.n) (y' : Fin (G.dim k) → ℝ) (v : ℕ × ℕ) :
    G.coord (Function.update x k y') v = if v.1 = k.val then ext y' v.2 else G.coord x v := by
  obtain ⟨v1, v2⟩ := v
  by_cases hv : v1 = k.val
  · subst hv
    rw [if_pos rfl, coord_eq, Function.update_self]
  · rw [if_neg hv]
    unfold MLGame.coord
    by_cases h : v1 < G.n
    · simp only [dif_pos h]
      rw [Function.update_of_ne]
      intro heq; exact hv (congrArg Fin.val heq)
    · simp only [dif_neg h]
theorem roleIdx_inj {q : ℕ} (i i' : Role q) (h : roleIdx i = roleIdx i') : i = i' := by
  rcases i with _ | _ | j <;> rcases i' with _ | _ | j' <;> simp [roleIdx, Fin.ext_iff] at h ⊢ <;> omega
theorem roleIdx_lt {p : ℕ} (i : Role (2 * p + 1)) : roleIdx i < 2 * p + 3 := by
  rcases i with _ | _ | j <;> simp [roleIdx] <;> omega
theorem roleIdx_surj {p : ℕ} (k : ℕ) (hk : k < 2 * p + 3) : ∃ i : Role (2 * p + 1), roleIdx i = k := by
  match k, hk with
  | 0, _ => exact ⟨none, rfl⟩
  | 1, _ => exact ⟨some none, rfl⟩
  | k + 2, hk => exact ⟨some (some ⟨k, by omega⟩), by simp [roleIdx]; omega⟩
noncomputable def Phi (G : MLGame) (r d m q : ℕ) (x : G.Profile) : Role q → LStrat (Fin r × Fin d) m :=
  fun i => toLS r d m (fun c => G.coord x (roleIdx i, c))
theorem util_role (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit) (hwf : C.WellFormed)
    (i : Role (2 * p + 1)) (x : (buildGame τ p r C.d m b M pad C.gates).Profile)
    (hk : roleIdx i < (buildGame τ p r C.d m b M pad C.gates).n) :
    (buildGame τ p r C.d m b M pad C.gates).utility ⟨roleIdx i, hk⟩ x =
      (1 + gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i
        (Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1) x)) / 3 := by
  show evalMonos _ _ = _
  rw [bg_player]
  rcases i with _ | _ | j
  · simp only [roleIdx]
    exact evalX r C.d m (2 * p + 1) M _ _
  · simp only [roleIdx, one_ne_zero, if_false]
    exact evalY τ p r m b M C hwf _
  · simp only [roleIdx, show ¬ (2 + j.val = 0) by omega, show ¬ (2 + j.val = 1) by omega, if_false,
      show 2 + j.val - 2 = j.val by omega]
    exact evalC r C.d m (2 * p + 1) M j.val j.isLt _ _
theorem valO_mem (C : GCircuit) (z : Fin C.d → ℝ) (hz : ∀ a, z a ∈ Set.Icc (0 : ℝ) 1)
    (o : Option ℕ) : C.valO z o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [GCircuit.valO]
  | some a =>
    simp only [GCircuit.valO, GCircuit.val]
    split_ifs with h
    · exact hz _
    · simp
theorem clip01_mem (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clip01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)
theorem gateMap_mem (τ : ℝ) (g : GGate) (u v : ℝ) : gateMap τ g u v ∈ Set.Icc (0 : ℝ) 1 := by
  cases g <;> exact clip01_mem _
theorem ftilde_mem (τ : ℝ) (p : ℕ) (C : GCircuit) (zz : Fin (2 * p) → Fin C.d → ℝ)
    (hz : ∀ j a, zz j a ∈ Set.Icc (0 : ℝ) 1) (i : Fin C.d) :
    ftilde τ p C zz i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ftilde
  set v : Fin (2 * p) → ℝ := fun j => if j.val < p then C.valO (zz j) (C.gates.get i).argA
    else C.valO (zz j) (C.gates.get i).argB with hvdef
  have hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; simp only [hvdef]; split_ifs
    · exact valO_mem C _ (hz j) _
    · exact valO_mem C _ (hz j) _
  have hw : ∀ ξ : Fin (2 * p) → Bool, 0 ≤ ∏ j, (if ξ j then v j else 1 - v j) := by
    intro ξ; apply Finset.prod_nonneg; intro j _
    split_ifs
    · exact (hv j).1
    · linarith [(hv j).2]
  have hsum : ∑ ξ : Fin (2 * p) → Bool, ∏ j, (if ξ j then v j else 1 - v j) = 1 := by
    rw [← Fintype.prod_sum (fun j (bb : Bool) => if bb then v j else 1 - v j)]
    simp
  constructor
  · apply Finset.sum_nonneg; intro ξ _
    exact mul_nonneg (hw ξ) (gateMap_mem _ _ _ _).1
  · calc _ ≤ ∑ ξ : Fin (2 * p) → Bool, ∏ j, (if ξ j then v j else 1 - v j) := by
          apply Finset.sum_le_sum; intro ξ _
          exact mul_le_of_le_one_right (hw ξ) (gateMap_mem _ _ _ _).2
      _ = 1 := hsum
theorem gtilde_mem (τ : ℝ) (p : ℕ) (C : GCircuit) (b r : ℕ) (hb : 1 ≤ b)
    (z : Fin (2 * p + 1) → Fin r × Fin C.d → ℝ) (hz : ∀ j a, z j a ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin r × Fin C.d) : gtilde τ p C b z a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gtilde
  rw [zpow_b]
  have hbpos : (1 : ℝ) ≤ (b : ℝ) ^ (a.1.val + 1) := one_le_pow₀ (by exact_mod_cast hb)
  have hβ0 : 0 < 1 / (b : ℝ) ^ (a.1.val + 1) := by positivity
  have hβ1 : 1 / (b : ℝ) ^ (a.1.val + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hbpos
  have hf := ftilde_mem τ p C (fun j => layer (z (Fin.castSucc j)) a.1)
    (fun j i' => hz _ _) a.2
  have hzl := hz (Fin.last (2 * p)) a
  obtain ⟨hf0, hf1⟩ := hf
  obtain ⟨hz0, hz1⟩ := hzl
  constructor
  · nlinarith
  · nlinarith
end CEPolytopeHard.Red.FD
namespace CEPolytopeHard.Red.FE
open CEPolytopeHard CEPolytopeHard.Red CEPolytopeHard.Red.FA CEPolytopeHard.Red.FB CEPolytopeHard.Red.FC
  CEPolytopeHard.Red.FD
theorem scaled_mem {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 < c) (hD : 0 < Fintype.card ι)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ c) :
    0 ≤ 2 / ((Fintype.card ι : ℝ) * c) * ∑ a, f a ∧ 2 / ((Fintype.card ι : ℝ) * c) * ∑ a, f a ≤ 2 := by
  have hD' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hD
  have hs0 : 0 ≤ ∑ a, f a := Finset.sum_nonneg fun a _ => (hf a).1
  have hs1 : ∑ a, f a ≤ (Fintype.card ι : ℝ) * c := by
    calc ∑ a, f a ≤ ∑ _a : ι, c := Finset.sum_le_sum fun a _ => (hf a).2
      _ = _ := by simp
  constructor
  · positivity
  · calc 2 / ((Fintype.card ι : ℝ) * c) * ∑ a, f a ≤ 2 / ((Fintype.card ι : ℝ) * c) * ((Fintype.card ι : ℝ) * c) :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = 2 := by field_simp
theorem lcost_mem {ι : Type} [Fintype ι] {m : ℕ} (s : LStrat ι m) (hD : 0 < Fintype.card ι)
    (ht : ∀ a, (s a).2.1 ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ lcost s ∧ lcost s ≤ 1 := by
  have hD' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hD
  unfold lcost
  have hs0 : 0 ≤ ∑ a, (s a).2.1 := Finset.sum_nonneg fun a _ => (ht a).1
  have hs1 : ∑ a, (s a).2.1 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ a, (s a).2.1 ≤ ∑ _a : ι, (1 : ℝ) := Finset.sum_le_sum fun a _ => (ht a).2
      _ = _ := by simp
  constructor
  · positivity
  · rw [one_div, inv_mul_le_iff₀ hD', mul_one]; exact hs1
theorem gu_mem {ι : Type} [Fintype ι] (m q M : ℕ) (hD : 0 < Fintype.card ι)
    (gt : (Fin q → ι → ℝ) → ι → ℝ)
    (hgt : ∀ z : Fin q → ι → ℝ, (∀ j a, z j a ∈ Set.Icc (0 : ℝ) 1) → ∀ a, gt z a ∈ Set.Icc (0 : ℝ) 1)
    (s : Role q → LStrat ι m) (hx : ∀ i a, (s i a).1 ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ i a, (s i a).2.1 ∈ Set.Icc (0 : ℝ) 1) (i : Role q) :
    gameUtility m q (M : ℝ) gt i s ∈ Set.Icc (-1 : ℝ) 2 := by
  rcases i with _ | _ | j
  · have hl := lcost_mem (s none) hD (ht none)
    have hq : (0 : ℝ) < 1 + q * M := by positivity
    have h := scaled_mem (fun a => projX (s none) a * (projX (s (some none)) + (M : ℝ) • ∑ j, projX (s (some (some j)))) a)
      (1 + q * M) hq hD (by
        intro a
        simp only [projX, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have h1 := hx none a; have h2 := hx (some none) a
        have hz0 : 0 ≤ ∑ j : Fin q, (s (some (some j)) a).1 := Finset.sum_nonneg fun j _ => (hx _ a).1
        have hz1 : ∑ j : Fin q, (s (some (some j)) a).1 ≤ q := by
          calc ∑ j : Fin q, (s (some (some j)) a).1 ≤ ∑ _j : Fin q, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hx _ a).2
            _ = q := by simp
        have hM : (0 : ℝ) ≤ M := by positivity
        obtain ⟨h10, h11⟩ := h1; obtain ⟨h20, h21⟩ := h2
        constructor
        · positivity
        · have : (s (some none) a).1 + (M : ℝ) * ∑ j : Fin q, (s (some (some j)) a).1 ≤ 1 + q * M := by
            nlinarith
          calc (s none a).1 * ((s (some none) a).1 + (M : ℝ) * ∑ j : Fin q, (s (some (some j)) a).1)
              ≤ 1 * (1 + q * M) := mul_le_mul h11 this (by positivity) (by norm_num)
            _ = 1 + q * M := one_mul _)
    simp only [gameUtility, ip]
    constructor <;> linarith [h.1, h.2, hl.1, hl.2]
  · have hl := lcost_mem (s (some none)) hD (ht (some none))
    have h := scaled_mem (fun a => projX (s (some none)) a * gt (fun j => projX (s (some (some j)))) a) 1
      one_pos hD (by
        intro a
        have h1 := hx (some none) a
        have h2 := hgt (fun j => projX (s (some (some j)))) (fun j a => hx _ a) a
        simp only [projX] at h1 h2 ⊢
        exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩)
    simp only [mul_one] at h
    simp only [gameUtility, ip]
    constructor <;> linarith [h.1, h.2, hl.1, hl.2]
  · have hl := lcost_mem (s (some (some j))) hD (ht (some (some j)))
    have h := scaled_mem (fun a => projX (s (some (some j))) a * projX (s none) a) 1
      one_pos hD (by
        intro a
        have h1 := hx (some (some j)) a
        have h2 := hx none a
        simp only [projX] at ⊢
        exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩)
    simp only [mul_one] at h
    simp only [gameUtility, ip]
    constructor <;> linarith [h.1, h.2, hl.1, hl.2]
theorem lt_dim (D m a k : ℕ) (ha : a < D) (hk : k ≤ m + 1) : k * D + a < D * (m + 2) := by
  calc k * D + a < k * D + D := by omega
    _ = (k + 1) * D := by ring
    _ ≤ (m + 2) * D := Nat.mul_le_mul_right _ (by omega)
    _ = D * (m + 2) := by ring
theorem monosX_ok (D q M m : ℕ) : ∀ mo ∈ monosX D q M,
    (∀ v ∈ mo.2, v.1 < q + 2 ∧ v.2 < D * (m + 2)) ∧ (mo.2.map Prod.fst).Nodup := by
  intro mo hmo
  simp only [monosX, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hmo
  rcases hmo with rfl | ⟨a, ha, (rfl | ⟨j, hj, rfl⟩) | rfl⟩
  · simp
  · have h1 := lt_dim D m a 0 ha (by omega); simp only [zero_mul, zero_add] at h1
    simp; omega
  · have h1 := lt_dim D m a 0 ha (by omega); simp only [zero_mul, zero_add] at h1
    simp; omega
  · have h1 := lt_dim D m a 1 ha (by omega); simp only [one_mul] at h1
    simp; omega
theorem monosCopy_ok (D j q m : ℕ) (hj : j < q) : ∀ mo ∈ monosCopy D j,
    (∀ v ∈ mo.2, v.1 < q + 2 ∧ v.2 < D * (m + 2)) ∧ (mo.2.map Prod.fst).Nodup := by
  intro mo hmo
  simp only [monosCopy, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_singleton,
    List.not_mem_nil, or_false] at hmo
  rcases hmo with rfl | ⟨a, ha, rfl | rfl⟩
  · simp
  · have h1 := lt_dim D m a 0 ha (by omega); simp only [zero_mul, zero_add] at h1
    simp; omega
  · have h1 := lt_dim D m a 1 ha (by omega); simp only [one_mul] at h1
    simp; omega
theorem inputOf_lt (p : ℕ) (C : GCircuit) (hwf : C.WellFormed) (i : ℕ) (hi : i < C.d) (j : ℕ)
    (hP : ((decide (j < p) && (C.gates.getD i (.const 0)).argA.isSome) ||
      (decide (p ≤ j) && (C.gates.getD i (.const 0)).argB.isSome)) = true) :
    inputOf p (C.gates.getD i (.const 0)) j < C.d := by
  have hg : C.gates.getD i (.const 0) = C.gates.get ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ hi]; rfl
  rw [hg] at hP ⊢
  have hin := gate_mem_inputs C hwf ⟨i, hi⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
  unfold inputOf
  rcases hP with ⟨hjp, hA⟩ | ⟨hjp, hB⟩
  · rw [if_pos hjp]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hA
    rw [ha]; exact hin.1 a ha
  · rw [if_neg (by omega)]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hB
    rw [ha]; exact hin.2 a ha
theorem monosY_ok (τ : ℚ) (p r m b : ℕ) (C : GCircuit) (hwf : C.WellFormed) :
    ∀ mo ∈ monosY τ p r C.d b C.gates,
    (∀ v ∈ mo.2, v.1 < 2 * p + 1 + 2 ∧ v.2 < r * C.d * (m + 2)) ∧ (mo.2.map Prod.fst).Nodup := by
  intro mo hmo
  rw [monosY_eq] at hmo
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hmo
  rcases hmo with rfl | ⟨ℓ, hℓ, i, hi, hmo⟩
  · simp
  have hidx : ℓ * C.d + i < r * C.d := idx_lt (r := r) (d := C.d) (⟨ℓ, hℓ⟩, ⟨i, hi⟩)
  have hD1 := lt_dim (r * C.d) m (ℓ * C.d + i) 0 hidx (by omega)
  have hD2 := lt_dim (r * C.d) m (ℓ * C.d + i) 1 hidx (by omega)
  simp only [zero_mul, zero_add, one_mul] at hD1 hD2
  unfold innerY at hmo
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_singleton, List.not_mem_nil,
    or_false] at hmo
  rcases hmo with (rfl | ⟨T, hT, rfl⟩) | rfl
  · simp; omega
  · unfold subsetsFor at hT
    rw [List.mem_filter, List.mem_sublists] at hT
    obtain ⟨hTs, hTP⟩ := hT
    rw [List.all_eq_true] at hTP
    have hTn : T.Nodup := List.nodup_range.sublist hTs
    constructor
    · intro v hv
      simp only [List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨j, hj, rfl⟩
      · simp; omega
      · have hj2 : j < 2 * p := List.mem_range.1 (hTs.subset hj)
        have hin := inputOf_lt p C hwf i hi j (hTP j hj)
        have : ℓ * C.d + inputOf p (C.gates.getD i (.const 0)) j < r * C.d :=
          idx_lt (r := r) (d := C.d) (⟨ℓ, hℓ⟩, ⟨_, hin⟩)
        simp only
        constructor
        · omega
        · have := lt_dim (r * C.d) m _ 0 this (by omega); simp only [zero_mul, zero_add] at this
          exact this
    · simp only [List.map_cons, List.map_map, Function.comp_def]
      refine List.Nodup.cons ?_ ?_
      · simp only [List.mem_map, not_exists, not_and]; intro j _; omega
      · exact hTn.map (fun a b h => by simpa using h)
  · simp; omega
theorem playerRows_len (D m pad : ℕ) (isX : Bool) :
    ∀ row ∈ playerRows D m pad isX, row.1.length = D * (m + 2) := by
  simp only [playerRows, rowsFor, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons,
    List.mem_range]
  refine ⟨fun a _ => ?_, ?_⟩
  · simp [denseRow]
  · cases isX <;> simp
theorem strat_iff (τ : ℚ) (p r m b M pad : ℕ) (gates : List GGate)
    (k : Fin (buildGame τ p r gates.length m b M pad gates).n)
    (y : Fin ((buildGame τ p r gates.length m b M pad gates).dim k) → ℝ) :
    y ∈ (buildGame τ p r gates.length m b M pad gates).strategySet k ↔
      ∀ a < r * gates.length, InPoly13 m (ext y a) (ext y (r * gates.length + a))
        (fun j => ext y (wix (r * gates.length) j.val a)) := by
  unfold MLGame.strategySet
  rw [Set.mem_setOf_eq, bg_rows]
  exact playerRows_iff' _ _ _ _ (bg_dim τ p r _ m b M pad gates k) y
theorem coord_mem (τ : ℚ) (p r m b M pad : ℕ) (gates : List GGate)
    (x : (buildGame τ p r gates.length m b M pad gates).Profile)
    (hx : ∀ k, x k ∈ (buildGame τ p r gates.length m b M pad gates).strategySet k) (v : ℕ × ℕ) :
    (buildGame τ p r gates.length m b M pad gates).coord x v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨v1, v2⟩ := v
  by_cases h : v1 < (buildGame τ p r gates.length m b M pad gates).n
  · have := coord_eq _ x ⟨v1, h⟩ v2
    simp only at this
    rw [this]
    exact bounds_of_poly _ _ (bg_dim τ p r _ m b M pad gates _) _
      ((strat_iff τ p r m b M pad gates _ _).1 (hx _)) v2
  · unfold MLGame.coord; simp [h]
theorem bg_valid (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit) (hwf : C.WellFormed) (hr : 1 ≤ r)
    (hb : 1 ≤ b) (hd : 1 ≤ C.d) : (buildGame τ p r C.d m b M pad C.gates).Valid := by
  refine ⟨fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, ?_⟩
  · intro row hrow
    rw [bg_rows] at hrow
    rw [bg_dim]
    exact playerRows_len _ _ _ _ row hrow
  · have hok : ∀ mo ∈ ((buildGame τ p r C.d m b M pad C.gates).player k).monos,
        (∀ v ∈ mo.2, v.1 < 2 * p + 1 + 2 ∧ v.2 < r * C.d * (m + 2)) ∧ (mo.2.map Prod.fst).Nodup := by
      rw [bg_player]
      split_ifs with h0 h1
      · exact monosX_ok (r * C.d) (2 * p + 1) M m
      · exact monosY_ok τ p r m b C hwf
      · have := lt_of_lt_of_eq k.isLt (bg_n τ p r C.d m b M pad C.gates)
        exact monosCopy_ok (r * C.d) (k.val - 2) (2 * p + 1) m (by omega)
    intro mo hmo
    refine ⟨fun v hv => ?_, (hok mo hmo).2⟩
    have h1 := (hok mo hmo).1 v hv
    have hn : v.1 < (buildGame τ p r C.d m b M pad C.gates).n := by rw [bg_n]; omega
    exact ⟨hn, by rw [bg_dim]; exact h1.2⟩
  · refine ⟨0, (strat_iff τ p r m b M pad C.gates k 0).2 fun a _ => ?_⟩
    have : ∀ c, ext (0 : Fin ((buildGame τ p r C.d m b M pad C.gates).dim k) → ℝ) c = 0 := by
      intro c; unfold ext; split_ifs <;> rfl
    simp only [this]
    unfold InPoly13; simp
  · refine (Metric.isBounded_closedBall (x := (0 : Fin ((buildGame τ p r C.d m b M pad C.gates).dim k) → ℝ))
      (r := 1)).subset ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    have := bounds_of_poly _ _ (bg_dim τ p r _ m b M pad C.gates k) y
      ((strat_iff τ p r m b M pad C.gates k y).1 hy) c.val
    have e : ext y c.val = y c := by simp [ext, c.isLt]
    rw [e] at this
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  · intro x hx k
    have hk := lt_of_lt_of_eq k.isLt (bg_n τ p r C.d m b M pad C.gates)
    obtain ⟨i, hi⟩ := roleIdx_surj (p := p) k.val hk
    have hk' : k = ⟨roleIdx i, by rw [hi]; exact k.isLt⟩ := Fin.ext hi.symm
    rw [hk', util_role τ p r m b M pad C hwf]
    have hcm := coord_mem τ p r m b M pad C.gates x hx
    have hD : 0 < Fintype.card (Fin r × Fin C.d) := by simp; omega
    have hg := gu_mem m (2 * p + 1) M hD (gtilde (τ : ℝ) p C b)
      (fun z hz a => gtilde_mem (τ : ℝ) p C b r hb z hz a)
      (Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1) x)
      (fun i a => hcm _) (fun i a => hcm _) i
    constructor <;> linarith [hg.1, hg.2]
end CEPolytopeHard.Red.FE
namespace CEPolytopeHard.Red.FF
open CEPolytopeHard CEPolytopeHard.Red CEPolytopeHard.Red.FA CEPolytopeHard.Red.FB CEPolytopeHard.Red.FC
  CEPolytopeHard.Red.FD CEPolytopeHard.Red.FE CorrelatedAuctionComplexity.Main
theorem flatMap_len_ge {α β : Type} (l : List α) (f : α → List β) (hf : ∀ a, 1 ≤ (f a).length) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hf a; omega
theorem pack_len (ns : List ℕ) : ns.length ≤ (pack ns).length := by
  unfold pack
  apply flatMap_len_ge
  intro a; simp [encodeNat]; omega
theorem bg_encode (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate) :
    pad + 2 ≤ (buildGame τ p r d m b M pad gates).encode.length := by
  unfold MLGame.encode
  refine le_trans ?_ (pack_len _)
  have hrow : ∀ row : List ℚ × ℚ, 1 ≤ (encRow row).length := by intro row; simp [encRow, lenList]
  have h1 : pad ≤ (playerRows (r * d) m pad true).length := by simp [playerRows]
  have h2 := flatMap_len_ge (playerRows (r * d) m pad true) encRow hrow
  simp only [buildGame, lenList, List.flatMap_cons, encPlayer, List.length_cons, List.length_append]
  omega
theorem roleIdx_lt_n (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit) (i : Role (2 * p + 1)) :
    roleIdx i < (buildGame τ p r C.d m b M pad C.gates).n := by
  rw [bg_n]; exact roleIdx_lt i
theorem Phi_mem (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit)
    (x : (buildGame τ p r C.d m b M pad C.gates).Profile)
    (hx : ∀ k, x k ∈ (buildGame τ p r C.d m b M pad C.gates).strategySet k) (i : Role (2 * p + 1)) :
    Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1) x i ∈ LStratSet (Fin r × Fin C.d) m := by
  have hk := roleIdx_lt_n τ p r m b M pad C i
  have he : (fun c => (buildGame τ p r C.d m b M pad C.gates).coord x (roleIdx i, c)) =
      ext (x ⟨roleIdx i, hk⟩) := funext fun c => coord_eq _ x ⟨_, hk⟩ c
  unfold Phi
  rw [he]
  exact toLS_mem _ _ _ _ ((strat_iff τ p r m b M pad C.gates _ _).1 (hx _))
theorem Phi_update (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit)
    (x : (buildGame τ p r C.d m b M pad C.gates).Profile) (i : Role (2 * p + 1))
    (s : LStrat (Fin r × Fin C.d) m) (hs : s ∈ LStratSet (Fin r × Fin C.d) m) :
    Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1)
      (Function.update x ⟨roleIdx i, roleIdx_lt_n τ p r m b M pad C i⟩
        (svec r C.d m (dim := (buildGame τ p r C.d m b M pad C.gates).dim
          ⟨roleIdx i, roleIdx_lt_n τ p r m b M pad C i⟩) s))
      = Function.update (Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1) x) i s := by
  funext i'
  unfold Phi
  simp only [coord_update]
  by_cases h : i' = i
  · subst h
    rw [Function.update_self]
    simp only [if_pos rfl]
    exact toLS_svec (bg_dim τ p r C.d m b M pad C.gates _) s hs
  · rw [Function.update_of_ne h]
    have hne : roleIdx i' ≠ roleIdx i := fun h' => h (roleIdx_inj _ _ h')
    simp only [hne, if_false]
theorem ce_transfer (τ : ℚ) (p r m b M pad : ℕ) (C : GCircuit) (hwf : C.WellFormed)
    (ε : ℝ) (ν : (buildGame τ p r C.d m b M pad C.gates).Profile →₀ ℝ)
    (hν : IsApproxCE (buildGame τ p r C.d m b M pad C.gates).strategySet
        (buildGame τ p r C.d m b M pad C.gates).utility ε ν) :
    ∃ μ : (Role (2 * p + 1) → LStrat (Fin r × Fin C.d) m) →₀ ℝ,
        IsApproxCE (E := fun _ : Role (2 * p + 1) => LStrat (Fin r × Fin C.d) m)
          (fun _ => LStratSet (Fin r × Fin C.d) m)
          (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b)) (3 * ε) μ ∧
        μ.support.card ≤ ν.support.card ∧
        ∀ s ∈ μ.support, ∃ x ∈ ν.support, ∀ (ℓ : Fin r) (i : Fin C.d),
          projX (s none) (ℓ, i) = (buildGame τ p r C.d m b M pad C.gates).coord x
            (0, ℓ.val * C.d + i.val) := by
  classical
  set Φ := Phi (buildGame τ p r C.d m b M pad C.gates) r C.d m (2 * p + 1) with hΦ
  obtain ⟨hν0, hν1, hνS, hνD⟩ := hν
  have hsupp : ∀ s ∈ (ν.mapDomain Φ).support, ∃ x ∈ ν.support, Φ x = s := by
    intro s hs
    have := Finsupp.mapDomain_support hs
    simpa using this
  refine ⟨ν.mapDomain Φ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    apply Finset.sum_nonneg
    intro x _
    dsimp only
    rw [Finsupp.single_apply]
    split_ifs
    · exact hν0 x
    · exact le_refl 0
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hν1
  · intro s hs i
    obtain ⟨x, hx, rfl⟩ := hsupp s hs
    exact Phi_mem τ p r m b M pad C x (hνS x hx) i
  · intro i φ hφ
    set k : Fin (buildGame τ p r C.d m b M pad C.gates).n := ⟨roleIdx i, roleIdx_lt_n τ p r m b M pad C i⟩ with hk
    let φ' : (Fin ((buildGame τ p r C.d m b M pad C.gates).dim k) → ℝ) → (Fin ((buildGame τ p r C.d m b M pad C.gates).dim k) → ℝ) :=
      fun y => svec r C.d m (dim := (buildGame τ p r C.d m b M pad C.gates).dim k) (φ (toLS r C.d m (ext y)))
    have hφ' : Set.MapsTo φ' ((buildGame τ p r C.d m b M pad C.gates).strategySet k) ((buildGame τ p r C.d m b M pad C.gates).strategySet k) := by
      intro y hy
      have h1 := toLS_mem _ _ _ _ ((strat_iff τ p r m b M pad C.gates k y).1 hy)
      exact (strat_iff τ p r m b M pad C.gates k _).2
        (svec_poly (bg_dim τ p r C.d m b M pad C.gates k) _ (hφ h1))
    have hD := hνD k φ' hφ'
    have hΦk : ∀ x : (buildGame τ p r C.d m b M pad C.gates).Profile, toLS r C.d m (ext (x k)) = Φ x i := by
      intro x
      simp only [hΦ, Phi]
      congr 1
      funext c
      exact (coord_eq _ x k c).symm
    have hterm : ∀ x ∈ ν.support, ν x * (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i
        (Function.update (Φ x) i (φ (Φ x i))) - gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i (Φ x))
        = 3 * (ν x * ((buildGame τ p r C.d m b M pad C.gates).utility k (Function.update x k (φ' (x k))) - (buildGame τ p r C.d m b M pad C.gates).utility k x)) := by
      intro x hx
      have hmem := Phi_mem τ p r m b M pad C x (hνS x hx) i
      have hup := Phi_update τ p r m b M pad C x i (φ (Φ x i)) (hφ hmem)
      have e1 := util_role τ p r m b M pad C hwf i (Function.update x k (φ' (x k)))
        (roleIdx_lt_n τ p r m b M pad C i)
      have e2 := util_role τ p r m b M pad C hwf i x (roleIdx_lt_n τ p r m b M pad C i)
      have hφx : φ' (x k) = svec r C.d m (dim := (buildGame τ p r C.d m b M pad C.gates).dim k) (φ (Φ x i)) := by
        simp only [φ', hΦk x]
      rw [← hk] at e1 e2
      rw [e1, e2, hφx, hup]
      ring
    have hL : ∑ s ∈ (ν.mapDomain Φ).support, (ν.mapDomain Φ) s *
        (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i (Function.update s i (φ (s i))) -
          gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i s)
        = ∑ x ∈ ν.support, ν x * (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i
          (Function.update (Φ x) i (φ (Φ x i))) - gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i (Φ x)) := by
      have := Finsupp.sum_mapDomain_index (f := Φ) (s := ν)
        (h := fun s w => w * (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i
          (Function.update s i (φ (s i))) - gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b) i s))
        (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
      exact this
    rw [hL, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    linarith
  · calc (ν.mapDomain Φ).support.card ≤ (ν.support.image Φ).card :=
          Finset.card_le_card Finsupp.mapDomain_support
      _ ≤ ν.support.card := Finset.card_image_le
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := hsupp s hs
    exact ⟨x, hx, fun ℓ i => rfl⟩
theorem build_correct_F (τ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (p : ℕ)
    (hp : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ (p : ℝ)) (r m b M pad : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (hd : 1 ≤ C.d) :
    (buildGame τ p r C.d m b M pad C.gates).Valid ∧
    (buildGame τ p r C.d m b M pad C.gates).n = 2 * p + 3 ∧
    pad + 2 ≤ (buildGame τ p r C.d m b M pad C.gates).encode.length ∧
    ∀ (ε : ℝ) (ν : (buildGame τ p r C.d m b M pad C.gates).Profile →₀ ℝ),
      IsApproxCE (buildGame τ p r C.d m b M pad C.gates).strategySet
        (buildGame τ p r C.d m b M pad C.gates).utility ε ν →
      ∃ μ : (Role (2 * p + 1) → LStrat (Fin r × Fin C.d) m) →₀ ℝ,
        IsApproxCE (E := fun _ : Role (2 * p + 1) => LStrat (Fin r × Fin C.d) m)
          (fun _ => LStratSet (Fin r × Fin C.d) m)
          (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b)) (3 * ε) μ ∧
        μ.support.card ≤ ν.support.card ∧
        ∀ s ∈ μ.support, ∃ x ∈ ν.support, ∀ (ℓ : Fin r) (i : Fin C.d),
          projX (s none) (ℓ, i) = (buildGame τ p r C.d m b M pad C.gates).coord x
            (0, ℓ.val * C.d + i.val) :=
  ⟨bg_valid τ p r m b M pad C hwf hr hb hd, bg_n τ p r C.d m b M pad C.gates,
    bg_encode τ p r C.d m b M pad C.gates, fun ε ν hν => ce_transfer τ p r m b M pad C hwf ε ν hν⟩
end CEPolytopeHard.Red.FF
open CEPolytopeHard CEPolytopeHard.Red
theorem solution (τ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (p : ℕ)
    (hp : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ (p : ℝ)) (r m b M pad : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (hd : 1 ≤ C.d) :
    (buildGame τ p r C.d m b M pad C.gates).Valid ∧
    (buildGame τ p r C.d m b M pad C.gates).n = 2 * p + 3 ∧
    pad + 2 ≤ (buildGame τ p r C.d m b M pad C.gates).encode.length ∧
    ∀ (ε : ℝ) (ν : (buildGame τ p r C.d m b M pad C.gates).Profile →₀ ℝ),
      IsApproxCE (buildGame τ p r C.d m b M pad C.gates).strategySet
        (buildGame τ p r C.d m b M pad C.gates).utility ε ν →
      ∃ μ : (Role (2 * p + 1) → LStrat (Fin r × Fin C.d) m) →₀ ℝ,
        IsApproxCE (E := fun _ : Role (2 * p + 1) => LStrat (Fin r × Fin C.d) m)
          (fun _ => LStratSet (Fin r × Fin C.d) m)
          (gameUtility m (2 * p + 1) (M : ℝ) (gtilde (τ : ℝ) p C b)) (3 * ε) μ ∧
        μ.support.card ≤ ν.support.card ∧
        ∀ s ∈ μ.support, ∃ x ∈ ν.support, ∀ (ℓ : Fin r) (i : Fin C.d),
          projX (s none) (ℓ, i) = (buildGame τ p r C.d m b M pad C.gates).coord x
            (0, ℓ.val * C.d + i.val) :=
  CEPolytopeHard.Red.FF.build_correct_F τ hτ0 hτ1 p hp r m b M pad hr hb hM C hwf hfo hd
