-- Prove2me | solution 1 for NSWUGHard.Red.yes_struct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:44.20006+00:00
-- url     : https://prove2.me/submissions/7df2bd1e-281e-4c1c-8503-a441a4afbe97

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction

open Finset

namespace NSWUGHard.Red.YesStructPf
open NSWUGHard

lemma card_supp : (univ.filter (fun v : Fin 4 → Fin 3 => v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1)).card = 9 := by
  decide

lemma card_supp_coord : ∀ (t : Fin 4) (s : Fin 3),
    (univ.filter (fun v : Fin 4 → Fin 3 => (v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1) ∧ v t = s)).card = 3 := by
  decide

lemma card_coord : ∀ (t : Fin 4) (s : Fin 3),
    (univ.filter (fun v : Fin 4 → Fin 3 => v t = s)).card = 27 := by
  decide

def chiF (v : Fin 4 → Fin 3) : Option (Fin 4) :=
  if v 0 = 0 then some 0 else if v 1 = 0 then some 1 else
    if v 2 = 0 then some 2 else if v 3 = 0 then some 3 else none

lemma chiF_zero {v : Fin 4 → Fin 3} {t : Fin 4} (h : chiF v = some t) : v t = 0 := by
  unfold chiF at h
  split_ifs at h <;> simp_all

lemma chiF_none {v : Fin 4 → Fin 3} (h : chiF v = none) : v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 ∧ v 3 ≠ 0 := by
  unfold chiF at h
  split_ifs at h <;> simp_all

lemma chiF_supp {v : Fin 4 → Fin 3} (h : v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1) : chiF v ≠ none := by
  have key : ∀ a b : Fin 3, a = 0 ∨ b = 0 ∨ a + b = 0 ∨ a + 2 * b = 0 := by decide
  intro hn
  have := chiF_none hn
  rcases key (v 0) (v 1) with h0 | h0 | h0 | h0
  · exact this.1 h0
  · exact this.2.1 h0
  · exact this.2.2.1 (h.1.trans h0)
  · exact this.2.2.2 (h.2.trans h0)

lemma sum_ite_const {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ v, if p v then c else 0) = ((univ.filter p).card : ℝ) * c := by
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

lemma etaPrime_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (v : Fin 4 → Fin 3) : 0 ≤ etaPrime ε v := by
  unfold etaPrime eta mu4
  split_ifs <;> nlinarith

lemma balanced (ε : ℝ) (t : Fin 4) (s : Fin 3) :
    (∑ v : Fin 4 → Fin 3, etaPrime ε v * (if v t = s then 1 else 0)) = 1 / 3 := by
  have hp : ∀ v : Fin 4 → Fin 3, etaPrime ε v * (if v t = s then 1 else 0) =
      (if (v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1) ∧ v t = s then (1 - ε) / 9 else 0) +
      (if v t = s then ε / 81 else 0) := by
    intro v
    unfold etaPrime eta mu4
    by_cases h1 : v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1 <;> by_cases h2 : v t = s <;>
      simp [h1, h2] <;> ring
  simp_rw [hp]
  rw [sum_add_distrib, sum_ite_const, sum_ite_const, card_supp_coord, card_coord]
  push_cast; ring

noncomputable def Pt (ε : ℝ) (t : Fin 4) : ℝ :=
  ∑ v : Fin 4 → Fin 3, etaPrime ε v * (if chiF v = some t then 1 else 0)

lemma sum_Pt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 1 - ε ≤ ∑ t, Pt ε t := by
  unfold Pt
  rw [sum_comm]
  have hp : ∀ v : Fin 4 → Fin 3,
      (if v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1 then (1 - ε) / 9 else 0) ≤
        ∑ t, etaPrime ε v * (if chiF v = some t then 1 else 0) := by
    intro v
    rw [← mul_sum]
    have hs : (∑ t : Fin 4, (if chiF v = some t then (1:ℝ) else 0)) = if chiF v = none then 0 else 1 := by
      cases hc : chiF v with
      | none => simp
      | some t0 => simp
    rw [hs]
    split_ifs with hC hn hn
    · exact absurd hn (chiF_supp hC)
    · unfold etaPrime eta mu4; rw [if_pos hC]; nlinarith
    · simp
    · simpa using etaPrime_nonneg h0 h1 v
  calc 1 - ε = ((univ.filter (fun v : Fin 4 → Fin 3 => v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1)).card : ℝ)
        * ((1 - ε) / 9) := by rw [card_supp]; push_cast; ring
    _ = ∑ v : Fin 4 → Fin 3, (if v 2 = v 0 + v 1 ∧ v 3 = v 0 + 2 * v 1 then (1 - ε) / 9 else 0) :=
        (sum_ite_const _ _).symm
    _ ≤ _ := sum_le_sum fun v _ => hp v

lemma prod_ite_eq_pow {n : ℕ} (c : Fin n) (x y : ℝ) :
    (∏ i : Fin n, if i = c then x else y) = x * y ^ (n - 1) := by
  rw [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne', prod_const, prod_const]
  simp [card_erase_of_mem]


lemma inner {R : ℕ} (ε : ℝ) (π : Fin 4 → Equiv.Perm (Fin R)) (t : Fin 4) (c : Fin R)
    (z : Fin R → Fin 3) (hz : z ((π t)⁻¹ c) = 0) :
    (∑ xs : Fin 4 → Fin R → Fin 3,
      if chiF (fun j => xs j ((π j)⁻¹ c)) = some t ∧ xs t = z then
        pEps R ε (fun j => xs j ∘ ⇑(π j)⁻¹) else 0) = (1 / 3) ^ (R - 1) * Pt ε t := by
  let Φ : (Fin 4 → Fin R → Fin 3) ≃ (Fin 4 → Fin R → Fin 3) :=
    { toFun := fun ys j => ys j ∘ ⇑(π j)
      invFun := fun xs j => xs j ∘ ⇑(π j)⁻¹
      left_inv := fun ys => by funext j x; simp
      right_inv := fun xs => by funext j x; simp }
  set w : Fin R → Fin 3 := z ∘ ⇑(π t)⁻¹ with hw
  rw [← Equiv.sum_comp Φ]
  have h1 : ∀ ys : Fin 4 → Fin R → Fin 3,
      (if chiF (fun j => Φ ys j ((π j)⁻¹ c)) = some t ∧ Φ ys t = z then
        pEps R ε (fun j => Φ ys j ∘ ⇑(π j)⁻¹) else 0) =
      ∏ i : Fin R, (etaPrime ε (fun j => ys j i) * (if ys t i = w i then 1 else 0) *
        (if i = c then (if chiF (fun j => ys j i) = some t then 1 else 0) else 1)) := by
    intro ys
    have e1 : (fun j => Φ ys j ((π j)⁻¹ c)) = fun j => ys j c := by
      funext j; simp [Φ]
    have e2 : (fun j => Φ ys j ∘ ⇑(π j)⁻¹) = ys := by
      funext j x; simp [Φ]
    have e3 : (Φ ys t = z) ↔ ys t = w := by
      constructor
      · intro h; funext x; rw [hw, ← h]; simp [Φ]
      · intro h; funext x; simp [Φ, h, hw]
    rw [e1, e2, prod_mul_distrib, prod_mul_distrib, prod_boole, prod_ite_eq']
    simp only [mem_univ, if_true]
    have e4 : (∀ i ∈ (univ : Finset (Fin R)), ys t i = w i) ↔ ys t = w := by
      simp [funext_iff]
    have e5 : (∀ i, ys t i = w i) ↔ ys t = w := funext_iff.symm
    by_cases ha : chiF (fun j => ys j c) = some t <;> by_cases hb : ys t = w <;>
      simp [ha, hb, e3, e5, pEps]
  simp_rw [h1]
  rw [show (∑ x : Fin 4 → Fin R → Fin 3, ∏ i : Fin R, ((etaPrime ε fun j => x j i) *
      (if x t i = w i then 1 else 0)) * (if i = c then (if (chiF fun j => x j i) = some t then 1 else 0) else 1))
      = ∑ W : Fin R → Fin 4 → Fin 3, ∏ i : Fin R, (etaPrime ε (W i) * (if W i t = w i then 1 else 0) *
        (if i = c then (if chiF (W i) = some t then 1 else 0) else 1)) from
      Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin 4) (_ : Fin R) => Fin 3)) _ _ (fun ys => rfl)]
  rw [← Fintype.prod_sum (fun i v => etaPrime ε v * (if v t = w i then 1 else 0) *
        (if i = c then (if chiF v = some t then 1 else 0) else 1))]
  have h3 : ∀ i : Fin R, (∑ v : Fin 4 → Fin 3, etaPrime ε v * (if v t = w i then 1 else 0) *
        (if i = c then (if chiF v = some t then 1 else 0) else 1)) = if i = c then Pt ε t else 1 / 3 := by
    intro i
    by_cases hi : i = c
    · subst hi
      have hwc : w i = 0 := by rw [hw]; exact hz
      simp only [if_true, hwc, Pt]
      refine sum_congr rfl fun v _ => ?_
      by_cases hc : chiF v = some t
      · simp [hc, chiF_zero hc]
      · simp [hc]
    · simp only [hi, if_false, mul_one]
      exact balanced ε t (w i)
  simp_rw [h3]
  rw [prod_ite_eq_pow]
  simp; ring


lemma sumB (L : UGInstance) (b : Fin L.nB) :
    (∑ a' : Fin L.nA, if (a', b) ∈ L.E then (1:ℝ) else 0) = L.degB b := by
  rw [Finset.sum_boole]
  unfold UGInstance.degB
  norm_cast
  refine (Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [mem_filter, mem_univ, true_and]
    rw [← he2]; exact he1
  · intro e1 h1 e2 h2 h
    exact Prod.ext h (((mem_filter.mp h1).2).trans ((mem_filter.mp h2).2).symm)
  · intro a' ha'
    exact ⟨(a', b), mem_filter.mpr ⟨(mem_filter.mp ha').2, rfl⟩, rfl⟩

lemma sumA (L : UGInstance) (a : Fin L.nA) :
    (∑ b' : Fin L.nB, if (a, b') ∈ L.E then (1:ℝ) else 0) = L.degA a := by
  rw [Finset.sum_boole]
  unfold UGInstance.degA
  norm_cast
  refine (Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    simp only [mem_filter, mem_univ, true_and]
    rw [← he2]; exact he1
  · intro e1 h1 e2 h2 h
    exact Prod.ext (((mem_filter.mp h1).2).trans ((mem_filter.mp h2).2).symm) h
  · intro b' hb'
    exact ⟨(a, b'), mem_filter.mpr ⟨(mem_filter.mp hb').2, rfl⟩, rfl⟩

lemma tuple_count (L : UGInstance) (b : Fin L.nB) (t : Fin 4) (a : Fin L.nA) :
    (∑ as : Fin 4 → Fin L.nA, if (∀ j, (as j, b) ∈ L.E) ∧ as t = a then (1:ℝ) else 0) =
      (if (a, b) ∈ L.E then 1 else 0) * (L.degB b : ℝ) ^ 3 := by
  have hp : ∀ as : Fin 4 → Fin L.nA, (if (∀ j, (as j, b) ∈ L.E) ∧ as t = a then (1:ℝ) else 0) =
      ∏ j, ((if (as j, b) ∈ L.E then 1 else 0) * (if j = t then (if as j = a then 1 else 0) else 1)) := by
    intro as
    rw [prod_mul_distrib, prod_boole, prod_ite_eq']
    by_cases h1 : ∀ j, (as j, b) ∈ L.E <;> by_cases h2 : as t = a <;> simp [h1, h2]
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun j a' => (if (a', b) ∈ L.E then (1:ℝ) else 0) *
    (if j = t then (if a' = a then 1 else 0) else 1))]
  have h3 : ∀ j : Fin 4, (∑ a', (if (a', b) ∈ L.E then (1:ℝ) else 0) *
      (if j = t then (if a' = a then 1 else 0) else 1)) =
      if j = t then (if (a, b) ∈ L.E then 1 else 0) else (L.degB b : ℝ) := by
    intro j
    by_cases hj : j = t
    · simp [hj]
    · simp only [hj, if_false, mul_one]; exact sumB L b
  simp_rw [h3]
  rw [prod_ite_eq_pow]

def rawCol (L : UGInstance) (labB : Fin L.nB → Fin L.R) (p : Fin L.nB × (Fin 4 → L.RAgent)) :
    Fin 4 → Fin 3 :=
  fun j => (p.2 j).2 ((L.perm ((p.2 j).1, p.1))⁻¹ (labB p.1))

lemma small_t (L : UGInstance) (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε : ℝ)
    (labA : Fin L.nA → Fin L.R) (labB : Fin L.nB → Fin L.R) (a : Fin L.nA)
    (ha : ∀ b, (a, b) ∈ L.E → L.perm (a, b) (labA a) = labB b)
    (z : Fin L.R → Fin 3) (hz : z (labA a) = 0) (t : Fin 4) :
    (∑ s : L.SmallGood, if chiF (rawCol L labB s.1) = some t ∧ s.1.2 t = (a, z) then
        L.smallValue ε s else 0) = (1 / (L.nA : ℝ)) * ((1 / 3) ^ (L.R - 1) * Pt ε t) := by
  set K := (1 / 3 : ℝ) ^ (L.R - 1) * Pt ε t with hK
  have hA : (∑ s : L.SmallGood, if chiF (rawCol L labB s.1) = some t ∧ s.1.2 t = (a, z) then
        L.smallValue ε s else 0)
      = ∑ p : Fin L.nB × (Fin 4 → L.RAgent), if (∀ j, ((p.2 j).1, p.1) ∈ L.E) then
          (if chiF (rawCol L labB p) = some t ∧ p.2 t = (a, z) then
            pEps L.R ε (fun j => (p.2 j).2 ∘ ⇑(L.perm ((p.2 j).1, p.1))⁻¹) /
              ((L.nB : ℝ) * (L.degB p.1 : ℝ) ^ 4) else 0) else 0 := by
    symm
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun q : Fin L.nB × (Fin 4 → L.RAgent) => ∀ j, ((q.2 j).1, q.1) ∈ L.E)
      _ (fun q => by simp)]
    exact Fintype.sum_congr _ _ (fun s => rfl)
  rw [hA, Fintype.sum_prod_type]
  have hC : ∀ b : Fin L.nB, (∑ g : Fin 4 → L.RAgent, if (∀ j, ((g j).1, b) ∈ L.E) then
          (if chiF (rawCol L labB (b, g)) = some t ∧ g t = (a, z) then
            pEps L.R ε (fun j => (g j).2 ∘ ⇑(L.perm ((g j).1, b))⁻¹) /
              ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) else 0) else 0)
      = (if (a, b) ∈ L.E then 1 else 0) * (L.degB b : ℝ) ^ 3 * (K / ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4)) := by
    intro b
    refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Fin L.nA) (fun _ => Fin L.R → Fin 3)) _
      (fun q => if (∀ j, (q.1 j, b) ∈ L.E) then
          (if chiF (rawCol L labB (b, fun j => (q.1 j, q.2 j))) = some t ∧ (q.1 t, q.2 t) = (a, z) then
            pEps L.R ε (fun j => q.2 j ∘ ⇑(L.perm (q.1 j, b))⁻¹) /
              ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) else 0) else 0) (fun g => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hD : ∀ as : Fin 4 → Fin L.nA, (∑ xs : Fin 4 → Fin L.R → Fin 3,
        if (∀ j, (as j, b) ∈ L.E) then
          (if chiF (rawCol L labB (b, fun j => (as j, xs j))) = some t ∧ (as t, xs t) = (a, z) then
            pEps L.R ε (fun j => xs j ∘ ⇑(L.perm (as j, b))⁻¹) /
              ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) else 0) else 0)
        = if (∀ j, (as j, b) ∈ L.E) ∧ as t = a then K / ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) else 0 := by
      intro as
      by_cases hc : ∀ j, (as j, b) ∈ L.E
      · by_cases hat : as t = a
        · rw [if_pos ⟨hc, hat⟩]
          have hz' : z ((L.perm (as t, b))⁻¹ (labB b)) = 0 := by
            rw [hat, Equiv.Perm.inv_eq_iff_eq.mpr (ha b (by rw [← hat]; exact hc t)).symm]; exact hz
          rw [hK, ← inner ε (fun j => L.perm (as j, b)) t (labB b) z hz', Finset.sum_div]
          refine sum_congr rfl fun xs _ => ?_
          rw [if_pos hc]
          rw [show rawCol L labB (b, fun j => (as j, xs j)) =
            fun j => xs j ((L.perm (as j, b))⁻¹ (labB b)) from rfl]
          simp only [Prod.mk.injEq, hat, true_and]
          split_ifs <;> simp
        · simp [hc, hat]
      · simp [hc]
    simp_rw [hD]
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have := tuple_count L b t a
    rw [Finset.sum_boole] at this
    rw [this]
  simp_rw [hC]
  obtain ⟨⟨dA, hdA⟩, ⟨dB, hdB⟩⟩ := hreg
  obtain ⟨⟨a0, b0⟩, he0⟩ := hE
  have hdBpos : (0 : ℝ) < dB := by
    have h1 := sumB L b0
    rw [hdB b0] at h1
    have : (1:ℝ) ≤ ∑ a' : Fin L.nA, if (a', b0) ∈ L.E then (1:ℝ) else 0 := by
      calc (1:ℝ) = if (a0, b0) ∈ L.E then 1 else 0 := by simp [he0]
        _ ≤ _ := single_le_sum (f := fun a' => if (a', b0) ∈ L.E then (1:ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (mem_univ a0)
    linarith
  have hnA : (0 : ℝ) < L.nA := by
    have : 0 < L.nA := Fin.pos a0
    exact_mod_cast this
  have hcount : (L.nA : ℝ) * dA = (L.nB : ℝ) * dB := by
    have h1 : (∑ a' : Fin L.nA, ∑ b' : Fin L.nB, if (a', b') ∈ L.E then (1:ℝ) else 0) =
        ∑ b' : Fin L.nB, ∑ a' : Fin L.nA, if (a', b') ∈ L.E then (1:ℝ) else 0 := sum_comm
    simp_rw [sumA, sumB, hdA, hdB] at h1
    simpa [sum_const, card_univ, Fintype.card_fin] using h1
  simp_rw [hdB]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sumA, hdA]
  field_simp
  have : (dA : ℝ) = L.nB * dB / L.nA := by field_simp; linarith
  have hnB : (L.nB : ℝ) ≠ 0 := by
    have := Fin.pos b0
    positivity
  rw [this]; field_simp


lemma card_zero_coord {R : ℕ} (i : Fin R) :
    ((univ.filter (fun x : Fin R → Fin 3 => x i = 0)).card : ℝ) = 3 ^ (R - 1) := by
  rw [← Finset.sum_boole]
  have hp : ∀ x : Fin R → Fin 3, (if x i = 0 then (1:ℝ) else 0) =
      ∏ j, (if j = i then (if x j = 0 then (1:ℝ) else 0) else 1) := by
    intro x
    rw [prod_ite_eq']
    simp
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun (j : Fin R) (v : Fin 3) =>
    if j = i then (if v = 0 then (1:ℝ) else 0) else 1)]
  have h3 : ∀ j : Fin R, (∑ v : Fin 3, if j = i then (if v = 0 then (1:ℝ) else 0) else 1) =
      if j = i then 1 else 3 := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [h3]
  rw [prod_ite_eq_pow]; ring

lemma smallValue_nonneg (L : UGInstance) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (s : L.SmallGood) :
    0 ≤ L.smallValue ε s := by
  unfold UGInstance.smallValue pEps
  apply div_nonneg
  · exact prod_nonneg fun i _ => etaPrime_nonneg h0 h1 _
  · positivity

open Classical in
noncomputable def mkX (L : UGInstance) (δ : ℝ) (labA : Fin L.nA → Fin L.R) (labB : Fin L.nB → Fin L.R)
    (σ : ∀ a : Fin L.nA, Fin (2 * 3 ^ (L.R - 1)) ≃ {x : Fin L.R → Fin 3 // x (labA a) ≠ 0})
    (D : L.RAgent → Prop) (e : {u : L.RAgent // D u} ↪ L.DummyGood δ) :
    Allocation L.RAgent (L.RGood δ)
  | Sum.inl s => match chiF (rawCol L labB s.1) with
      | some t => if (s.1.2 t).2 (labA (s.1.2 t).1) = 0 then some (s.1.2 t) else none
      | none => none
  | Sum.inr (Sum.inl g) => some (g.1, (σ g.1 g.2).1)
  | Sum.inr (Sum.inr k) => if h : ∃ u, e u = k then some (Classical.choose h).1 else none

section
variable (L : UGInstance) (δ : ℝ) (labA : Fin L.nA → Fin L.R) (labB : Fin L.nB → Fin L.R)
    (σ : ∀ a : Fin L.nA, Fin (2 * 3 ^ (L.R - 1)) ≃ {x : Fin L.R → Fin 3 // x (labA a) ≠ 0})
    (D : L.RAgent → Prop) (e : {u : L.RAgent // D u} ↪ L.DummyGood δ)

lemma mkX_inl_zero (s : L.SmallGood) (u : L.RAgent)
    (h : mkX L δ labA labB σ D e (Sum.inl s) = some u) : u.2 (labA u.1) = 0 := by
  simp only [mkX] at h
  split at h
  · split_ifs at h with hz
    cases h
    exact hz
  · cases h

lemma mkX_inl_iff (s : L.SmallGood) (u : L.RAgent) (hu : u.2 (labA u.1) = 0) :
    mkX L δ labA labB σ D e (Sum.inl s) = some u ↔
      ∃ t, chiF (rawCol L labB s.1) = some t ∧ s.1.2 t = u := by
  simp only [mkX]
  split
  · rename_i t ht
    constructor
    · intro h
      split_ifs at h with hz
      cases h
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t', ht', hu'⟩
      rw [ht] at ht'
      cases ht'
      rw [if_pos (by rw [hu']; exact hu), hu']
  · rename_i ht
    constructor
    · intro h; cases h
    · rintro ⟨t', ht', -⟩
      rw [ht] at ht'
      cases ht'

lemma mkX_dummy_D (k : L.DummyGood δ) (u : L.RAgent)
    (h : mkX L δ labA labB σ D e (Sum.inr (Sum.inr k)) = some u) : D u := by
  simp only [mkX] at h
  split_ifs at h with hk
  cases h
  exact (Classical.choose hk).2

lemma mkX_dummy_self (u : L.RAgent) (hD : D u) :
    mkX L δ labA labB σ D e (Sum.inr (Sum.inr (e ⟨u, hD⟩))) = some u := by
  simp only [mkX]
  have hk : ∃ v, e v = e ⟨u, hD⟩ := ⟨_, rfl⟩
  rw [dif_pos hk]
  have := e.injective (Classical.choose_spec hk)
  rw [this]

lemma mkX_large (g : L.LargeGood) :
    mkX L δ labA labB σ D e (Sum.inr (Sum.inl g)) = some (g.1, (σ g.1 g.2).1) := rfl

lemma mkX_OL_iff (u : L.RAgent) :
    L.OwnLargeRecipient (mkX L δ labA labB σ D e) u ↔ u.2 (labA u.1) ≠ 0 := by
  unfold UGInstance.OwnLargeRecipient
  constructor
  · rintro ⟨k, hk⟩
    rw [mkX_large] at hk
    have := (σ u.1 k).2
    rw [Option.some.injEq] at hk
    rw [← hk] at this ⊢
    exact this
  · intro h
    refine ⟨(σ u.1).symm ⟨u.2, h⟩, ?_⟩
    rw [mkX_large]
    simp

end


lemma card_large_eq (R : ℕ) (hR : 0 < R) (i : Fin R) :
    Fintype.card (Fin (2 * 3 ^ (R - 1))) = Fintype.card {x : Fin R → Fin 3 // x i ≠ 0} := by
  rw [Fintype.card_fin, Fintype.card_subtype]
  have h0 : (univ.filter (fun x : Fin R → Fin 3 => x i = 0)).card = 3 ^ (R - 1) := by
    exact_mod_cast card_zero_coord i
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R → Fin 3)))
    (fun x => x i = 0)
  rw [card_univ, Fintype.card_pi, h0] at hsum
  simp only [Fintype.card_fin, prod_const, card_univ] at hsum
  have hR1 : 3 ^ R = 3 * 3 ^ (R - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hR1] at hsum
  simp only [ne_eq]
  omega

lemma card_dummy_le (L : UGInstance) (δ : ℝ) (A' : Finset (Fin L.nA))
    (hA' : (1 - δ) * (L.nA : ℝ) ≤ (A'.card : ℝ)) (labA : Fin L.nA → Fin L.R) :
    Fintype.card {u : L.RAgent // u.1 ∉ A' ∧ u.2 (labA u.1) = 0} ≤ Fintype.card (L.DummyGood δ) := by
  rw [Fintype.card_fin, Fintype.card_subtype]
  set m := (univ.filter (fun a : Fin L.nA => a ∉ A')).card with hm
  have hcnt : ((univ.filter (fun u : L.RAgent => u.1 ∉ A' ∧ u.2 (labA u.1) = 0)).card : ℝ) =
      (m : ℝ) * 3 ^ (L.R - 1) := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    have hp : ∀ (a : Fin L.nA) (x : Fin L.R → Fin 3),
        (if a ∉ A' ∧ x (labA a) = 0 then (1:ℝ) else 0) =
          (if a ∉ A' then 1 else 0) * (if x (labA a) = 0 then 1 else 0) := by
      intro a x
      by_cases h1 : a ∉ A' <;> by_cases h2 : x (labA a) = 0 <;> simp [h1, h2]
    simp_rw [hp, ← Finset.mul_sum, Finset.sum_boole, card_zero_coord, ← Finset.sum_mul,
      Finset.sum_boole]
    rw [hm]
  have hmle : (m : ℝ) ≤ δ * L.nA := by
    have h1 : (m : ℝ) + A'.card = L.nA := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin L.nA)))
        (fun a => a ∉ A')
      simp only [not_not, card_univ, Fintype.card_fin] at this
      rw [Finset.filter_mem_eq_inter, univ_inter] at this
      rw [hm]; exact_mod_cast this
    linarith
  have hfl : m ≤ ⌊δ * (L.nA : ℝ)⌋₊ := Nat.le_floor hmle
  have : (univ.filter (fun u : L.RAgent => u.1 ∉ A' ∧ u.2 (labA u.1) = 0)).card =
      m * 3 ^ (L.R - 1) := by exact_mod_cast hcnt
  rw [this]
  exact Nat.mul_le_mul_right _ hfl

end NSWUGHard.Red.YesStructPf

open NSWUGHard NSWUGHard.Red.YesStructPf Finset in
theorem solution (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) (hYes : L.Yes δ) :
    ∃ X : Allocation L.RAgent (L.RGood δ),
      (∀ g : L.LargeGood, ∃ x, X (Sum.inr (Sum.inl g)) = some (g.1, x)) ∧
      (∀ (u : L.RAgent) (g g' : L.LargeGood), X (Sum.inr (Sum.inl g)) = some u →
        X (Sum.inr (Sum.inl g')) = some u → g = g') ∧
      (∀ (u : L.RAgent) (g : L.RGood δ), L.OwnLargeRecipient X u → X g = some u →
        ∃ lg : L.LargeGood, g = Sum.inr (Sum.inl lg)) ∧
      (∀ u : L.RAgent, ¬ L.OwnLargeRecipient X u → ∀ largeVal : ℝ,
        (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) ≤ bundleValue (L.redVal ε δ largeVal) X u) := by
  obtain ⟨A', hA', Λ, hΛ⟩ := hYes
  let σ : ∀ a : Fin L.nA, Fin (2 * 3 ^ (L.R - 1)) ≃ {x : Fin L.R → Fin 3 // x (Λ.labA a) ≠ 0} :=
    fun a => Fintype.equivOfCardEq (card_large_eq L.R hR (Λ.labA a))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (card_dummy_le L δ A' hA' Λ.labA)
  set X := mkX L δ Λ.labA Λ.labB σ (fun u => u.1 ∉ A' ∧ u.2 (Λ.labA u.1) = 0) e with hX
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro g
    exact ⟨_, mkX_large ..⟩
  · rintro u ⟨a, k⟩ ⟨a', k'⟩ h h'
    rw [hX, mkX_large] at h h'
    rw [← h'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := (σ a).injective (Subtype.ext h2)
    rw [this]
  · intro u g hOL hg
    rw [hX, mkX_OL_iff] at hOL
    rcases g with s | lg | k
    · exact absurd (mkX_inl_zero _ _ _ _ _ _ _ s u hg) hOL
    · exact ⟨lg, rfl⟩
    · exact absurd (mkX_dummy_D _ _ _ _ _ _ _ k u hg).2 hOL
  · intro u hOL largeVal
    rw [hX, mkX_OL_iff, not_not] at hOL
    unfold bundleValue
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL : (∑ g : L.LargeGood, if X (Sum.inr (Sum.inl g)) = some u then
        L.redVal ε δ largeVal u (Sum.inr (Sum.inl g)) else 0) = 0 := by
      refine sum_eq_zero fun g _ => if_neg fun h => ?_
      have hOL' : L.OwnLargeRecipient X u := by
        rw [hX, mkX_large] at h
        refine ⟨g.2, ?_⟩
        have h1 : g.1 = u.1 := congrArg Prod.fst (Option.some.inj h)
        rw [hX, ← h1, mkX_large]
        exact h
      rw [hX, mkX_OL_iff] at hOL'
      exact hOL' hOL
    suffices H : (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) ≤
        (∑ s : L.SmallGood, if X (Sum.inl s) = some u then
          L.redVal ε δ largeVal u (Sum.inl s) else 0) +
        ((∑ g : L.LargeGood, if X (Sum.inr (Sum.inl g)) = some u then
          L.redVal ε δ largeVal u (Sum.inr (Sum.inl g)) else 0) +
        ∑ k : L.DummyGood δ, if X (Sum.inr (Sum.inr k)) = some u then
          L.redVal ε δ largeVal u (Sum.inr (Sum.inr k)) else 0) by
      convert H
    rw [hL, zero_add]
    have hS0 : 0 ≤ ∑ s : L.SmallGood, if X (Sum.inl s) = some u then
        L.redVal ε δ largeVal u (Sum.inl s) else 0 := by
      refine sum_nonneg fun s _ => ?_
      split_ifs
      · simp only [UGInstance.redVal]
        split_ifs
        · exact smallValue_nonneg L hε0 hε1 s
        · exact le_refl _
      · exact le_refl _
    have hcst : 0 ≤ (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) := by
      apply div_nonneg (by linarith); positivity
    have hD0 : 0 ≤ ∑ k : L.DummyGood δ, if X (Sum.inr (Sum.inr k)) = some u then
        L.redVal ε δ largeVal u (Sum.inr (Sum.inr k)) else 0 := by
      refine sum_nonneg fun k _ => ?_
      split_ifs
      · exact hcst
      · exact le_refl _
    by_cases hA : u.1 ∈ A'
    · -- small goods suffice
      suffices hS : (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) ≤
          ∑ s : L.SmallGood, if X (Sum.inl s) = some u then
            L.redVal ε δ largeVal u (Sum.inl s) else 0 by linarith
      have hpt : ∀ s : L.SmallGood, (if X (Sum.inl s) = some u then
          L.redVal ε δ largeVal u (Sum.inl s) else 0) =
          ∑ t : Fin 4, if chiF (rawCol L Λ.labB s.1) = some t ∧ s.1.2 t = (u.1, u.2) then
            L.smallValue ε s else 0 := by
        intro s
        by_cases h : X (Sum.inl s) = some u
        · rw [if_pos h]
          obtain ⟨t, ht, hu⟩ := (mkX_inl_iff _ _ _ _ _ _ _ s u hOL).mp h
          simp only [UGInstance.redVal]
          rw [if_pos ⟨t, hu⟩]
          rw [Finset.sum_eq_single t]
          · rw [if_pos ⟨ht, hu⟩]
          · intro t' _ ht'
            rw [if_neg]
            rintro ⟨h1, -⟩
            rw [ht] at h1
            exact ht' (Option.some.inj h1).symm
          · intro hn; exact absurd (mem_univ t) hn
        · rw [if_neg h]
          symm
          refine sum_eq_zero fun t _ => if_neg ?_
          rintro ⟨h1, h2⟩
          exact h ((mkX_inl_iff _ _ _ _ _ _ _ s u hOL).mpr ⟨t, h1, h2⟩)
      simp_rw [hpt]
      rw [Finset.sum_comm]
      have ha : ∀ b, (u.1, b) ∈ L.E → L.perm (u.1, b) (Λ.labA u.1) = Λ.labB b :=
        fun b hb => hΛ (u.1, b) hb hA
      simp_rw [small_t L hreg hE ε Λ.labA Λ.labB u.1 ha u.2 hOL]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hP := sum_Pt hε0 hε1
      have hnA : (0 : ℝ) < L.nA := by
        obtain ⟨⟨a0, _⟩, _⟩ := hE
        have : 0 < L.nA := Fin.pos a0
        exact_mod_cast this
      have h3 : (0 : ℝ) < (1 / 3) ^ (L.R - 1) := by positivity
      calc (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1))
          = 1 / (L.nA : ℝ) * ((1 / 3) ^ (L.R - 1) * (1 - ε)) := by
            rw [div_pow, one_pow]; field_simp
        _ ≤ 1 / (L.nA : ℝ) * ((1 / 3) ^ (L.R - 1) * ∑ t, Pt ε t) := by
            gcongr
    · -- one dummy good
      have hD : u.1 ∉ A' ∧ u.2 (Λ.labA u.1) = 0 := ⟨hA, hOL⟩
      suffices hS : (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) ≤
          ∑ k : L.DummyGood δ, if X (Sum.inr (Sum.inr k)) = some u then
            L.redVal ε δ largeVal u (Sum.inr (Sum.inr k)) else 0 by linarith
      have hk := mkX_dummy_self L δ Λ.labA Λ.labB σ _ e u hD
      calc (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1))
          = if X (Sum.inr (Sum.inr (e ⟨u, hD⟩))) = some u then
            L.redVal ε δ largeVal u (Sum.inr (Sum.inr (e ⟨u, hD⟩))) else 0 := by
            rw [if_pos hk]; rfl
        _ ≤ _ := single_le_sum (f := fun k : L.DummyGood δ => if X (Sum.inr (Sum.inr k)) = some u then
            L.redVal ε δ largeVal u (Sum.inr (Sum.inr k)) else 0)
            (fun k _ => by split_ifs; exacts [hcst, le_refl _]) (mem_univ _)
