-- Prove2me | solution 1 for ChainMapHierarchy.lemma_V_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:26:44.033266+00:00
-- url     : https://prove2.me/submissions/fa820767-2816-460e-b4a5-a8a43178fa5d

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CMV4

variable {C : F2Complex}

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma deg_Qd (q : (cupCode C 1).Qubit) : C.deg q.1 = 1 := by
  have h := q.2
  change C.deg q.1 + -1 = 0 at h
  omega

/-- The nested product of the basis vectors of a tuple. -/
def Nc (P : CochainProduct C) (m : ℕ) (e : Fin (m + 1) → (cupCode C 1).Qubit) : C.ι → ZMod 2 :=
  nestCup P m (fun j => C.basisVec (e j).1)

lemma Nc_succ (P : CochainProduct C) (m : ℕ) (e : Fin (m + 2) → (cupCode C 1).Qubit) :
    Nc P (m + 1) e = P.mul (C.basisVec (e 0).1) (Nc P m (Fin.tail e)) := rfl

lemma basisVec_deg (x : C.ι) : C.basisVec x ∈ C.degSubmodule (C.deg x) := by
  intro y hy
  simp only [basisVec]
  exact Pi.single_eq_of_ne (fun (h : y = x) => hy (by rw [h])) _

lemma Nc_deg (P : CochainProduct C) :
    ∀ (m : ℕ) (e : Fin (m + 1) → (cupCode C 1).Qubit), Nc P m e ∈ C.degSubmodule ((m : ℤ) + 1) := by
  intro m
  induction m with
  | zero =>
    intro e
    have h := basisVec_deg (C := C) (e 0).1
    rw [deg_Qd] at h
    simpa [Nc, nestCup] using h
  | succ m ih =>
    intro e
    rw [Nc_succ]
    have h1 := basisVec_deg (C := C) (e 0).1
    rw [deg_Qd] at h1
    have h2 := P.deg_mul 1 ((m : ℤ) + 1) _ _ h1 (ih (Fin.tail e))
    have : (1 : ℤ) + ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [this] at h2
    exact h2

/-- Expansion of the second argument in the basis. -/
lemma mul_expand (P : CochainProduct C) (a b : C.ι → ZMod 2) :
    P.mul a b = ∑ z, b z • P.mul a (C.basisVec z) := by
  have hb : b = ∑ z, b z • C.basisVec z := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      rw [Pi.single_eq_of_ne (Ne.symm hz), mul_zero]
    · simp
  conv_lhs => rw [hb]
  rw [map_sum]
  simp only [map_smul]

lemma mul_apply_ne (P : CochainProduct C) (a b : C.ι → ZMod 2) (x : C.ι)
    (h : P.mul a b x ≠ 0) : ∃ z, b z ≠ 0 ∧ P.mul a (C.basisVec z) x ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  rw [mul_expand, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun z _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : b z = 0
  · rw [hz, zero_mul]
  · rw [hc z hz, mul_zero]

lemma mul_ne (P : CochainProduct C) (a b : C.ι → ZMod 2) (h : P.mul a b ≠ 0) :
    ∃ z, b z ≠ 0 ∧ P.mul a (C.basisVec z) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, P.mul a b x ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  obtain ⟨z, hz, hz'⟩ := mul_apply_ne P a b x hx
  exact ⟨z, hz, fun h0 => hz' (by rw [h0]; rfl)⟩

/-- The support of a cochain. -/
def supp' (v : C.ι → ZMod 2) : Finset C.ι := Finset.univ.filter fun x => v x ≠ 0

lemma supp_mul_le (P : CochainProduct C) (a b : C.ι → ZMod 2) :
    supp' (P.mul a b) ⊆ (supp' b).biUnion fun z => supp' (P.mul a (C.basisVec z)) := by
  intro x hx
  simp only [supp', Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨z, hz, hz'⟩ := mul_apply_ne P a b x hx
  simp only [supp', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨z, hz, hz'⟩


/-! ### Counting tuples with a nonzero nested product -/

section Count

variable (P : CochainProduct C) (n s : ℕ)

lemma supp_basisVec_card (x : C.ι) : (supp' (C.basisVec x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun a ha' b hb' => ?_)
  have ha : C.basisVec x a ≠ 0 := (Finset.mem_filter.mp ha').2
  have hb : C.basisVec x b ≠ 0 := (Finset.mem_filter.mp hb').2
  simp only [basisVec] at ha hb
  by_contra h
  by_cases hax : a = x
  · exact hb (Pi.single_eq_of_ne (fun hbx => h (hax.trans hbx.symm)) _)
  · exact ha (Pi.single_eq_of_ne hax _)

lemma deg_of_Nc_ne (m : ℕ) (e : Fin (m + 1) → (cupCode C 1).Qubit) (z : C.ι)
    (hz : Nc P m e z ≠ 0) : C.deg z = (m : ℤ) + 1 := by
  by_contra h
  exact hz (Nc_deg P m e z h)

lemma Bsz (hout : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P 1 q s) :
    ∀ m : ℕ, m + 1 ≤ n → ∀ e : Fin (m + 1) → (cupCode C 1).Qubit,
      (supp' (Nc P m e)).card ≤ s ^ m := by
  intro m
  induction m with
  | zero =>
    intro _ e
    simpa [Nc, nestCup] using supp_basisVec_card (C := C) (e 0).1
  | succ m ih =>
    intro hm e
    rw [Nc_succ]
    have hN := ih (by omega) (Fin.tail e)
    have hos := hout ((m : ℤ) + 1) (by omega) (by omega)
    calc (supp' (P.mul (C.basisVec (e 0).1) (Nc P m (Fin.tail e)))).card
        ≤ ((supp' (Nc P m (Fin.tail e))).biUnion
            fun z => supp' (P.mul (C.basisVec (e 0).1) (C.basisVec z))).card :=
          Finset.card_le_card (supp_mul_le P _ _)
      _ ≤ ∑ z ∈ supp' (Nc P m (Fin.tail e)),
            (supp' (P.mul (C.basisVec (e 0).1) (C.basisVec z))).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ supp' (Nc P m (Fin.tail e)), s := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          have hz' : Nc P m (Fin.tail e) z ≠ 0 := by
            simpa [supp'] using hz
          exact hos.1 (e 0).1 z (deg_Qd (e 0)) (deg_of_Nc_ne P m _ z hz')
      _ = (supp' (Nc P m (Fin.tail e))).card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s ^ m * s := Nat.mul_le_mul_right _ hN
      _ = s ^ (m + 1) := (pow_succ s m).symm

lemma tail_inj (m : ℕ) (e e' : Fin (m + 2) → (cupCode C 1).Qubit) (h0 : (e 0).1 = (e' 0).1)
    (ht : Fin.tail e = Fin.tail e') : e = e' := by
  rw [← Fin.cons_self_tail e, ← Fin.cons_self_tail e', ht, Subtype.ext h0]

lemma Acount (hout : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P 1 q s) :
    ∀ m : ℕ, m + 1 ≤ n → ∀ x : C.ι,
      (Finset.univ.filter fun e : Fin (m + 1) → (cupCode C 1).Qubit => Nc P m e x ≠ 0).card ≤
        s ^ m := by
  intro m
  induction m with
  | zero =>
    intro _ x
    simp only [pow_zero]
    refine Finset.card_le_one.mpr (fun e he0 e' he0' => ?_)
    have he : C.basisVec (e 0).1 x ≠ 0 := (Finset.mem_filter.mp he0).2
    have he' : C.basisVec (e' 0).1 x ≠ 0 := (Finset.mem_filter.mp he0').2
    simp only [basisVec] at he he'
    have h1 : (e 0).1 = x := by
      by_contra h
      exact he (Pi.single_eq_of_ne (Ne.symm h) _)
    have h2 : (e' 0).1 = x := by
      by_contra h
      exact he' (Pi.single_eq_of_ne (Ne.symm h) _)
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact Subtype.ext (h1.trans h2.symm)
  | succ m ih =>
    intro hm x
    by_cases hx : C.deg x = ((m + 1 : ℕ) : ℤ) + 1
    · set Pr := Finset.univ.filter fun pr : C.ι × C.ι =>
        C.deg pr.1 = 1 ∧ C.deg pr.2 = (m : ℤ) + 1 ∧
          P.mul (C.basisVec pr.1) (C.basisVec pr.2) x ≠ 0 with hPr
      have hPrs : Pr.card ≤ s := by
        have hos := hout ((m : ℤ) + 1) (by omega) (by omega)
        refine le_trans (le_of_eq ?_) (hos.2 x (by rw [hx]; push_cast; ring))
        rfl
      have hsub : (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
          Nc P (m + 1) e x ≠ 0) ⊆ Pr.biUnion fun pr =>
            Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              (e 0).1 = pr.1 ∧ Nc P m (Fin.tail e) pr.2 ≠ 0 := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [Nc_succ] at he
        obtain ⟨z, hz, hz'⟩ := mul_apply_ne P _ _ x he
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hPr]
        exact ⟨((e 0).1, z), ⟨deg_Qd (e 0), deg_of_Nc_ne P m _ z hz, hz'⟩, rfl, hz⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ pr ∈ Pr, (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              (e 0).1 = pr.1 ∧ Nc P m (Fin.tail e) pr.2 ≠ 0).card := Finset.card_biUnion_le
        _ ≤ ∑ pr ∈ Pr, s ^ m := by
            refine Finset.sum_le_sum (fun pr _ => ?_)
            refine le_trans ?_ (ih (by omega) pr.2)
            refine Finset.card_le_card_of_injOn Fin.tail ?_ ?_
            · intro e he
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
              exact he.2
            · intro e he e' he' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he he'
              exact tail_inj m e e' (he.1.trans he'.1.symm) h
        _ = Pr.card * s ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s * s ^ m := Nat.mul_le_mul_right _ hPrs
        _ = s ^ (m + 1) := by ring
    · have : (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
          Nc P (m + 1) e x ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ h
        exact hx (deg_of_Nc_ne P (m + 1) e x h)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _


lemma Nc_ne_tail (m : ℕ) (e : Fin (m + 2) → (cupCode C 1).Qubit) (h : Nc P (m + 1) e ≠ 0) :
    Nc P m (Fin.tail e) ≠ 0 := by
  intro h0
  apply h
  rw [Nc_succ, h0, map_zero]

lemma Tcount (hin : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) → InputSparse P 1 q s)
    (hout : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P 1 q s) :
    ∀ m : ℕ, m ≤ n → ∀ (j : Fin (m + 1)) (x : (cupCode C 1).Qubit),
      (Finset.univ.filter fun e : Fin (m + 1) → (cupCode C 1).Qubit =>
        e j = x ∧ Nc P m e ≠ 0).card ≤ (s + 1) ^ (m * m) := by
  intro m
  induction m with
  | zero =>
    intro _ j x
    simp only [Nat.mul_zero, pow_zero]
    refine Finset.card_le_one.mpr (fun e he e' he' => ?_)
    have h1 := (Finset.mem_filter.mp he).2.1
    have h2 := (Finset.mem_filter.mp he').2.1
    funext i
    rw [Fin.fin_one_eq_zero i, ← Fin.fin_one_eq_zero j, h1, h2]
  | succ m ih =>
    intro hm j x
    have his := hin ((m : ℤ) + 1) (by omega) (by omega)
    have hs1 : s ≤ s + 1 := Nat.le_succ s
    cases j using Fin.cases with
    | zero =>
      set Zs := Finset.univ.filter fun z : C.ι =>
        C.deg z = (m : ℤ) + 1 ∧ P.mul (C.basisVec x.1) (C.basisVec z) ≠ 0 with hZs
      have hZ : Zs.card ≤ s := by
        refine le_trans (le_of_eq ?_) (his.1 x.1 (deg_Qd x))
        rw [hZs]
      have hsub : (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
          e 0 = x ∧ Nc P (m + 1) e ≠ 0) ⊆ Zs.biUnion fun z =>
            Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              (e 0).1 = x.1 ∧ Nc P m (Fin.tail e) z ≠ 0 := by
        intro e he
        obtain ⟨he1, he2⟩ := (Finset.mem_filter.mp he).2
        rw [Nc_succ, he1] at he2
        obtain ⟨z, hz, hz'⟩ := mul_ne P _ _ he2
        rw [Finset.mem_biUnion]
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, deg_of_Nc_ne P m _ z hz, hz'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he1], hz⟩⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ z ∈ Zs, (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              (e 0).1 = x.1 ∧ Nc P m (Fin.tail e) z ≠ 0).card := Finset.card_biUnion_le
        _ ≤ ∑ z ∈ Zs, s ^ m := by
            refine Finset.sum_le_sum (fun z _ => ?_)
            refine le_trans ?_ (Acount P n s hout m (by omega) z)
            refine Finset.card_le_card_of_injOn Fin.tail ?_ ?_
            · intro e he
              have := (Finset.mem_filter.mp he).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2⟩
            · intro e he e' he' h
              have h1 := (Finset.mem_filter.mp he).2
              have h2 := (Finset.mem_filter.mp he').2
              exact tail_inj m e e' (h1.1.trans h2.1.symm) h
        _ = Zs.card * s ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s * s ^ m := Nat.mul_le_mul_right _ hZ
        _ ≤ (s + 1) * (s + 1) ^ m := Nat.mul_le_mul hs1 (Nat.pow_le_pow_left hs1 m)
        _ = (s + 1) ^ (m + 1) := by ring
        _ ≤ (s + 1) ^ ((m + 1) * (m + 1)) :=
            Nat.pow_le_pow_right (Nat.succ_pos s) (by nlinarith)
    | succ j' =>
      set T' := Finset.univ.filter fun t : Fin (m + 1) → (cupCode C 1).Qubit =>
        t j' = x ∧ Nc P m t ≠ 0 with hT'
      have hT : T'.card ≤ (s + 1) ^ (m * m) := ih (by omega) j' x
      have hsub : (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
          e j'.succ = x ∧ Nc P (m + 1) e ≠ 0) ⊆ T'.biUnion fun t =>
            Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              Fin.tail e = t ∧ P.mul (C.basisVec (e 0).1) (Nc P m t) ≠ 0 := by
        intro e he
        obtain ⟨he1, he2⟩ := (Finset.mem_filter.mp he).2
        rw [Finset.mem_biUnion]
        refine ⟨Fin.tail e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, Nc_ne_tail P m e he2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩⟩
        rw [← Nc_succ]
        exact he2
      have hfib : ∀ t ∈ T', (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
          Fin.tail e = t ∧ P.mul (C.basisVec (e 0).1) (Nc P m t) ≠ 0).card ≤ s ^ m * s := by
        intro t _
        have h1 : (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
            Fin.tail e = t ∧ P.mul (C.basisVec (e 0).1) (Nc P m t) ≠ 0).card ≤
            (Finset.univ.filter fun y : (cupCode C 1).Qubit =>
              P.mul (C.basisVec y.1) (Nc P m t) ≠ 0).card := by
          refine Finset.card_le_card_of_injOn (fun e => e 0) ?_ ?_
          · intro e he
            have := (Finset.mem_filter.mp he).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2⟩
          · intro e he e' he' h
            have h1 := (Finset.mem_filter.mp he).2
            have h2 := (Finset.mem_filter.mp he').2
            exact tail_inj m e e' (congrArg Subtype.val h) (h1.1.trans h2.1.symm)
        have h2 : (Finset.univ.filter fun y : (cupCode C 1).Qubit =>
            P.mul (C.basisVec y.1) (Nc P m t) ≠ 0) ⊆ (supp' (Nc P m t)).biUnion fun z =>
              Finset.univ.filter fun y : (cupCode C 1).Qubit =>
                P.mul (C.basisVec y.1) (C.basisVec z) ≠ 0 := by
          intro y hy
          obtain ⟨z, hz, hz'⟩ := mul_ne P _ _ (Finset.mem_filter.mp hy).2
          rw [Finset.mem_biUnion]
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩⟩
        have h3 : ∀ z ∈ supp' (Nc P m t), (Finset.univ.filter fun y : (cupCode C 1).Qubit =>
            P.mul (C.basisVec y.1) (C.basisVec z) ≠ 0).card ≤ s := by
          intro z hz
          have hz' : Nc P m t z ≠ 0 := (Finset.mem_filter.mp hz).2
          refine le_trans ?_ (his.2 z (deg_of_Nc_ne P m t z hz'))
          refine Finset.card_le_card_of_injOn (fun y => y.1) ?_ ?_
          · intro y hy
            have := (Finset.mem_filter.mp hy).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, deg_Qd y, this⟩
          · intro y _ y' _ h
            exact Subtype.ext h
        calc _ ≤ _ := h1
          _ ≤ _ := Finset.card_le_card h2
          _ ≤ ∑ z ∈ supp' (Nc P m t), (Finset.univ.filter fun y : (cupCode C 1).Qubit =>
                P.mul (C.basisVec y.1) (C.basisVec z) ≠ 0).card := Finset.card_biUnion_le
          _ ≤ ∑ z ∈ supp' (Nc P m t), s := Finset.sum_le_sum h3
          _ = (supp' (Nc P m t)).card * s := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ s ^ m * s := Nat.mul_le_mul_right _ (Bsz P n s hout m (by omega) t)
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ T', (Finset.univ.filter fun e : Fin (m + 2) → (cupCode C 1).Qubit =>
              Fin.tail e = t ∧ P.mul (C.basisVec (e 0).1) (Nc P m t) ≠ 0).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ t ∈ T', s ^ m * s := Finset.sum_le_sum hfib
        _ = T'.card * (s ^ m * s) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (s + 1) ^ (m * m) * ((s + 1) ^ m * (s + 1)) :=
            Nat.mul_le_mul hT (Nat.mul_le_mul (Nat.pow_le_pow_left hs1 m) hs1)
        _ = (s + 1) ^ (m * m + m + 1) := by ring
        _ ≤ (s + 1) ^ ((m + 1) * (m + 1)) :=
            Nat.pow_le_pow_right (Nat.succ_pos s) (by nlinarith)

end Count


/-! ### Circuit tools (as for Theorem III.5) -/

lemma sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn2] <;> decide

lemma greedy_color {E : Type} [Fintype E] [DecidableEq E] (adj : E → E → Prop)
    (hirr : ∀ e, ¬ adj e e) (hsymm : ∀ e f, adj e f → adj f e) (Δ : ℕ)
    (hdeg : ∀ e, (Finset.univ.filter (adj e)).card ≤ Δ) :
    ∃ c : E → Fin (Δ + 1), ∀ e f, adj e f → c e ≠ c f := by
  have key : ∀ S : Finset E, ∃ c : E → Fin (Δ + 1), ∀ e ∈ S, ∀ f ∈ S, adj e f → c e ≠ c f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
    | insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hused : ((S.filter (adj a)).image c).card < Δ + 1 := by
        calc ((S.filter (adj a)).image c).card ≤ (S.filter (adj a)).card := Finset.card_image_le
          _ ≤ (Finset.univ.filter (adj a)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ Δ := hdeg a
          _ < Δ + 1 := Nat.lt_succ_self _
      obtain ⟨k, hk⟩ : ∃ k : Fin (Δ + 1), k ∉ (S.filter (adj a)).image c := by
        by_contra h
        push_neg at h
        have h1 : (Finset.univ : Finset (Fin (Δ + 1))) ⊆ (S.filter (adj a)).image c :=
          fun k _ => h k
        have h2 := Finset.card_le_card h1
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      refine ⟨Function.update c a k, fun e he f hf hef => ?_⟩
      rw [Finset.mem_insert] at he hf
      by_cases hea : e = a
      · subst hea
        have hfe : f ≠ e := fun h => hirr e (h ▸ hef)
        have hfS : f ∈ S := hf.resolve_left hfe
        rw [Function.update_self, Function.update_of_ne hfe]
        intro h
        apply hk
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hfS, hef⟩)
      · have heS : e ∈ S := he.resolve_left hea
        by_cases hfa : f = a
        · subst hfa
          rw [Function.update_self, Function.update_of_ne hea]
          intro h
          apply hk
          rw [← h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨heS, hsymm _ _ hef⟩)
        · have hfS : f ∈ S := hf.resolve_left hfa
          rw [Function.update_of_ne hea, Function.update_of_ne hfa]
          exact hc e heS f hfS hef
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun e f h => hc e (Finset.mem_univ _) f (Finset.mem_univ _) h⟩

lemma phaseOp_mul {Q : Type} [Fintype Q] (P R : Cfg Q → ZMod 2) :
    phaseOp P * phaseOp R = phaseOp (fun y => P y + R y) := by
  simp only [phaseOp, Matrix.diagonal_mul_diagonal, sgn2_add]

lemma phaseOp_zero {Q : Type} [Fintype Q] : phaseOp (fun _ : Cfg Q => (0 : ZMod 2)) = 1 := by
  simp only [phaseOp, sgn2, if_true]
  exact Matrix.diagonal_one

lemma list_prod_phaseOp {Q : Type} [Fintype Q] {α : Type} (l : List α) (P : α → Cfg Q → ZMod 2) :
    (l.map fun a => phaseOp (P a)).prod = phaseOp (fun y => (l.map fun a => P a y).sum) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil]; exact phaseOp_zero.symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, phaseOp_mul]

lemma sum_fin_list {n : ℕ} {β : Type} [AddCommMonoid β] (f : Fin n → β) :
    ((List.finRange n).map f).sum = ∑ k, f k := by
  rw [Fin.sum_univ_def]


/-! ### The copy-cup circuit -/

section Circuit

variable (P : CochainProduct C) (n : ℕ) (M : C.ι → ZMod 2)

/-- The `C^{ℓ-1}Z` terms of the copy-cup gate. -/
abbrev HE : Type :=
  {e : Fin (n + 1) → (cupCode C 1).Qubit // invariant P n (fun j => C.basisVec (e j).1) M ≠ 0}

def Conf {P : CochainProduct C} {n : ℕ} {M : C.ι → ZMod 2} (e f : HE P n M) : Prop :=
  e ≠ f ∧ ∃ j, e.1 j = f.1 j

/-- The support of a term. -/
def suppE (e : Fin (n + 1) → (cupCode C 1).Qubit) : Finset (JQ fun _ : Fin (n + 1) => cupCode C 1) :=
  Finset.univ.image fun j => (⟨j, e j⟩ : JQ fun _ : Fin (n + 1) => cupCode C 1)

lemma suppE_inj (e : Fin (n + 1) → (cupCode C 1).Qubit) :
    Function.Injective fun j => (⟨j, e j⟩ : JQ fun _ : Fin (n + 1) => cupCode C 1) := by
  intro i j h
  exact (Sigma.mk.inj_iff.mp h).1

lemma suppE_card (e : Fin (n + 1) → (cupCode C 1).Qubit) : (suppE n e).card = n + 1 := by
  rw [suppE, Finset.card_image_of_injective _ (suppE_inj n e), Finset.card_univ, Fintype.card_fin]

lemma mem_suppE (e : Fin (n + 1) → (cupCode C 1).Qubit) (p : JQ fun _ : Fin (n + 1) => cupCode C 1)
    (hp : p ∈ suppE n e) : p.2 = e p.1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  rfl

lemma suppE_disj (e f : Fin (n + 1) → (cupCode C 1).Qubit) (h : ∀ j, e j ≠ f j) :
    Disjoint (suppE n e) (suppE n f) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact h p.1 ((mem_suppE n e p hp).symm.trans (mem_suppE n f p hp'))

lemma prod_suppE (e : Fin (n + 1) → (cupCode C 1).Qubit)
    (y : Cfg (JQ fun _ : Fin (n + 1) => cupCode C 1)) :
    ∏ q ∈ suppE n e, y q = ∏ j, y ⟨j, e j⟩ := by
  rw [suppE, Finset.prod_image (fun i _ j _ h => suppE_inj n e h)]

lemma invariant_ne_Nc (e : Fin (n + 1) → (cupCode C 1).Qubit)
    (h : invariant P n (fun j => C.basisVec (e j).1) M ≠ 0) : Nc P n e ≠ 0 := by
  intro h0
  apply h
  show C.pair (Nc P n e) M = 0
  rw [h0]
  simp [pair]

lemma conf_card (s : ℕ) (hin : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) → InputSparse P 1 q s)
    (hout : ∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P 1 q s) (e : HE P n M) :
    (Finset.univ.filter (Conf e)).card ≤ (n + 1) * (s + 1) ^ (n * n) := by
  have hsub : Finset.univ.filter (Conf e) ⊆ Finset.univ.biUnion fun j =>
      Finset.univ.filter fun f : HE P n M => f.1 j = e.1 j := by
    intro f hf
    obtain ⟨_, j, hj⟩ := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j, (Finset.univ.filter fun f : HE P n M => f.1 j = e.1 j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin (n + 1), (s + 1) ^ (n * n) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine le_trans ?_ (Tcount P n s hin hout n le_rfl j (e.1 j))
        refine Finset.card_le_card_of_injOn (fun f => f.1) ?_ ?_
        · intro f hf
          have := (Finset.mem_filter.mp hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this, invariant_ne_Nc P n M f.1 f.2⟩
        · intro f _ f' _ h
          exact Subtype.ext h
    _ = (n + 1) * (s + 1) ^ (n * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma copyCup_eq_terms :
    copyCupGate C P n 1 M = phaseOp (fun y => ∑ e : HE P n M, ∏ j, y ⟨j, e.1 j⟩) := by
  unfold copyCupGate
  congr 1
  funext y
  symm
  calc ∑ e : HE P n M, ∏ j, y ⟨j, e.1 j⟩
      = ∑ e ∈ Finset.univ.filter (fun e : Fin (n + 1) → (cupCode C 1).Qubit =>
          invariant P n (fun j => C.basisVec (e j).1) M ≠ 0), ∏ j, y ⟨j, e j⟩ :=
        (Finset.sum_subtype _ (by simp) (fun e : Fin (n + 1) → (cupCode C 1).Qubit =>
          ∏ j, y ⟨j, e j⟩)).symm
    _ = ∑ e : Fin (n + 1) → (cupCode C 1).Qubit,
          if invariant P n (fun j => C.basisVec (e j).1) M ≠ 0 then ∏ j, y ⟨j, e j⟩ else 0 :=
        Finset.sum_filter _ _
    _ = _ := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases h : invariant P n (fun j => C.basisVec (e j).1) M = 0
        · rw [if_neg (not_not.mpr h), h, zero_mul]
        · rw [if_pos h]
          rcases zmod2_cases (invariant P n (fun j => C.basisVec (e j).1) M) with h1 | h1
          · exact absurd h1 h
          · rw [h1, one_mul]

end Circuit

end CMV4

open CMV4 in
/-- **Lemma V.4**, arXiv:2609.02999v1, p. 50. -/
theorem solution :
    ∃ F : ℕ → ℕ → ℕ, ∀ (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ)
      (M : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1)) (s : ℕ),
      (∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) → InputSparse P.toCochainProduct 1 q s) →
      (∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P.toCochainProduct 1 q s) →
        HasDepthAtMost (IsMCZGateExactly (n + 1)) (F n s)
          (copyCupGate C P.toCochainProduct n 1 M) := by
  refine ⟨fun n s => (n + 1) * (s + 1) ^ (n * n) + 1, ?_⟩
  intro C _ P n M _ s hin hout
  obtain ⟨c, hc⟩ := greedy_color (Conf (P := P.toCochainProduct) (n := n) (M := M))
    (fun e h => h.1 rfl)
    (fun e f h => ⟨Ne.symm h.1, let ⟨j, hj⟩ := h.2; ⟨j, hj.symm⟩⟩)
    ((n + 1) * (s + 1) ^ (n * n)) (conf_card P.toCochainProduct n M s hin hout)
  set gateOf : HE P.toCochainProduct n M → Gate (JQ fun _ : Fin (n + 1) => cupCode C 1) :=
    fun e => ⟨suppE n e.1, mczOp (suppE n e.1)⟩ with hgate
  set L : Fin ((n + 1) * (s + 1) ^ (n * n) + 1) → List (Gate (JQ fun _ : Fin (n + 1) => cupCode C 1)) :=
    fun k => ((Finset.univ.filter fun e => c e = k).toList).map gateOf with hLdef
  refine ⟨(List.finRange ((n + 1) * (s + 1) ^ (n * n) + 1)).map L, ?_, ?_, ?_⟩
  · intro Lk hLk
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hLk
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨suppE n e.1, suppE_card n e.1, rfl⟩
    · rw [hLdef, List.pairwise_map]
      refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) (fun e he f hf hef => ?_)
      rw [Finset.mem_toList, Finset.mem_filter] at he hf
      apply suppE_disj
      intro j hj
      exact hc e f ⟨hef, j, hj⟩ (he.2.trans hf.2.symm)
  · simp
  · rw [copyCup_eq_terms]
    unfold circuitOp
    have hlayer : ∀ k, layerOp (L k) = phaseOp (fun y => ∑ e ∈ Finset.univ.filter (fun e => c e = k),
        ∏ j, y ⟨j, e.1 j⟩) := by
      intro k
      unfold layerOp
      rw [hLdef]
      simp only [List.map_map]
      have : (Gate.op ∘ gateOf) = fun e : HE P.toCochainProduct n M =>
          phaseOp (fun y : Cfg (JQ fun _ : Fin (n + 1) => cupCode C 1) => ∏ j, y ⟨j, e.1 j⟩) := by
        funext e
        simp only [Function.comp_apply, hgate, mczOp]
        congr 1
        funext y
        exact prod_suppE n e.1 y
      rw [this, list_prod_phaseOp]
      congr 1
      funext y
      rw [Finset.sum_map_toList]
    rw [List.map_map]
    have : (layerOp ∘ L) = fun k => phaseOp (fun y => ∑ e ∈ Finset.univ.filter (fun e => c e = k),
        ∏ j, y ⟨j, e.1 j⟩) := by
      funext k
      exact hlayer k
    rw [this, ← List.map_reverse, list_prod_phaseOp]
    congr 1
    funext y
    rw [List.map_reverse, List.sum_reverse, sum_fin_list]
    exact Finset.sum_fiberwise _ _ _
