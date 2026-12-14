-- Prove2me | solution 3 for BurauFaithful.burau_three_spec_kernel
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:48:30.975403+00:00
-- url     : https://prove2.me/submissions/1883f524-390a-4e2d-bd41-17d9ffd1ef5d

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

open BurauFaithful

namespace P2M_52a67d60

open BraidsLinksMCG BurauFaithful

abbrev B3 := ArtinBraidGroup 3

noncomputable def φ : B3 →* GL (Fin 3) ℤ :=
  (Matrix.GeneralLinearGroup.map (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ))).comp
    (burauRep 3)

noncomputable def act (g : B3) (u : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ((φ g : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).mulVec u

lemma act_mul (g h : B3) (u : Fin 3 → ℤ) : act (g * h) u = act g (act h u) := by
  simp [act, map_mul, Units.val_mul, Matrix.mulVec_mulVec]

lemma act_one (u : Fin 3 → ℤ) : act 1 u = u := by
  simp [act]

def s1 : B3 := sigma ⟨0, by decide⟩
def s2 : B3 := sigma ⟨1, by decide⟩

lemma burauRep_sigma (i : Fin (3 - 1)) : burauRep 3 (sigma i) = burauGen i := by
  rw [burauRep, sigma]
  exact PresentedGroup.toGroup.of _

lemma φ_sigma (i : Fin (3 - 1)) : ((φ (sigma i) : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
    (burauMatrix i).map (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)) := by
  simp only [φ, MonoidHom.comp_apply, burauRep_sigma]
  rfl

lemma φ_s1 : ((φ s1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = !![2, -1, 0; 1, 0, 0; 0, 0, 1] := by
  rw [s1, φ_sigma]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [burauMatrix_apply]

lemma φ_s2 : ((φ s2 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, 0; 0, 2, -1; 0, 1, 0] := by
  rw [s2, φ_sigma]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [burauMatrix_apply]


lemma act_s1 (u : Fin 3 → ℤ) : act s1 u = ![2 * u 0 - u 1, u 0, u 2] := by
  rw [act, φ_s1]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma act_s2 (u : Fin 3 → ℤ) : act s2 u = ![u 0, 2 * u 1 - u 2, u 1] := by
  rw [act, φ_s2]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma braid : s1 * s2 * s1 = s2 * s1 * s2 := by
  have hmem : (FreeGroup.of (⟨0, by decide⟩ : Fin (3-1)) * FreeGroup.of ⟨1, by decide⟩ *
      FreeGroup.of ⟨0, by decide⟩ *
      (FreeGroup.of ⟨1, by decide⟩ * FreeGroup.of ⟨0, by decide⟩ * FreeGroup.of ⟨1, by decide⟩)⁻¹)
        ∈ braidRels 3 := by
    right; exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl⟩
  have h := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

def S : B3 := s1 * s2 * s1
def Bb : B3 := s1 * s2
def Z : B3 := S * S

lemma Bb3 : Bb ^ 3 = Z := by
  calc Bb ^ 3 = (s1 * s2 * s1) * (s2 * s1 * s2) := by
          simp only [Bb, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = Z := by rw [← braid]; rfl

lemma comm_S : Commute S Z := by
  show S * (S * S) = (S * S) * S
  group

lemma comm_Bb : Commute Bb Z := by
  rw [← Bb3]
  exact Commute.self_pow Bb 3

def bpow (e : Bool) : B3 := if e then Bb ^ 2 else Bb

def W : List Bool → B3
  | [] => 1
  | e :: l => S * bpow e * W l

def tS (t : Bool) : B3 := if t then S else 1

def NF (g : B3) : Prop := ∃ (m : ℤ) (f : ℕ) (l : List Bool) (t : Bool), f < 3 ∧
  g = Z ^ m * Bb ^ f * W l * tS t

lemma NF_S {g : B3} (hg : NF g) : NF (S * g) := by
  obtain ⟨m, f, l, t, hf, rfl⟩ := hg
  have hc : S * Z ^ m = Z ^ m * S := (comm_S.zpow_right m).eq
  interval_cases f
  · cases l with
    | nil =>
      cases t
      · refine ⟨m, 0, [], true, by norm_num, ?_⟩
        simp only [W, tS, pow_zero, mul_one, Bool.false_eq_true, if_false, if_true]
        exact hc
      · refine ⟨m + 1, 0, [], false, by norm_num, ?_⟩
        simp only [W, tS, pow_zero, mul_one]
        rw [← mul_assoc, hc, mul_assoc, zpow_add_one]
        simp [Z]
    | cons e l =>
      refine ⟨m + 1, if e then 2 else 1, l, t, by split_ifs <;> norm_num, ?_⟩
      have hb : bpow e = Bb ^ (if e then 2 else 1) := by
        cases e <;> simp [bpow]
      simp only [W, pow_zero, mul_one, ← hb]
      rw [zpow_add_one]
      simp only [← mul_assoc]
      rw [hc]
      simp only [Z, mul_assoc]
  · refine ⟨m, 0, false :: l, t, by norm_num, ?_⟩
    simp only [W, bpow, pow_zero, mul_one, pow_one, Bool.false_eq_true, if_false]
    simp only [← mul_assoc]
    rw [hc]
  · refine ⟨m, 0, true :: l, t, by norm_num, ?_⟩
    simp only [W, bpow, pow_zero, mul_one, if_true]
    simp only [← mul_assoc]
    rw [hc]

lemma NF_Bb {g : B3} (hg : NF g) : NF (Bb * g) := by
  obtain ⟨m, f, l, t, hf, rfl⟩ := hg
  have hc : Bb * Z ^ m = Z ^ m * Bb := (comm_Bb.zpow_right m).eq
  interval_cases f
  · refine ⟨m, 1, l, t, by norm_num, ?_⟩
    simp only [← mul_assoc, pow_zero, mul_one, pow_one]
    rw [hc]
  · refine ⟨m, 2, l, t, by norm_num, ?_⟩
    simp only [← mul_assoc, pow_one]
    rw [hc, pow_two, mul_assoc (Z ^ m)]
  · refine ⟨m + 1, 0, l, t, by norm_num, ?_⟩
    simp only [← mul_assoc, pow_zero, mul_one]
    rw [hc, zpow_add_one, ← Bb3]
    simp only [mul_assoc, pow_succ, pow_zero, one_mul]

lemma NF_Zinv {g : B3} (hg : NF g) : NF (Z⁻¹ * g) := by
  obtain ⟨m, f, l, t, hf, rfl⟩ := hg
  refine ⟨m - 1, f, l, t, hf, ?_⟩
  rw [zpow_sub_one]
  simp only [mul_assoc]
  rw [← mul_assoc Z⁻¹, (Commute.zpow_right (Commute.refl Z) m).inv_left.eq]
  simp only [mul_assoc]


lemma s1_eq : s1 = Z⁻¹ * (Bb * (Bb * S)) := by
  rw [← Bb3]; simp only [Bb, S, pow_succ, pow_zero, one_mul]; group

lemma s1inv_eq : s1⁻¹ = Z⁻¹ * (S * Bb) := by
  simp only [Z, S, Bb]; group

lemma s2_eq : s2 = Z⁻¹ * (S * (Bb * Bb)) := by
  simp only [Z, S, Bb]; group

lemma s2inv_eq : s2⁻¹ = Z⁻¹ * (Bb * S) := by
  rw [← Bb3]; simp only [Bb, S, pow_succ, pow_zero, one_mul]; group

lemma all_NF (g : B3) : NF g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin (3-1) → B3)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, [], false, by norm_num, by simp [W, tS]; rfl⟩
  | mul_left x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · change NF (s1 * y)
      rw [s1_eq]; simp only [mul_assoc]
      exact NF_Zinv (NF_Bb (NF_Bb (NF_S ih)))
    · change NF (s2 * y)
      rw [s2_eq]; simp only [mul_assoc]
      exact NF_Zinv (NF_S (NF_Bb (NF_Bb ih)))
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · change NF (s1⁻¹ * y)
      rw [s1inv_eq]; simp only [mul_assoc]
      exact NF_Zinv (NF_S (NF_Bb ih))
    · change NF (s2⁻¹ * y)
      rw [s2inv_eq]; simp only [mul_assoc]
      exact NF_Zinv (NF_Bb (NF_S ih))

lemma act_S (u : Fin 3 → ℤ) : act S u = ![2 * u 0 - 2 * u 1 + u 2, 2 * u 0 - u 1, u 0] := by
  simp only [S, act_mul, act_s1, act_s2]
  ext i; fin_cases i <;> simp <;> ring

lemma act_Bb (u : Fin 3 → ℤ) : act Bb u = ![2 * u 0 - 2 * u 1 + u 2, u 0, u 1] := by
  simp only [Bb, act_mul, act_s1, act_s2]
  ext i; fin_cases i <;> simp <;> ring

lemma act_ZZ (u : Fin 3 → ℤ) : act (Z * Z) u = u := by
  simp only [Z, act_mul, act_S]
  ext i; fin_cases i <;> simp <;> ring

def K (u : Fin 3 → ℤ) : Prop := u 1 = u 0 + u 2

lemma act_Z {u : Fin 3 → ℤ} (hu : K u) : act Z u = -u := by
  simp only [Z, act_mul, act_S]
  unfold K at hu
  ext i; fin_cases i <;> simp <;> linarith

lemma K_neg {u : Fin 3 → ℤ} (hu : K u) : K (-u) := by
  unfold K at *; simp; linarith

lemma act_neg (g : B3) (u : Fin 3 → ℤ) : act g (-u) = -act g u := by
  simp [act, Matrix.mulVec_neg]

lemma act_zpow_fix {g : B3} (hg : ∀ u, K u → act g u = u) (n : ℤ) :
    ∀ u, K u → act (g ^ n) u = u := by
  have hinv : ∀ u, K u → act g⁻¹ u = u := by
    intro u hu
    conv_lhs => rw [← hg u hu]
    rw [← act_mul, inv_mul_cancel, act_one]
  induction n using Int.induction_on with
  | zero => intro u _; simp [act_one]
  | succ n ih =>
    intro u hu
    rw [zpow_add_one, act_mul, hg u hu, ih u hu]
  | pred n ih =>
    intro u hu
    rw [zpow_sub_one, act_mul, hinv u hu, ih u hu]

lemma act_ZZ_zpow (n : ℤ) (u : Fin 3 → ℤ) (hu : K u) : act ((Z * Z) ^ n) u = u :=
  act_zpow_fix (fun v _ => act_ZZ v) n u hu

lemma act_Z_zpow (m : ℤ) (u : Fin 3 → ℤ) (hu : K u) :
    (Even m ∧ act (Z ^ m) u = u) ∨ (¬ Even m ∧ act (Z ^ m) u = -u) := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · left
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [hk, zpow_mul, zpow_two]
    exact act_ZZ_zpow k u hu
  · right
    refine ⟨by rw [Int.not_even_iff_odd]; exact ⟨k, hk⟩, ?_⟩
    rw [hk, zpow_add_one, zpow_mul, zpow_two, act_mul, act_Z hu]
    exact act_ZZ_zpow k (-u) (K_neg hu)


def PX (u : Fin 3 → ℤ) : Prop := K u ∧ 0 < u 0 * u 2
def PY (u : Fin 3 → ℤ) : Prop := K u ∧ u 0 * u 2 < 0
def PX1 (u : Fin 3 → ℤ) : Prop := PX u ∧ (u 0 - u 2) * u 2 < 0
def PX2 (u : Fin 3 → ℤ) : Prop := PX u ∧ 0 < (u 0 - u 2) * u 2
def PY1 (u : Fin 3 → ℤ) : Prop := PY u ∧ (u 0 + u 2) * u 2 < 0
def PY2 (u : Fin 3 → ℤ) : Prop := PY u ∧ 0 < (u 0 + u 2) * u 2

lemma S_XY {u : Fin 3 → ℤ} (h : PX u) : PY (act S u) := by
  obtain ⟨hk, hp⟩ := h
  unfold K at hk
  rw [act_S]
  refine ⟨?_, ?_⟩ <;> simp [K, hk] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

lemma S_YX {u : Fin 3 → ℤ} (h : PY u) : PX (act S u) := by
  obtain ⟨hk, hp⟩ := h
  unfold K at hk
  rw [act_S]
  refine ⟨?_, ?_⟩ <;> simp [K, hk] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

lemma S_Y1X1 {u : Fin 3 → ℤ} (h : PY1 u) : PX1 (act S u) := by
  obtain ⟨⟨hk, hp⟩, hq⟩ := h
  refine ⟨S_YX ⟨hk, hp⟩, ?_⟩
  unfold K at hk
  rw [act_S]
  simp
  rcases lt_trichotomy (u 2) 0 with h2 | h2 | h2
  · have : 0 < u 0 := by nlinarith
    have : 0 < u 0 + u 2 := by nlinarith
    nlinarith
  · rw [h2] at hp; simp at hp
  · have : u 0 < 0 := by nlinarith
    have : u 0 + u 2 < 0 := by nlinarith
    nlinarith

lemma S_Y2X2 {u : Fin 3 → ℤ} (h : PY2 u) : PX2 (act S u) := by
  obtain ⟨⟨hk, hp⟩, hq⟩ := h
  refine ⟨S_YX ⟨hk, hp⟩, ?_⟩
  unfold K at hk
  rw [act_S]
  simp
  rcases lt_trichotomy (u 2) 0 with h2 | h2 | h2
  · have : 0 < u 0 := by nlinarith
    have : u 0 + u 2 < 0 := by nlinarith
    nlinarith
  · rw [h2] at hp; simp at hp
  · have : u 0 < 0 := by nlinarith
    have : 0 < u 0 + u 2 := by nlinarith
    nlinarith

lemma B_XY2 {u : Fin 3 → ℤ} (h : PX u) : PY2 (act Bb u) := by
  obtain ⟨hk, hp⟩ := h
  unfold K at hk
  rw [act_Bb]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [K, hk] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

lemma B2_XY1 {u : Fin 3 → ℤ} (h : PX u) : PY1 (act (Bb ^ 2) u) := by
  obtain ⟨hk, hp⟩ := h
  unfold K at hk
  rw [pow_two, act_mul, act_Bb, act_Bb]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [K, hk] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

lemma bpow_XY {u : Fin 3 → ℤ} (e : Bool) (h : PX u) :
    (if e then PY1 else PY2) (act (bpow e) u) := by
  cases e
  · exact B_XY2 h
  · exact B2_XY1 h

lemma W_cons_X {u : Fin 3 → ℤ} (e : Bool) (l : List Bool)
    (ih : PX (act (W l) u)) : (if e then PX1 else PX2) (act (W (e :: l)) u) := by
  simp only [W, act_mul]
  have := bpow_XY e ih
  cases e
  · exact S_Y2X2 this
  · exact S_Y1X1 this

lemma W_X {u : Fin 3 → ℤ} (l : List Bool) (h : PX u) : PX (act (W l) u) := by
  induction l with
  | nil => simpa [W, act_one] using h
  | cons e l ih =>
    have := W_cons_X e l ih
    cases e
    · exact this.1
    · exact this.1


lemma contra {P : (Fin 3 → ℤ) → Prop} {v : Fin 3 → ℤ} (g : B3) (hw : P (act g v))
    (hv : ¬ P v) (hv' : ¬ P (-v)) (h : act g v = v ∨ act g v = -v) : False := by
  rcases h with h | h <;> rw [h] at hw <;> contradiction

def vX1 : Fin 3 → ℤ := ![1, 3, 2]
def vX2 : Fin 3 → ℤ := ![2, 3, 1]
def vY1 : Fin 3 → ℤ := ![-2, -1, 1]
def vY2 : Fin 3 → ℤ := ![-1, 1, 2]

lemma hX1 : PX1 vX1 := by simp [PX1, PX, K, vX1]
lemma hX2 : PX2 vX2 := by simp [PX2, PX, K, vX2]
lemma hY1 : PY1 vY1 := by simp [PY1, PY, K, vY1]
lemma hY2 : PY2 vY2 := by simp [PY2, PY, K, vY2]

lemma pingpong (f : ℕ) (hf : f < 3) (l : List Bool) (t : Bool)
    (H : ∀ u, K u → act (Bb ^ f * W l * tS t) u = u ∨ act (Bb ^ f * W l * tS t) u = -u) :
    f = 0 ∧ l = [] ∧ t = false := by
  rcases l with _ | ⟨e, l⟩ <;> cases t <;> interval_cases f
  · exact ⟨rfl, rfl, rfl⟩
  · exfalso
    refine contra (P := PY) (v := vX1) _ ?_ (by simp [PY, K, vX1]) (by simp [PY, K, vX1])
      (H _ hX1.1.1)
    simp only [W, tS, act_mul, act_one, pow_one, mul_one, Bool.false_eq_true, if_false]
    exact (B_XY2 hX1.1).1
  · exfalso
    refine contra (P := PY) (v := vX1) _ ?_ (by simp [PY, K, vX1]) (by simp [PY, K, vX1])
      (H _ hX1.1.1)
    simp only [W, tS, act_mul, act_one, mul_one, Bool.false_eq_true, if_false]
    exact (B2_XY1 hX1.1).1
  · exfalso
    refine contra (P := PY) (v := vX1) _ ?_ (by simp [PY, K, vX1]) (by simp [PY, K, vX1])
      (H _ hX1.1.1)
    simp only [W, tS, act_mul, act_one, pow_zero, one_mul, if_true]
    exact S_XY hX1.1
  · exfalso
    refine contra (P := PY2) (v := vY1) _ ?_ (by simp [PY2, PY, K, vY1])
      (by simp [PY2, PY, K, vY1]) (H _ hY1.1.1)
    simp only [W, tS, act_mul, act_one, pow_one, if_true]
    exact B_XY2 (S_YX hY1.1)
  · exfalso
    refine contra (P := PY1) (v := vY2) _ ?_ (by simp [PY1, PY, K, vY2])
      (by simp [PY1, PY, K, vY2]) (H _ hY2.1.1)
    simp only [W, tS, act_mul, act_one, if_true]
    exact B2_XY1 (S_YX hY2.1)
  · -- f = 0, l = e :: l, t = false
    exfalso
    cases e
    · refine contra (P := PX2) (v := vX1) _ ?_ (by simp [PX2, PX, K, vX1])
        (by simp [PX2, PX, K, vX1]) (H _ hX1.1.1)
      simp only [tS, pow_zero, one_mul, mul_one, Bool.false_eq_true, if_false]
      exact W_cons_X false l (W_X l hX1.1)
    · refine contra (P := PX1) (v := vX2) _ ?_ (by simp [PX1, PX, K, vX2])
        (by simp [PX1, PX, K, vX2]) (H _ hX2.1.1)
      simp only [tS, pow_zero, one_mul, mul_one, Bool.false_eq_true, if_false]
      exact W_cons_X true l (W_X l hX2.1)
  · exfalso
    refine contra (P := PY) (v := vX1) _ ?_ (by simp [PY, K, vX1]) (by simp [PY, K, vX1])
      (H _ hX1.1.1)
    simp only [tS, act_mul, pow_one, mul_one, Bool.false_eq_true, if_false]
    exact (B_XY2 (W_X (e :: l) hX1.1)).1
  · exfalso
    refine contra (P := PY) (v := vX1) _ ?_ (by simp [PY, K, vX1]) (by simp [PY, K, vX1])
      (H _ hX1.1.1)
    simp only [tS, act_mul, mul_one, Bool.false_eq_true, if_false]
    exact (B2_XY1 (W_X (e :: l) hX1.1)).1
  · exfalso
    refine contra (P := PX) (v := vY1) _ ?_ (by simp [PX, K, vY1]) (by simp [PX, K, vY1])
      (H _ hY1.1.1)
    simp only [tS, act_mul, pow_zero, one_mul, if_true]
    exact W_X (e :: l) (S_YX hY1.1)
  · exfalso
    refine contra (P := PY2) (v := vY1) _ ?_ (by simp [PY2, PY, K, vY1])
      (by simp [PY2, PY, K, vY1]) (H _ hY1.1.1)
    simp only [tS, act_mul, pow_one, if_true]
    exact B_XY2 (W_X (e :: l) (S_YX hY1.1))
  · exfalso
    refine contra (P := PY1) (v := vY2) _ ?_ (by simp [PY1, PY, K, vY2])
      (by simp [PY1, PY, K, vY2]) (H _ hY2.1.1)
    simp only [tS, act_mul, if_true]
    exact B2_XY1 (W_X (e :: l) (S_YX hY2.1))


lemma φ_Bb6 : φ (Bb ^ 6) = 1 := by
  have h6 : Bb ^ 6 = Z * Z := by
    rw [show (6:ℕ) = 3 + 3 from rfl, pow_add, Bb3]
  rw [h6]
  apply Units.ext
  rw [Matrix.ext_iff_mulVec]
  intro v
  have := act_ZZ v
  simpa [act] using this

lemma easy (k : ℤ) : φ (Bb ^ (6 * k)) = 1 := by
  rw [zpow_mul, map_zpow, show ((6 : ℤ)) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, φ_Bb6, one_zpow]

theorem hard (β : B3) (hβ : φ β = 1) : ∃ k : ℤ, β = Bb ^ (6 * k) := by
  obtain ⟨m, f, l, t, hf, rfl⟩ := all_NF β
  have hβ' : Z ^ m * Bb ^ f * W l * tS t = Z ^ m * (Bb ^ f * W l * tS t) := by
    simp only [mul_assoc]
  rw [hβ'] at hβ ⊢
  have hact : ∀ u, act (Z ^ m * (Bb ^ f * W l * tS t)) u = u := by
    intro u; simp [act, hβ]
  have key : ∀ u, act (Bb ^ f * W l * tS t) u = act (Z ^ (-m)) u := by
    intro u
    have : Bb ^ f * W l * tS t = Z ^ (-m) * (Z ^ m * (Bb ^ f * W l * tS t)) := by
      rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    rw [this, act_mul, hact]
  have H : ∀ u, K u → act (Bb ^ f * W l * tS t) u = u ∨ act (Bb ^ f * W l * tS t) u = -u := by
    intro u hu
    rcases act_Z_zpow (-m) u hu with ⟨_, h1⟩ | ⟨_, h1⟩
    · left; rw [key, h1]
    · right; rw [key, h1]
  obtain ⟨rfl, rfl, rfl⟩ := pingpong f hf l t H
  have h1 : Bb ^ 0 * W [] * tS false = 1 := by simp [W, tS]
  rw [h1, mul_one] at hact ⊢
  rcases act_Z_zpow m vX1 hX1.1.1 with ⟨he, _⟩ | ⟨_, h2⟩
  · obtain ⟨k, hk⟩ := he
    refine ⟨k, ?_⟩
    rw [hk, ← Bb3, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  · exfalso
    rw [hact vX1] at h2
    have := congrFun h2 0
    simp [vX1] at this

end P2M_52a67d60

theorem solution (β : BraidsLinksMCG.ArtinBraidGroup 3) :
    Matrix.GeneralLinearGroup.map (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ))
        (BurauFaithful.burauRep 3 β) = 1 ↔
      ∃ k : ℤ, β = (BraidsLinksMCG.sigma ⟨0, by decide⟩ * BraidsLinksMCG.sigma ⟨1, by decide⟩) ^
        (6 * k) := by
  constructor
  · intro h
    exact P2M_52a67d60.hard β h
  · rintro ⟨k, rfl⟩
    exact P2M_52a67d60.easy k

