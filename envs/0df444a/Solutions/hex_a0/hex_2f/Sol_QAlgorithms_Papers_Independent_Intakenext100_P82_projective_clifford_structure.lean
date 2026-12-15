-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P82.projective_clifford_structure
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:05:03.057594+00:00
-- url     : https://prove2.me/submissions/2092c7b2-9560-4deb-aeff-35dd60b9fd3c

import Definitions.hex_26.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P82

noncomputable section

open scoped BigOperators
open QAlgorithms.Papers.Independent.Intakenext100.P82

namespace H25PCS

local notation "Mat" => Matrix Bool Bool ℂ

/-- Gaussian integers, computably. -/
structure G where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def G.mul (x y : G) : G := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def G.add (x y : G) : G := ⟨x.re + y.re, x.im + y.im⟩
def G.toC (x : G) : ℂ := (x.re : ℂ) + (x.im : ℂ) * Complex.I

lemma G.toC_mul (x y : G) : (x.mul y).toC = x.toC * y.toC := by
  simp only [G.toC, G.mul]; push_cast; ring_nf; simp [Complex.I_sq]; ring

lemma G.toC_add (x y : G) : (x.add y).toC = x.toC + y.toC := by
  simp only [G.toC, G.add]; push_cast; ring

lemma G.toC_inj {x y : G} (h : x.toC = y.toC) : x = y := by
  cases x; cases y
  simp only [G.toC] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  simp [h1, h2]

lemma G.toC_ne {x : G} (h : x ≠ ⟨0, 0⟩) : x.toC ≠ 0 := by
  intro h0
  apply h
  apply G.toC_inj
  simpa [G.toC] using h0

structure M where
  a : G
  b : G
  c : G
  d : G
  deriving DecidableEq

def M.mul (x y : M) : M :=
  ⟨(x.a.mul y.a).add (x.b.mul y.c), (x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c), (x.c.mul y.b).add (x.d.mul y.d)⟩

def M.smul (p : G) (x : M) : M := ⟨p.mul x.a, p.mul x.b, p.mul x.c, p.mul x.d⟩

def M.one : M := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

def M.toC (x : M) : Mat :=
  Matrix.of fun i j => match i, j with
    | false, false => x.a.toC
    | false, true => x.b.toC
    | true, false => x.c.toC
    | true, true => x.d.toC

lemma M.toC_mul (x y : M) : (x.mul y).toC = x.toC * y.toC := by
  ext i j
  cases i <;> cases j <;>
    (simp [M.toC, M.mul, Matrix.mul_apply, G.toC_mul, G.toC_add]; try ring)

lemma M.toC_smul (p : G) (x : M) : (M.smul p x).toC = p.toC • x.toC := by
  ext i j
  cases i <;> cases j <;> simp [M.toC, M.smul, G.toC_mul]

lemma M.toC_one : M.one.toC = 1 := by
  ext i j
  cases i <;> cases j <;> simp [M.toC, M.one, G.toC]

lemma M.toC_inj {x y : M} (h : x.toC = y.toC) : x = y := by
  have h1 := congrFun (congrFun h false) false
  have h2 := congrFun (congrFun h false) true
  have h3 := congrFun (congrFun h true) false
  have h4 := congrFun (congrFun h true) true
  simp only [M.toC, Matrix.of_apply] at h1 h2 h3 h4
  cases x; cases y
  have := G.toC_inj h1
  have := G.toC_inj h2
  have := G.toC_inj h3
  have := G.toC_inj h4
  simp_all

def firstNZ (A B : M) : G × G :=
  if B.a ≠ ⟨0, 0⟩ then (B.a, A.a) else if B.b ≠ ⟨0, 0⟩ then (B.b, A.b)
  else if B.c ≠ ⟨0, 0⟩ then (B.c, A.c) else (B.d, A.d)

def ok (A B : M) : Prop :=
  (firstNZ A B).1 ≠ ⟨0, 0⟩ ∧ (firstNZ A B).2 ≠ ⟨0, 0⟩ ∧
    M.smul (firstNZ A B).1 A = M.smul (firstNZ A B).2 B

instance (A B : M) : Decidable (ok A B) := by unfold ok; infer_instance

def lm : BsCliffordLetter → M
  | .h => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩
  | .s => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩

def lp : BsCliffordLetter → Equiv.Perm (Fin 4)
  | .h => Equiv.swap 0 2
  | .s => Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2

def lu : BsCliffordLetter → (Mat)ˣ
  | .h => hUnit
  | .s => sUnit

def gm (w : List BsCliffordLetter) : M := (w.map lm).foldr M.mul M.one
def pm (w : List BsCliffordLetter) : Equiv.Perm (Fin 4) := (w.map lp).foldr (· * ·) 1
def um (w : List BsCliffordLetter) : (Mat)ˣ := (w.map lu).foldr (· * ·) 1

def gmI (i : Fin 24) : M := gm (cliffordWords i)
def pmI (i : Fin 24) : Equiv.Perm (Fin 4) := pm (cliffordWords i)

lemma D1 : ∀ i j : Fin 24, pmI i = pmI j → i = j := by decide +kernel

lemma D2 : ∀ i j k : Fin 24, pmI k = pmI i * pmI j → ok ((gmI i).mul (gmI j)) (gmI k) := by
  decide +kernel

lemma D3 : ∀ i : Fin 24, (gmI i).mul (lm .h) = (lm .h).mul (gmI i) →
    (gmI i).mul (lm .s) = (lm .s).mul (gmI i) → pmI i = 1 := by decide +kernel

lemma sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

lemma lm_rel (l : BsCliffordLetter) :
    ∃ r : ℂ, r ≠ 0 ∧ (lm l).toC = r • ((lu l : (Mat)ˣ) : Mat) := by
  cases l
  · refine ⟨((Real.sqrt 2 : ℝ) : ℂ), sqrt2_ne, ?_⟩
    have := sqrt2_ne
    ext i j
    cases i <;> cases j <;>
      simp [M.toC, lm, lu, hUnit, QAlgorithms.hadamard, G.toC, this]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    cases i <;> cases j <;>
      simp [M.toC, lm, lu, sUnit, QAlgorithms.phaseS, G.toC]

lemma gm_rel (w : List BsCliffordLetter) :
    ∃ r : ℂ, r ≠ 0 ∧ (gm w).toC = r • ((um w : (Mat)ˣ) : Mat) := by
  induction w with
  | nil => exact ⟨1, one_ne_zero, by simp [gm, um, M.toC_one]⟩
  | cons l w ih =>
    obtain ⟨r, hr, e⟩ := ih
    obtain ⟨s, hs, e'⟩ := lm_rel l
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    have h1 : gm (l :: w) = (lm l).mul (gm w) := rfl
    have h2 : um (l :: w) = lu l * um w := rfl
    rw [h1, h2, M.toC_mul, e, e', Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

abbrev PM := ProjectiveMatrices

lemma mk_eq_of_smul (a b : (Mat)ˣ) (c : ℂ) (h : (b : Mat) = c • (a : Mat)) :
    (QuotientGroup.mk a : PM) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq, Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  simp only [Units.val_mul, h, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Units.val_mul, inv_mul_cancel]
  simp

def Q (i : Fin 24) : PM := QuotientGroup.mk (um (cliffordWords i))

lemma key (i j k : Fin 24) (h : pmI k = pmI i * pmI j) : Q i * Q j = Q k := by
  obtain ⟨hp, hq, he⟩ := D2 i j k h
  set p := (firstNZ ((gmI i).mul (gmI j)) (gmI k)).1
  set q := (firstNZ ((gmI i).mul (gmI j)) (gmI k)).2
  obtain ⟨ri, hri, ei⟩ := gm_rel (cliffordWords i)
  obtain ⟨rj, hrj, ej⟩ := gm_rel (cliffordWords j)
  obtain ⟨rk, hrk, ek⟩ := gm_rel (cliffordWords k)
  have he' := congrArg M.toC he
  rw [M.toC_smul, M.toC_smul, M.toC_mul] at he'
  simp only [gmI] at he'
  rw [ei, ej, ek, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul] at he'
  have hne : q.toC * rk ≠ 0 := mul_ne_zero (G.toC_ne hq) hrk
  unfold Q
  rw [← QuotientGroup.mk_mul]
  apply mk_eq_of_smul _ _ ((q.toC * rk)⁻¹ * (p.toC * ri * rj))
  rw [← smul_smul, Units.val_mul, he', inv_smul_smul₀ hne]

lemma um_mem (w : List BsCliffordLetter) : (QuotientGroup.mk (um w) : PM) ∈ cliffordSubgroup := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons l w ih =>
    have h2 : um (l :: w) = lu l * um w := rfl
    rw [h2, QuotientGroup.mk_mul]
    refine Subgroup.mul_mem _ ?_ ih
    cases l
    · exact Subgroup.subset_closure (by simp [lu])
    · exact Subgroup.subset_closure (by simp [lu])

lemma comm_of_center (i : Fin 24) (l : BsCliffordLetter)
    (h : um (cliffordWords i) ∈ Subgroup.center (Mat)ˣ) :
    (gmI i).mul (lm l) = (lm l).mul (gmI i) := by
  apply M.toC_inj
  obtain ⟨r, hr, e⟩ := gm_rel (cliffordWords i)
  obtain ⟨s, hs, e'⟩ := lm_rel l
  have hc := (Subgroup.mem_center_iff.1 h) (lu l)
  have hc' := congrArg Units.val hc
  simp only [Units.val_mul] at hc'
  simp only [M.toC_mul, gmI]
  rw [e, e', Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul, hc', mul_comm]

def e : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective pmI ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j h => D1 i j h, by simp [Fintype.card_perm]; rfl⟩)

def φ : Equiv.Perm (Fin 4) →* PM :=
  MonoidHom.mk' (fun σ => Q (e.symm σ)) (by
    intro a b
    symm
    apply key
    show e (e.symm (a * b)) = e (e.symm a) * e (e.symm b)
    simp)

lemma φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro σ h
  have h' : Q (e.symm σ) = 1 := h
  unfold Q at h'
  rw [QuotientGroup.eq_one_iff] at h'
  have := D3 (e.symm σ) (comm_of_center _ .h h') (comm_of_center _ .s h')
  have h3 : e (e.symm σ) = 1 := this
  simpa using h3

lemma φ_range : φ.range = cliffordSubgroup := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    exact um_mem _
  · unfold cliffordSubgroup
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · refine ⟨e 1, ?_⟩
      show Q (e.symm (e 1)) = _
      rw [Equiv.symm_apply_apply]
      show (QuotientGroup.mk (hUnit * 1) : PM) = _
      rw [mul_one]
    · refine ⟨e 4, ?_⟩
      show Q (e.symm (e 4)) = _
      rw [Equiv.symm_apply_apply]
      show (QuotientGroup.mk (sUnit * 1) : PM) = _
      rw [mul_one]

end H25PCS

open H25PCS in
theorem solution :
    Nat.card cliffordSubgroup = 24 ∧
      Nonempty (cliffordSubgroup ≃* Equiv.Perm (Fin 4)) := by
  let E : Equiv.Perm (Fin 4) ≃* cliffordSubgroup :=
    (MonoidHom.ofInjective φ_inj).trans (MulEquiv.subgroupCongr φ_range)
  refine ⟨?_, ⟨E.symm⟩⟩
  rw [Nat.card_congr E.symm.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

end
