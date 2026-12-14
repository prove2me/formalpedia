-- Prove2me | solution 1 for TrapClifford.lemma_2_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:49:14.30799+00:00
-- url     : https://prove2.me/submissions/7cffb055-b62c-4caf-b2b6-55dca23e7b9a

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

open TrapClifford

namespace P2M_4edbd1c5

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma isUnit_det_of_mem {U : Matrix (Fin n) (Fin n) F} (h : U ∈ invUpper F n) :
    IsUnit U.det := by
  rw [det_of_isUpperTriangular (fun i j hij => h.1 i j hij)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => h.2 i)

lemma diag_mul {U V : Matrix (Fin n) (Fin n) F} (hU : ∀ i j, j < i → U i j = 0)
    (hV : ∀ i j, j < i → V i j = 0) (i : Fin n) : (U * V) i i = U i i * V i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hU i k h, zero_mul]
    · rw [hV k i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma mul_mem {U V : Matrix (Fin n) (Fin n) F} (hU : U ∈ invUpper F n)
    (hV : V ∈ invUpper F n) : U * V ∈ invUpper F n := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · exact BlockTriangular.mul (b := id) (fun i j h => hU.1 i j h) (fun i j h => hV.1 i j h) hij
  · rw [diag_mul hU.1 hV.1]; exact mul_ne_zero (hU.2 i) (hV.2 i)

lemma inv_mem {U : Matrix (Fin n) (Fin n) F} (hU : U ∈ invUpper F n) :
    U⁻¹ ∈ invUpper F n := by
  have hdet := isUnit_det_of_mem hU
  letI := U.invertibleOfIsUnitDet hdet
  have htri : (U⁻¹).BlockTriangular id :=
    blockTriangular_inv_of_blockTriangular (fun i j h => hU.1 i j h)
  refine ⟨fun i j hij => htri hij, fun i => ?_⟩
  have h1 : (U * U⁻¹) i i = 1 := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.one_apply_eq]
  rw [diag_mul hU.1 (fun i j h => htri h)] at h1
  exact right_ne_zero_of_mul_eq_one h1

lemma one_mem : (1 : Matrix (Fin n) (Fin n) F) ∈ invUpper F n :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_lt h).symm, fun i => by simp⟩

lemma P_inv_mul (σ : Equiv.Perm (Fin n)) :
    (σ⁻¹).permMatrix F * σ.permMatrix F = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

lemma P_mul_inv (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix F * (σ⁻¹).permMatrix F = 1 := by
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

lemma isUnit_det_P (σ : Equiv.Perm (Fin n)) : IsUnit (σ.permMatrix F).det := by
  have h : (σ.permMatrix F).det * ((σ⁻¹).permMatrix F).det = 1 := by
    rw [← det_mul, P_mul_inv, det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

lemma P_mul_apply (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (σ.permMatrix F * M) i j = M (σ i) j := by
  rw [PEquiv.toMatrix_toPEquiv_mul]; rfl

lemma mul_P_apply (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (M * σ.permMatrix F) i j = M i (σ.symm j) := by
  rw [PEquiv.mul_toMatrix_toPEquiv]; rfl

/-- (K1) -/
lemma isUnit_of_decomp {σ : Equiv.Perm (Fin n)} {U1 U2 M : Matrix (Fin n) (Fin n) F}
    (h1 : U1 ∈ invUpper F n) (h2 : U2 ∈ invUpper F n) (h : U1 * σ.permMatrix F * U2 = M) :
    IsUnit M.det := by
  rw [← h, det_mul, det_mul]
  exact ((isUnit_det_of_mem h1).mul (isUnit_det_P σ)).mul (isUnit_det_of_mem h2)

lemma perm_eq_one_of_le (ρ : Equiv.Perm (Fin n)) (h : ∀ i, i ≤ ρ i) : ρ = 1 := by
  have hsum : ∑ i, ((ρ i : Fin n) : ℕ) = ∑ i, ((i : Fin n) : ℕ) :=
    Equiv.sum_comp ρ (fun i => ((i : Fin n) : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i : Fin n => ((i : Fin n) : ℕ))
    (g := fun i => ((ρ i : Fin n) : ℕ)) (fun i _ => h i)).mp hsum.symm
  ext i
  exact (this i (Finset.mem_univ i)).symm

/-- (K2) disjointness of Bruhat cells. -/
lemma perm_unique {σ τ : Equiv.Perm (Fin n)} {U1 U2 V1 V2 : Matrix (Fin n) (Fin n) F}
    (hU1 : U1 ∈ invUpper F n) (hU2 : U2 ∈ invUpper F n) (hV1 : V1 ∈ invUpper F n)
    (hV2 : V2 ∈ invUpper F n)
    (h : U1 * σ.permMatrix F * U2 = V1 * τ.permMatrix F * V2) : σ = τ := by
  set A := V1⁻¹ * U1 with hA
  set C := V2 * U2⁻¹ with hC
  have hAm : A ∈ invUpper F n := mul_mem (inv_mem hV1) hU1
  have hCm : C ∈ invUpper F n := mul_mem hV2 (inv_mem hU2)
  have hAC : A * σ.permMatrix F = τ.permMatrix F * C := by
    have e1 : V1⁻¹ * (U1 * σ.permMatrix F * U2) * U2⁻¹ =
        V1⁻¹ * (V1 * τ.permMatrix F * V2) * U2⁻¹ := by rw [h]
    rw [hA, hC]
    calc V1⁻¹ * U1 * σ.permMatrix F
        = V1⁻¹ * (U1 * σ.permMatrix F * U2) * U2⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv U2 (isUnit_det_of_mem hU2),
            Matrix.mul_one]
      _ = V1⁻¹ * (V1 * τ.permMatrix F * V2) * U2⁻¹ := e1
      _ = τ.permMatrix F * (V2 * U2⁻¹) := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left V1 _ (isUnit_det_of_mem hV1)]
  have hle : ∀ i, i ≤ (σ⁻¹ * τ) i := by
    intro i
    have e := congrFun (congrFun hAC i) (τ i)
    rw [mul_P_apply, P_mul_apply] at e
    have hne : A i (σ.symm (τ i)) ≠ 0 := by rw [e]; exact hCm.2 (τ i)
    by_contra hlt
    exact hne (hAm.1 i _ (lt_of_not_ge hlt))
  have h1 := perm_eq_one_of_le (σ⁻¹ * τ) hle
  rw [inv_mul_eq_one] at h1
  exact h1

/-- number of leading zeros of a row -/
def lz (v : Fin n → F) : ℕ := (Finset.univ.filter (fun j : Fin n => ∀ j' ≤ j, v j' = 0)).card

lemma lz_eq (v : Fin n → F) (c : Fin n) (hc : v c ≠ 0) (hlt : ∀ j < c, v j = 0) :
    lz v = c := by
  unfold lz
  have : Finset.univ.filter (fun j : Fin n => ∀ j' ≤ j, v j' = 0) = Finset.Iio c := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h; by_contra hjc; exact hc (h c (not_lt.mp hjc))
    · intro hj j' hj'; exact hlt j' (lt_of_le_of_lt hj' hj)
  rw [this, Fin.card_Iio]

lemma lz_ge (v : Fin n → F) (c : Fin n) (h : ∀ j ≤ c, v j = 0) : (c : ℕ) + 1 ≤ lz v := by
  unfold lz
  have hsub : Finset.Iic c ⊆ Finset.univ.filter (fun j : Fin n => ∀ j' ≤ j, v j' = 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_Iic] at hj
    intro j' hj'; exact h j' (le_trans hj' hj)
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  exact this

/-- (K3) existence of the Bruhat decomposition. -/
lemma exists_decomp (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det) :
    ∃ σ : Equiv.Perm (Fin n), ∃ U1 ∈ invUpper F n, ∃ U2 ∈ invUpper F n,
      U1 * σ.permMatrix F * U2 = M := by
  classical
  let Bf : Finset (Matrix (Fin n) (Fin n) F) := Finset.univ.filter (· ∈ invUpper F n)
  have hne : Bf.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem⟩⟩
  obtain ⟨U0, hU0, hmax⟩ := Finset.exists_max_image Bf (fun U => ∑ i, lz ((U * M) i)) hne
  have hU0' : U0 ∈ invUpper F n := (Finset.mem_filter.mp hU0).2
  set A := U0 * M with hA
  have hAdet : IsUnit A.det := by rw [hA, det_mul]; exact (isUnit_det_of_mem hU0').mul hM
  have hrow : ∀ i, ∃ j, A i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hAdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i (fun j => h j))
  have hlead : ∀ i, ∃ c, A i c ≠ 0 ∧ ∀ j < c, A i j = 0 := by
    intro i
    obtain ⟨j0, hj0⟩ := hrow i
    obtain ⟨c, hc, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min {j | A i j ≠ 0} ⟨j0, hj0⟩
    exact ⟨c, hc, fun j hj => by by_contra h; exact hmin j h hj⟩
  choose c hc1 hc2 using hlead
  have key : ∀ i k, i < k → c i ≠ c k := by
    intro i k hlt hik
    set t := A i (c i) / A k (c k) with ht
    set E : Matrix (Fin n) (Fin n) F := 1 - Matrix.single i k t with hE
    have hik' : i ≠ k := ne_of_lt hlt
    have hEm : E ∈ invUpper F n := by
      refine ⟨fun r l hlr => ?_, fun r => ?_⟩
      · rw [hE, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hlr).symm, Matrix.single_apply,
          if_neg, sub_zero]
        rintro ⟨rfl, rfl⟩; exact absurd hlr (not_lt.mpr hlt.le)
      · rw [hE, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.single_apply, if_neg, sub_zero]
        · exact one_ne_zero
        rintro ⟨rfl, h⟩; exact hik' h.symm
    have hEA : ∀ r j, (E * A) r j = A r j - if r = i then t * A k j else 0 := by
      intro r j
      rw [hE, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
      congr 1
      rw [Matrix.mul_apply]
      by_cases hr : r = i
      · subst hr
        rw [if_pos rfl, Finset.sum_eq_single k]
        · rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]
        · intro l _ hl; rw [Matrix.single_apply, if_neg (fun h => hl h.2.symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ k) h
      · rw [if_neg hr]
        apply Finset.sum_eq_zero
        intro l _
        rw [Matrix.single_apply, if_neg (fun h => hr h.1.symm), zero_mul]
    have hlt_i : lz (A i) < lz ((E * A) i) := by
      rw [lz_eq (A i) (c i) (hc1 i) (hc2 i)]
      apply lt_of_lt_of_le (Nat.lt_succ_self _)
      apply lz_ge
      intro j hj
      rw [hEA, if_pos rfl]
      rcases lt_or_eq_of_le hj with hj | hj
      · rw [hc2 i j hj, hc2 k j (hik ▸ hj), mul_zero, sub_zero]
      · subst hj
        rw [ht, hik, div_mul_cancel₀ _ (hc1 k), sub_self]
    have hmem : E * U0 ∈ Bf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_mem hEm hU0'⟩
    have hle := hmax _ hmem
    have hgt : ∑ r, lz (A r) < ∑ r, lz ((E * U0 * M) r) := by
      rw [Matrix.mul_assoc, ← hA]
      apply Finset.sum_lt_sum
      · intro r _
        by_cases hr : r = i
        · subst hr; exact hlt_i.le
        · have : (E * A) r = A r := by funext j; rw [hEA, if_neg hr, sub_zero]
          rw [this]
      · exact ⟨i, Finset.mem_univ _, hlt_i⟩
    exact absurd hle (not_le.mpr hgt)
  have hinj : Function.Injective c := by
    intro i k hik
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i k h hik
    · exact key k i h hik.symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ i, σ i = c i := fun i => rfl
  set U2 := (σ⁻¹).permMatrix F * A with hU2
  have hU2m : U2 ∈ invUpper F n := by
    refine ⟨fun a b hba => ?_, fun a => ?_⟩
    · rw [hU2, P_mul_apply]
      apply hc2
      have : c (σ⁻¹ a) = a := by rw [← hσ]; exact σ.apply_symm_apply a
      rw [this]; exact hba
    · rw [hU2, P_mul_apply]
      have : c (σ⁻¹ a) = a := by rw [← hσ]; exact σ.apply_symm_apply a
      have h1 := hc1 (σ⁻¹ a)
      rwa [this] at h1
  refine ⟨σ, U0⁻¹, inv_mem hU0', U2, hU2m, ?_⟩
  rw [hU2, Matrix.mul_assoc U0⁻¹, ← Matrix.mul_assoc (σ.permMatrix F), P_mul_inv, Matrix.one_mul,
    hA, Matrix.nonsing_inv_mul_cancel_left U0 _ (isUnit_det_of_mem hU0')]


lemma P_inv_eq (σ : Equiv.Perm (Fin n)) : (σ.permMatrix F)⁻¹ = (σ⁻¹).permMatrix F :=
  Matrix.inv_eq_left_inv (P_inv_mul σ)

lemma P_inv_inv_eq (σ : Equiv.Perm (Fin n)) : ((σ⁻¹).permMatrix F)⁻¹ = σ.permMatrix F :=
  Matrix.inv_eq_left_inv (P_mul_inv σ)

lemma P_mul_inv_cancel_left (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) F) :
    σ.permMatrix F * ((σ⁻¹).permMatrix F * X) = X := by
  rw [← Matrix.mul_assoc, P_mul_inv, Matrix.one_mul]

lemma P_inv_mul_cancel_left (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) F) :
    (σ⁻¹).permMatrix F * (σ.permMatrix F * X) = X := by
  rw [← Matrix.mul_assoc, P_inv_mul, Matrix.one_mul]

/-- (K4) the fiber over a point of the cell is in bijection with `S σ`. -/
lemma fiber_card (σ : Equiv.Perm (Fin n)) {M U10 U20 : Matrix (Fin n) (Fin n) F}
    (h10 : U10 ∈ invUpper F n) (h20 : U20 ∈ invUpper F n) (h0 : U10 * σ.permMatrix F * U20 = M)
    (s : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (hs : ∀ p, p ∈ s ↔ p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M)
    (t : Finset (Matrix (Fin n) (Fin n) F))
    (ht : ∀ A, A ∈ t ↔ A ∈ invUpper F n ∧
      (σ⁻¹).permMatrix F * A * σ.permMatrix F ∈ invUpper F n) :
    s.card = t.card := by
  have d10 := isUnit_det_of_mem h10
  symm
  apply Finset.card_nbij' (fun A => (U10 * A, (σ⁻¹).permMatrix F * A⁻¹ * σ.permMatrix F * U20))
    (fun p => U10⁻¹ * p.1)
  · intro A hA
    rw [Finset.mem_coe, ht] at hA
    rw [Finset.mem_coe, hs]
    dsimp only
    have dA := isUnit_det_of_mem hA.1
    refine ⟨mul_mem h10 hA.1, mul_mem ?_ h20, ?_⟩
    · have e : (σ⁻¹).permMatrix F * A⁻¹ * σ.permMatrix F =
          ((σ⁻¹).permMatrix F * A * σ.permMatrix F)⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, P_inv_eq σ, P_inv_inv_eq σ, Matrix.mul_assoc]
      rw [e]; exact inv_mem hA.2
    · rw [← h0]
      simp only [Matrix.mul_assoc, P_mul_inv_cancel_left, Matrix.mul_nonsing_inv_cancel_left A _ dA]
  · intro p hp
    rw [Finset.mem_coe, hs] at hp
    rw [Finset.mem_coe, ht]
    dsimp only
    refine ⟨mul_mem (inv_mem h10) hp.1, ?_⟩
    have d2 := isUnit_det_of_mem hp.2.1
    have h3 : p.1 * σ.permMatrix F * p.2 = U10 * σ.permMatrix F * U20 := by rw [hp.2.2, h0]
    have e : (σ⁻¹).permMatrix F * (U10⁻¹ * p.1) * σ.permMatrix F = U20 * p.2⁻¹ := by
      calc (σ⁻¹).permMatrix F * (U10⁻¹ * p.1) * σ.permMatrix F
          = (σ⁻¹).permMatrix F * (U10⁻¹ * (p.1 * σ.permMatrix F * p.2)) * p.2⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d2, Matrix.mul_one]
        _ = (σ⁻¹).permMatrix F * (U10⁻¹ * (U10 * σ.permMatrix F * U20)) * p.2⁻¹ := by rw [h3]
        _ = U20 * p.2⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left U10 _ d10,
              P_inv_mul_cancel_left]
    rw [e]; exact mul_mem h20 (inv_mem hp.2.1)
  · intro A _
    exact Matrix.nonsing_inv_mul_cancel_left U10 A d10
  · intro p hp
    rw [Finset.mem_coe, hs] at hp
    have d1 := isUnit_det_of_mem hp.1
    have h3 : p.1 * σ.permMatrix F * p.2 = U10 * σ.permMatrix F * U20 := by rw [hp.2.2, h0]
    refine Prod.ext (Matrix.mul_nonsing_inv_cancel_left U10 p.1 d10) ?_
    show (σ⁻¹).permMatrix F * (U10⁻¹ * p.1)⁻¹ * σ.permMatrix F * U20 = p.2
    calc (σ⁻¹).permMatrix F * (U10⁻¹ * p.1)⁻¹ * σ.permMatrix F * U20
        = (σ⁻¹).permMatrix F * (p.1⁻¹ * (U10 * σ.permMatrix F * U20)) := by
          rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv U10 d10]
          simp only [Matrix.mul_assoc]
      _ = (σ⁻¹).permMatrix F * (p.1⁻¹ * (p.1 * σ.permMatrix F * p.2)) := by rw [h3]
      _ = p.2 := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left p.1 _ d1,
            P_inv_mul_cancel_left]

/-- (K5) counting matrices with a prescribed zero pattern and nonzero diagonal. -/
lemma card_pattern (Z : Fin n → Fin n → Prop) (hZ : ∀ x, ¬ Z x x)
    (s : Finset (Matrix (Fin n) (Fin n) F))
    (hs : ∀ A, A ∈ s ↔ (∀ x, A x x ≠ 0) ∧ ∀ x y, Z x y → A x y = 0)
    (e : Finset (Fin n × Fin n)) (he : ∀ p, p ∈ e ↔ p.1 ≠ p.2 ∧ ¬ Z p.1 p.2) :
    s.card = (Fintype.card F - 1) ^ n * Fintype.card F ^ e.card := by
  classical
  let t : Fin n → Fin n → Finset F := fun x y =>
    if x = y then Finset.univ.filter (· ≠ 0) else if Z x y then {0} else Finset.univ
  have h2 : s.card = (Fintype.piFinset (fun x => Fintype.piFinset (t x))).card := by
    apply Finset.card_equiv (Matrix.of.symm)
    intro A
    rw [hs]
    simp only [Fintype.mem_piFinset, Matrix.of_symm_apply, t]
    constructor
    · rintro ⟨hd, hz⟩ x y
      split_ifs with hxy hz'
      · subst hxy; simpa using hd x
      · simpa using hz x y hz'
      · exact Finset.mem_univ _
    · intro h
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · have := h x x; rw [if_pos rfl] at this; simpa using this
      · have := h x y
        rw [if_neg (fun e => by subst e; exact hZ x hxy), if_pos hxy] at this
        simpa using this
  have hc : ∀ x y, (t x y).card = (Fintype.card F - 1) ^ (if x = y then 1 else 0) *
      Fintype.card F ^ (if x ≠ y ∧ ¬ Z x y then 1 else 0) := by
    intro x y
    simp only [t]
    by_cases hxy : x = y
    · subst hxy; simp [Finset.filter_ne']
    · rw [if_neg hxy, if_neg hxy, pow_zero, one_mul]
      by_cases hz : Z x y
      · rw [if_pos hz, if_neg (fun h => h.2 hz), pow_zero, Finset.card_singleton]
      · rw [if_neg hz, if_pos ⟨hxy, hz⟩, pow_one, Finset.card_univ]
  rw [h2, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, hc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hn : ∑ x : Fin n, ∑ y : Fin n, (if x = y then 1 else 0) = n := by simp
  have he' : ∑ x : Fin n, ∑ y : Fin n, (if x ≠ y ∧ ¬ Z x y then 1 else 0) = e.card := by
    have : e = Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ Z p.1 p.2) := by
      ext p; rw [he]; simp
    rw [this, Finset.card_filter, Fintype.sum_prod_type]
  rw [hn, he']

lemma card_B (t : Finset (Matrix (Fin n) (Fin n) F)) (ht : ∀ A, A ∈ t ↔ A ∈ invUpper F n)
    (e : Finset (Fin n × Fin n)) (he : ∀ p, p ∈ e ↔ p.1 ≠ p.2 ∧ ¬ p.2 < p.1) :
    t.card = (Fintype.card F - 1) ^ n * Fintype.card F ^ e.card :=
  card_pattern (fun x y => y < x) (fun x => lt_irrefl x) t
    (fun A => by rw [ht]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩) e he

lemma card_S (σ : Equiv.Perm (Fin n)) (t : Finset (Matrix (Fin n) (Fin n) F))
    (ht : ∀ A, A ∈ t ↔ A ∈ invUpper F n ∧
      (σ⁻¹).permMatrix F * A * σ.permMatrix F ∈ invUpper F n)
    (e : Finset (Fin n × Fin n)) (he : ∀ p, p ∈ e ↔ p.1 ≠ p.2 ∧ ¬ (p.2 < p.1 ∨ σ p.2 < σ p.1)) :
    t.card = (Fintype.card F - 1) ^ n * Fintype.card F ^ e.card := by
  have hentry : ∀ (A : Matrix (Fin n) (Fin n) F) a b,
      ((σ⁻¹).permMatrix F * A * σ.permMatrix F) a b = A (σ⁻¹ a) (σ⁻¹ b) := by
    intro A a b; rw [mul_P_apply, P_mul_apply]; rfl
  refine card_pattern (fun x y => y < x ∨ σ y < σ x)
    (fun x h => by rcases h with h | h <;> exact lt_irrefl _ h) t (fun A => ?_) e he
  rw [ht]
  constructor
  · rintro ⟨hA, hA'⟩
    refine ⟨hA.2, fun x y hxy => ?_⟩
    rcases hxy with h | h
    · exact hA.1 x y h
    · have := hA'.1 (σ x) (σ y) h
      rw [hentry] at this
      simpa using this
  · rintro ⟨hd, hz⟩
    refine ⟨⟨fun i j hij => hz i j (Or.inl hij), hd⟩, fun a b hab => ?_, fun a => ?_⟩
    · rw [hentry]; apply hz; right; simpa using hab
    · rw [hentry]; exact hd _

lemma exp_identity (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ (p.2 < p.1 ∨ σ p.2 < σ p.1))).card
      + inversions σ =
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ p.2 < p.1)).card := by
  rw [← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ p.2 < p.1))
    (fun p : Fin n × Fin n => σ p.1 < σ p.2)]
  unfold inversions
  congr 1
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨⟨hne, h1⟩, lt_of_le_of_ne (not_lt.mp h2) ?_⟩
      intro h; exact hne (σ.injective h)
    · rintro ⟨⟨hne, h1⟩, h2⟩
      exact ⟨hne, h1, not_lt.mpr h2.le⟩
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ne_of_lt h1, not_lt.mpr h1.le⟩, not_lt.mpr h2.le⟩
    · rintro ⟨⟨hne, h1⟩, h2⟩
      refine ⟨lt_of_le_of_ne (not_lt.mp h1) hne, lt_of_le_of_ne (not_lt.mp h2) ?_⟩
      intro h; exact hne (σ.injective h).symm

lemma sum_fin_eq (e : Finset (Fin n × Fin n)) (he : ∀ p, p ∈ e ↔ p.1 ≠ p.2 ∧ ¬ p.2 < p.1) :
    ∑ i : Fin n, (i : ℕ) = e.card := by
  have h1 : e = Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    ext p
    rw [he, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h2) h1
    · intro h; exact ⟨ne_of_lt h, not_lt.mpr h.le⟩
  rw [h1, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma natCard_set {α : Type*} (S : Set α) (t : Finset α) (ht : ∀ x, x ∈ t ↔ x ∈ S) :
    Nat.card S = t.card := by
  rw [← Nat.card_eq_finsetCard t]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => (ht x).symm))

lemma natCard_B : Nat.card (invUpper F n) = (Fintype.card F - 1) ^ n * Fintype.card F ^
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ p.2 < p.1)).card := by
  classical
  rw [natCard_set (invUpper F n) (Finset.univ.filter (· ∈ invUpper F n)) (fun x => by simp)]
  exact card_B _ (fun A => by simp) _ (fun p => by simp)

lemma card_glMat_eq : Nat.card (glMat F n) = Nat.card (GL (Fin n) F) :=
  Nat.card_congr
    { toFun := fun M => ((Matrix.isUnit_iff_isUnit_det _).mpr M.2).unit
      invFun := fun u => ⟨u.1, (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext rfl }

lemma card_gl_real (e : Finset (Fin n × Fin n)) (he : ∀ p, p ∈ e ↔ p.1 ≠ p.2 ∧ ¬ p.2 < p.1) :
    (Nat.card (glMat F n) : ℝ) = (Fintype.card F : ℝ) ^ e.card *
      ∏ k ∈ Finset.Icc 1 n, ((Fintype.card F : ℝ) ^ k - 1) := by
  rw [card_glMat_eq, Matrix.card_GL_field, Nat.cast_prod]
  have hq : ∀ i : Fin n, ((Fintype.card F ^ n - Fintype.card F ^ (i : ℕ) : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ (i : ℕ) * ((Fintype.card F : ℝ) ^ (n - 1 - (i : ℕ) + 1) - 1) := by
    intro i
    have hi := i.2
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hi.le), Nat.cast_pow, Nat.cast_pow,
      mul_sub, ← pow_add, mul_one]
    congr 2
    omega
  simp only [hq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [sum_fin_eq e he]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun j => (Fintype.card F : ℝ) ^ (n - 1 - j + 1) - 1) n,
    Finset.prod_range_reflect (fun j => (Fintype.card F : ℝ) ^ (j + 1) - 1) n,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  apply Finset.prod_congr (by simp)
  intro k _
  ring

lemma fib_empty (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F)
    {inst : DecidablePred fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M}
    (h : ∀ U1 U2, U1 ∈ invUpper F n → U2 ∈ invUpper F n → U1 * σ.permMatrix F * U2 ≠ M) :
    (@Finset.filter _ (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M) inst
      Finset.univ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact h p.1 p.2 hp.1 hp.2.1 hp.2.2

lemma fib_main (σ : Equiv.Perm (Fin n)) {M U10 U20 : Matrix (Fin n) (Fin n) F}
    (h10 : U10 ∈ invUpper F n) (h20 : U20 ∈ invUpper F n) (h0 : U10 * σ.permMatrix F * U20 = M)
    {inst : DecidablePred fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M} :
    (@Finset.filter _ (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M) inst
      Finset.univ).card =
    (Fintype.card F - 1) ^ n * Fintype.card F ^
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ ¬ (p.2 < p.1 ∨ σ p.2 < σ p.1))).card := by
  classical
  refine (fiber_card σ h10 h20 h0 _ ?_ (Finset.univ.filter (fun A => A ∈ invUpper F n ∧
    (σ⁻¹).permMatrix F * A * σ.permMatrix F ∈ invUpper F n)) ?_).trans ?_
  · intro p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact card_S σ _ (fun A => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      (fun p => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

end P2M_4edbd1c5

open P2M_4edbd1c5 in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) F) :
    (open Classical in
      ∑ σ : Equiv.Perm (Fin n), mallows (F := F) n σ *
        (((Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
            p.1 ∈ invUpper F n ∧ p.2 ∈ invUpper F n ∧ p.1 * σ.permMatrix F * p.2 = M).card : ℝ) /
          (Nat.card (invUpper F n) : ℝ) ^ 2)) =
      (open Classical in if IsUnit M.det then 1 / (Nat.card (glMat F n) : ℝ) else 0) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq1
  have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub hq1.le, Nat.cast_one]
  have hB : (Nat.card (invUpper F n) : ℝ) = ((Fintype.card F : ℝ) - 1) ^ n *
      (Fintype.card F : ℝ) ^
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ p.2 < p.1)).card := by
    rw [natCard_B, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hcast]
  split_ifs with hM
  · obtain ⟨σ0, U10, h10, U20, h20, h0⟩ := exists_decomp M hM
    rw [Finset.sum_eq_single σ0]
    · rw [fib_main σ0 h10 h20 h0, hB,
        card_gl_real (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ p.2 < p.1))
          (fun p => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]),
        Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hcast]
      have hexp := exp_identity σ0
      unfold mallows
      rw [← hexp, pow_add]
      have hQ0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
      have hQm1 : (Fintype.card F : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hQ1)
      have hP : ∏ k ∈ Finset.Icc 1 n, ((Fintype.card F : ℝ) ^ k - 1) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have hk1 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        exact sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hQ1 hk1))
      field_simp
    · intro σ _ hσ
      rw [fib_empty σ M (fun U1 U2 h1 h2 h => hσ (perm_unique h1 h2 h10 h20 (h.trans h0.symm))),
        Nat.cast_zero, zero_div, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ0) h
  · apply Finset.sum_eq_zero
    intro σ _
    rw [fib_empty σ M (fun U1 U2 h1 h2 h => hM (isUnit_of_decomp h1 h2 h)), Nat.cast_zero,
      zero_div, mul_zero]
