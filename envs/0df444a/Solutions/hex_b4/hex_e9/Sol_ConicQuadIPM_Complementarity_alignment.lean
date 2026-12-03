-- Prove2me | solution 1 for ConicQuadIPM.Complementarity.alignment
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:06.868864+00:00
-- url     : https://prove2.me/submissions/bd32fb7b-e1d1-4c1e-b959-1033f3ca2c82

import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Definitions.hex_1c.hex_fd.Def_ConicQuadIPM_Complementarity_Setting
import Theorems.hex_1d.hex_99.Thm_ConicQuadIPM_Complementarity_lemma_3_1

open Matrix ConicQuadIPM.Complementarity
set_option autoImplicit false
set_option maxHeartbeats 800000

private lemma p2m_arrow_e1 {d : ℕ} (v : Fin d → ℝ) :
    arrow v *ᵥ e1 = v := by
  ext a
  change (∑ j : Fin d, arrow v a j * e1 j) = v a
  rw [Finset.sum_eq_single (⟨0, a.pos⟩ : Fin d)]
  · by_cases ha : a.val = 0
    · have he : a = (⟨0, a.pos⟩ : Fin d) := Fin.ext ha
      rw [← he]
      simp [arrow, e1, ha]
    · simp [arrow, e1, ha]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [e1, hj0]
  · simp

private lemma p2m_arrow_apply {d : ℕ} (u v : Fin d → ℝ) (a : Fin d) :
    (arrow u *ᵥ v) a =
      if a.val = 0 then u ⬝ᵥ v
      else coord u 0 * v a + coord v 0 * u a := by
  by_cases ha : a.val = 0
  · simp [mulVec, dotProduct, arrow, ha]
  · simp only [ha, if_false]
    have hrow : ∀ j : Fin d, arrow u a j * v j =
        (if j.val = 0 then u a * v j else 0) +
        (if j = a then coord u 0 * v j else 0) := by
      intro j
      by_cases hj0 : j.val = 0
      · have hja : j ≠ a := by
          intro he
          subst j
          exact ha hj0
        simp [arrow, ha, hj0, hja]
      · by_cases hja : j = a
        · subst j
          simp [arrow, ha]
        · simp [arrow, ha, hj0, hja, Ne.symm hja]
    change (∑ j : Fin d, arrow u a j * v j) = _
    simp_rw [hrow, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hhead :
        (∑ j : Fin d, if j.val = 0 then u a * v j else 0) = u a * coord v 0 := by
      simp [coord, Finset.mul_sum, mul_ite]
    rw [hhead]
    ring

private lemma p2m_arrow_product_apply {d : ℕ} (u v : Fin d → ℝ) (a : Fin d) :
    ((arrow u * arrow v) *ᵥ e1) a =
      if a.val = 0 then u ⬝ᵥ v
      else coord u 0 * v a + coord v 0 * u a := by
  rw [← mulVec_mulVec, p2m_arrow_e1, p2m_arrow_apply]

private lemma p2m_arrow_products_zero_iff {d : ℕ} (hd : 0 < d) (u v : Fin d → ℝ) :
    ((arrow u * arrow v) *ᵥ e1 = 0 ∧ (arrow v * arrow u) *ᵥ e1 = 0) ↔
      (u ⬝ᵥ v = 0 ∧ ∀ j : Fin d, 1 ≤ j.val →
        coord u 0 * v j + coord v 0 * u j = 0) := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h.1 (⟨0, hd⟩ : Fin d)
      simpa only [p2m_arrow_product_apply, Fin.val_mk, if_true, Pi.zero_apply] using h0
    · intro j hj
      have h0 := congrFun h.1 j
      have hj0 : j.val ≠ 0 := by omega
      simpa only [p2m_arrow_product_apply, hj0, if_false, Pi.zero_apply] using h0
  · rintro ⟨hdot, htail⟩
    constructor
    · ext j
      by_cases hj : j.val = 0
      · simpa only [p2m_arrow_product_apply, hj, if_true, Pi.zero_apply] using hdot
      · simpa only [p2m_arrow_product_apply, hj, if_false, Pi.zero_apply] using
          htail j (by omega)
    · ext j
      by_cases hj : j.val = 0
      · simpa only [p2m_arrow_product_apply, hj, if_true, Pi.zero_apply, dotProduct_comm] using hdot
      · simpa only [p2m_arrow_product_apply, hj, if_false, Pi.zero_apply, add_comm] using
          htail j (by omega)

theorem solution {k : ℕ} (kind : Fin k → ConeKind) (n : Fin k → ℕ)
    (hwf : WellFormed kind n) (x s : (i : Fin k) → Fin (n i) → ℝ)
    (hx : inK kind x) (hs : inK kind s) (i : Fin k) (hcomp : x i ⬝ᵥ s i = 0)
    (hx1 : coord (Tmat (kind i) (n i) *ᵥ x i) 0 ≠ 0)
    (hs1 : coord (Tmat (kind i) (n i) *ᵥ s i) 0 ≠ 0) :
    (∀ j : Fin (n i), 1 ≤ j.val →
      (Tmat (kind i) (n i) *ᵥ x i) j =
        -(coord (Tmat (kind i) (n i) *ᵥ x i) 0 / coord (Tmat (kind i) (n i) *ᵥ s i) 0) *
          (Tmat (kind i) (n i) *ᵥ s i) j) ∧
    (arrow (Tmat (kind i) (n i) *ᵥ x i) * arrow (Tmat (kind i) (n i) *ᵥ s i)) *ᵥ e1 = 0 ∧
    (arrow (Tmat (kind i) (n i) *ᵥ s i) * arrow (Tmat (kind i) (n i) *ᵥ x i)) *ᵥ e1 = 0 := by
  have hproducts :
      (arrow (Tmat (kind i) (n i) *ᵥ x i) * arrow (Tmat (kind i) (n i) *ᵥ s i)) *ᵥ e1 = 0 ∧
      (arrow (Tmat (kind i) (n i) *ᵥ s i) * arrow (Tmat (kind i) (n i) *ᵥ x i)) *ᵥ e1 = 0 := by
    have hw : WellFormed (fun _ : Fin 1 => kind i) (fun _ => n i) := fun _ => hwf i
    have hxx : inK (fun _ : Fin 1 => kind i) (fun _ => x i) := fun _ => hx i
    have hss : inK (fun _ : Fin 1 => kind i) (fun _ => s i) := fun _ => hs i
    have hb := (ConicQuadIPM.Complementarity.lemma_3_1
      (fun _ : Fin 1 => kind i) (fun _ => n i) hw
      (fun _ => x i) (fun _ => s i) hxx hss).mp (by simpa using hcomp)
    exact hb 0
  refine ⟨?_, hproducts⟩
  intro j hj
  have ht := congrFun hproducts.1 j
  have hj0 : j.val ≠ 0 := by omega
  simp only [p2m_arrow_product_apply, hj0, if_false, Pi.zero_apply] at ht
  field_simp [hs1]
  nlinarith [ht]
