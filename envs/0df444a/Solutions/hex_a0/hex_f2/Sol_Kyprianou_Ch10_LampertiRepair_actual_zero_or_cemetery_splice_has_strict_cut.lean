-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_zero_or_cemetery_splice_has_strict_cut
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:20:15.774559+00:00
-- url     : https://prove2.me/submissions/34b84a3a-d99e-4af2-8de5-b65a2bfacf46

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (V : Time → ℝ × ℝ) (L : Mass) (zeroEnd : Bool)
    (X : Time → ℝ) (ζ : Mass)
    (hBefore : ∀ t : Time, (t : Mass) < L → (V t).2 = 0 ∧ 0 ≤ (V t).1)
    (hCemetery : L ≠ ⊤ → zeroEnd = false → V L.toNNReal = (0,1))
    (hZero : L ≠ ⊤ → zeroEnd = true → ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1))
    (hReg : zeroEnd = true → X 0 = 0 ∧ Levy.firstStrictNegative (fun t (_ : Unit) => X t) () = 0) :
    sInf {t : Mass | t ≠ ⊤ ∧ ((V t.toNNReal).2 ≠ 0 ∨ (V t.toNNReal).1 < 0)} = L := by
  let S := {t : Mass | t ≠ ⊤ ∧ ((V t.toNNReal).2 ≠ 0 ∨ (V t.toNNReal).1 < 0)}
  change sInf S = L
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra! h
    have hfin := ne_top_of_lt h
    cases hZ : zeroEnd
    · have hS : L ∈ S := ⟨hfin, Or.inl (hCemetery hfin hZ ▸ one_ne_zero)⟩
      exact h.not_ge (sInf_le hS)
    · let l := L.toNNReal
      have hl : (l : Mass) = L := ENNReal.coe_toNNReal hfin
      obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      let a : Time := Real.toNNReal (q : ℝ)
      have hla : l < a := ENNReal.coe_lt_coe.mp (hl ▸ h₁)
      have hgap : 0 < (↑(a-l) : Mass) := ENNReal.coe_pos.mpr (tsub_pos_of_lt hla)
      have hpass := (hReg hZ).2
      have hInf : Levy.firstStrictNegative (fun t (_ : Unit) => X t) () < (↑(a-l) : Mass) :=
        hpass ▸ hgap
      obtain ⟨r,⟨hr,hXr⟩,hr'⟩ := sInf_lt_iff.mp hInf
      let d := r.toNNReal
      have hd : (d : Mass) = r := ENNReal.coe_toNNReal hr
      have hd0 : 0 < d := by
        by_contra! h0
        have hD : d = 0 := nonpos_iff_eq_zero.mp h0
        have H : X d < 0 := hXr
        rw [hD,(hReg hZ).1] at H
        exact (lt_irrefl _) H
      have hDa : d < a-l := ENNReal.coe_lt_coe.mp (hd ▸ hr')
      let t := l+d
      have hlt : l < t := lt_add_of_pos_right _ hd0
      have hta : t < a := by
        dsimp [t]
        calc
          l+d < l+(a-l) := add_lt_add_right hDa _
          _ = a := add_tsub_cancel_of_le hla.le
      have htL : L < (t : Mass) := hl ▸ ENNReal.coe_lt_coe.mpr hlt
      have hK := hZero hfin hZ t htL
      have htd : t-l = d := by simp [t,add_comm]
      rw [htd] at hK
      have hS : (t : Mass) ∈ S := by
        refine ⟨ENNReal.coe_ne_top,?_⟩
        rw [ENNReal.toNNReal_coe,hK]
        by_cases hζ : (d : Mass) < ζ
        · exact Or.inr (by simpa only [if_pos hζ] using hXr)
        · exact Or.inl (by simp [hζ])
      exact ((ENNReal.coe_lt_coe.mpr hta).trans h₂).not_ge (sInf_le hS)
  · intro t ht
    by_contra! h
    obtain ⟨h₁,h₂⟩ := hBefore t.toNNReal (by rwa [ENNReal.coe_toNNReal ht.1])
    exact ht.2.elim (fun h => h h₁) (fun h => h.not_ge h₂)
