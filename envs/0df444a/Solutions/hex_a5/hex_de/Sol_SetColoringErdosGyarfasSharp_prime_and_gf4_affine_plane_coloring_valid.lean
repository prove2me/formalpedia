-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.prime_and_gf4_affine_plane_coloring_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:38:17.134479+00:00
-- url     : https://prove2.me/submissions/c4487877-5897-4700-ab86-783e2ffd52ae

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution {q : Nat} (F : FiniteFieldOps q) :
    IsValidSetColoring (affinePlaneSetColoring F) (q + 1) (q * q) ∧
    (∀ p (hp : IsPrimeNat p), IsValidSetColoring (affinePlaneSetColoring (primeFieldOps p hp)) (p + 1) (p * p)) ∧
    IsValidSetColoring (affinePlaneSetColoring gf4FieldOps) 5 16 := by
  have hgen : ∀ {m : Nat} (Fm : FiniteFieldOps m),
      IsValidSetColoring (affinePlaneSetColoring Fm) (m + 1) (m * m) := by
    intro m Fm v hv_mono
    have hm : 0 < m := by have := Fm.hq; omega
    have hall : ∀ c : Fin (m * m), colorHitsClique (affinePlaneSetColoring Fm) v c = true := by
      intro c
      let ell : Fin 2 → Fin m := fun t =>
        if t.val = 0 then ⟨c.val / m, Nat.div_lt_of_lt_mul c.isLt⟩ else ⟨c.val % m, Nat.mod_lt _ hm⟩
      let w : Fin (m + 1) → (Fin 2 → Fin m) := fun i t =>
        if t.val = 0 then ⟨(v i).val / m, Nat.div_lt_of_lt_mul (v i).isLt⟩
        else ⟨(v i).val % m, Nat.mod_lt _ hm⟩
      rcases (finite_field_hyperplane_coloring_universal Fm 2).2 ell w with ⟨i, j, hij, heq⟩
      have hdot_eq :
          Fm.add (Fm.mul ⟨c.val / m, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨(v i).val / m, Nat.div_lt_of_lt_mul (v i).isLt⟩)
                 (Fm.mul ⟨c.val % m, Nat.mod_lt _ hm⟩ ⟨(v i).val % m, Nat.mod_lt _ hm⟩) =
          Fm.add (Fm.mul ⟨c.val / m, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨(v j).val / m, Nat.div_lt_of_lt_mul (v j).isLt⟩)
                 (Fm.mul ⟨c.val % m, Nat.mod_lt _ hm⟩ ⟨(v j).val % m, Nat.mod_lt _ hm⟩) := by
        simp only [dotFin, vecHead, vecTail, ell, w, ff_add_zero] at heq
        exact heq
      have hne_v : ((v i).val == (v j).val) = false := beq_false_of_ne (by have := hv_mono i j hij; omega)
      have hcol : (affinePlaneSetColoring Fm).color (v i) (v j) c = true := by
        simp only [affinePlaneSetColoring, hne_v, Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_true hdot_eq
      unfold colorHitsClique
      rw [List.any_eq_true]
      refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
      rw [List.any_eq_true]
      refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
      have hcond : i.val < m + 1 ∧ j.val < m + 1 ∧ i.val < j.val := ⟨i.isLt, j.isLt, hij⟩
      simp only [dite_pos hcond]
      exact hcol
    have hsum : sumFin (fun c : Fin (m * m) => if colorHitsClique (affinePlaneSetColoring Fm) v c then 1 else 0) = m * m := by
      unfold sumFin
      rw [sumNat_congr (m * m) _ (fun _ => 1) (fun c hc => by simp only [dite_pos hc, hall ⟨c, hc⟩]; rfl),
          sumNat_const, Nat.mul_one]
    omega
  exact ⟨hgen F, fun p hp => hgen (primeFieldOps p hp), hgen gf4FieldOps⟩
