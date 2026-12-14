-- Prove2me | solution 1 for IntegerBoxSieve.zero_boxCount_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:59:10.721247+00:00
-- url     : https://prove2.me/submissions/ab6c0b89-d212-447e-9775-0b359a4a4191

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]





private theorem boxCount_eq_filter_card {σ : Type*} [Fintype σ] (P : (σ → ℤ) → Prop) (N : ℕ) :
    boxCount P N = (@Finset.filter _ P (Classical.decPred _) (box σ N)).card := by
  unfold boxCount
  rfl





















end IntegerBoxSieve

end

section



namespace IntegerBoxSieve

open scoped Classical









/-- A nonzero integral polynomial has at most its degree times the
side length to the dimension minus one zeros in an integer box. -/
theorem _root_.solution {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (hF : F ≠ 0) (N : ℕ) :
    boxCount (fun x => F.eval x = 0) N * (2*N+1) ≤ F.totalDegree * (2*N+1)^n := by
  classical
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := I.map ⟨(Int.cast : ℤ → ℚ), Int.cast_injective⟩
  let P := MvPolynomial.map (Int.castRingHom ℚ) F
  have hP : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hF
  have hJ : J.card = 2*N+1 := by
    rw [Finset.card_map]
    change (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  have hcount : boxCount (fun x => F.eval x = 0) N ≤
      ((Fintype.piFinset fun _ : Fin n => J).filter (fun x => P.eval x = 0)).card := by
    rw [boxCount_eq_filter_card]
    apply Finset.card_le_card_of_injOn (fun x i => (x i : ℚ))
    · intro s hs
      simp only [Finset.mem_coe,Finset.mem_filter] at hs
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
      · exact Finset.mem_map.mpr ⟨s j, Finset.mem_Icc.mpr (mem_box.mp hs.1 j),rfl⟩
      · have he : P.eval (fun i => (s i : ℚ)) = (F.eval s : ℚ) :=
          (MvPolynomial.eval_map _ _ _).trans
            (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) s F).symm
        rw [he,hs.2,Int.cast_zero]
    · intro s _ t _ hst
      funext i
      exact Int.cast_injective (congrFun hst i)
  have hbound := MvPolynomial.schwartz_zippel_totalDegree hP J
  have hcard : (0 : ℚ) < (J.card : ℚ)^n := by rw [hJ]; positivity
  have hJpos : (0 : ℚ) < J.card := by rw [hJ]; positivity
  have hboundQ : (((Fintype.piFinset fun _ : Fin n => J).filter
        (fun x => P.eval x = 0)).card : ℚ) / (J.card : ℚ)^n ≤
      (P.totalDegree : ℚ) / J.card := by exact_mod_cast hbound
  have hc : ((Fintype.piFinset fun _ : Fin n => J).filter (fun x => P.eval x = 0)).card *
      J.card ≤ P.totalDegree * J.card^n := by
    exact_mod_cast (div_le_div_iff₀ hcard hJpos).mp hboundQ
  have hD : P.totalDegree ≤ F.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  rw [← hJ]
  exact (Nat.mul_le_mul_right _ hcount).trans (hc.trans (Nat.mul_le_mul_right _ hD))

end IntegerBoxSieve

end
