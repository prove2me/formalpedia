-- Prove2me | solution 1 for DCPSim.theorem_A_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:45:41.640481+00:00
-- url     : https://prove2.me/submissions/cd65edd5-8cff-4339-add2-e005638d2d22

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

open DCPSim

/-- arXiv:2610.06811v1, Theorem A.4, p. 25 (discrete derivatives of Clifford phase polynomials).
If `d : 𝔽₂ⁿ → ℤ₈` is a Clifford phase polynomial, then for every `v ∈ 𝔽₂ⁿ` there are `r_v ∈ ℤ₄`
and a linear `ℓ_v : 𝔽₂ⁿ → 𝔽₂` with `Δ_v d(x) = 2r_v + 4ℓ_v(x) (mod 8)` (A.9). -/
theorem solution {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) (v : Bits n) :
    ∃ (r : ZMod 4) (ℓ : Bits n → ZMod 2), IsLinearF2 ℓ ∧
      ∀ x, dderiv v d x = 2 * (r.val : ZMod 8) + 4 * bitCast (ℓ x) := by
  obtain ⟨d₀, α, β, hdx⟩ := hd
  have P2 : ∀ a b : ZMod 2, (4 : ZMod 8) * bitCast (a + b) = 4 * bitCast a + 4 * bitCast b := by
    decide
  have P4 : ∀ a b : ZMod 4, (2 : ZMod 8) * ((a + b).val : ZMod 8) =
      2 * (a.val : ZMod 8) + 2 * (b.val : ZMod 8) := by
    decide
  have P5 : ∀ (a : ZMod 4) (b : ZMod 2), (2 : ZMod 8) * ((a * (b.val : ZMod 4)).val : ZMod 8) =
      2 * (a.val : ZMod 8) * bitCast b := by
    decide
  have P6 : ∀ c b b' : ZMod 2,
      (2 : ZMod 8) * (((2 : ZMod 4) * (c.val : ZMod 4) * (b.val : ZMod 4) * (b'.val : ZMod 4)).val : ZMod 8) =
      4 * (c.val : ZMod 8) * bitCast b * bitCast b' := by
    decide
  have P7 : ∀ (a : ZMod 4) (b c : ZMod 2), (4 : ZMod 8) * bitCast ((a.val : ZMod 2) * b * c) =
      4 * (a.val : ZMod 8) * bitCast b * bitCast c := by
    decide
  have P8 : ∀ c y w w' y' : ZMod 2, (4 : ZMod 8) * bitCast (c * (y * w' + w * y')) =
      4 * (c.val : ZMod 8) * (bitCast y * bitCast w' + bitCast w * bitCast y') := by
    decide
  have Pa : ∀ (a : ZMod 4) (y w : ZMod 2), (2 : ZMod 8) * ((a.val : ZMod 8) * bitCast (y + w)) =
      2 * ((a.val : ZMod 8) * bitCast y) + 2 * (a.val : ZMod 8) * bitCast w +
        4 * (a.val : ZMod 8) * bitCast w * bitCast y := by
    decide
  have Pb : ∀ c y w y' w' : ZMod 2,
      (4 : ZMod 8) * ((c.val : ZMod 8) * bitCast (y + w) * bitCast (y' + w')) =
      4 * ((c.val : ZMod 8) * bitCast y * bitCast y') + 4 * (c.val : ZMod 8) * bitCast w * bitCast w' +
        4 * (c.val : ZMod 8) * (bitCast y * bitCast w' + bitCast w * bitCast y') := by
    decide
  let φ : ZMod 4 →+ ZMod 8 := AddMonoidHom.mk' (fun a => 2 * (a.val : ZMod 8)) P4
  let ψ : ZMod 2 →+ ZMod 8 := AddMonoidHom.mk' (fun a => 4 * bitCast a) P2
  refine ⟨∑ i, α i * ((v i).val : ZMod 4) + ∑ i, ∑ j, (if i < j then
      (2 : ZMod 4) * ((β i j).val : ZMod 4) * ((v i).val : ZMod 4) * ((v j).val : ZMod 4) else 0),
    fun x => ∑ i, ((α i).val : ZMod 2) * v i * x i +
      ∑ i, ∑ j, (if i < j then β i j * (x i * v j + v i * x j) else 0), ?_, ?_⟩
  · show ∃ u : Bits n, ∀ x, _ = dot u x
    refine ⟨fun k => ((α k).val : ZMod 2) * v k + ∑ j, (if k < j then β k j * v j else 0) +
      ∑ i, (if i < k then β i k * v i else 0), fun x => ?_⟩
    simp only [dot]
    have e1 : ∀ i j : Fin n, (if i < j then β i j * (x i * v j + v i * x j) else 0) =
        (if i < j then β i j * v j else 0) * x i + (if i < j then β i j * v i * x j else 0) := by
      intro i j
      split_ifs <;> ring
    have e2 : ∑ i, ∑ j, (if i < j then β i j * v i * x j else 0) =
        ∑ k, (∑ i, (if i < k then β i k * v i else 0)) * x k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> ring
    have e3 : ∑ i, ∑ j, ((if i < j then β i j * v j else 0) * x i) =
        ∑ k, (∑ j, (if k < j then β k j * v j else 0)) * x k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
    simp only [e1, Finset.sum_add_distrib]
    rw [e2, e3]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  · intro x
    have hc : (2 : ZMod 8) * (((∑ i, α i * ((v i).val : ZMod 4) + ∑ i, ∑ j, (if i < j then
        (2 : ZMod 4) * ((β i j).val : ZMod 4) * ((v i).val : ZMod 4) * ((v j).val : ZMod 4) else 0)) :
          ZMod 4).val : ZMod 8) =
        ∑ i, 2 * ((α i).val : ZMod 8) * bitCast (v i) +
        ∑ i, ∑ j, (if i < j then 4 * ((β i j).val : ZMod 8) * bitCast (v i) * bitCast (v j) else 0) := by
      change φ _ = _
      rw [map_add, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => P5 _ _)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs
        · exact P6 _ _ _
        · exact map_zero φ
    have hd' : (4 : ZMod 8) * bitCast (∑ i, ((α i).val : ZMod 2) * v i * x i +
        ∑ i, ∑ j, (if i < j then β i j * (x i * v j + v i * x j) else 0)) =
        ∑ i, 4 * ((α i).val : ZMod 8) * bitCast (v i) * bitCast (x i) +
        ∑ i, ∑ j, (if i < j then 4 * ((β i j).val : ZMod 8) *
          (bitCast (x i) * bitCast (v j) + bitCast (v i) * bitCast (x j)) else 0) := by
      change ψ _ = _
      rw [map_add, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => P7 _ _ _)
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs
        · exact P8 _ _ _ _ _
        · exact map_zero ψ
    have ha : 2 * ∑ i, ((α i).val : ZMod 8) * bitCast ((x + v) i) =
        2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) + ∑ i, 2 * ((α i).val : ZMod 8) * bitCast (v i) +
        ∑ i, 4 * ((α i).val : ZMod 8) * bitCast (v i) * bitCast (x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Pa _ _ _)
    have hb : 4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast ((x + v) i) *
        bitCast ((x + v) j) else 0) =
        4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
        ∑ i, ∑ j, (if i < j then 4 * ((β i j).val : ZMod 8) * bitCast (v i) * bitCast (v j) else 0) +
        ∑ i, ∑ j, (if i < j then 4 * ((β i j).val : ZMod 8) *
          (bitCast (x i) * bitCast (v j) + bitCast (v i) * bitCast (x j)) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · exact Pb _ _ _ _ _
      · simp
    show d (x + v) - d x = _
    rw [hdx (x + v), hdx x, hc, hd']
    linear_combination ha + hb
