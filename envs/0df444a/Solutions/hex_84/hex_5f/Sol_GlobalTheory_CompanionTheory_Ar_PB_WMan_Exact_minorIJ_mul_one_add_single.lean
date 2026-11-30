-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact.minorIJ_mul_one_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:59.651392+00:00
-- url     : https://prove2.me/submissions/cfdd7e2b-9d1e-4393-9650-6367992db17f

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_93.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecond
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
theorem _root_.solution (H : Matrix (Fin N) (Fin N) ℂ) (I C : Finset (Fin N)) {ca cb : Fin N} (hlt : ca < cb)
    (hiff : ca ∈ C ↔ cb ∈ C) (t : ℂ) :
    minorIJ (H * (1 + Matrix.single cb ca t)) I C = minorIJ H I C := by
  have hne : ∀ x, ¬ (x = cb ∧ x = ca) := fun x hx => hlt.ne (hx.2.symm.trans hx.1)
  have hent : ∀ x y, (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) x y =
      (if x = y then 1 else 0) + (if x = cb ∧ y = ca then t else 0) := by
    intro x y
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, eq_comm]
  rw [minorIJ_mul_of_support H _ I C]
  · have h1 : minorIJ (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) C C = 1 := by
      rw [minorIJ_eq_det _ C C _ rfl rfl, Matrix.det_of_lowerTriangular]
      · refine Finset.prod_eq_one fun x _ => ?_
        rw [Matrix.submatrix_apply, hent, if_pos rfl, if_neg, add_zero]
        rintro ⟨e1, e2⟩
        exact hne _ ⟨e1, e2⟩
      · intro x y hxy
        have hxy' : x < y := hxy
        have hs := (C.orderEmbOfFin rfl).strictMono hxy'
        rw [Matrix.submatrix_apply, hent, if_neg hs.ne, if_neg, add_zero]
        rintro ⟨e1, e2⟩
        rw [e1, e2] at hs
        exact absurd hs (not_lt.mpr hlt.le)
    rw [h1, mul_one]
  · intro k c hc hk
    have hkc : k ≠ c := by
      rintro rfl
      exact hk hc
    rw [hent, if_neg hkc, if_neg, add_zero]
    rintro ⟨e1, e2⟩
    rw [e1] at hk
    rw [e2] at hc
    exact hk (hiff.mp hc)
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
