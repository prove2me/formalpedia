-- Prove2me | solution 1 for Auto.aux_prismCoordinates_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:32.816324+00:00
-- url     : https://prove2.me/submissions/41dc6bd5-2d89-4160-b8f3-02d269fc6f4b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → RealVector n → ℝ) (u : RealVector k) (s : ℝ) (z : RealVector n) :
    (∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      ‖F (prismIndex hk hkn i)
        (prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
          (aux_prismCoordinates n k hkn (u, (s, z))).2 h i)‖ₑ) =
      ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
        ‖F (prismIndex hk hkn hi.2)
          (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ := by
  rw [← Fintype.prod_prod_type'
    (fun h i => ‖F (prismIndex hk hkn i)
      (prismPoint hk hkn (aux_prismCoordinates n k hkn (u, (s, z))).1
        (aux_prismCoordinates n k hkn (u, (s, z))).2 h i)‖ₑ)]
  apply Finset.prod_congr rfl
  intro hi _
  exact congrArg (fun x => ‖F (prismIndex hk hkn hi.2) x‖ₑ)
    (aux_prismPoint_eq_prismPullbackCoordinates n k hk hkn u s z hi.1 hi.2)
end Auto
