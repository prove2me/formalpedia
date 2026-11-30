-- Prove2me | solution 1 for Auto.simplificationOnePrism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:27:00.162969+00:00
-- url     : https://prove2.me/submissions/d45c957b-cd78-4538-bc59-5e10b352f0d7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_cd.hex_3a.Thm_Auto_aux_prismIndex_top_apply
public import Theorems.hex_be.hex_af.Thm_Auto_aux_prismPoint_top_apply
public import Theorems.hex_93.hex_88.Thm_Auto_aux_coordinateSum_topFiber
public import Theorems.hex_9d.hex_0b.Thm_Auto_aux_integral_topFiber

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (K : KKernel n) (_hK : MemW0 K)
    (hzero : ∀ z : RealVector n × ℝ, ∫ q : ℝ, K (z.1, z.2 + q) = 0)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (_hF : F ∈ normalizedFunctionTuples n) :
    prismBrascampLiebForm n n hn le_rfl K (fun i x => F i x) = 0 := by
  unfold prismBrascampLiebForm
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  have hproduct (x : RealVector (n - n + 1)) :
      (∏ h : Fin n → Fin 2, ∏ i : Fin (n - n + 1),
        F (prismIndex hn le_rfl i) (prismPoint hn le_rfl y x h i)) =
        ∏ h : Fin n → Fin 2, F (aux_topIndex n hn) (cubeCorner y h) := by
    apply Finset.prod_congr rfl
    intro h _
    rw [Finset.prod_eq_single_of_mem (aux_topFiberIndex n) (Finset.mem_univ _)]
    · rw [aux_prismIndex_top_apply n hn, aux_prismPoint_top_apply n hn y x h]
    · intro i _ hi
      exact (hi (Fin.ext (by omega))).elim
  simp_rw [hproduct]
  let P : ℝ := ∏ h : Fin n → Fin 2, F (aux_topIndex n hn) (cubeCorner y h)
  have hslice :
      (∫ x : RealVector (n - n + 1),
        K (y.2 - y.1, coordinateSum y.1 + coordinateSum x)) = 0 := by
    calc
      (∫ x : RealVector (n - n + 1),
        K (y.2 - y.1, coordinateSum y.1 + coordinateSum x)) =
          ∫ x : RealVector (n - n + 1),
            K (y.2 - y.1, coordinateSum y.1 + x (aux_topFiberIndex n)) := by
              simp only [aux_coordinateSum_topFiber]
      _ = ∫ q : ℝ, K (y.2 - y.1, coordinateSum y.1 + q) :=
        aux_integral_topFiber n (fun q => K (y.2 - y.1, coordinateSum y.1 + q))
      _ = 0 := hzero (y.2 - y.1, coordinateSum y.1)
  calc
    (∫ x : RealVector (n - n + 1),
      K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) * P) =
        (∫ x : RealVector (n - n + 1),
          K (y.2 - y.1, coordinateSum y.1 + coordinateSum x)) * P :=
      integral_mul_const P _
    _ = 0 := by rw [hslice, zero_mul]
end Auto
