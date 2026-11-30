-- Prove2me | solution 1 for Auto.aux_prismBrascampLiebForm_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:31.614833+00:00
-- url     : https://prove2.me/submissions/04fe6bff-a674-4857-b14a-dec58525ca8b

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n l J : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (K : Fin J → KKernel l) (hK : ∀ j, MemW0 (K j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n l hl hln (fun u => ∑ j, K j u) (fun i x => F i x) =
      ∑ j, prismBrascampLiebForm n l hl hln (K j) (fun i x => F i x) := by
  let P : KKernel l → ((RealVector l × RealVector l) × RealVector (n - l + 1)) → ℝ :=
    fun L p => L (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin l → Fin 2, ∏ i : Fin (n - l + 1),
        F (prismIndex hl hln i) (prismPoint hl hln p.1 p.2 h i)
  have hKsum : MemW0 (fun u => ∑ j, K j u) :=
    aux_memW0_finset_sum Finset.univ K (fun j _ => hK j)
  have hPsum : Integrable (P (fun u => ∑ j, K j u)) := by
    simpa [P] using aux_integrable_prismIntegrand n l hl hln
      (fun u => ∑ j, K j u) hKsum F
  have hP (j : Fin J) : Integrable (P (K j)) := by
    simpa [P] using aux_integrable_prismIntegrand n l hl hln (K j) (hK j) F
  change (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
      P (fun u => ∑ j, K j u) (y, x)) =
    ∑ j, ∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1), P (K j) (y, x)
  calc
    (∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
        P (fun u => ∑ j, K j u) (y, x)) =
      ∫ p, P (fun u => ∑ j, K j u) p := by
        simpa only [Measure.volume_eq_prod] using
          (integral_prod (P (fun u => ∑ j, K j u)) hPsum).symm
    _ = ∫ p, ∑ j, P (K j) p := by
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp [P]
      rw [Finset.sum_mul]
    _ = ∑ j, ∫ p, P (K j) p := by
      rw [integral_finsetSum]
      intro j _
      exact hP j
    _ = ∑ j, ∫ y : RealVector l × RealVector l, ∫ x : RealVector (n - l + 1),
        P (K j) (y, x) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Measure.volume_eq_prod] using (integral_prod (P (K j)) (hP j))
end Auto
