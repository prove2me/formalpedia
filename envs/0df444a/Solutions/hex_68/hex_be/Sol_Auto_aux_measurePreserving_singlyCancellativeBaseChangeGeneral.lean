-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeBaseChangeGeneral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:11.336892+00:00
-- url     : https://prove2.me/submissions/9acbf5ed-c578-422f-a5ed-3946dc5a94f7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_7d.hex_89.Thm_Auto_aux_measurePreserving_a2AffineMap
public import Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply
public import Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeBaseChangeGeneral n k) volume volume := by
  let eTail : ℝ × RealVector (n - k) → RealVector (n - k + 1) :=
    (aux_prismTailSplitEquiv (n - k) (0 : Fin (n - k + 1))).symm
  have hTail : MeasurePreserving eTail volume volume :=
    (aux_measurePreserving_prismTailSplit (n - k) (0 : Fin (n - k + 1))).symm _
  have hA : MeasurePreserving
      (fun p : ℝ × RealVector (n - k + 1) => (p.2, p.2 0 - p.1)) volume volume :=
    aux_measurePreserving_a2AffineMap (n - k)
  have hprod : MeasurePreserving
      (Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k)
        (Prod.map (id : ℝ → ℝ) eTail)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (RealVector k × RealVector k))).prod
        ((MeasurePreserving.id (volume : Measure ℝ)).prod hTail)
  have hprodA : MeasurePreserving
      (Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k)
        (fun p : ℝ × RealVector (n - k + 1) => (p.2, p.2 0 - p.1)))
      volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (RealVector k × RealVector k))).prod hA
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        (RealVector k × RealVector k) × (RealVector (n - k + 1) × ℝ) ≃ᵐ
          ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ)
      volume volume := by
    simpa using (volume_preserving_prodAssoc
      (α₁ := RealVector k × RealVector k) (β₁ := RealVector (n - k + 1))
      (γ₁ := ℝ)).symm
  convert hassoc.comp (hprodA.comp hprod) using 1
  funext p
  rcases p with ⟨y, t, r, x⟩
  change ((y, (Fin.cons r x : RealVector (n - k + 1))), r - t) =
    ((y, eTail (r, x)), eTail (r, x) 0 - t)
  rw [show eTail (r, x) = Fin.cons r x by
    apply (aux_prismTailSplitEquiv (n - k) (0 : Fin (n - k + 1))).injective
    rw [MeasurableEquiv.apply_symm_apply, aux_prismTailSplitEquiv_apply]
    apply Prod.ext
    · simp
    · funext i
      simp [eraseVector]]
  rfl
end Auto
