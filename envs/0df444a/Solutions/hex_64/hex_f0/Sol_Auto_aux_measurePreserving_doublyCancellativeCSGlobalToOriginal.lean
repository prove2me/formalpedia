-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSGlobalToOriginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:02:45.558831+00:00
-- url     : https://prove2.me/submissions/65259484-1e7a-4cb8-a171-510c2737e4a6

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_4c.hex_f1.Thm_Auto_aux_measurePreserving_singlyCancellativeGlobalToOriginal
public import Theorems.hex_91.hex_c2.Thm_Auto_aux_measurePreserving_doublyCancellativeCSGlobalReorder

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_doublyCancellativeCSGlobalToOriginal n k hkn)
      volume volume := by
  have hmap : MeasurePreserving
      (Prod.map (aux_singlyCancellativeGlobalToOriginal n k hkn) (id : ℝ → ℝ))
      volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (aux_measurePreserving_singlyCancellativeGlobalToOriginal n k hkn).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  have hEq : aux_doublyCancellativeCSGlobalToOriginal n k hkn =
      (Prod.map (aux_singlyCancellativeGlobalToOriginal n k hkn) (id : ℝ → ℝ)) ∘
        aux_doublyCancellativeCSGlobalReorder n k := by
    funext p
    rcases p with ⟨⟨⟨⟨u, t⟩, r⟩, s⟩, z⟩
    rfl
  rw [hEq]
  exact hmap.comp (aux_measurePreserving_doublyCancellativeCSGlobalReorder n k)
end Auto
