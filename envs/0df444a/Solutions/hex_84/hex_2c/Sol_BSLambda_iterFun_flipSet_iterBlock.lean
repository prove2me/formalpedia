-- Prove2me | solution 1 for BSLambda.iterFun_flipSet_iterBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:37:14.291445+00:00
-- url     : https://prove2.me/submissions/b5058b28-6666-4a19-a7d9-cb9e1ea900e3

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
public import Theorems.hex_e3.hex_6b.Thm_BSLambda_iterBlock_zero
public import Theorems.hex_f8.hex_14.Thm_BSLambda_iterFun_zero
public import Theorems.hex_84.hex_0d.Thm_BSLambda_comp_flipSet_product
public import Theorems.hex_f1.hex_26.Thm_BSLambda_iterFun_zeroInput
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.zeroInput_apply


attribute [local simp] BSLambda.iterBlock_zero
attribute [local simp] BSLambda.iterFun_zero

set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open Function
universe u
variable {V ι : Type*} [DecidableEq V] {f : Input V → Bool} {blk : ι → Finset V}
namespace BSLambda
theorem _root_.solution (hzero : f (zeroInput V) = false)
    (hflip : ∀ i, f (flipSet (zeroInput V) (blk i)) = true) :
    ∀ (m : ℕ) (t : IterCoord ι m),
      iterFun f m (flipSet (zeroInput (IterCoord V m)) (iterBlock blk m t)) = true
  | 0 => fun _ ↦ by
      change flipSet (zeroInput PUnit) Finset.univ PUnit.unit = true
      simp
  | m + 1 => fun t ↦
      (comp_flipSet_product (iterFun_zeroInput hzero m)
        (solution hzero hflip m t.2)).trans (hflip t.1)
end BSLambda
