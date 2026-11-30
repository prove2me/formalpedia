-- Prove2me | solution 2 for BSLambda.PartialAssign.Conflict.mem_violSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:01:44.069997+00:00
-- url     : https://prove2.me/submissions/06dd44fb-6b15-4102-81b4-2cbfdf7ffe03

module
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
public import Theorems.hex_42.hex_4a.Thm_BSLambda_PartialAssign_Sat_eq_of_fixed
public import Theorems.hex_de.hex_f1.Thm_BSLambda_PartialAssign_proj_apply
public import Theorems.hex_bf.hex_ad.Thm_BSLambda_PartialAssign_proj_sat
public import Theorems.hex_64.hex_90.Thm_BSLambda_PartialAssign_mem_fixedSet
public import Theorems.hex_1d.hex_9f.Thm_BSLambda_PartialAssign_mem_violSet
public import Theorems.hex_7a.hex_d9.Thm_BSLambda_PartialAssign_mem_violSet_iff_exists_ne
public import Theorems.hex_f8.hex_11.Thm_BSLambda_PartialAssign_dist_eq_zero_iff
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


attribute [local simp] BSLambda.PartialAssign.proj_apply
attribute [local simp] BSLambda.PartialAssign.proj_sat
attribute [local simp] BSLambda.PartialAssign.mem_fixedSet
attribute [local simp] BSLambda.PartialAssign.mem_violSet
attribute [local simp] BSLambda.PartialAssign.dist_eq_zero_iff

set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.PartialAssign
variable {V : Type*}
variable [Fintype V]
namespace BSLambda.PartialAssign
namespace Conflict
theorem _root_.solution {P Q : PartialAssign V} {v : V} (h : P.Conflict Q v)
    {x : Input V} (hx : P.Sat x) : v ∈ Q.violSet x := by
  obtain ⟨b, hP, hQ⟩ := h
  refine mem_violSet_iff_exists_ne.2 ⟨!b, hQ, ?_⟩
  simp [hx.eq_of_fixed hP]
end Conflict
end BSLambda.PartialAssign
