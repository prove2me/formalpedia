-- Prove2me | solution 3 for GlobalTheory.DelGlob.ResRange.resG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:24.571489+00:00
-- url     : https://prove2.me/submissions/d7544f77-ddd5-418e-bf9f-39e22a2fccfc

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_34.hex_59.Thm_GlobalTheory_WeilRestrict_resG_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilRestrict.resG_apply


set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [Algebra K Ω] [Field L] [Algebra L Ω] [Algebra K L]
  [IsScalarTower K L Ω]
theorem solution (τ : G L Ω) (z : Ω) : resG K L Ω τ z = τ z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold resG; first | rfl | simp_all | ring | omega | grind | aesop)
