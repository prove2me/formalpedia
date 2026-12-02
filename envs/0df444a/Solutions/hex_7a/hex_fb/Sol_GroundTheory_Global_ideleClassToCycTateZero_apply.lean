-- Prove2me | solution 1 for GroundTheory.Global.ideleClassToCycTateZero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:32.578263+00:00
-- url     : https://prove2.me/submissions/f59f71ae-bde8-46f8-9844-d0c567ca9526

import Mathlib
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.smul_ideleClassMap



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) (c : Additive (IdeleClassGroup K)) :
    ideleClassToCycTateZero K L σ c = QuotientAddGroup.mk ⟨Additive.ofMul (ideleClassMap K L c.toMul),
      by
        rw [AddMonoidHom.mem_ker, cycSubOne_apply, Representation.ofMulDistribMulAction_apply_apply,
          sub_eq_zero]
        exact congrArg Additive.ofMul (smul_ideleClassMap σ _)⟩ :=
  rfl
end GroundTheory.Global
