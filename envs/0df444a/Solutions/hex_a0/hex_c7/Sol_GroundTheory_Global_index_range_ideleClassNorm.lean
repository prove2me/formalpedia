-- Prove2me | solution 1 for GroundTheory.Global.index_range_ideleClassNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:22:12.465335+00:00
-- url     : https://prove2.me/submissions/acc5f437-66da-445b-8c8d-5e624e4cb0be

import Mathlib
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Theorems.hex_0e.hex_9c.Thm_GroundTheory_Global_natCard_cycTateZero_ideleClassGroup
import Theorems.hex_24.hex_af.Thm_GroundTheory_Global_IdeleGroup_cycHerbrand_ideleClassGroup
import Theorems.hex_62.hex_35.Thm_GroundTheory_Global_cycHerbrand_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    (ideleClassNorm K L).range.index = finrank K L *
      Nat.card (CycTateNegOne (Representation.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)) σ) ∧
    Nat.card (CycTateNegOne (Representation.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)) σ)
      ≠ 0 := by
  obtain ⟨hH, hval⟩ := IdeleGroup.cycHerbrand_ideleClassGroup (K := K) (L := L) σ hσ
  have := hH.2
  have hpos : Nat.card (CycTateNegOne (Representation.ofMulDistribMulAction Gal(L/K)
      (IdeleClassGroup L)) σ) ≠ 0 := Nat.card_pos.ne'
  refine ⟨?_, hpos⟩
  rw [cycHerbrand_eq, natCard_cycTateZero_ideleClassGroup σ hσ,
    div_eq_iff (Nat.cast_ne_zero.2 hpos)] at hval
  exact_mod_cast hval
end GroundTheory.Global
