-- Prove2me | solution 1 for GlobalTheory.K4.topGal_topZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:31.881956+00:00
-- url     : https://prove2.me/submissions/b6736379-b016-4e16-b344-73ffbd2a8ccb

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Theorems.hex_63.hex_32.Thm_GlobalTheory_K4_isPrimitiveRoot_eOm
import Theorems.hex_ed.hex_f7.Thm_GlobalTheory_K4_algebraMap_mem_mdl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
namespace GlobalTheory.K4
theorem _root_.solution [IsAlgClosed Ω] (X : Tower Ω ε) {M l n : ℕ} (hl : l ≠ 0) (hM : l ^ n ∣ M) (g : topGal X M) :
    g (topZeta X M l n) = topZeta X M l n := by
  have h := isPrimitiveRoot_eOm ε (pow_ne_zero n hl)
  rw [Nat.cast_pow] at h
  have hm : algebraMap Ω X.K (eOm ε (1 / (l : ℚ) ^ n)) ∈ topF X M :=
    algebraMap_mem_mdl X _ _ _ fun s hs => (mem_fixMu_iff s).1 hs _ ((h.pow_eq_one_iff_dvd M).2 hM)
  have e : topZeta X M l n = algebraMap (topF X M) (topBar X M) ⟨_, hm⟩ :=
    (IsScalarTower.algebraMap_apply (topF X M) (topL X M) (topBar X M) ⟨_, hm⟩).symm
  rw [e, g.commutes]
end GlobalTheory.K4
