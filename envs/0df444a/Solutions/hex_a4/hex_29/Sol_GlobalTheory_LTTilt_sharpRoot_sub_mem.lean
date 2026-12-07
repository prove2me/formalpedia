-- Prove2me | solution 1 for GlobalTheory.LTTilt.sharpRoot_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:03.3958+00:00
-- url     : https://prove2.me/submissions/ec4d8749-f67e-4552-86bb-c9e4a40a04eb

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_f6.hex_e3.Thm_GlobalTheory_TiltAlgClosed_mk_sharpRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution {f : ℕ} {π : OC l} (hπl : ((l : ℕ) : OC l) ∈ span {π}) {x : OCb l} {v : ℕ → OC l}
    (hx : IsTiltOf f π x v) (n : ℕ) : GlobalTheory.TiltAlgClosed.sharpRoot (O := OC l) (p := l) x (f * n) - v n ∈ span {π} := by
  obtain ⟨y, hy, hyv⟩ := hx n
  have h1 : GlobalTheory.TiltAlgClosed.sharpRoot (O := OC l) (p := l) x (f * n) - y ∈ span {((l : ℕ) : OC l)} := by
    rw [← Ideal.Quotient.eq, GlobalTheory.TiltAlgClosed.mk_sharpRoot, hy]
  have h2 := span_le.2 (Set.singleton_subset_iff.2 hπl) h1
  have := (span {π}).add_mem h2 hyv
  rwa [sub_add_sub_cancel] at this
end GlobalTheory.LTTilt
