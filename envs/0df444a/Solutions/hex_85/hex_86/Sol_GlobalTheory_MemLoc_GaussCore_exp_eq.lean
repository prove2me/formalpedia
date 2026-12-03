-- Prove2me | solution 1 for GlobalTheory.MemLoc.GaussCore.exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:31:58.05916+00:00
-- url     : https://prove2.me/submissions/f05e0ea8-ce07-4bdc-b489-fc9301b4eb16

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_82.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcrisStatement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisNormOfNonzeroStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomialStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.GaussCore
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.GaussCore
theorem _root_.solution {u v c c' : ℝ} {k k' : ℤ} (hu : 0 < u) (huv : u < v) (hc : 0 < c)
    (h : ∀ r, u < r → r < v → c * r ^ k = c' * r ^ k') : k = k' := by
  obtain ⟨r, h1, h2⟩ := exists_between huv
  obtain ⟨s, h3, h4⟩ := exists_between h2
  have hr : 0 < r := hu.trans h1
  have hs : 0 < s := hr.trans h3
  have e1 := h r h1 h2
  have e2 := h s (h1.trans h3) h4
  have hq : 1 < s / r := (one_lt_div hr).2 h3
  have hc' : c' ≠ 0 := by
    rintro rfl
    have : 0 < c * r ^ k := mul_pos hc (zpow_pos hr _)
    rw [e1, zero_mul] at this
    exact lt_irrefl _ this
  apply zpow_right_injective₀ (one_pos.trans hq) hq.ne'
  have a1 : r ^ k ≠ 0 := (zpow_pos hr _).ne'
  have a2 : r ^ k' ≠ 0 := (zpow_pos hr _).ne'
  show (s / r) ^ k = (s / r) ^ k'
  rw [div_zpow, div_zpow, ← mul_div_mul_left _ _ hc.ne', e1, e2, mul_div_mul_left _ _ hc']
end GlobalTheory.MemLoc.GaussCore
