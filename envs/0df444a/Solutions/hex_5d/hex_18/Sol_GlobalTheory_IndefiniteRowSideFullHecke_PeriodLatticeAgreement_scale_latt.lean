-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.scale_latt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:24.497403+00:00
-- url     : https://prove2.me/submissions/4a755856-3eeb-4e45-9849-c31f47f7c754

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Theorems.hex_27.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_mem_latt
import Theorems.hex_1c.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_mem_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open Formalism.MainNotions.TaylorLogMetric
open scoped UpperHalfPlane
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
theorem _root_.solution (c ω₁ τ : ℂ) : scale c (latt ω₁ τ) = latt (c * ω₁) τ := by
  ext w
  rw [mem_scale, mem_latt]
  constructor
  · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
    exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨_, ⟨m, n, rfl⟩, by ring⟩
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
