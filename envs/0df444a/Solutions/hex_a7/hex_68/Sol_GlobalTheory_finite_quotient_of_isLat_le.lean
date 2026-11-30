-- Prove2me | solution 1 for GlobalTheory.finite_quotient_of_isLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:54.150478+00:00
-- url     : https://prove2.me/submissions/1525dbc0-5886-458a-8d74-7f763fe61057

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Theorems.hex_36.hex_2a.Thm_GlobalTheory_finite_quotient_submoduleOf_of_isZLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {g : ℕ} (M M' : Submodule ℤ (Fl g)), IsLat M → IsLat M' → M ≤ M' →
      Finite (↥M' ⧸ M.submoduleOf M') := by
  rintro g M M' ⟨_, _⟩ ⟨_, _⟩ h
  exact finite_quotient_submoduleOf_of_isZLattice M M' h
end GlobalTheory
