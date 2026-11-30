-- Prove2me | solution 1 for GlobalTheory.T.integrableOn_periodic_fundamental_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:49.896219+00:00
-- url     : https://prove2.me/submissions/656387ac-5e26-40b9-b232-0fae1495aecb

import Mathlib
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomain
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
import Theorems.hex_02.hex_b7.Thm_GlobalTheory_integrableOn_periodic_of_isLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {V : Type} [NormedAddCommGroup V] (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∀ (φ : Fl g → V), Continuous φ → (∀ l ∈ M, ∀ x, φ (x + l) = φ x) → IntegrableOn φ D := by
  first | exact @GlobalTheory.integrableOn_periodic_of_isLat | exact GlobalTheory.integrableOn_periodic_of_isLat | (intros; apply GlobalTheory.integrableOn_periodic_of_isLat <;> assumption)
end _root_.GlobalTheory.T
