-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_cyc_of_9c5c70f064fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:19.746856+00:00
-- url     : https://prove2.me/submissions/4182308d-f12d-4605-b51a-d4690f2a284c

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
import Theorems.hex_cb.hex_b0.Thm_P2M_Formalism_L2_LocGap_Gal__Q_cyc_8ab027618f2c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (χ' : GQ l →* ℚ_[l]ˣ)
    (h : ∀ g : GQ l, (χ' g : ℚ_[l]) = ((cyclotomicCharacter (Om l) l g.toRingEquiv : ℤ_[l]) : ℚ_[l]))
    (g : GQ l) (m : ℕ) (ζ : Om l) (hζ : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χ' g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by
  rw [h g]
  exact χQ_cyc g m ζ hζ
end Formalism.L2.LocGap.Gal
