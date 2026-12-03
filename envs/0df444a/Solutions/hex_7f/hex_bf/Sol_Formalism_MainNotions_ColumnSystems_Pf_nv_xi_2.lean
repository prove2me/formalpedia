-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.nv_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:09.256195+00:00
-- url     : https://prove2.me/submissions/66abb258-4062-4f6c-951b-1166c8ea6691

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {t b : ℕ} {v : BVar N r t} (h : ∀ c, v ≠ xiVar N r t c) {g : MvPolynomial (BVar N r t) (KK O)}
    (hg : g ∈ XiPolZ O N r t b) : v ∉ g.vars := by
  intro hv
  obtain ⟨m, hm, hvm⟩ := (MvPolynomial.mem_vars v).1 hv
  have h1 := (MvPolynomial.mem_restrictSupport_iff (KK O)).1 (Submodule.mem_inf.1 hg).1 hm
  obtain ⟨c, hc⟩ := h1.1 v hvm
  exact h c hc
end Formalism.MainNotions.ColumnSystems.Pf
