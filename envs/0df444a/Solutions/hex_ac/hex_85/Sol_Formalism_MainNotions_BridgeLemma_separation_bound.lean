-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.separation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:35.493038+00:00
-- url     : https://prove2.me/submissions/caf7decd-91b9-4c31-a0dc-4d0e352a7bed

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Theorems.hex_a3.hex_57.Thm_Formalism_MainNotions_BridgeLemma_szf_normG
import Theorems.hex_67.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_szf_normDD
import Theorems.hex_2f.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_separation_bound_of_norms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (CA c5 C4 C0 cT : ℝ) (hCA : 1 ≤ CA) (hcT : 0 < cT) :
    ∃ K0 Cl0 : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu CT : ℝ),
      K0 ≤ D.R.k → Cl0 ≤ Cl → LocalBesselAndTopKernel.MassRatioTheoremTwo D large₂ C0 C' Cl Cg cb Cu cT CT C4 c5 CA := by
  obtain ⟨K0, Cl0, h⟩ := separation_bound_of_norms CA c5 C4 C0 cT hCA hcT
  refine ⟨K0, Cl0, fun D large₂ C' Cl Cg cb Cu CT hK hCl => ?_⟩
  intro hh
  have hd : NumberField.discr D.host.E = NumberField.discr D.host.F ^ 2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hh.1
    exact hd
  exact h D large₂ C' Cl Cg cb Cu CT (szf_normDD D hd) (szf_normG D) hK hCl hh
end Formalism.MainNotions.BridgeLemma
