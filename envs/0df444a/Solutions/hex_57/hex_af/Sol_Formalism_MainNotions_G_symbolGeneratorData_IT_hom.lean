-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.IT_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:58:56.542775+00:00
-- url     : https://prove2.me/submissions/cb8ef046-65be-44e9-8a93-691a8d9a03ef

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_b2.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_hom_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable {w Fr Q g}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {H : PP} (h : bc_IT Fr H) : IsWeightedHomogeneous (normalVariableWeight n' k r) H 0 := by
  obtain ⟨h0, h1, _, rfl⟩ := h
  rw [← hom_iff]
  intro m hm
  have hm' : m ∈ h0.support := support_map_subset _ _ hm
  unfold normDeg
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [if_neg (h1 v ((mem_vars v).2 ⟨m, hm', hv⟩))]
end Formalism.MainNotions.G.symbolGeneratorData
