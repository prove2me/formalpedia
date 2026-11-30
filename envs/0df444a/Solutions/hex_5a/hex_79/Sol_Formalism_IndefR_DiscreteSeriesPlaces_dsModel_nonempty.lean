-- Prove2me | solution 1 for Formalism.IndefR.DiscreteSeriesPlaces.dsModel_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:55:37.052161+00:00
-- url     : https://prove2.me/submissions/597566ce-6924-491f-9e0a-42170a5fc41a

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Theorems.hex_34.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_exists_large_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.DiscreteSeriesPlaces
theorem _root_.solution (P : ∀ τ, PlaceDat V S τ) : Nonempty (DSModel V S) := by
  classical
  have hex : ∀ τ, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsDS (P τ).ε (P τ).lam σ := fun τ =>
    ReciprocityTheory.ChartRestriction.DS.G2.discrete_series_exists_large_gap V.rank (P τ).ε (P τ).lam (P τ).hc (P τ).h (P τ).gap (P τ).big
  choose H nH iH σ hσ using hex
  exact ⟨@DSModel.mk D V S H nH iH σ (fun τ => (P τ).lam) (fun τ => (P τ).ε) (fun τ => (P τ).fr)
    (fun τ => (P τ).enum) hσ (fun τ => (P τ).fr_unit) (fun τ => (P τ).fr_gram)⟩
end Formalism.IndefR.DiscreteSeriesPlaces
