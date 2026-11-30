-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.SmDerA.EcL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:19:18.548956+00:00
-- url     : https://prove2.me/submissions/000ba667-e2d4-4c04-8e4f-3ce9ec67bc41

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.SmDerA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    EcL hσ Z = Tm hσ (S7.cpart1 ε Z) + Complex.I • Tm hσ (S7.cpart2 ε Z) := rfl
end ReciprocityTheory.ChartRestriction.DS.SmDerA
