-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:11.987467+00:00
-- url     : https://prove2.me/submissions/6babe226-c146-4217-be0c-5b2c919118ed

import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS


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
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hσ : IsURepOn (UJset ε) σ) (v : smD ε σ) (a b : Fin n) :
    ((smE ε σ a b v : smD ε σ) : H) =
      dS σ (S7.cpart1 ε (Matrix.single a b 1)) v +
        Complex.I • dS σ (S7.cpart2 ε (Matrix.single a b 1)) v :=
  ((exists_smoothDerived ε σ).choose_spec.choose_spec.2 hσ).1 v a b
end ReciprocityTheory.ChartRestriction.DS
