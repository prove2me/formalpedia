-- Prove2me | solution 1 for GlobalTheory.TowerRestrict.res_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:10.217659+00:00
-- url     : https://prove2.me/submissions/34e000e2-d8de-465b-8ed1-6a828c1e9455

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_58.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormIsotropicPartAddMiddlePartStatement
import Definitions.hex_29.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionIsotropicSplitSmoothRealPointsStatement
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZeroStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Theorems.hex_a0.hex_91.Thm_GlobalTheory_TowerRestrict_continuous_midPart
import Theorems.hex_c6.hex_4e.Thm_GlobalTheory_TowerRestrict_midPart_infPart
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_TowerRestrict_res_heis_mid
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TowerRestrict
variable {D : D7}
variable {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
  {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.TowerRestrict
theorem _root_.solution (hs : IsIsoSplit V V' C B) (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r))
    {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) : ∃ U : AddSubgroup (WO V' W), IsOpen (U : Set (WO V' W)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ V' W u (res V V' W C B μ 𝓨 f) = res V V' W C B μ 𝓨 f := by
  obtain ⟨U, hU, hfix⟩ := hf.level
  refine ⟨U.comap (midHom B), hU.preimage (continuous_midPart B), fun u hu h0 => ?_⟩
  have e := hfix (midPart V V' W B u) hu (midPart_infPart B h0)
  rw [← res_heis_mid hs, e]
end GlobalTheory.TowerRestrict
