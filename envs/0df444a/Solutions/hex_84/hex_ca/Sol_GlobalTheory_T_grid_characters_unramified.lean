-- Prove2me | solution 1 for GlobalTheory.T.grid_characters_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:11:52.681476+00:00
-- url     : https://prove2.me/submissions/5a09405d-8b1d-44a4-92e8-6faae2e8de23

import Mathlib
import Definitions.hex_e5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridCharactersUnramified
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_1a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridCharactersUnramifiedStatement
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_fc.hex_b4.Thm_GlobalTheory_GridUnr_chi_eta_unramAt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc) (μ₀ : T), Lc.Is μ₀ → ∀ (t : T) (v : HeightOneSpectrum (𝓞 D.host.F)) (e : AF D.host.F), IsPlaceIdem D v e → v ∉ G.pl.S0 → ∀ i : Fin D.R.m, GlobalTheory.WeilParts.UnramAt e (G.ch.chi (D.R.m - i)) ∧ GlobalTheory.WeilParts.UnramAt e Lc.eta := by
  first | exact @GlobalTheory.GridUnr.chi_eta_unramAt | exact GlobalTheory.GridUnr.chi_eta_unramAt | (intros; apply GlobalTheory.GridUnr.chi_eta_unramAt <;> assumption)
end _root_.GlobalTheory.T
