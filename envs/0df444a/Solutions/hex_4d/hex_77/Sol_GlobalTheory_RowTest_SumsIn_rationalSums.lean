-- Prove2me | solution 1 for GlobalTheory.RowTest.SumsIn.rationalSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:43:26.675217+00:00
-- url     : https://prove2.me/submissions/9475857c-f9cc-4d97-b823-1a43df680b97

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
  {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ}
namespace GlobalTheory.RowTest
namespace SumsIn
theorem _root_.solution {A A' WW : HSp D} {X : Tri T A A' WW} (h : SumsIn W σ X)
    (hi : ∀ t P g, IntegrableOn (X.ker W.ψ W.θ t P g) X.fd X.m) (hi' : ∀ t P g, IntegrableOn (X.ker' W.ψ W.θ t P g) X.fd' X.m') :
    X.RationalSums W.ψ W.θ σ := by
  obtain ⟨Ω, Ω', hΩ, hΩ', hs⟩ := h
  refine ⟨Ω, Ω', hΩ, hΩ', fun t g hg => ⟨fun k => ⟨hi t _ g, ?_⟩, fun k => ⟨hi' t _ g, ?_⟩⟩⟩
  · obtain ⟨z, hz⟩ := (hs t g hg).1 k (hi t _ g)
    exact ⟨z, by rw [hz]; field_simp⟩
  · obtain ⟨z, hz⟩ := (hs t g hg).2 k (hi' t _ g)
    exact ⟨z, by rw [hz]; field_simp⟩
end SumsIn
end GlobalTheory.RowTest
