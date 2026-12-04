-- Prove2me | solution 1 for GlobalTheory.BotMove.moveTri_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:54.089609+00:00
-- url     : https://prove2.me/submissions/9f9d29a9-1057-434f-92d2-9ab5601192b4

import Mathlib
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_df.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveTriLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BotMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7} {T : Type} {A A' WW : HSp D}
variable (Y : Tri T A A' WW) (ΛA : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E))
  (ΛA' : Submodule (𝓞 D.host.E) (Fin A'.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin WW.rank → D.host.E))
  (g : GA D A) (g' : GA D A') (h : GA D WW) (t₀ : T) (r r' : T → ℂ)
namespace GlobalTheory.BotMove
theorem _root_.solution : (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rA.Λ = ΛA ∧ (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rA'.Λ = ΛA' ∧
    (moveTri Y ΛA ΛA' ΛW g g' h t₀ r r').rW.Λ = ΛW := ⟨rfl, rfl, rfl⟩
end GlobalTheory.BotMove
