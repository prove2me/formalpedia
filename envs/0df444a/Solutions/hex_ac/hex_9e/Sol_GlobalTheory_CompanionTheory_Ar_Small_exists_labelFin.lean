-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.exists_labelFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:40:45.633736+00:00
-- url     : https://prove2.me/submissions/0f05ced9-37bc-4cc0-9c8a-8b64e02a9d6e

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open Formalism.L2.Pj (FrPt FrMap Rul evR sOf embK Ix FromTest EvalWD IsNatural TRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution (D : Datum H) (σ : E →+* ℂ) (i : Fin (D.mult σ)) :
    ∃ (s : CMType H ⊕ CMType H) (k : Fin (labelRk D s)),
      (⟨labelC s, labelFin D s k⟩ : Σ τ : E →+* ℂ, Fin (D.mult τ)) = ⟨σ, i⟩ := by
  obtain ⟨s, rfl⟩ := (labelC_bijective H).2 σ
  exact ⟨s, Fin.cast (mult_labelC D s) i, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Small
