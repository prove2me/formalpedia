-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel.keyPB_of_keyOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:46.663566+00:00
-- url     : https://prove2.me/submissions/f655f61e-5d24-439b-b79e-8c77fe2141c7

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_e6.hex_67.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
theorem _root_.solution {R K : Type} [CommRing R] [Field K] (f : R →+* K) (t : SAB H (Sp R)) (th : t.PP.L.Sec)
    (x : KeyIn K) (v : Fin x.P.g → (epsR R ⟶ t.G)) (hv hab hd hs ha hk hth) (h : KeyOver f t th x v) :
    KeyPB x (keyInOf t th x.P.g x.g_pos v hv hab hd hs ha hk hth) f := by
  obtain ⟨φ, he, w, h1, h2, h3, h4, h5⟩ := h
  refine ⟨φ, he, w, rfl, dualMap f, h1, h2, h3, h4, fun a => ?_, ?_, h5⟩
  · ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
  · ext <;> simp [dualMap]
end GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
