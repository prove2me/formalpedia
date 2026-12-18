-- Prove2me | solution 1 for GlobalTheory.T.drAt_spMap_eq_drVia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:28:32.06213+00:00
-- url     : https://prove2.me/submissions/16146c1d-78b9-4ce5-ac0c-257dc0e6ce19

import Mathlib
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrVia
import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_6f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrViaStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (φ : K →+* ℂ_[p]) (y : Sp K ⟶ (Φ.C k).Y.X) (f : (Φ.C k).Y.Fn), drAt Φ k la p (spMap φ ≫ y) f = drVia Φ k la p y φ f := by
  first | exact @GlobalTheory.CovHt.Link.drAt_spMap_comp | exact GlobalTheory.CovHt.Link.drAt_spMap_comp | (intros; apply GlobalTheory.CovHt.Link.drAt_spMap_comp <;> assumption)
end _root_.GlobalTheory.T
