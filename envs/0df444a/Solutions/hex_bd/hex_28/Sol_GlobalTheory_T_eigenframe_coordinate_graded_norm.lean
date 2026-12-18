-- Prove2me | solution 1 for GlobalTheory.T.eigenframe_coordinate_graded_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:01:34.375507+00:00
-- url     : https://prove2.me/submissions/72b6319d-aace-4c37-b50f-a8016c01f8de

import Mathlib
import Definitions.hex_b6.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNorm
import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_6e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNormStatement
import Theorems.hex_56.hex_40.Thm_GlobalTheory_CovHt_Link_DrAtFrame_drAt_eq_of_isCoord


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
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (x : Sp K ⟶ (Φ.C k).Y.X) (F : (Φ.C k).Y.Fn) (φ : κ.c.F →+* K) (xg : Sp K ⟶ s.T.Z.X) (gf : EigFrame s.T.Z φ xg) (a : K), (∀ τ i, grNorm s.T.Z.t xg (latDR s.T.Z.t xg) (gf.v τ) i = 1) → IsCoord (Φ.C k) x gf (expo S.Dw (drSym la)) F a → drAt Φ k la p x F = ‖a‖ := by
  first | exact @GlobalTheory.CovHt.Link.DrAtFrame.drAt_eq_of_isCoord | exact GlobalTheory.CovHt.Link.DrAtFrame.drAt_eq_of_isCoord | (intros; apply GlobalTheory.CovHt.Link.DrAtFrame.drAt_eq_of_isCoord <;> assumption)
end _root_.GlobalTheory.T
