-- Prove2me | solution 1 for GlobalTheory.T.padic_point_affine_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:08:39.531988+00:00
-- url     : https://prove2.me/submissions/5150b92b-91cc-4de5-bcca-6deb876d295d

import Mathlib
import Definitions.hex_3f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApprox
import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApproxStatement
import Theorems.hex_3c.hex_69.Thm_GlobalTheory_CovHt_Link_SemiCont_drAt_lowerSemicont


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
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (f : (Φ.C k).Y.Fn), f ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (p : ℕ) [Fact p.Prime] (x : Sp ℂ_[p] ⟶ (Φ.C k).Y.X) (δ : ℝ), 0 < δ → ∃ (U : (Φ.C k).Y.X.Opens) (hU : IsAffineOpen U) (ε : Γ((Φ.C k).Y.X, U) →+* ℂ_[p]), x = spMap ε ≫ hU.fromSpec ∧ ∃ (t : Finset Γ((Φ.C k).Y.X, U)) (η : ℝ), 0 < η ∧ ∀ ε' : Γ((Φ.C k).Y.X, U) →+* ℂ_[p], (∀ h ∈ t, ‖ε' h - ε h‖ < η) → drAt Φ k la p x f - δ < drAt Φ k la p (spMap ε' ≫ hU.fromSpec) f := by
  first | exact @GlobalTheory.CovHt.Link.SemiCont.drAt_lowerSemicont | exact GlobalTheory.CovHt.Link.SemiCont.drAt_lowerSemicont | (intros; apply GlobalTheory.CovHt.Link.SemiCont.drAt_lowerSemicont <;> assumption)
end _root_.GlobalTheory.T
