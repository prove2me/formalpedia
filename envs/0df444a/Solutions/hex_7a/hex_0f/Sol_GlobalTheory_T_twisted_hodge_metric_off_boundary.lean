-- Prove2me | solution 1 for GlobalTheory.T.twisted_hodge_metric_off_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:16:51.002846+00:00
-- url     : https://prove2.me/submissions/37c30342-9560-4f97-af0f-c6c7fdbc698d

import Mathlib
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundaryStatement
import Theorems.hex_4f.hex_ac.Thm_GlobalTheory_ShFam_GalCarry_hodge_metAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (T : Tw s.T.Z) (x x' : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) (y : GlobalTheory.CxPts (genStr s.T.Z) σ), ¬ LiesIn y (genBd s.T.Z) → T.MetAt y (x.hodge σ) (x'.hodge σ) := by
  first | exact @GlobalTheory.ShFam.GalCarry.hodge_metAt | exact GlobalTheory.ShFam.GalCarry.hodge_metAt | (intros; apply GlobalTheory.ShFam.GalCarry.hodge_metAt <;> assumption)
end _root_.GlobalTheory.T
