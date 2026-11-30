-- Prove2me | solution 1 for GlobalTheory.AddLaw.ptHom_eq_ptHom_iff_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:52.925591+00:00
-- url     : https://prove2.me/submissions/fbe1fc7c-645e-4c6e-8b19-2b1f1756b761

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PtHomEqPtHomIffProportional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AddLaw
open GlobalTheory.WeierstrassCurve
namespace GlobalTheory.AddLaw
theorem _root_.solution (R : Type) [CommRing R] (W : WeierstrassCurve R)
    (A : Type) [CommRing A] (ρ : R →+* A) (P Q : Fin 3 → A)
    (hP : IsUnimodularSol (W.map ρ) P) (hQ : IsUnimodularSol (W.map ρ) Q) :
    ptHom W ρ P hP = ptHom W ρ Q hQ ↔ Proportional P Q :=
  ptHom_eq_ptHom_iff_minors W hP hQ
end GlobalTheory.AddLaw
