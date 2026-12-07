-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.KMC.res_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:24.252485+00:00
-- url     : https://prove2.me/submissions/f37a8f31-89be-4589-9b56-88b863c645be

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_8f.hex_1c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainExistsOfNaturalEvaluation
import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_b8.hex_ef.Def_Development_EtaleCohomology_TateTwists_KumMulCocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.KMC
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (s : Sec F U) :
    Sec.res g (Sec.map φ s) = Sec.map φ (Sec.res g s) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
