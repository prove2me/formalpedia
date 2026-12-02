-- Prove2me | solution 1 for GlobalTheory.EtC.contCone_idCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:41.186191+00:00
-- url     : https://prove2.me/submissions/a0cf5afa-eb33-4235-aecc-4ea53e062911

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct
open GlobalTheory GlobalTheory.EtC
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution (F : Shv R) (E : Spc) : ContCone R F (idCone E) := by
  intro n
  refine ⟨fun x => ⟨⟨⟨⟩⟩, x, pull_id R E F n x⟩, fun i y hy => ⟨i, 𝟙 i, ?_⟩⟩
  rw [CategoryTheory.Functor.map_id]
  exact hy
end GlobalTheory.EtC
