-- Prove2me | solution 3 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.pull_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:52.077118+00:00
-- url     : https://prove2.me/submissions/4991af90-1ed8-4310-93c6-7aca6202a3b8

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem solution {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') (F : Shv R) {n : ℤ}
    (α : Cocycle ((chains R).obj E') (res R F) n) : pull R f F n (CohomologyClass.mk α) = CohomologyClass.mk (pcoc f α) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pull; try unfold CohomologyClass.mk; try unfold pcoc; first | rfl | omega | ring | norm_num | simp_all | grind)
