-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.kpair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:55.66173+00:00
-- url     : https://prove2.me/submissions/d9bb0c1d-33a9-4ef7-91a3-d2700a25f019

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_6c.hex_d9.Thm_GlobalTheory_CompanionTheory_KTypeCone_first_generator_mem_pair_algebra
import Theorems.hex_4b.hex_c6.Thm_GlobalTheory_CompanionTheory_KTypeCone_second_generator_mem_pair_algebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution (a b : Fin n) : (kF E1 E2 a b, kF F1 F2 a b) ∈ pairAlg E1 E2 F1 F2 :=
  add_mem (first_generator_mem_pair_algebra a b) (second_generator_mem_pair_algebra a b)
end GlobalTheory.CompanionTheory.KTypeCone
