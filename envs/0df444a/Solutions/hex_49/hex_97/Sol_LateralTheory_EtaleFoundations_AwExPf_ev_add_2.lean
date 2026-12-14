-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.AwExPf.ev_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:42.184395+00:00
-- url     : https://prove2.me/submissions/cc080b32-9c84-43d7-8d4c-20989620810b

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e4.hex_28.Def_Development_EtaleCohomology_TateTwists_AlexanderWhitneyExistence
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_be.hex_7f.Def_Development_EtaleCohomology_TateTwists_FreeExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AwExPf
variable {R : Type} [CommRing R]
theorem solution {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (α + β) p s h U x = ev α p s h U x + ev β p s h U x := by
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
