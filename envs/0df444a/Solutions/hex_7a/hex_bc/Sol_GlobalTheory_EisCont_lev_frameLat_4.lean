-- Prove2me | solution 4 for GlobalTheory.EisCont.lev_frameLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:52:23.434167+00:00
-- url     : https://prove2.me/submissions/11772ca2-1e86-474f-bed7-929120648bd2

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Set Metric Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EisCont
variable {D : D7}
theorem solution (T : HSp D) (a : GL (Fin T.rank) (AE D)) : lev T (AdelicU.frameLat T) a = Kmax T a := by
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
  | (try unfold lev; try unfold AdelicU.frameLat; try unfold Kmax; first | rfl | omega | ring | norm_num | simp_all | grind)
