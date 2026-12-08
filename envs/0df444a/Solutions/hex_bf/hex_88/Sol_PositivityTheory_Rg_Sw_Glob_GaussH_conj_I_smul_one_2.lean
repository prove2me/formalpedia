-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.GaussH.conj_I_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:21.395371+00:00
-- url     : https://prove2.me/submissions/d5f0b6c0-c6da-4616-aa09-b6d9380bb3cd

import Definitions.hex_a0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
import Definitions.hex_d0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}
theorem solution : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
