-- Prove2me | solution 3 for GlobalTheory.CoverRead.Test.idCov_ratForms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:40:01.878768+00:00
-- url     : https://prove2.me/submissions/4c0c42a8-c0f8-4bb0-af16-8fad8046e2ab

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverRead GlobalTheory.CoverRead.Test
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
theorem solution (nab : NabV (T.Q.Xo j) T.Q.c) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    (idCov T j σ nab).ratForms a n = baseForms T j σ a n := by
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
  | (try unfold idCov; try unfold nab; try unfold ratForms; first | rfl | omega | ring | norm_num | simp_all | grind)
