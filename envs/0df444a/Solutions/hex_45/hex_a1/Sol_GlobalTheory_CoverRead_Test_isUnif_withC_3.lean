-- Prove2me | solution 3 for GlobalTheory.CoverRead.Test.isUnif_withC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:14:19.567027+00:00
-- url     : https://prove2.me/submissions/6ea7892f-c4fa-4ae2-883c-df8f698d7134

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
theorem solution (C : Cover T j σ) (cc : C.U₂.Comp → ℂ) : (withC C cc).IsUnif ↔ C.IsUnif := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold withC; try unfold IsUnif; try unfold C.IsUnif; first | tauto | simp_all | grind | aesop)
