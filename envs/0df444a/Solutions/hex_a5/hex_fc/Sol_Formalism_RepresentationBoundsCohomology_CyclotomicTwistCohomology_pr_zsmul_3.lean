-- Prove2me | solution 3 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.pr_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:50.204714+00:00
-- url     : https://prove2.me/submissions/836ca230-6436-4872-afcf-baf2439e941d

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}
theorem solution (c : ℤ_[ℓ]) (y : Tt.Oi) : Tt.pr (c • y) = c • Tt.pr y := by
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
  | (try unfold Tt.pr; first | rfl | omega | ring | norm_num | simp_all | grind)
