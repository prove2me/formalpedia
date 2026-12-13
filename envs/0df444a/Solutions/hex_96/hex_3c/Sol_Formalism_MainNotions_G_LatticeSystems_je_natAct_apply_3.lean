-- Prove2me | solution 3 for Formalism.MainNotions.G.LatticeSystems.je_natAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:32:55.953742+00:00
-- url     : https://prove2.me/submissions/2e52d036-620c-48fb-85e0-1391c737300f

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
theorem solution (G : GAtP p) (A : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (x : G.P.Xsp) :
    G.P.natAct A x = (∏ v, ∏ s, (je_g G v (A v) s).det ^ (-(lamAt (G.P.lam0 v) s (Fin.last G.P.m)))) •
      G.P.subst (fun v s => G.P.gPos v s ((A v)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v))) x := by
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
  | (try unfold G.P.m; try unfold G.P.Qq; first | rfl | simp_all | ring | omega | grind | aesop)
