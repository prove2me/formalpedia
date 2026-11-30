-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.eq_zero_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:30:59.585746+00:00
-- url     : https://prove2.me/submissions/83380072-5b35-432e-abeb-a1fa4f79586d

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
import Theorems.hex_ce.hex_90.Thm_PositivityTheory_Rg_Cz_pm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Cz.pm_apply



set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution {P : Type} (σ : Equiv.Perm P) (f : TV n M P) (h : pm σ f = -f) (I : P → Fin n)
    (hI : I ∘ σ = I) : f I = 0 := by
  have e := congrFun h I
  rw [pm_apply, hI, Pi.neg_apply, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at e
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero
end UpperTheory.V.Z.GSp4Splitting.Low
