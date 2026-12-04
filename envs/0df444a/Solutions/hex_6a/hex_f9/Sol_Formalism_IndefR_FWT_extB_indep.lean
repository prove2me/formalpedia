-- Prove2me | solution 1 for Formalism.IndefR.FWT.extB_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:38.740039+00:00
-- url     : https://prove2.me/submissions/7119d6d4-08d5-4c13-9410-c8c38907290c

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_99.hex_37.Thm_Formalism_IndefR_FWT_lc_ker
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
namespace Formalism.IndefR.FWT
theorem _root_.solution (σ : L →+* ℂ) {w : Fin n → H} (hw : LinearIndependent ℂ w) {m : ℕ} {x : Fin m → Fin n → L}
    (hx : LinearIndependent L x) : LinearIndependent ℂ fun k => extB σ w (x k) := by
  let _ : Algebra L ℂ := σ.toAlgebra
  have h1 : LinearIndependent ℂ fun k => algebraMap L ℂ ∘ x k := linearIndependent_algebraMap_comp_iff.2 hx
  exact h1.map' _ (lc_ker hw)
end Formalism.IndefR.FWT
