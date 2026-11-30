-- Prove2me | solution 1 for PI.VolStabSW.IdxHW.cr_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:12:50.206237+00:00
-- url     : https://prove2.me/submissions/7852eef2-242e-46a4-b90f-c8c1fee7bda7

import Mathlib
import Definitions.hex_f3.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxA
import Definitions.hex_c4.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  IsLocalRing
open PI.VolStabSW.IdxHW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (b : Module.Basis (Fin 2) F E) (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (a : ℕ)
namespace PI.VolStabSW.IdxHW
theorem _root_.solution (f : Fin 2 → Fv F v) (k : Fin 2) :
    cr b v ((Algebra.TensorProduct.basis (Fv F v) b).equivFun.symm f) k = f k := by
  have : cr b v ((Algebra.TensorProduct.basis (Fv F v) b).equivFun.symm f) k =
      (Algebra.TensorProduct.basis (Fv F v) b).equivFun
        ((Algebra.TensorProduct.basis (Fv F v) b).equivFun.symm f) k := by
    simp [cr, Module.Basis.equivFun_apply]
  rw [this, LinearEquiv.apply_symm_apply]
end PI.VolStabSW.IdxHW
