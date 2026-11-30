-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirJac.equiv_of_common_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:17:40.011316+00:00
-- url     : https://prove2.me/submissions/fc77dbbd-e491-4450-9f99-714decf8e355

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
variable {M V X Y : Type} [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.BZMirJac
theorem _root_.solution (ρ : Representation ℂ M X) (σ : Representation ℂ M Y) (T : M → V → V)
    (p : V →ₗ[ℂ] X) (q : V →ₗ[ℂ] Y) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : LinearMap.ker p = LinearMap.ker q) (hpT : ∀ m v, p (T m v) = ρ m (p v))
    (hqT : ∀ m v, q (T m v) = σ m (q v)) : Nonempty (ρ.Equiv σ) := by
  let e : X ≃ₗ[ℂ] Y := (p.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq))
  have he : ∀ v, e (p v) = q v := by
    intro v
    have h1 : (p.quotKerEquivOfSurjective hp).symm (p v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show q.quotKerEquivOfSurjective hq (Submodule.quotEquivOfEq _ _ hk
      ((p.quotKerEquivOfSurjective hp).symm (p v))) = q v
    rw [h1]
    rfl
  refine ⟨Representation.Equiv.mk e fun m => LinearMap.ext fun x => ?_⟩
  obtain ⟨v, rfl⟩ := hp x
  show e (ρ m (p v)) = σ m (e (p v))
  rw [← hpT, he, he, hqT]
end GlobalTheory.CompanionTheory.BZMirJac
