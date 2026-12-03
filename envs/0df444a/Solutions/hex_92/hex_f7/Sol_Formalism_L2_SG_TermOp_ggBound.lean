-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.ggBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:16:41.548952+00:00
-- url     : https://prove2.me/submissions/02b68432-16d1-44a0-b9b6-8a7affdc7e4a

import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
namespace Formalism.L2.SG.TermOp
theorem _root_.solution (h : Formalism.L2.SG.GGMirabolic.TermsGGBound) (hψ : ∀ v, TR.psi0 v ≠ 1)
    (hq : ∀ v, 3 ≤ Fintype.card (TR.Fq v)) :
    (tOf F0 F0' TR cs cs' FdN FdN').GGBound
      (∏ v, (1 + 3 / (Fintype.card (TR.Fq v) : ℝ))) := by
  classical
  refine h TR.Pl TR.Fq D.R.k TR.psi0 hψ hq (Iof TR) (fun x j hx => ?_) (fun i j => j⁻¹ * i)
    (fun i j _ => ?_) _ _ _ _ (tOf F0 F0' TR cs cs' FdN FdN') (fun i j => ?_) rfl
  · rw [MulOpposite.smul_eq_mul_unop] at hx
    exact MulOpposite.unop_injective (mul_left_cancel (hx.trans (mul_one j).symm))
  · rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_inv_cancel_left]
  · rw [if_pos ⟨MulOpposite.op (j⁻¹ * i), by
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_inv_cancel_left]⟩]
    rfl
end Formalism.L2.SG.TermOp
