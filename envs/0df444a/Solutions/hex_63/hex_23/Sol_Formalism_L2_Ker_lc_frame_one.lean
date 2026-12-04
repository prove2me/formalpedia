-- Prove2me | solution 1 for Formalism.L2.Ker.lc_frame_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:25:58.579804+00:00
-- url     : https://prove2.me/submissions/ed5794cc-9df6-497b-a440-692c4003588c

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_73.hex_8e.Thm_Formalism_L2_Ker_lc_sqAct_mul
import Theorems.hex_ad.hex_e5.Thm_Formalism_L2_Ker_lc_sqAct_smul
import Theorems.hex_4e.hex_39.Thm_Formalism_L2_Ker_brOne_last
import Theorems.hex_c3.hex_6c.Thm_Formalism_L2_Ker_brOne_sqAct
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (hI : Br.Interlace hN l s) (hS : SameShift l s) (g : GL (Fin n) ℂ) (a : ℂˣ)
    (f : MvPolynomial (Fin N × Fin N) ℂ) :
    sqAct ℂ n s g (brOne ℂ hN l s f) = (((a ^ Formalism.MainNotions.PrimeDegreeVariant.degZ l s : ℂˣ) : ℂ))⁻¹ •
      brOne ℂ hN l s (sqAct ℂ N l (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ n N hN.symm g * Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ N a) f) := by
  rw [lc_sqAct_mul, brOne_sqAct hN l s hS, brOne_last hN l s hI, lc_sqAct_smul, inv_smul_smul₀ (Units.ne_zero _)]
end Formalism.L2.Ker
