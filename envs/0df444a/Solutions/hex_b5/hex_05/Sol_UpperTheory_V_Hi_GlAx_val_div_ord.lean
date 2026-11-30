-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.val_div_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:30.884947+00:00
-- url     : https://prove2.me/submissions/4cd7bab6-d83f-4ac4-8bfb-bcad49f3f823

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_97.hex_c2.Thm_UpperTheory_V_Hi_GlAx_unif_spec
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_SmGL_ord_eq_one
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution (x : kˣ) : valuation k ((x / unif k ^ ord k x : kˣ) : k) = 1 := by
  let o : kˣ →* Multiplicative ℤ := MonoidHom.mk' (fun x => .ofAdd (ord k x)) fun x y => by
    rw [ord_mul, ofAdd_add]
  have h1 : o (x / unif k ^ ord k x) = 1 := by
    rw [map_div, map_zpow, show o (unif k) = .ofAdd 1 from congrArg Multiplicative.ofAdd (ord_eq_one unif_spec),
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact div_self' _
  exact ord_eq_zero_iff.1 (ofAdd_eq_one.1 h1)
end UpperTheory.V.Hi.GlAx
