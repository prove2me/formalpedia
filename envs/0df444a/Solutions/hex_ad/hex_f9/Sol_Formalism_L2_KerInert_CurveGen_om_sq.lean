-- Prove2me | solution 1 for Formalism.L2.KerInert.CurveGen.om_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:15.208927+00:00
-- url     : https://prove2.me/submissions/7d904371-440f-4024-b3e7-610ba79aa54b

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_17.hex_bd.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_basis_841a4868ec36
import Theorems.hex_ce.hex_9a.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_coeff_unique_91ff815ab897
import Theorems.hex_78.hex_02.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_om_coe_5fa917f41074


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.CurveGen
open PI.ClassNumImQ.ZetaNonvanishing₂.Loc (om om_coe basis coeff_unique)
variable {d : ℕ} {K : Type} [Field K] [NumberField K] {b : K}
namespace Formalism.L2.KerInert.CurveGen
theorem _root_.solution (hq : PI.ClassNumImQ.QuadData d K b) (m : ℤ) (hm : (d : ℤ) + 1 = 4 * m) :
    om hq * om hq = om hq - (m : 𝓞 K) := by
  have hb : b ^ 2 = -(d : K) := hq.2.2.2.1
  have hmK : (d : K) + 1 = 4 * (m : K) := by
    have h := congrArg (Int.cast : ℤ → K) hm
    push_cast at h
    exact h
  have ho' : algebraMap (𝓞 K) K (om hq) = (1 + b) / 2 := om_coe hq
  apply RingOfIntegers.ext
  have hc : ∀ y : 𝓞 K, (y : K) = algebraMap (𝓞 K) K y := fun _ => rfl
  rw [hc, hc, map_mul, map_sub, map_intCast, ho']
  linear_combination (1 / 4 : K) * hb - (1 / 4 : K) * hmK
end Formalism.L2.KerInert.CurveGen
