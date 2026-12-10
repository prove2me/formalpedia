-- Prove2me | solution 1 for P2M_Formalism_L2_Ker_valuation_mul__581a31df251e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:18.471455+00:00
-- url     : https://prove2.me/submissions/fedd6c5b-3824-4c76-b18e-a2388a0f0363

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_c5.hex_46.Thm_Formalism_L2_Ker_ml_unit_mul
import Theorems.hex_f2.hex_7d.Thm_Formalism_L2_Ker_isUnit_div_pow_valuation
import Theorems.hex_f0.hex_99.Thm_Formalism_L2_Ker_valuation_eq_of_isUnit_div_pow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution (q : ℕ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    LocE.vP P q (a * b) = LocE.vP P q a + LocE.vP P q b := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  apply valuation_eq_of_isUnit_div_pow q hq hu
  have e : a * b / (q : E) ^ (LocE.vP P q a + LocE.vP P q b) = a / (q : E) ^ LocE.vP P q a * (b / (q : E) ^ LocE.vP P q b) := by
    rw [zpow_add₀ hq0, mul_div_mul_comm]
  rw [e]
  exact ml_unit_mul (isUnit_div_pow_valuation q hq hu a ha) (isUnit_div_pow_valuation q hq hu b hb)
end Formalism.L2.Ker
