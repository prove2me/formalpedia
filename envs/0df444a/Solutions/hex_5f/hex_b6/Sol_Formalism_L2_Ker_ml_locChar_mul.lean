-- Prove2me | solution 1 for Formalism.L2.Ker.ml_locChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:37.195467+00:00
-- url     : https://prove2.me/submissions/b2a24f19-e3c1-499b-8bfc-903e22ff4f3f

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_20.hex_1e.Thm_Formalism_L2_Ker_ml_ne_zero
import Theorems.hex_c5.hex_b0.Thm_Formalism_L2_Ker_ml_int_inv
import Theorems.hex_f2.hex_7d.Thm_Formalism_L2_Ker_isUnit_div_pow_valuation
import Theorems.hex_5a.hex_d3.Thm_P2M_Formalism_L2_Ker_valuation_mul__581a31df251e
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_39.hex_0c.Thm_Formalism_L2_Ker_intAt_of_isUnit
import Theorems.hex_69.hex_db.Thm_Formalism_L2_Ker_unitV_mul_unit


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
variable {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution (q : ℕ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (cq : K) (hcq : cq ≠ 0)
    (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    LocE.locChar q cq χ (a * b) = LocE.locChar q cq χ a * LocE.locChar q cq χ b := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  have hB := isUnit_div_pow_valuation q hq hu b hb
  unfold LocE.locChar
  rw [valuation_mul₂ q hq hu a b ha hb, zpow_add₀ hcq, zpow_add₀ hq0, mul_div_mul_comm,
    unitV_mul_unit χ (intAt_of_isUnit hB) (ml_int_inv hB) (ml_ne_zero hB)]
  ring
end Formalism.L2.Ker
