-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.liftCmp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:48:56.985454+00:00
-- url     : https://prove2.me/submissions/ae21dec0-50e8-40bf-a57a-d6b3b2878fc9

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_17.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_QuotMk
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_52.hex_fc.Thm_UpperTheory_V_KernelIndexFullLattice_quotMk_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.LiftCmp := by
  intro E _ _ _ a μ _ μ₁ _ hp v Φ hΦ
  have h1 := Lp.coeFn_compMeasurePreserving (toLp μ₁ v) hp
  have h2 := hp.quasiMeasurePreserving.ae hΦ
  have h3 : ∀ᵐ q ∂(quotMeasure (latticeGL E a) μ),
      (UpperTheory.V.KernelIndexFullLattice.cmp hp v : Quot (latticeGL E a) → ℂ) q = Φ (UpperTheory.V.KernelIndexFullLattice.quotMap E a q) := by
    filter_upwards [h1, h2] with q hq1 hq2
    exact hq1.trans hq2
  filter_upwards [ae_quotMeasure_iff.1 h3] with g hg
  rw [← UpperTheory.V.KernelIndexFullLattice.quotMk_holds E a g]
  exact hg
end UpperTheory.V.KernelIndexFullLattice
