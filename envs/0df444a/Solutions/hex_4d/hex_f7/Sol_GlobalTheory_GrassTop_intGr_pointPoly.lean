-- Prove2me | solution 1 for GlobalTheory.GrassTop.intGr_pointPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:47.385503+00:00
-- url     : https://prove2.me/submissions/e1204ab6-26b6-41d2-a8a5-334c7a299743

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsPointPoly
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_68.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqFlagDegreeWeight
import Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralPointClassEqOne
import Theorems.hex_0b.hex_d6.Thm_GlobalTheory_GoodMetric_antisymm_chernRoots_mul_fibrePoint
import Theorems.hex_99.hex_a6.Thm_GlobalTheory_GrassTop_degFl_rho_antisymm
import Theorems.hex_99.hex_35.Thm_GlobalTheory_GrassTop_prod_factorial_mult
import Theorems.hex_fa.hex_e3.Thm_GlobalTheory_GrassTop_rho_eq_flagMap
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_SchubertPoint_schubGam_pointPoly
import Theorems.hex_f2.hex_40.Thm_GlobalTheory_Schubert_schubGam_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop
namespace GlobalTheory.GrassTop
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H),
    intGr H Dw (pointPoly H Dw) = 1 := by
  intro E _ _ _ H Dw
  unfold intGr
  rw [← GlobalTheory.GoodMetric.antisymm_chernRoots_mul_fibrePoint, degFl_rho_antisymm, prod_factorial_mult,
    rho_eq_flagMap, ← GlobalTheory.Schubert.schubGam_apply, GlobalTheory.SchubertPoint.schubGam_pointPoly, mul_one]
  have hne : ((Dw.p.factorial * Dw.q.factorial : ℝ) ^ Fintype.card (GlobalTheory.AllWt.Psi H)) ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)
  exact div_self hne
end GlobalTheory.GrassTop
