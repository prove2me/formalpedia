-- Prove2me | solution 1 for GlobalTheory.DegTop.boundedBy_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:13:36.731502+00:00
-- url     : https://prove2.me/submissions/cf55620c-6706-4d8d-a195-5915f10caad0

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteTypeStatement
import Definitions.hex_8c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBoundStatement
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Theorems.hex_e1.hex_80.Thm_GlobalTheory_DegTop_even_nsmul
import Theorems.hex_27.hex_15.Thm_GlobalTheory_DegTop_homN_pow_mul
import Theorems.hex_85.hex_19.Thm_GlobalTheory_DegTop_exists_homN_le
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_AllWt_homN_nonneg
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_AllWt_mem_cuspW
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree
open scoped ENNReal
open GlobalTheory GlobalTheory.DegTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.DegTop
theorem _root_.solution {Z : Comp Xo c} {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) {G G' : WTZ E} (hG : Even G.2)
    (hG' : Even G'.2) {a : ℕ} {θ : Rul Xo c} (hb : BoundedBy U x Z σ (a • (G - G')) θ G a) (k : ℕ) {f : Rul Xo c}
    (hf : f ∈ cuspOn U Z ((a * k) • G')) : BoundedBy U x Z σ ((a * k) • G) (θ ^ k * f) G (a * k) := by
  obtain ⟨n, w, C, hC⟩ := hb
  obtain ⟨B, hB⟩ := exists_homN_le x (U σ) ((mem_cuspW.1 hf.1).2 σ hσ)
  refine ⟨n, w, C ^ k * B ^ 2, fun z hz => ?_⟩
  have e : (a * k) • G = k • (a • (G - G')) + (a * k) • G' := by rw [← mul_nsmul, nsmul_sub, sub_add_cancel]
  rw [e, homN_pow_mul x (U σ) (even_nsmul (hG.sub hG') a) (even_nsmul hG' _) _ _ hz.1, mul_pow, ← pow_mul, mul_comm k 2,
    pow_mul, pow_mul, mul_right_comm, ← mul_pow]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (hC z hz) k
  exact mul_le_mul h1 (pow_le_pow_left₀ (homN_nonneg _ _ _ _ _) (hB z hz.1) 2) (sq_nonneg _)
    ((pow_nonneg (sq_nonneg _) k).trans h1)
end GlobalTheory.DegTop
