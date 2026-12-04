-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.valConst_of_powEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:41.795409+00:00
-- url     : https://prove2.me/submissions/8c24f339-3461-45dd-a113-f8b55cad13f4

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_bc.hex_66.Thm_GlobalTheory_ValConstOfPowEq_isLocalRing_of_integers
import Theorems.hex_b4.hex_aa.Thm_GlobalTheory_ValConstOfPowEq_exists_chart_top
import Theorems.hex_67.hex_da.Thm_GlobalTheory_ValConstOfPowEq_chartGen_isGen
import Theorems.hex_ce.hex_19.Thm_GlobalTheory_ValConstOfPowEq_isCoord_chartGen
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_ValConstOfPowEq_val_of_isCoord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O)
    (hϖ : Irreducible ϖ) (Z : Scheme.{0}) (f : Z ⟶ Spec (.of O)) (D : LB Z), D.IsLB →
    ∀ sig : (D.pull (genericι f)).Gen, sig.IsGen →
    ∀ (M : ℕ) (n : ℤ) (gen : (lbPow D M).Gen), 1 ≤ M → gen.IsGen → PowEq f ϖ hϖ D sig M n gen →
    ValConst f ϖ D sig M n := by
  intro O _ _ _ ϖ hϖ Z f D hD sig hsig M n gen _ _ hpow
  intro R C Γ₀ _ _ _ _ v hv φ _ _ ybar hf y hy
  haveI := isLocalRing_of_integers hv
  obtain ⟨j₀, hj₀⟩ := exists_chart_top D hD ybar
  exact ⟨⟨chartGen D ybar j₀ hj₀, _, chartGen_isGen D hD ybar j₀ hj₀,
    isCoord_chartGen D sig hsig ybar y hy j₀ hj₀⟩,
    fun e c _ hc => val_of_isCoord hv ϖ hϖ D sig M n gen hpow φ ybar hf y hy j₀ hj₀ e c hc⟩
end GlobalTheory.ValConstOfPowEq
