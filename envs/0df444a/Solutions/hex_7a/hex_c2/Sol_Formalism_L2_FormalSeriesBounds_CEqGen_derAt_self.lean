-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.derAt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:46:29.064858+00:00
-- url     : https://prove2.me/submissions/e19999fe-1661-4352-b66e-b913c42fafcb

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_16.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_expPt_col
import Theorems.hex_5f.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_expPt_self0
import Theorems.hex_a0.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_subst_E_hCol
import Theorems.hex_73.hex_48.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_hRow_self
import Theorems.hex_ae.hex_37.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_subst_sg_self
import Theorems.hex_e4.hex_41.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_derAt_rawU
import Theorems.hex_bd.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_u_integral
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_7f.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_dVar_eq
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution : DerAt V (Y.rawSelf p) := by
  intro g k
  have hES := MvPowerSeries.hasSubst_of_constantCoeff_zero (expPt_self0 Y p)
  have hcol := fun col : Fin 2 => derAt_rawU Y d (fun g c i => (Y.rawSelf p).u g c (col, i))
    (fun g c i => Y.rawSelf_u_integral p g c (col, i)) g k
  choose J hJI hJ using hcol
  refine ⟨∑ col, hCol col (J col), intS_sum _ fun col _ =>
    IntS.subst (fun _ => MvPowerSeries.constantCoeff_X _) (fun _ => intS_X _) (hJI col), ?_⟩
  have e1 : MvPowerSeries.subst (fun q : Fin 2 × (Fin 2 × Fin dd) => (Y.rawSelf p).expPt q.1 q.2)
      (∑ col, hCol col (J col)) =
      ∑ col, MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (colU Y p col).expPt q.1 q.2) (J col) := by
    rw [← MvPowerSeries.coe_substAlgHom hES, map_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [MvPowerSeries.coe_substAlgHom, subst_E_hCol]
  have e2 : MvPowerSeries.subst ((Y.rawSelf p).expPt g) ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) k)) =
      ∑ col, MvPowerSeries.subst ((colU Y p col).expPt g) ((colU Y p col).sg ((colU Y p col).u (1 - g) k)) := by
    rw [subst_sg_self Y p (fun x => expPt_self0 Y p (g, x))]
    refine Finset.sum_congr rfl fun col _ => ?_
    congr 1
    funext i
    exact expPt_col Y p g col i
  have e3 : dVar (⟨1 - g, k⟩ : WV fun _ : Fin 2 => I0) (Y.rawSelf p).hRow =
      ∑ col, dVar (⟨1 - g, k⟩ : WV fun _ : Fin 2 => I0) (colU Y p col).hRow := by
    rw [hRow_self, dVar_eq, map_sum]
    simp only [dVar_eq]
  rw [e3, e1, e2, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun col _ => hJ col
end Formalism.L2.FormalSeriesBounds.CEqGen
