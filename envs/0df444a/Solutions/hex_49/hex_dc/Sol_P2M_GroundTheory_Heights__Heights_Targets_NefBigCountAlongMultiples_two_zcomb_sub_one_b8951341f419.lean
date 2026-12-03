-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_two_zcomb_sub_one_b8951341f419
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:12:49.548339+00:00
-- url     : https://prove2.me/submissions/6a3cb5e5-7543-4029-8a48-5b8e1dd1636d

import Mathlib
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_a8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiplesAmple
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_ca.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefBigCountAlongMultiples
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefBigCountAlongMultiples
namespace GroundTheory.Heights₂.Heights.Targets.NefBigCountAlongMultiples
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (M : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)
    (q k : ℕ) (hkq : k < q) :
    ((2 : ℕ) • (HermLine.zcomb M (fsH ι) ((q : ℤ) - k * ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).a - fun _ => (1 : ℤ)) =
      ((2 * (q - k) : ℕ) : ℤ) • M.a + fun _ => ((1 : ℕ) : ℤ) := by
  funext j
  have hfs : (fsH ι).a j = 1 := rfl
  simp only [HermLine.zcomb, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfs]
  rw [Nat.cast_mul, Nat.cast_sub hkq.le]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.Targets.NefBigCountAlongMultiples
