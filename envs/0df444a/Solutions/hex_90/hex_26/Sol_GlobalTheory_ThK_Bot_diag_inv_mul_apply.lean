-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.diag_inv_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:46:26.604289+00:00
-- url     : https://prove2.me/submissions/98b33c82-8452-47b8-a479-4614c3475d36

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}
namespace GlobalTheory.ThK.Bot
theorem _root_.solution {ϖ : Fv F v} (hϖ : ϖ ≠ 0) (e : Fin n → ℤ) {T : GL (Fin n) (Fv F v)}
    (hT : T.1 = Matrix.diagonal (fun i => ϖ ^ e i)) (M : Matrix (Fin n) (Fin d) (Fv F v)) (i : Fin n) (j : Fin d) :
    ((T⁻¹).1 * M) i j = ϖ ^ (-e i) * M i j := by
  have h : T.1 * ((T⁻¹).1 * M) = M := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have h' := congrFun (congrFun h i) j
  rw [hT, Matrix.diagonal_mul] at h'
  rw [← h', ← mul_assoc, ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_mul]
end GlobalTheory.ThK.Bot
