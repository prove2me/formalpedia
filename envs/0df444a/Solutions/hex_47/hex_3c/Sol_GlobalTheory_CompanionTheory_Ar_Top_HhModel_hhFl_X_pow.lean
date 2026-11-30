-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhFl_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:55:59.820521+00:00
-- url     : https://prove2.me/submissions/66b21f13-c848-4775-9629-16250eadf4b2

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
import Theorems.hex_2e.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_monomial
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
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhModel
theorem _root_.solution (II : IntersectionSystem) (p : Ψ × Fin N) :
    hhFl Ψ N II (X p ^ (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1)) = (-1) ^ (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) *
      II (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) (fun _ => xLine Ψ N p) := by
  rw [X_pow_eq_monomial, hhFl_monomial, hFlMono, if_pos (by simp; rfl)]
  simp only [Finsupp.degree_single, one_mul]
  congr 1
  show II (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1) _ = _
  congr 1
  funext k
  have hl : (Finsupp.toMultiset (Finsupp.single p (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1))).toList.length =
      GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1 := by simp
  unfold GroundTheory.Heights₂.Heights.LowerBoundFree.monoLines
  rw [dif_pos (by rw [hl]; exact k.2)]
  congr 1
  have hm := List.get_mem (Finsupp.toMultiset (Finsupp.single p (GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N + 1))).toList
    ⟨k, by rw [hl]; exact k.2⟩
  rw [Multiset.mem_toList, Finsupp.mem_toMultiset] at hm
  simpa using Finsupp.support_single_subset hm
end GlobalTheory.CompanionTheory.Ar.Top.HhModel
