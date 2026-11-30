-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:35.715638+00:00
-- url     : https://prove2.me/submissions/3807581d-8fdb-440e-a3bf-878a83e0552d

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_1a.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_of_faces_5b827a2c5750
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {S : Type} [CommRing S]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (c : ∀ k, ι k) (k₀ : K) (b : ι k₀)
    (hb : b ≠ c k₀) {f : KH.CechC S ι M 0} (h0 : KH.cechD S ι M 0 f = 0) :
    KH.cellRes S M (chartCell c).1 (pairCell c k₀ b hb).1 (f (chartCell c)) =
      KH.cellRes S M (chartCell (Function.update c k₀ b)).1 (pairCell c k₀ b hb).1
        (f (chartCell (Function.update c k₀ b))) := by
  classical
  refine (res_eq_of_faces (pairCell c k₀ b hb) k₀ hb.symm (by simp [pairCell])
    (fun l hl => by simp only [pairCell]; rw [Function.update_of_ne hl, Finset.card_singleton])
    (chartCell (Function.update c k₀ b)) (chartCell c) ?_ ?_ h0).symm
  · funext l
    by_cases hl : l = k₀
    · subst hl
      simp only [chartCell, pairCell, Function.update_self]
      ext i
      simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro rfl; exact ⟨hb, Or.inr rfl⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
    · simp only [chartCell, pairCell, Function.update_of_ne hl]
  · funext l
    by_cases hl : l = k₀
    · subst hl
      simp only [chartCell, pairCell, Function.update_self]
      ext i
      simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro rfl; exact ⟨hb.symm, Or.inl rfl⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h2 h1
    · simp only [chartCell, pairCell, Function.update_of_ne hl]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
