-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:46.624745+00:00
-- url     : https://prove2.me/submissions/99e610c4-a1dd-444e-af56-12b5c95e07c0

import Mathlib
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_27.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConjIntNum
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_bc.hex_ce.Def_GroundTheory_GlobalFields_ComplexMultiplication_ExistsRingEquivExtendOfIsTranscendenceBasis
import Definitions.hex_98.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [Algebra F Ω]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
theorem _root_.solution (y : (Σ k, ι k) → Ω) (s : F →+* ℂ) (z : (Σ k, ι k) → ℂ) :
    (∀ f ∈ pieceIdeal y s, eval z f = 0) ↔
      (∀ f ∈ mCoordIdeal y, eval z (MvPolynomial.map (Int.castRingHom ℂ) f) = 0) ∧ LiesOver y s z := by
  have key : ∀ I : Ideal (MvPolynomial (Σ k, ι k) ℂ), (∀ f ∈ I, eval z f = 0) ↔ I ≤ RingHom.ker (eval z) :=
    fun I => ⟨fun h f hf => RingHom.mem_ker.2 (h f hf), fun h f hf => RingHom.mem_ker.1 (h hf)⟩
  rw [key, pieceIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
  apply and_congr
  · exact ⟨fun h f hf => RingHom.mem_ker.1 (Ideal.mem_comap.1 (h hf)),
      fun h f hf => Ideal.mem_comap.2 (RingHom.mem_ker.2 (h f hf))⟩
  · constructor
    · intro h d g g' θ hg hg' hgg
      have := h ⟨d, g, g', θ, hg, hg', hgg, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, eval_C] at this
      exact sub_eq_zero.1 this
    · rintro h f ⟨d, g, g', θ, hg, hg', hgg, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, eval_C]
      exact sub_eq_zero.2 (h d g g' θ hg hg' hgg)
end GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
