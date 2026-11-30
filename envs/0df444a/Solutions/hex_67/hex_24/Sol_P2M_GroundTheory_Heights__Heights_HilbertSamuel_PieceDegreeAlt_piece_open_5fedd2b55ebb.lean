-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:12:39.365128+00:00
-- url     : https://prove2.me/submissions/1c19b0b2-c73e-46ba-8b50-2b2ce49a84ca

import Mathlib
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_27.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConjIntNum
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_bc.hex_ce.Def_GroundTheory_GlobalFields_ComplexMultiplication_ExistsRingEquivExtendOfIsTranscendenceBasis
import Definitions.hex_98.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceDegree
import Theorems.hex_63.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_43.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_liesOver_3b3bd6917398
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
theorem _root_.solution [NumberField F] {y : (Σ k, ι k) → Ω}
    (hex : ∀ z ∈ mcPts (mCoordIdeal y), ∃! s : F →+* ℂ, LiesOver y s z) (s : F →+* ℂ) :
    ∀ z ∈ mcPts (mCoordIdeal y), (∀ f ∈ pieceIdeal y s, eval z f = 0) →
      ∀ᶠ z' in 𝓝 z, z' ∈ mcPts (mCoordIdeal y) → ∀ f ∈ pieceIdeal y s, eval z' f = 0 := by
  intro z hz hzI
  have hzs : LiesOver y s z := ((zero_pieceIdeal_iff y s z).1 hzI).2
  let U : Set ((Σ k, ι k) → ℂ) := ⋃ s' ∈ ({s}ᶜ : Set (F →+* ℂ)), {z | LiesOver y s' z}
  have hU : IsClosed U :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun s' _ => EmbeddingWeight.isClosed_liesOver y s'
  have hzU : z ∉ U := by
    simp only [U, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_exists]
    intro s' hs' h'
    exact hs' ((hex z hz).unique h' hzs)
  filter_upwards [hU.isOpen_compl.mem_nhds hzU] with z' hz' hz'P
  obtain ⟨s', hs', -⟩ := hex z' hz'P
  have hss : s' = s := by
    by_contra hne
    exact hz' (Set.mem_biUnion (x := s') hne hs')
  subst hss
  exact (zero_pieceIdeal_iff y s' z').2 ⟨hz'P.2, hs'⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
