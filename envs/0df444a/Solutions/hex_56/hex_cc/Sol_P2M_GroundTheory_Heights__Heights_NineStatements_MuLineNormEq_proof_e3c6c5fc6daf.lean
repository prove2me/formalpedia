-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_proof_e3c6c5fc6daf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:46.54842+00:00
-- url     : https://prove2.me/submissions/de02f4b8-9736-4953-b07b-c60dfea30f08

import Mathlib
import Definitions.hex_4c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuLineNormEq
import Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Theorems.hex_5f.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_datum_norm_pos_cc052bcecdef
import Theorems.hex_f9.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_exists_datum_smul_6ca03dba0c5a
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_a8.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_eq_smul_orbitRep_d4893c86613a
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
namespace GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (hI : MuFrameNormIndep.Statement D H) :
    MuLineNormEq.Statement D H := by
  intro z hz d
  obtain ⟨s, hs, hzs⟩ := exists_eq_smul_orbitRep z
  set w := orbitRep z with hwdef
  have hzX : z ∈ mcPts (mCoordIdeal D.y) \ D.Bd := hz
  have hwP : w ∈ mcPts (mCoordIdeal D.y) := by
    have h := mcPts_smul D.arith.2.1.2.1 (fun k => (s k)⁻¹) (fun k => inv_ne_zero (hs k)) hzX.1
    convert h using 1
    funext p
    rw [hzs]
    simp [torusSmul, inv_mul_cancel_left₀ (hs p.1)]
  have hw : w ∈ D.Xo := ⟨hwP, fun hB => hzX.2 (by rw [hzs]; exact D.bd_torus w hB s hs)⟩
  obtain ⟨d', hdd'⟩ := exists_datum_smul D H hw hs hzs hz d
  have hpos := datum_norm_pos D H hw d'
  have hM : muMetric H w = d'.norm := by
    rw [muMetric, dif_pos ⟨d'⟩]
    exact hI w hw _ d'
  have hR := refNorm_pos H.aMu hwP.1
  have hRz : refNorm H.aMu z = (∏ k, ‖s k‖ ^ H.aMu k) * refNorm H.aMu w := by
    rw [hzs]
    exact refNorm_smul _ s w
  show refNorm H.aMu z * Real.exp (Real.log (muMetric H w / refNorm H.aMu w)) = d.norm
  rw [hM, Real.exp_log (div_pos hpos hR), hRz, hdd']
  field_simp
end GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
