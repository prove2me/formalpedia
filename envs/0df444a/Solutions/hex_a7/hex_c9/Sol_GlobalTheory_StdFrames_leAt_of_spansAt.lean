-- Prove2me | solution 1 for GlobalTheory.StdFrames.leAt_of_spansAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:53:09.140943+00:00
-- url     : https://prove2.me/submissions/62d921c9-5852-4f69-8a21-4e05f2051fe5

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_57.hex_74.Thm_GlobalTheory_StdFrames_int_of_spans
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_StdFrames_isFrame_lat
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_e0.hex_86.Thm_GlobalTheory_StdFrames_cpt_of_isIdemAt
import Theorems.hex_2a.hex_f9.Thm_GlobalTheory_StdFrames_cpt_mem_of_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.StdFrames
theorem _root_.solution {V : HSp D} {β₀ M : GL (Fin V.rank) (Ef D)} (h₀ : crdLat V V.L0 = lat β₀) {Q : Pl D.host.E}
    (h : SpansAt Q V M.val) : LeAt Q M β₀ ∧ LeAt Q β₀ M := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e1, e0⟩ := cpt_of_isIdemAt he
  generalize toEAf D e = δ at h e1 e0
  have hδ : δ ∈ OA D := (mem_OA_iff _).2 fun P => by
    by_cases hP : P = Q
    · rw [hP, e1]; exact one_mem _
    · rw [e0 P hP]; exact zero_mem _
  have hfr : ∀ x : Fin V.rank → Ef D, (fun i => δ * x i) ∈ hatL (F := D.host.F) (crdLat V V.L0) ↔
      ∀ i, δ * ((β₀⁻¹).val *ᵥ x) i ∈ OA D := fun x => by
    rw [h₀, isFrame_lat β₀, show (fun i => δ * x i) = δ • x from rfl, mulVec_smul]
    rfl
  obtain ⟨h1, h2⟩ := int_of_spans (OA D) hδ β₀ M fun x => (hfr x).symm.trans (h x)
  exact ⟨fun i j => cpt_mem_of_mul e1 (h1 i j), fun i j => cpt_mem_of_mul e1 (h2 i j)⟩
end GlobalTheory.StdFrames
