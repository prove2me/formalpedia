-- Prove2me | solution 1 for LateralTheory.E.LeafProjModelPfImm.leafQProjImm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:30.974139+00:00
-- url     : https://prove2.me/submissions/48013a03-d59b-4749-a36c-528fc8c96f9c

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
import Theorems.hex_71.hex_29.Thm_LateralTheory_E_LeafProjModelPfImm_exists_finset_adjoin_laurent_preimage
import Theorems.hex_dc.hex_eb.Thm_P2M_LateralTheory_E_LeafProjModelPfImm_isIso___of_eq_top_51e329368013
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_fb.hex_28.Thm_GlobalTheory_ProjSpace_surjective_appLE_chart_iff
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm
namespace LateralTheory.E.LeafProjModelPfImm
theorem _root_.solution : LateralTheory.E.LeafProjModelPf.LeafQProjImm := by
  intro k _ A _ _ _
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  let v : Fin (n + 1) → A := Fin.cons 1 (fun j => f (X j))
  have hv : Ideal.span (Set.range v) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
  have hU : pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0 = ⊤ := by
    rw [pt_preimage_chart]; ext1; simp [v, spOpen]; rfl
  refine ⟨n, pt (algebraMap k A) v hv, ?_, ?_, pt_str _ _ _⟩
  · have h1 : IsAffine (chart k n 0) := isAffineOpen_chart k n 0
    have hWa : IsAffineOpen (pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0) := by rw [hU]; exact isAffineOpen_top _
    have : IsAffine (pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0) := hWa
    have hs : Function.Surjective ((pt (algebraMap k A) v hv).app (chart k n 0)).hom := by
      rw [Scheme.Hom.app_eq_appLE, surjective_appLE_chart_iff]
      exact exists_finset_adjoin_laurent_preimage f hf v rfl (fun j => rfl) hv _ hU _
    have hc : IsClosedImmersion (pt (algebraMap k A) v hv ∣_ chart k n 0) := by
      rw [MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
        (Arrow.isoMk hWa.isoSpec (isAffineOpen_chart k n 0).isoSpec (Scheme.Opens.toSpecΓ_naturality _ _) :
          Arrow.mk (pt (algebraMap k A) v hv ∣_ chart k n 0) ≅
            Arrow.mk (Spec.map ((pt (algebraMap k A) v hv).app (chart k n 0))))]
      exact IsClosedImmersion.spec_of_surjective _ hs
    have h2 : IsImmersion ((pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0).ι ≫ pt (algebraMap k A) v hv) := by
      rw [← morphismRestrict_ι]; infer_instance
    have := isIso_ι_of_eq_top _ hU
    have e : pt (algebraMap k A) v hv = inv (pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0).ι ≫
        ((pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0).ι ≫ pt (algebraMap k A) v hv) := by simp
    rw [e]; infer_instance
  · infer_instance
end LateralTheory.E.LeafProjModelPfImm
