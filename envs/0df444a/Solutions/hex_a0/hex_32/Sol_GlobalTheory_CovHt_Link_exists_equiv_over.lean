-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.exists_equiv_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:49:13.066257+00:00
-- url     : https://prove2.me/submissions/b574e613-1006-4d12-9cde-3a46ee4d005a

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_b5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponents
import Theorems.hex_70.hex_d8.Thm_Formalism_L2_Host_Frame_label
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_46.Thm_GlobalTheory_DatUniq_exists_equiv
import Theorems.hex_ef.hex_29.Thm_GlobalTheory_Ex_AbPartIso_exists_equiv
import Theorems.hex_27.hex_de.Thm_GlobalTheory_FamAlg_exists_equiv
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_KeyFam_SamePeriod_exists_equiv
import Theorems.hex_21.hex_81.Thm_GlobalTheory_MatchRigid_exists_equiv
import Theorems.hex_cc.hex_d3.Thm_GlobalTheory_OneBasis_Bridge_exists_equiv
import Theorems.hex_d3.hex_8e.Thm_GlobalTheory_OrbitScalar_exists_mem_dom
import Theorems.hex_e1.hex_8e.Thm_GlobalTheory_PerGam_exists_equiv
import Theorems.hex_0b.hex_4d.Thm_GlobalTheory_PowSections_exists_equiv
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_RigidGeneric_exists_equiv
import Theorems.hex_30.hex_70.Thm_GlobalTheory_SS_ModelPoints_exists_equiv
import Theorems.hex_dc.hex_6d.Thm_GlobalTheory_SW_UnAct_exists_mem_dom
import Theorems.hex_23.hex_43.Thm_GlobalTheory_SecMove_exists_equiv
import Theorems.hex_d1.hex_01.Thm_GlobalTheory_SectionAut_exists_equiv
import Theorems.hex_80.hex_b0.Thm_GlobalTheory_ShFam_PtComp_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag), ∃ q : s.Comp ≃ Comp s.Xo κ.c, ∀ k, Over Φ k (q k) := by
  intro D A N j S κ s Φ
  obtain ⟨q, hq⟩ := GlobalTheory.ShFam.PtComp.exists_equiv s
  refine ⟨q, fun k => ?_⟩
  letI := (constF κ.e (Φ.C k).Y).toAlgebra
  intro t
  have hx : (GlobalTheory.AllWt.ptF (Φ.C k).y0 ≫ s.T.Z.jQ) t = (Φ.C k).π (genericPt (Φ.C k).Y t) := by
    rw [(Φ.C k).y0_x]; rfl
  have hon : OnComp s k ((Φ.C k).π (genericPt (Φ.C k).Y t)) := by
    obtain ⟨z, hz⟩ : ((s.U κ.σ₀).X k).dom.Nonempty := GlobalTheory.OrbitScalar.exists_mem_dom _
    refine ⟨⟨z, hz⟩, fun pt => ?_⟩
    exact (isPreconnected_range (Φ.C k).π.continuous).subset_connectedComponent ⟨_, rfl⟩
      (Φ.label k ⟨z, hz⟩ pt)
  have e := (hq k _).1 hon
  show GlobalTheory.AllWt.ptF (Φ.C k).y0 t ∈ ((q k : _) : Set _)
  rw [e]
  rw [Set.mem_preimage]
  have : s.T.Z.jQ (GlobalTheory.AllWt.ptF (Φ.C k).y0 t) = (GlobalTheory.AllWt.ptF (Φ.C k).y0 ≫ s.T.Z.jQ) t := rfl
  rw [this, hx]
  exact mem_connectedComponent
end GlobalTheory.CovHt.Link
