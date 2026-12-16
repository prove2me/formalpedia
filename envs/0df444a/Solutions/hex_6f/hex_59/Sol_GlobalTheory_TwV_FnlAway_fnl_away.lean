-- Prove2me | solution 1 for GlobalTheory.TwV.FnlAway.fnl_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:15.761141+00:00
-- url     : https://prove2.me/submissions/366eb00d-5a67-4d0e-92d7-3815c8ada7ec

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledLatticeVectorMemDualBaseLatticeCompletionStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeAtBadPlaces
import Theorems.hex_be.hex_a0.Thm_GlobalTheory_TwV_FnlAway_exists_place
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_TwV_FnlAway_prV_pullV_congr
import Theorems.hex_e5.hex_ab.Thm_GlobalTheory_TwV_FnlAway_mem_latS_of_latCo
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Mass_Genus_exists_place
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_Mem_GJModel_exists_place
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_NormSum_RepAt_exists_place
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.FnlAway
open scoped TensorProduct
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
namespace GlobalTheory.TwV.FnlAway
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ (j : ℕ) (hj : j ≤ D.R.m) (β : (St j hj).Ch) (x x₁ : UA D j hj)
  (p p₁ : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) j), IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
  (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1) →
  ∀ (P : t.Pr.vT (t.word u)) (w : Sp t.X.E (D.R.N j)), w ∈ p.deco.1.at P.1 → w ∈ p₁.deco.1.at P.1 → p₁.deco.1.f P w = p.deco.1.f P w) := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a hPin H j hj β x x₁ p p₁ hp hp₁ hag P w hw hw₁
  obtain ⟨v, hTv, hov, hvU⟩ := exists_place H j hj P
  have hxv := hag v hvU
  obtain ⟨s, hs, hsw⟩ := (mem_locP _ _ _).1 hw
  obtain ⟨s', hs', hsw'⟩ := (mem_locP _ _ _).1 hw₁
  have h1 : (s' * s) • w ∈ p.deco.1.N := by rw [mul_smul]; exact Submodule.smul_mem _ _ hsw
  have h2 : (s' * s) • w ∈ p₁.deco.1.N := by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hsw'
  have hmem : ∀ (y : UA D j hj) (q : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) j), IsPtAd A a j hj β y q →
      ∀ w' ∈ q.deco.1.N, (fun l => prV (E := D.host.E) v (pullV (F := D.host.F) (ratA D.host.F (A.crd j hj) * y.1)
        (fun b => t.seam.iE (w' b)) l)) ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
        (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D j hj) ((St j hj).K β).lev.Lb)) := by
    intro y q hq w' hw'
    have hy : (fun b => t.seam.iE (w' b)) ∈ latCo D.sp (gramN D j hj) (A.crd j hj) a y.1 ((St j hj).K β).lev.Lb := by
      rw [← hq.lat]
      exact Submodule.subset_span ⟨w', hw', rfl⟩
    exact mem_latS_of_latCo D.sp (gramN D j hj) (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D j hj) (A.crd j hj) a y.1 y.2
      _ ((St j hj).K β).lev.Lb_fin ((St j hj).K β).lev.Lb_span ((St j hj).K β).lev.Lb_int v _ hy
  let z : latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
      (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D j hj) ((St j hj).K β).lev.Lb)) :=
    ⟨_, hmem x p hp _ h1⟩
  have e1 := hp.fnl P v hTv hov _ h1 z rfl
  have e2 := hp₁.fnl P v hTv hov _ h2 z (by
    funext l
    exact (prV_pullV_congr v (A.crd j hj) x.1 x₁.1 hxv _ l).symm)
  have e3 : p₁.deco.1.f P ((s' * s) • w) = p.deco.1.f P ((s' * s) • w) := e2.trans e1.symm
  rw [p₁.deco.2.f_smul P _ w hw₁, p.deco.2.f_smul P _ w hw] at e3
  haveI hP := P.1.isPrime
  have hu : Ideal.Quotient.mk P.1.asIdeal (s' * s) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun hm => (hP.mem_or_mem hm).elim hs' hs
  exact mul_left_cancel₀ hu e3
end GlobalTheory.TwV.FnlAway
