-- Prove2me | solution 1 for GlobalTheory.JetsOne.one_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:20:07.391935+00:00
-- url     : https://prove2.me/submissions/8010e2f8-1e9c-466c-b0c4-bba344b4449c

import Mathlib
import Definitions.hex_55.hex_03.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsChain
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Theorems.hex_00.hex_9b.Thm_GlobalTheory_JetsOne_last_int
import Theorems.hex_20.hex_14.Thm_GlobalTheory_JetsOne_sum_last
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a1.hex_2e.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_sum_last
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_94.hex_34.Thm_GlobalTheory_FunObj_ClassFin_finite_finCl_and_gamOrd
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_FunObj_finite_finCl_and_gamOrd
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_07.hex_dc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsAdReps_pos
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_64.hex_9a.Thm_GlobalTheory_JetsOne_liftC_left
import Theorems.hex_b2.hex_b0.Thm_GlobalTheory_JetsOne_liftC_real
import Theorems.hex_2f.hex_2f.Thm_GlobalTheory_JetsOne_liftC_right
import Theorems.hex_21.hex_95.Thm_GlobalTheory_JetsOne_ptV_congr
import Theorems.hex_08.hex_75.Thm_GlobalTheory_JetsOne_sumV_eq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7}
variable {V V' : ℕ → HSp D} {Mo Mo' : ℕ → Type} [∀ n, AddCommGroup (Mo n)] [∀ n, Module ℂ (Mo n)]
  [∀ n, AddCommGroup (Mo' n)] [∀ n, Module ℂ (Mo' n)]
variable {comp : ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)} {v : GfC (V 0) → Mo 0}
  {comp' : ∀ n, GfC (V' n) → GfC (V' (n + 1)) → Mo' n →ₗ[ℂ] Mo' (n + 1)} {v' : GfC (V' 0) → Mo' 0}
  {ρ : ∀ n, GA D (V n) →* Module.End ℂ (Mo n)} {ker : ∀ n, GA D (V n) → GA D (V (n + 1)) → ℂ} {Λ : ∀ n, Module.Dual ℂ (Mo n)}
  {ρ' : ∀ n, GA D (V' n) →* Module.End ℂ (Mo' n)} {ker' : ∀ n, GA D (V' n) → GA D (V' (n + 1)) → ℂ}
  {Λ' : ∀ n, Module.Dual ℂ (Mo' n)} {N : ℕ} {s : GA D (V' N) →* GA D (V N)} {e : GfC (V' N) → GfC (V N)}
  {B : Mo N →ₗ[ℂ] Mo' N →ₗ[ℂ] ℂ}
  (hc : ∀ n < N, ArrowOK comp ρ ker Λ n) {F : GA D (V 0) → ℂ} (hF : IsFinReal (ρ 0) F (Λ 0) v)
  (hFa : ∀ γ ∈ GQ (V 0), ∀ g, F (γ * g) = F g)
  (hc' : ∀ n < N, ArrowOK comp' ρ' ker' Λ' n) {F' : GA D (V' 0) → ℂ} (hF' : IsFinReal (ρ' 0) F' (Λ' 0) v')
  (hFa' : ∀ γ ∈ GQ (V' 0), ∀ g, F' (γ * g) = F' g)
  (h : LastOK (ρ N) (Λ N) (ρ' N) (Λ' N) s e B)
include hc hF hFa hc' hF' hFa' h
namespace GlobalTheory.JetsOne
theorem _root_.solution (μ : ∀ n, Measure (GA D (V n))) (fd : ∀ n, Set (GA D (V n)))
    (K : ∀ n, Subgroup (GL (Fin (V n).rank) (Lev.EAf D)))
    (hK : ∀ n < N, IsOpenCompactLevel _ (K n) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K n ≤ K₀ ∧ IsMeasDef _ K₀ (μ n) (fd n)) ∧
      ∀ k ∈ Lev.levA _ (K n), FixAt ker F n k ∧ ∀ g h, ker n (g * k) h = ker n g h)
    (μ' : ∀ n, Measure (GA D (V' n))) (fd' : ∀ n, Set (GA D (V' n)))
    (K' : ∀ n, Subgroup (GL (Fin (V' n).rank) (Lev.EAf D)))
    (hK' : ∀ n < N, IsOpenCompactLevel _ (K' n) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K' n ≤ K₀ ∧ IsMeasDef _ K₀ (μ' n) (fd' n)) ∧
      ∀ k ∈ Lev.levA _ (K' n), FixAt ker' F' n k ∧ ∀ g h, ker' n (g * k) h = ker' n g h)
    (hN : IsOpenCompactLevel _ (K' N) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K' N ≤ K₀ ∧ IsMeasDef _ K₀ (μ' N) (fd' N)) ∧
      ∀ k ∈ Lev.levA _ (K' N), FixAt ker F N (s k) ∧ FixAt ker' F' N k) :
    ∫ g in fd' N, liftC μ fd ker F N (s g) * liftC μ' fd' ker' F' N g ∂μ' N =
      ∑ᶠ c : (∀ j : Fin N, FinCl (V j) (K j)) × (∀ i : Fin (N + 1), FinCl (V' i) (K' i)),
        ((∏ j : Fin N, wgt (V j) (μ j) (K j) (c.1 j)) * ∏ i : Fin (N + 1), wgt (V' i) (μ' i) (K' i) (c.2 i)) *
          pairP comp v comp' v' N B (ptX N e (fun j => Quotient.out (c.1 j)) (fun i => Quotient.out (c.2 i)))
            (ext (P := fun j => GfC (V' j)) (N + 1) fun i => Quotient.out (c.2 i)) := by
  obtain ⟨n1, ⟨K₀, n2, n3, n4⟩, n5⟩ := hN
  have fA : ∀ j < N, Finite (FinCl (V j) (K j)) := fun j hj =>
    (ClassFin.finite_finCl_and_gamOrd _ _ (hc j hj).2.1 (hK j hj).1).1
  have fA' : ∀ j < N + 1, Finite (FinCl (V' j) (K' j)) := fun j hj => by
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
    · exact (ClassFin.finite_finCl_and_gamOrd _ _ h.pos n1).1
    · exact (ClassFin.finite_finCl_and_gamOrd _ _ (hc' j hj).2.1 (hK' j hj).1).1
  rw [last_int h (liftC_real hc hF hFa μ fd K hK N le_rfl) (liftC_real hc' hF' hFa' μ' fd' K' hK' N le_rfl)
    (liftC_left hc hFa μ fd N le_rfl) (liftC_left hc' hFa' μ' fd' N le_rfl) n1 n2 n3 n4
    (fun k hk => ⟨liftC_right μ fd N _ (n5 k hk).1, liftC_right μ' fd' N _ (n5 k hk).2⟩)]
  refine (sum_last comp' v' (A := fun n => FinCl (V' n) (K' n)) (fun _ c => Quotient.out c) (fun n => wgt (V' n) (μ' n) (K' n)) N fA'
    (fun z => B (sumV (A := fun n => FinCl (V n) (K n)) (fun _ c => Quotient.out c) (fun n => wgt (V n) (μ n) (K n))
      comp v N (e z)))).trans ?_
  letI : ∀ j : Fin N, Fintype (FinCl (V j) (K j)) := fun j => @Fintype.ofFinite _ (fA j j.2)
  letI : ∀ j : Fin (N + 1), Fintype (FinCl (V' j) (K' j)) := fun j => @Fintype.ofFinite _ (fA' j j.2)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sumV_eq comp v _ _ N fA, finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : ptV comp v (ptX N e (fun j => Quotient.out (a j)) (fun i => Quotient.out (b i))) N =
      ptV comp v (ext N fun j => Quotient.out (a j)) N := ptV_congr comp v N fun j hj => Function.update_of_ne hj.ne _ _
  have e2 : ptX N e (fun j => Quotient.out (a j)) (fun i => Quotient.out (b i)) N =
      e (ext (P := fun j => GfC (V' j)) (N + 1) (fun i => Quotient.out (b i)) N) := Function.update_self ..
  rw [pairP, e1, e2, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.JetsOne
