-- Prove2me | solution 1 for GlobalTheory.ThetaSeriesLaw.exists_open_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:02:50.424173+00:00
-- url     : https://prove2.me/submissions/01797a82-fdcf-4547-a32a-8545be8455b5

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaSeriesLawAndLevel
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_ThetaSeriesLaw_bt_add_left
import Theorems.hex_1b.hex_45.Thm_GlobalTheory_ThetaSeriesLaw_bt_add_right
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_ThetaSeriesLaw_bt_zero_right
import Theorems.hex_74.hex_32.Thm_GlobalTheory_ThetaSeriesLaw_snd_bt
import Theorems.hex_12.hex_3e.Thm_GlobalTheory_ThetaSeriesLaw_bt_eq_pair
import Theorems.hex_3e.hex_46.Thm_GlobalTheory_ThetaSeriesLaw_exists_section
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_d9.hex_26.Thm_GlobalTheory_FinTranslate_ker_mem_nhds
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaSeriesLaw
open Filter Topology
open scoped TensorProduct
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D)
namespace GlobalTheory.ThetaSeriesLaw
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (Z : Set (Mx D T.rank ρ))
    {K : Set (Matrix (Fin T.rank) (Fin ρ) (Af D.host.F ⊗[D.host.F] D.host.E))} (hK : IsCompact K)
    (hZ : ∀ z ∈ Z, z.map (finPart D) ∈ K) :
    ∃ V : AddSubgroup (Mx D T.rank ρ), IsOpen (V : Set (Mx D T.rank ρ)) ∧
      ∀ b ∈ V, b.map (infPart D) = 0 → ∀ z ∈ Z, ψ (bt d T z b) = 1 := by
  haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  obtain ⟨s, hs, hsf⟩ := exists_section D
  have hadd : ∀ z a b, ψ (pairA D.host.F 0 (bt d T z (a + b)).2) =
      ψ (pairA D.host.F 0 (bt d T z a).2) * ψ (pairA D.host.F 0 (bt d T z b).2) := fun z a b => by
    rw [← AddChar.map_add_eq_mul, bt_add_right]
    congr 1
    exact Prod.ext (add_zero _).symm rfl
  have hzero : ∀ z, ψ (pairA D.host.F 0 (bt d T z 0).2) = 1 := fun z => by
    rw [bt_zero_right]; exact ψ.map_zero_eq_one
  let V : AddSubgroup (Mx D T.rank ρ) :=
    { carrier := {b | ∀ z ∈ Z, ψ (pairA D.host.F 0 (bt d T z b).2) = 1}
      zero_mem' := fun z _ => hzero z
      add_mem' := fun {a b} ha hb z hz => by rw [hadd, ha z hz, hb z hz, one_mul]
      neg_mem' := fun {a} ha z hz => by
        have := hadd z a (-a)
        rw [add_neg_cancel, hzero, ha z hz, one_mul] at this
        exact this.symm }
  refine ⟨V, V.isOpen_of_mem_nhds (g := 0) ?_, fun b hb h0 z hz => ?_⟩
  · have hK' : IsCompact ((fun k => k.map s) '' K) := hK.image (continuous_id.matrix_map hs)
    have hc : Continuous fun p : Mx D T.rank ρ × Mx D T.rank ρ => (bt d T p.2 p.1).2 :=
      continuous_snd.comp (GlobalTheory.OrientedHeis.continuous_symplOH (continuous_snd.matrix_mul continuous_const)
        (continuous_fst.matrix_mul continuous_const))
    have hev : ∀ᶠ b in 𝓝 (0 : Mx D T.rank ρ), ∀ z ∈ (fun k => k.map s) '' K,
        ψ (pairA D.host.F 0 (bt d T z b).2) = 1 := by
      refine hK'.eventually_forall_of_forall_eventually fun z _ => ?_
      exact hc.continuousAt.preimage_mem_nhds (x := (0, z)) (t := {a | ψ (pairA D.host.F 0 a) = 1})
        (by rw [bt_zero_right]; exact GlobalTheory.FinTranslate.ker_mem_nhds hψ.1 hψ.2.1)
    refine Filter.mem_of_superset hev fun b hb z hz => ?_
    have h1 := hb _ ⟨_, hZ z hz, rfl⟩
    have h2 : (z - (z.map (finPart D)).map s).map (finPart D) = 0 := by
      ext i j
      exact (RingHom.map_sub _ _ _).trans (sub_eq_zero.2 (hsf _).symm)
    have h3 : (bt d T z b).2 = (bt d T ((z.map (finPart D)).map s) b).2 := by
      have h4 := bt_add_left d T (z - (z.map (finPart D)).map s) ((z.map (finPart D)).map s) b
      rw [sub_add_cancel] at h4
      rw [h4]
      exact (congrArg (· + _) (snd_bt d T h2 b)).trans (zero_add _)
    rw [h3]; exact h1
  · rw [bt_eq_pair d T z h0]; exact hb z hz
end GlobalTheory.ThetaSeriesLaw
