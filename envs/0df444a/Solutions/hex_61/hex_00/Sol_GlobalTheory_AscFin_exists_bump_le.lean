-- Prove2me | solution 1 for GlobalTheory.AscFin.exists_bump_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:58:32.951725+00:00
-- url     : https://prove2.me/submissions/1dee1299-6205-453e-b8bc-aca19f1554d2

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AscFinInhab_RCh_eq_zero_iff
import Theorems.hex_dc.hex_31.Thm_GlobalTheory_AscFinInhab_FCh_eq_zero_iff
import Theorems.hex_32.hex_04.Thm_GlobalTheory_AscFinInhab_coordH_apply
import Theorems.hex_4c.hex_86.Thm_GlobalTheory_AscFinInhab_bump_core
import Theorems.hex_6e.hex_47.Thm_GlobalTheory_AscFinInhab_mxAt_true_iff
import Theorems.hex_6f.hex_71.Thm_GlobalTheory_AscFinInhab_coordH_symm_zero
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
open scoped Classical
open Topology Metric
variable {D : D7}
namespace GlobalTheory.AscFinInhab
namespace _root_.GlobalTheory.AscFin
theorem _root_.solution {m n : ℕ} (x : Mx D m n) (A : AddSubgroup (Mx D m n)) (hA : FinLat A) (U : Set (Mx D m n))
    (hU : U ∈ 𝓝 x) :
    ∃ b : Mx D m n → ℝ, IsBump (fun z => (b z : ℂ)) ∧ b x = 1 ∧ (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧
      (∀ z, b z ≠ 0 → ∃ r : Mx D m n, r.map (finPart D) = 0 ∧ x + r ∈ U ∧ z - (x + r) ∈ A) ∧
      (∀ a ∈ A, ∀ z, b (z + a) = b z) := by
  have hR : ∀ a ∈ A, RCh D m n a = 0 := fun a ha =>
    (RCh_eq_zero_iff a).2 ((mxAt_true_iff a).1 (hA.fin a ha))
  let A' : AddSubgroup (XF D m n) := A.map (FCh D m n)
  have hc : IsCompact (A' : Set (XF D m n)) := by
    rw [AddSubgroup.coe_map]
    exact hA.cpt.image (continuous_FCh m n)
  have ho : IsOpen (A' : Set (XF D m n)) := by
    refine AddSubgroup.isOpen_of_mem_nhds A' (g := 0) ?_
    obtain ⟨U0, hU0o, h0, hU0⟩ := hA.opn
    let ι0 : XF D m n → Mx D m n := fun q => (coordH D m n).symm (0, q)
    have hι : Continuous ι0 := (coordH D m n).symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hι0 : ι0 0 = 0 := coordH_symm_zero m n
    refine Filter.mem_of_superset ((hU0o.preimage hι).mem_nhds (by rw [Set.mem_preimage, hι0]; exact h0)) ?_
    intro q hq
    have e : coordH D m n (ι0 q) = (0, q) := (coordH D m n).apply_symm_apply _
    rw [coordH_apply] at e
    have hA0 : ι0 q ∈ A := hU0 _ hq ((mxAt_true_iff _).2 ((RCh_eq_zero_iff _).1 (congrArg Prod.fst e)))
    exact ⟨ι0 q, hA0, congrArg Prod.snd e⟩
  have hcont : Continuous fun p => (coordH D m n).symm (p, FCh D m n x) :=
    (coordH D m n).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hx : (coordH D m n).symm (RCh D m n x, FCh D m n x) = x := by
    rw [← coordH_apply]; exact (coordH D m n).symm_apply_apply x
  have hpre : (fun p => (coordH D m n).symm (p, FCh D m n x)) ⁻¹' U ∈ 𝓝 (RCh D m n x) :=
    hcont.continuousAt.preimage_mem_nhds (by rw [hx]; exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨b, hb, hbx, hb01, hsupp, hper⟩ := bump_core x A' ho hc hε
  refine ⟨b, hb, hbx, hb01, fun z hz => ?_, fun a ha z => hper a z (hR a ha) (AddSubgroup.mem_map_of_mem _ ha)⟩
  obtain ⟨h1, h2⟩ := hsupp z hz
  obtain ⟨a, ha, hae⟩ := AddSubgroup.mem_map.1 h2
  refine ⟨z - x - a, (FCh_eq_zero_iff _).1 ?_, ?_, by abel_nf; exact ha⟩
  · rw [map_sub, map_sub, hae, sub_self]
  · have e : x + (z - x - a) = (coordH D m n).symm (RCh D m n z, FCh D m n x) := by
      rw [Homeomorph.eq_symm_apply, coordH_apply, map_add, map_add, map_sub, map_sub, map_sub, map_sub, hR a ha, hae]
      congr 1 <;> abel
    rw [e]
    exact hball (by rw [mem_ball, dist_eq_norm]; exact h1)
end _root_.GlobalTheory.AscFin
end GlobalTheory.AscFinInhab
