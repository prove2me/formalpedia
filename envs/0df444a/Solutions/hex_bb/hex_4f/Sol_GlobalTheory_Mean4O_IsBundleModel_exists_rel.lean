-- Prove2me | solution 1 for GlobalTheory.Mean4O.IsBundleModel.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:11.511024+00:00
-- url     : https://prove2.me/submissions/69cb5a59-3862-4393-8d1b-0c69c07303c7

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_Mean4O_GeomPt_push_surjective
import Theorems.hex_a7.hex_39.Thm_GlobalTheory_Mean4O_GeomPt_isAlgPt
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_Mean4O_exists_geomPt
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_Mean4O_isProper_of_comp
import Theorems.hex_fb.hex_c8.Thm_GlobalTheory_Mean4O_dense_preimage_push
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}
namespace GlobalTheory.Mean4O
namespace IsBundleModel
theorem _root_.solution {A : SlopeTestRemainingChoices Y} {c : Y.Comp} {m : ArMod (dimY Y)} {b : Y.Pt → m.X} {L : Y.ALB} {sp nf : Prop}
    (h : IsCompModel A c m b) (hb : IsBundleModel A c m b L sp nf) :
    ∃ (m' : ArMod (dimY Y)) (H : HermLB m'.p), (sp ↔ H.SemiPos (dimY Y)) ∧ (nf ↔ NefFib H) ∧ IsRelModel A c L m' H := by
  obtain ⟨⟨ι, -⟩, hr, hZ⟩ := h
  obtain ⟨X', _, q, π, hπ, H, n, d, hq, _, hd, hd0, hn, h₁, h₂, h₃, h₄, h₅⟩ := hb
  have := isProper_of_comp m.av hq π hπ
  refine ⟨⟨m.k, X', q, hq⟩, H, h₃, h₄, n, (Module.finrank ℤ m.k : ℝ) * d,
    fun x y => IsAlgPt x ∧ Y.compPt y = c ∧ π x = b y, hn,
    mul_pos (Nat.cast_pos.2 m.finrank_pos) (Nat.cast_pos.2 hd0), h₁, h₂, fun x hx => ?_, fun y hy => ?_, ?_,
    fun Z hz => ?_⟩
  · obtain ⟨w, hw⟩ := exists_geomPt hq ι hx
    obtain ⟨y, hy, e⟩ := hr.ge ((w.push π hπ).isAlgPt m.av)
    exact ⟨y, hx, hy, hw ▸ e.symm⟩
  · obtain ⟨w, hw⟩ := exists_geomPt m.av ι (hr.le ⟨y, hy, rfl⟩)
    obtain ⟨w', rfl⟩ := GeomPt.push_surjective π hπ w
    exact ⟨_, w'.isAlgPt hq, hy, hw⟩
  · rintro x y ⟨hx, hy, e⟩
    exact ⟨hx, hy, h₅ y hy x hx e⟩
  · obtain ⟨hs, hd'⟩ := (hZ Z).1 hz
    have h0 : Dense (GeomPt.base '' {w : GeomPt m.p ι | w.base ∈ b '' Z}) := hd'.mono (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := exists_geomPt m.av ι (hr.le ⟨y, hs hy, rfl⟩)
      exact ⟨w, ⟨y, hy, hw.symm⟩, hw⟩)
    refine (dense_preimage_push m.av hq π hπ (hd ▸ hd0) h0).mono ?_
    rintro _ ⟨w, ⟨y, hy, e⟩, rfl⟩
    exact ⟨y, hy, w.isAlgPt hq, hs hy, e.symm⟩
end IsBundleModel
end GlobalTheory.Mean4O
