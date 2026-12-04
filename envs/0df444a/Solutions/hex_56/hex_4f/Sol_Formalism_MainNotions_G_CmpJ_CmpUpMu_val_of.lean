-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.CmpUpMu.val_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:30:25.933298+00:00
-- url     : https://prove2.me/submissions/20c9d4f2-83fb-43d7-a73e-7030510cea64

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_48.hex_6d.Thm_Formalism_MainNotions_G_CmpJ_val_gen
import Theorems.hex_af.hex_49.Thm_Formalism_MainNotions_G_CmpJ_span_image_le
import Theorems.hex_2e.hex_dd.Thm_Formalism_L2_G_Cmp_li_of_li
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
variable {c Tw u μ w h} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
namespace Formalism.MainNotions.G.CmpJ
namespace CmpUpMu
theorem _root_.solution (S : CmpUpMu c Tw u μ w h Lv) (j : ℕ) (hj : j ≤ D.R.m)
    (hint : Submodule.span (D.gat u w h).O (S.cmp j '' (((Tw.fm u μ).lat j).L : Set ((Tw.fm u μ).lat j).V)) = Lv.Int j)
    (hs : ValScalar c u w h) (hf : LocFree Tw u μ w j) (y : ((Tw.fm u μ).lat j).V) (s : ℝ)
    (hv : vGeLat (D.gat u w h) (Lv.Int j) (S.cmp j y) s) : WeilJacquetShalikaLaw.VGe D w ((Tw.fm u μ).lat j).L y s := by
  obtain ⟨ϖ, hϖ, hmem⟩ := hv
  obtain ⟨ι, b, hb⟩ := hf
  have hli : LinearIndependent (D.gat u w h).Kf fun i => S.cmp j (b i) :=
    li_of_li (S.cmp j) ((Tw.fm u μ).lat j).b (S.li j hj) b b.linearIndependent
  have hN : Lv.Int j ≤ Submodule.span (D.gat u w h).O (Set.range fun i => S.cmp j (b i)) := by
    rw [← hint]
    refine span_image_le (S.cmp j) (Formalism.BasicNotions.intW D.what₂.places w) (fun a ha => (c.embW_int u w h a).1 ha) b _ ?_
    intro x hx
    rw [← hb]
    exact Submodule.subset_span hx
  obtain ⟨a, z, hz, hy, ha⟩ := val_gen (S.cmp j) (Formalism.BasicNotions.intW D.what₂.places w) (D.what₂.places.val w)
    (fun _ => Iff.rfl) b hli (Lv.Int j) hN _ y hmem
  refine ⟨a, z, by rw [hb]; exact hz, hy, ?_⟩
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · exact Or.inr (hs a s ϖ ha0 hϖ (ha.resolve_left ha0))
end CmpUpMu
end Formalism.MainNotions.G.CmpJ
