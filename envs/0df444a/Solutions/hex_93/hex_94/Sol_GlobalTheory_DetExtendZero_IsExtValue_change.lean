-- Prove2me | solution 1 for GlobalTheory.DetExtendZero.IsExtValue.change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:13:59.851792+00:00
-- url     : https://prove2.me/submissions/92076778-1c31-4a7f-add8-997e72990bc7

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Theorems.hex_a2.hex_ab.Thm_GlobalTheory_DetExtendZero_dual_id
import Theorems.hex_aa.hex_85.Thm_GlobalTheory_DetExtendZero_comb_map
import Theorems.hex_cb.hex_1a.Thm_GlobalTheory_DetExtendZero_toGen_fst
import Theorems.hex_e8.hex_9a.Thm_GlobalTheory_DetExtendZero_exists_above
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_DetExtendZero_separate
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_b7.hex_4e.Thm_GlobalTheory_FramedBaseChange_dual_id
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_79.hex_92.Thm_GlobalTheory_LevelTheta_spMap_id
import Theorems.hex_12.hex_74.Thm_GlobalTheory_Models_Cpt_exists_above
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_SiegelFromSharp_spMap_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_ZH_PowSec_spMap_id
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_ZM_FamOf_spMap_id
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_ZM_GoodFibre_spMap_id
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.DetExtendZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {U : (Xo.XF c).Opens} {τ : E →+* ℂ}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
namespace GlobalTheory.DetExtendZero
namespace IsExtValue
theorem _root_.solution (hT : EigStable Y.t c) (hU : IsOpen (FramedFlatCoordinates.compactification Y U))
    {sig : FramedFlatCoordinates.Rule Y U τ} (hs : sig ∈ FramedFlatCoordinates.sections Y U τ) {φ : c.F →+* R} {x : Sp R ⟶ Y.X}
    {v v' : Fin Dw.p → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)} {w w' : Fin Dw.q → (FramedFlatCoordinates.epsAt x ⟶ Y.t.G)}
    {M : Matrix (Fin Dw.p) (Fin Dw.p) R} {N : Matrix (Fin Dw.q) (Fin Dw.q) R}
    (h : RamifiedPlacesSplitEigen.IsFrame Y τ φ x v w) (h' : RamifiedPlacesSplitEigen.IsFrame Y τ φ x v' w') (hM : ∀ i, RamifiedPlacesSplitEigen.IsCombAt (M i) v (v' i))
    (hN : ∀ i, RamifiedPlacesSplitEigen.IsCombAt (N i) w (w' i)) {r r' : R} (hr : IsExtValue sig φ x v w r)
    (hr' : IsExtValue sig φ x v' w' r') : r * N.det = r' * M.det := by
  refine separate hT hU h (fun R' _ g a ha => ?_) fun R' _ g hg => by
    rw [map_mul, map_mul, hr.2 _ g hg, hr'.2 _ g hg, zero_mul, zero_mul]
  obtain ⟨a', ha'⟩ := exists_above (U := U) hT g h' fun z => by
    have := a.x_mem ⟨z, rfl⟩
    rwa [ha.2.1, Scheme.Hom.comp_apply] at this
  have hx : a'.x ≫ pullback.fst _ _ = spMap g ≫ x := by
    rw [ha'.2.1, Category.assoc, Category.assoc, toGen_fst, Category.comp_id]
  have hc : FramedFlatCoordinates.IsChange a a' (RingHom.id _) (g.mapMatrix M) (g.mapMatrix N) := by
    refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
    · rw [ha'.2.1, ha.2.1, spMap_id, Category.id_comp]
    · have := comb_map g hx (v := fun k => (v k).left) (hM i) (ha'.2.2.1 i)
      convert this using 2 with k k
      · rfl
      · rw [dual_id, ha.2.2.1]; exact Category.id_comp _
    · have := comb_map g hx (v := fun k => (w k).left) (hN i) (ha'.2.2.2 i)
      convert this using 2 with k k
      · rfl
      · rw [dual_id, ha.2.2.2]; exact Category.id_comp _
  have := hs _ _ _ _ a a' _ _ _ hc
  rw [map_mul, map_mul, hr.1 _ g _ a ha, hr'.1 _ g _ a' ha', RingHom.map_det, RingHom.map_det]
  exact this.symm
end IsExtValue
end GlobalTheory.DetExtendZero
