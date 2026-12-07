-- Prove2me | solution 2 for GlobalTheory.ObjRigid.aut_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:51:27.098739+00:00
-- url     : https://prove2.me/submissions/cedc5ec8-0d43-42b6-a9b2-ff603a02ff2c

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Theorems.hex_ae.hex_44.Thm_GlobalTheory_ObjRigid_weil_eq_of_iso
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_ObjRigid_fix_torsion
import Theorems.hex_a5.hex_a7.Thm_GlobalTheory_GrpTangent_etale_id_pow
import Theorems.hex_91.hex_09.Thm_GlobalTheory_fix_torsion_of_fix_geometric_of_etale
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.ObjRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H}
namespace GlobalTheory.ObjRigid
theorem _root_.solution (hS : Out.SerreSt) {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Sp B} (o : Obj D l b s) {k : Type} [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) [IsDominant x]
    (θ : o.t.G ≅ o.t.G) [IsMonHom θ.hom] (hact : ∀ a, o.t.act.act a ≫ θ.hom = θ.hom ≫ o.t.act.act a)
    (hL : LBIso o.t.PP.L (o.t.PP.L.pull θ.hom.left)) (heta : ∀ a, o.eta a ≫ θ.hom = o.eta a) :
    θ.hom = 𝟙 _ := by
  obtain ⟨w, hw⟩ := hL
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have := o.t.semi.smooth
  have := o.t.semi.geomConnected
  have := o.proper
  have hsub : Subsingleton (Sp k) := inferInstance
  let p : Sp k := IsLocalRing.closedPoint k
  have : ConnectedSpace S := by
    have : Nonempty S := ⟨x p⟩
    have : PreconnectedSpace S := x.denseRange.preconnectedSpace x.continuous
    exact ⟨inferInstance⟩
  have : ConnectedSpace o.t.G.left := GeometricallyConnected.connectedSpace o.t.G.hom o.t.G.hom.isOpenMap
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected o.t.G.hom (eSec o.t.G (x p))
  obtain ⟨-, ws, gs', -⟩ := o.t.sym
  let P : Out.PolAV S :=
    { A := o.t.G, g := d, smoothDim := hd, L := o.t.PP.L, isLB := o.t.PP.isLB, ample := o.ample, ktriv := o.ktriv
      isAb := ⟨inferInstance, inferInstance, inferInstance, ‹_›⟩
      rigid := ⟨o.t.PP.rig, o.t.PP.rigGen⟩
      sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }
  obtain ⟨-, I, -, -, hI⟩ := o.geom k x (Spec.preimage (x ≫ s)).hom (Spec.map_preimage _).symm
  have hMu : IsUnit (l.M : Γ(S, ⊤)) := by
    simpa using (b.unit _ hM).map ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ s.appTop).hom
  have : Etale (Out.mulA o.t.G l.M).left := GrpTangent.etale_id_pow o.t.G hMu
  have : IsSeparated (Out.mulA o.t.G l.M).left := by
    have : IsSeparated ((Out.mulA o.t.G l.M).left ≫ o.t.G.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ o.t.G.hom
  refine hS S P l.M l.three_le θ ‹_› (fun _ => ⟨⊤, trivial, ?_⟩)
    (fix_torsion_of_fix_geometric_of_etale o.t.G l.M x θ.hom fun y hy => ?_)
  · obtain ⟨t, ht⟩ := gen_of_iso ((isGen_iff w).1 hw) (o.t.G.hom ⁻¹ᵁ ⊤).ι
    refine gen_chartPull (chartPullOut o.t.PP.L _ _ _ _ fun n => ?_) t ht
    fin_cases n
    exacts [rfl, (Category.comp_id _).symm]
  · refine fix_torsion l I (IsMonHom.monoidHom θ.hom (Over.mk x)) (fun a z => ?_) (fun z z' c c' h h' => ?_)
      (fun a ha => ?_) y hy
    · show (z ≫ _) ≫ θ.hom = (z ≫ θ.hom) ≫ _
      rw [Category.assoc, hact, Category.assoc]
    · have : Subsingleton (Over.mk x).left := hsub
      exact unitOn_injective (weil_eq_of_iso (T := Over.mk x) o.t.PP.isLB θ w hw _ z z' _ _ h h')
    · show _ ≫ θ.hom = _
      rw [← hI a ha, Category.assoc, heta]
end GlobalTheory.ObjRigid
