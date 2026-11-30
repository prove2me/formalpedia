-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilObj.obj_tate_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:52.806927+00:00
-- url     : https://prove2.me/submissions/f5837f6b-9df3-4f7d-8f4a-f12445f6b936

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_spMap_comp_of
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_b2.hex_17.Thm_P2M_GlobalTheory_weilIs_grpPullback_of_comm__fc3df3d8c17a
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_25.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullCubical_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (B : Type) [CommRing B] (b : Base l B) (S X : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (t : SAB H X)
    (f : S ⟶ X) (_ : SABMap o.t t f) (Ω : Type) [Field Ω] (ξ₀ : Sp Ω ⟶ S) (k : Type) [Field k] [IsAlgClosed k]
    (i : Ω →+* k) (n : ℕ), 0 < n → ∃ (ζk : kˣ) (ev : D.La → (Over.mk (spMap i ≫ ξ₀ ≫ f) ⟶ t.G)),
      IsPrimitiveRoot ζk n ∧ (∀ a c, ev (a + c) = ev a * ev c) ∧ (∀ a, ev a = 1 ↔ ∃ c, a = n • c) ∧
      (∀ x, x ^ n = 1 ↔ ∃ a, ev a = x) ∧
      ∀ a c, Out.WeilIs t.G t.PP.L n (ev a) (ev c) (unitOn (ζk ^ D.EF a c)) := by
  intro E _ _ _ H D l B _ b S X s o t f m Ω _ ξ₀ k _ _ i n hn
  suffices key : ∀ q : Sp k ⟶ X, q = (spMap i ≫ ξ₀) ≫ f → ∃ (ζk : kˣ) (ev : D.La → (Over.mk q ⟶ t.G)),
      IsPrimitiveRoot ζk n ∧ (∀ a c, ev (a + c) = ev a * ev c) ∧ (∀ a, ev a = 1 ↔ ∃ c, a = n • c) ∧
      (∀ x, x ^ n = 1 ↔ ∃ a, ev a = x) ∧
      ∀ a c, Out.WeilIs t.G t.PP.L n (ev a) (ev c) (unitOn (ζk ^ D.EF a c)) from
    key _ (Category.assoc _ _ _).symm
  intro q hq
  subst hq
  let β₀ : B →+* Ω := (Spec.preimage (ξ₀ ≫ s)).hom
  have h1 : spMap β₀ = ξ₀ ≫ s := by
    simp only [β₀, spMap, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hβ : (spMap i ≫ ξ₀) ≫ s = spMap (i.comp β₀) := by
    rw [Category.assoc, spMap_comp_of, h1]
  obtain ⟨-, I, -, -, -⟩ := o.geom k (spMap i ≫ ξ₀) (i.comp β₀) hβ
  obtain ⟨w, hw, -, -⟩ := (isPullCubical_iff m.cm t.cub o.t.cub).1 m.lin
  have hLB : LBIso o.t.PP.L (t.PP.L.pull m.cm.F) := ⟨w, (isGen_iff w).2 hw⟩
  have hp : IsGrpPullback o.t.G t.G f m.cm.F := m.cart
  let T : Over S := Over.mk (spMap i ≫ ξ₀)
  let P := pushHom hp T
  have hinj : Function.Injective P := fun x y hxy =>
    Over.OverMorphism.ext (hp.1.hom_ext (congrArg CommaMorphism.left hxy) (by rw [Over.w x, Over.w y]))
  have hsurj : Function.Surjective P := fun x₀ =>
    ⟨Over.homMk (hp.1.lift x₀.left T.hom (Over.w x₀)) (hp.1.lift_snd _ _ _),
      Over.OverMorphism.ext (hp.1.lift_fst _ _ _)⟩
  refine ⟨I.ζ n, fun a => P (I.ev n a), I.ζ_prim n hn, fun a c => by
      show P (I.ev n (a + c)) = P (I.ev n a) * P (I.ev n c)
      rw [I.add, map_mul],
    fun a => (map_eq_one_iff P hinj).trans (I.ker n hn a), fun x => ?_, fun a c => ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj x
    rw [← map_pow, map_eq_one_iff P hinj, I.onto n hn]
    exact exists_congr fun a => hinj.eq_iff.symm
  · have h : Out.WeilIs o.t.G o.t.PP.L n (I.ev n a) (I.ev n c) (unitOn (I.ζ n ^ D.EF a c)) := I.isom n hn a c
    exact (GlobalTheory.weilIs_grpPullback_of_comm' X S t.G o.t.G f m.cm.F t.PP.L o.t.PP.L t.PP.isLB o.t.PP.isLB hp hLB T n
      (I.ev n a) (I.ev n c) (P (I.ev n a)) (P (I.ev n c)) _ rfl rfl).1 h
end GlobalTheory.CompanionTheory.Ar.WeilObj
