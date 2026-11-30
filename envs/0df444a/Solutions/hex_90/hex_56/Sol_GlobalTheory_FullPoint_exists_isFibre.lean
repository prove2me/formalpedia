-- Prove2me | solution 1 for GlobalTheory.FullPoint.exists_isFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:37.900329+00:00
-- url     : https://prove2.me/submissions/0b66835d-9fca-4093-9510-ae8b6385cdd9

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsFieldExtension
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfSurjectiveAppTopOfSection
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_AmpleLocal_relAmple_of_locally
import Theorems.hex_48.hex_00.Thm_GlobalTheory_ObjPull_objPull_of_pol
import Theorems.hex_18.hex_cc.Thm_GlobalTheory_PolPull_pol_pull_of_relAmple_local
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a2.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_SAB_rosatiAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FullPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.FullPoint
theorem _root_.solution {l : Geo.Tor.Level H} {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
    (ob : Obj D l b s) {K : Type} [Field K] [IsAlgClosed K] (y : Sp K ⟶ S) :
    ∃ o : Full D K, IsFibre ob y o ∧
      ∀ f : B →+* K, y ≫ s = spMap f → o.ρ = f b.ρ ∧ (o.I.ζ l.A : K) = f b.ζ := by
  letI := H.starRing
  obtain ⟨o', ⟨m⟩⟩ := ObjPull.objPull_of_pol (PolPull.pol_pull_of_relAmple_local AmpleLocal.relAmple_of_locally)
    E H D l B B b b (RingHom.id B) S (Sp K) s (y ≫ s) y rfl rfl
    (by rw [show spMap (RingHom.id B) = 𝟙 _ from Spec.map_id _, Category.comp_id]) ob
  let β : B →+* K := (Spec.preimage (y ≫ s)).hom
  obtain ⟨hdet, I, hI, hA, hM⟩ := o'.geom K (𝟙 _) β ((Category.id_comp _).trans (Spec.map_preimage (y ≫ s)).symm)
  obtain ⟨w, hw, -⟩ := m.lin
  have u : (toUnit (Over.mk (𝟙 (Sp K)))).left = 𝟙 _ := ObjPull.toUnit_left' _
  refine ⟨{ P := Obj.toPolAV o', oa := ⟨o'.t.act.toRingAct, o'.t.rosatiAdj⟩, prim := o'.t.prim, ρ := β b.ρ
            ρ_sq := by rw [← map_pow, b.ρ_sq, map_neg, map_natCast]
            det := hdet, I := I, closed := ‹_› },
    ⟨m.cm.F, m.cart, ⟨w, hw⟩, m.act, fun v => ?_, fun v hv => ?_⟩, fun f hf => ?_⟩
  · refine Eq.trans (congrArg (fun q => q.left ≫ m.cm.F) (hA v)).symm ?_
    rw [Over.comp_left, u]
    exact (congrArg (· ≫ m.cm.F) (Category.id_comp _)).trans (m.etaA v)
  · refine Eq.trans (congrArg (fun q => q.left ≫ m.cm.F) (hM v hv)).symm ?_
    rw [Over.comp_left, u]
    exact (congrArg (· ≫ m.cm.F) (Category.id_comp _)).trans (m.eta v)
  · obtain rfl : β = f := spMap_inj ((Spec.map_preimage (y ≫ s)).trans hf)
    exact ⟨rfl, hI⟩
end GlobalTheory.FullPoint
