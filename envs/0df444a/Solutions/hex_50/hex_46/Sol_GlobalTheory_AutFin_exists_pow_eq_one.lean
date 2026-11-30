-- Prove2me | solution 1 for GlobalTheory.AutFin.exists_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:33.358046+00:00
-- url     : https://prove2.me/submissions/b0a999ee-dc61-4b99-8dd2-fcd0ed508f6b

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMul
import Theorems.hex_01.hex_22.Thm_GlobalTheory_AutFin_ext_of_schDom
import Theorems.hex_50.hex_a2.Thm_GlobalTheory_AutFin_schDom_spec_map
import Theorems.hex_56.hex_63.Thm_GlobalTheory_AutFin_exists_pow_eq_one_field
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_LocalFibre_connectedSpace_sp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_6e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabMap_iso
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFin
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.AutFin
theorem _root_.solution (hmul : Out.MulNSt) (hS : Out.SerreSt) {X : Scheme.{0}} {t : SAB H X} (hp : IsProper t.G.hom)
    (hA : Out.RelAmple t.G t.PP.L) (hK : Out.KTriv t.G t.PP.L) {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    {x : Sp S ⟶ X} {t' : SAB H (Sp S)} (m m' : SABMap t' t x) (θ : Aut t'.G) (hθ : θ.hom.left ≫ m.φ = m'.φ) :
    ∃ N : ℕ, 0 < N ∧ θ ^ N = 1 := by
  let F := AlgebraicClosure (FractionRing S)
  let io : S →+* F := (algebraMap (FractionRing S) _).comp (algebraMap S _)
  have hio : Function.Injective io := (algebraMap (FractionRing S) _).injective.comp (IsFractionRing.injective S _)
  have : CharZero F := (RingHom.charZero_iff hio).1 inferInstance
  obtain ⟨tF, ⟨n⟩⟩ : ∃ tF : SAB H (Sp F), Nonempty (SABMap tF t' (spMap io)) := by
    obtain ⟨_, _, _, _, _, n, -⟩ := sabPull Out.CubePf.cubePull (spMap io) t'
    exact ⟨_, ⟨n⟩⟩
  obtain ⟨k, hk⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m n
  obtain ⟨k', hk'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m' n
  obtain ⟨ψ, hψ, hφ, -, -, v, hv, -⟩ := sabMap_iso k' k rfl rfl
  have hcomm : ψ.hom.left ≫ n.φ = n.φ ≫ θ.hom.left := by
    apply m.cart.1.hom_ext
    · have e1 : k.φ = n.φ ≫ m.φ := hk
      have e2 : k'.φ = n.φ ≫ m'.φ := hk'
      show (ψ.hom.left ≫ n.φ) ≫ m.φ = (n.φ ≫ θ.hom.left) ≫ m.φ
      rw [Category.assoc, ← e1, hφ, e2, Category.assoc, hθ]
    · have e : n.φ ≫ t'.G.hom = tF.G.hom ≫ spMap io := n.cart.1.w
      rw [Category.assoc, Category.assoc, Over.w, e, Over.w_assoc]
  have := tF.semi.smooth
  have := tF.semi.geomConnected
  obtain ⟨w, g, -⟩ := k.lin
  obtain ⟨U, hU, hc, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
    (x := (spMap io ≫ x) (IsLocalRing.closedPoint F)) trivial
  have hy : ∀ y, (spMap io ≫ x) y ∈ U := fun y =>
    (congrArg (fun V => y ∈ V) (Scheme.preimage_eq_top_of_closedPoint_mem (spMap io ≫ x) hc)).mpr trivial
  have am := relAmple_pull k.cart.1 t.PP.isLB tF.PP.isLB ((isGen_iff w).1 g) U hU hy hA
  have kt := kTriv_pull k.cart t.PP.isLB tF.PP.isLB ((isGen_iff w).1 g) hK
  have := LocalFibre.connectedSpace_sp F
  have : ConnectedSpace tF.G.left := GeometricallyConnected.connectedSpace tF.G.hom tF.G.hom.isOpenMap
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected tF.G.hom (eSec tF.G (IsLocalRing.closedPoint F))
  obtain ⟨-, ws, gs', -⟩ := tF.sym
  let P : Out.PolAV (Sp F) :=
    { A := tF.G, g := d, smoothDim := hd, L := tF.PP.L, isLB := tF.PP.isLB, ample := am, ktriv := kt
      isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) k.cart.1 hp, ‹_›⟩
      rigid := ⟨tF.PP.rig, tF.PP.rigGen⟩
      sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }
  obtain ⟨N, hN, hψN⟩ := @exists_pow_eq_one_field hmul hS F _ _ _ P ψ hψ v ((isGen_iff v).1 hv)
  let ψ' : Aut tF.G := ψ
  have hψN' : ψ' ^ N = 1 := hψN
  have hit : ∀ a : ℕ, (ψ' ^ a).hom.left ≫ n.φ = n.φ ≫ (θ ^ a).hom.left := by
    intro a
    induction a with
    | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | succ a ih =>
      rw [pow_succ, pow_succ]
      show (ψ.hom.left ≫ (ψ' ^ a).hom.left) ≫ n.φ = n.φ ≫ θ.hom.left ≫ (θ ^ a).hom.left
      rw [Category.assoc, ih, ← Category.assoc, hcomm, Category.assoc]
  refine ⟨N, hN, Iso.ext (Over.OverMorphism.ext ?_)⟩
  have := t'.semi.smooth
  have : IsProper t'.G.hom := MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 hp
  have : IsSchemeTheoreticallyDominant (spMap io) := schDom_spec_map io hio
  have : IsSchemeTheoreticallyDominant n.φ := IsSchemeTheoreticallyDominant.of_isPullback n.cart.1.flip
  refine ext_of_schDom t'.G.hom ((Over.w _).trans (Over.w _).symm) n.φ ?_
  rw [← hit, hψN']
  exact (Category.id_comp _).trans (Category.comp_id _).symm
end GlobalTheory.AutFin
