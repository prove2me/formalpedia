-- Prove2me | solution 1 for GlobalTheory.AutFin.acts_of_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:39.769526+00:00
-- url     : https://prove2.me/submissions/c9e83c14-b61e-46fe-b2c5-2c5693a003d7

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
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_55.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_cancel
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
  {t' : SAB H (Sp S)}
namespace GlobalTheory.AutFin
theorem _root_.solution {A G B Y : Scheme.{0}} {L : LB A} {M : LB G} (hL : L.IsLB) (hM : M.IsLB) {p : A ⟶ Sp S}
    {e : Sp S ⟶ A} {rig : LB.Gen (L.pull e)} {e₀ : B ⟶ G} {rig₀ : LB.Gen (M.pull e₀)} {b b' : Sp S ⟶ B} (hb : b' = b)
    {φ φ' : A ⟶ G} {θ : A ⟶ A} (hθ : θ ≫ φ = φ') (he : e ≫ θ = e)
    {w : LB.Iso L (M.pull φ)} {w' : LB.Iso L (M.pull φ')} (hw : PGen w) (hw' : PGen w')
    (r₁ : PMaps w (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) rig rig₀ b)
    (r₂ : PMaps w' (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) rig rig₀ b')
    {σ σ' : LB.Sec L} {ζ : S} (hζ : ∀ i, σ'.f i = constFn p _ ζ * σ.f i) {g : A ⟶ Y} {V : M.ι → Y.Opens}
    {s : ∀ j, Γ(Y, V j)}
    (K : ∀ (Z : Scheme.{0}) (r : Z ⟶ A) (z : Z) (j : M.ι) (k : L.ι), φ (r z) ∈ M.U j → r z ∈ L.U k →
      gs (r ≫ g) z (V j) (s j) = (gw w r z j k).val * gs r z _ (σ.f k))
    (K' : ∀ (Z : Scheme.{0}) (r : Z ⟶ A) (z : Z) (j : M.ι) (k : L.ι), φ' (r z) ∈ M.U j → r z ∈ L.U k →
      gs (r ≫ θ ≫ g) z (V j) (s j) = (gw w' r z j k).val * gs r z _ (σ'.f k)) :
    Acts p e rig σ θ ζ := by
  subst hθ hb
  obtain ⟨v, T⟩ := exists_cancel hM w w' hw hw' hL hL
  refine ⟨v, T.pgen_cancel hM hw hw', T.pmaps_cancel hM (fun _ => he.trans (Category.id_comp _).symm) r₁
    (by rwa [Category.id_comp]), fun Z r z i k hi hk => ?_⟩
  obtain ⟨j, hj⟩ := exists_chart hM (φ (θ (r z)))
  have e1 := K Z (r ≫ θ) z j i hj hi
  have e2 := K' Z r z j k hj hk
  rw [← Category.assoc, e1, T Z r z j i k hj hi hk, hζ k, gs_mul _ z _ hk, gs_constFn _ _ _ z hk, Units.val_mul,
    _root_.mul_assoc] at e2
  exact (Units.mul_right_inj _).1 e2
end GlobalTheory.AutFin
