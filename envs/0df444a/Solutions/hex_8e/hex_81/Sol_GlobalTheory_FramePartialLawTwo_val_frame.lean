-- Prove2me | solution 1 for GlobalTheory.FramePartialLawTwo.val_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:42:24.617008+00:00
-- url     : https://prove2.me/submissions/ef11a7c1-4665-41c3-b25f-ac35d3027f28

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Theorems.hex_6a.hex_56.Thm_GlobalTheory_FramePartialLawTwo_val_of_pmaps
import Theorems.hex_8a.hex_12.Thm_GlobalTheory_FramePartialLawTwo_pmaps_flat
import Theorems.hex_a8.hex_62.Thm_GlobalTheory_FramePartialLawTwo_prod_sq
import Theorems.hex_97.hex_05.Thm_GlobalTheory_FramePartialLawTwo_subst_jpt
import Theorems.hex_3c.hex_58.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_subst_jpt
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {t' : SAB H (Sp S)} {mp : SABMap t' t x0}
  {w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)}
variable {d : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {x' : ∀ m, jOG (𝟙 (Sp S)) d m 1 ⟶ t'.G}
namespace GlobalTheory.FramePartialLawTwo
theorem _root_.solution {e : ∀ m, FrTyG t x0 d x m} {e' : ∀ m, FrTyG t' (𝟙 (Sp S)) d x' m} {m : ℕ}
    {c₁ : LB.Gen (LB.LinComb t.PP.L (fun J => cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2),
      jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)] J ≫ mp.φ) (cε 2))}
    (h₁ : LB.Gen.Corr t.PP.L _ _ _ _ c₁ (e m))
    (h₂ : LB.Gen.Maps (LB.linCombIso w (cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2),
      jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)]) (cε 2)) (e' m) (flatGen t.PP.L mp.φ _ _ c₁))
    {n : ℕ} (φ : Fin 2 → Fin d → MvPolynomial (Fin n × Fin d) S) (a b : jOG (𝟙 (Sp S)) d m n ⟶ t'.G)
    (ha : homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 1 × Fin d => φ 0 p.2) ≫ x' m = a)
    (hb : homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 1 × Fin d => φ 1 p.2) ≫ x' m = b)
    {y : Sp (Jet S (Fin n × Fin d) m)} {J J'} (hJ : Good t.PP.L y J) (hJ' : Good t'.PP.L y J') :
    val (peG t x0 d x e m φ) (𝟙 (Sp (Jet S (Fin n × Fin d) m))) y J =
      (om w y J J' (a * b).left * (om w y J J' a.left)⁻¹ * (om w y J J' b.left)⁻¹ *
        om w y J J' (1 : jOG (𝟙 (Sp S)) d m n ⟶ t'.G).left) *
      val (peG t' (𝟙 (Sp S)) d x' e' m φ) (𝟙 (Sp (Jet S (Fin n × Fin d) m))) y J' := by
  have pm := pmaps_flat w _ _ _ _ h₂
  have e₀ := val_of_pmaps pm (fun _ => (Category.id_comp _).symm)
    (homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 2 × Fin d => φ p.1 p.2)).left hJ hJ'
  have p := prod_sq t' (homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 2 × Fin d => φ p.1 p.2))
    (jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2)) (jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)) (om w y J J')
  rw [subst_jpt, subst_jpt, ha, hb] at p
  refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) rfl (val_pull hJ' _ _ _).symm))
  refine (val_corr hJ h₁ _).symm.trans (Eq.trans (congrArg (fun r => val c₁ r y J)
    ((Category.id_comp _).trans (Category.comp_id _).symm)) (e₀.trans (congrArg₂ (· * ·) p ?_)))
  exact congrArg (fun r => val (L := t'.PP.L) (φ := cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2),
      jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)]) (ε := cε 2) (e' m) r y J') (Category.id_comp _).symm
end GlobalTheory.FramePartialLawTwo
