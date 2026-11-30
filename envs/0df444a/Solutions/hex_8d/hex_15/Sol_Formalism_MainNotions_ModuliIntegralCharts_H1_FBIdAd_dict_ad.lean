-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd.dict_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:42.711036+00:00
-- url     : https://prove2.me/submissions/0b66b2fe-21b9-42a5-8ffb-14909787253c

import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_ec.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ChartSer
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Theorems.hex_6d.hex_5f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_PP_sq
import Theorems.hex_cf.hex_bd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_PP_gen
import Theorems.hex_02.hex_c5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_val_peG
import Theorems.hex_d2.hex_4b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_val_scale
import Theorems.hex_89.hex_91.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_gm_unit
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {S : Type} [CommRing S] {d n n' k : ℕ} (m : ℕ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0} {x0 : Sp S ⟶ X0}
  (x : ∀ m, jOG x0 d m 1 ⟶ t.G)
variable {m} {y : (jOG x0 d m n).left} {J : ((jOG x0 d m n).left ⟶ t.G.left) → t.PP.L.ι} (hJ : Good t.PP.L y J)
variable {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G} {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)}
  {uvec : κ → Fin d → S} {x} (hc : IsChartG t x0 d G.F A.act tg uvec x)
include hc
omit hc
variable {e : ∀ m, FrTyG t x0 d x m} {ph1 ph2 : PS S 3 d} {sy : PS S 2 d} {ad : 𝓞 E → PS S 2 d}
  (hf : IsFrameG t x0 d x G.F A.act ph1 ph2 sy ad e)
include hJ
include hf
omit hf
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
theorem _root_.solution (a : 𝓞 E) {K : Type} [Fintype K] {φ : K → ((t.G ⊗ t.G).left ⟶ t.G.left)} {ε : K → ℤ}
    (wL : LB.Gen (LB.LinComb t.PP.L φ ε)) (U : (Jet S (Fin 2 × Fin d) m)ˣ) (hU : (U : Jet S (Fin 2 × Fin d) m) = psJet m (ad a))
    (h : LB.Gen.Corr t.PP.L _ _ _ _ (LB.mulGen t.PP.L _ _ _ _
      (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))).left)
      (peG t x0 d x e m ![fun j => psIn d m ![0] (A.act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)]))
      (scaleGenG t _ _ (unitΓ U) (peG t x0 d x e m ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (A.act (H.bar a) j)])))
    (u v : Q S d n) : VV m y (E2 (ad a) u v) = (val₂ wL y J (PP m x u) (PP m x v) * ee x e y J (ac (AQ A a) u) v *
      (ee x e y J u (ac (AQ A (H.bar a)) v))⁻¹).val := by
  have hc := gm_unit (y := y) U ![u, v]
  have e₀ := val_peG x hJ e ![u, v] ![fun j => psIn d m ![0] (A.act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)] (ac (AQ A a) (gen 0)) (gen 1)
    (by rintro ⟨l, j⟩; fin_cases l; exacts [hA a 0 j, hX 1 j])
    (by rintro ⟨l, j⟩; fin_cases l; exacts [(cc_psIn d m _ _).trans (A.const _ j), MvPolynomial.constantCoeff_X _ _])
  have e₁ := val_peG x hJ e ![u, v] ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (A.act (H.bar a) j)] (gen 0) (ac (AQ A (H.bar a)) (gen 1))
    (by rintro ⟨l, j⟩; fin_cases l; exacts [hX 0 j, hA _ 1 j])
    (by rintro ⟨l, j⟩; fin_cases l; exacts [MvPolynomial.constantCoeff_X _ _, (cc_psIn d m _ _).trans (A.const _ j)])
  rw [sq_ac, sq_gen, sq_gen] at e₀ e₁
  have e₂ := val_ros wL (homAt x0 (jQ m ![u, v])) hJ (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))
  simp only [PP_gen, PP_sq, sq_gen] at e₂
  have k := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (by simpa only [PP_gen] using e₂) e₀)).symm.trans
    ((val_corr hJ h _).trans ((val_scale hJ _ _ _).trans (congrArg₂ (· * ·) rfl e₁)))
  exact (hc _ hU).symm.trans (congrArg Units.val (eq_mul_inv_of_mul_eq k.symm))
end Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
