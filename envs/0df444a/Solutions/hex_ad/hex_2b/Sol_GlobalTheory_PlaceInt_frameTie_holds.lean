-- Prove2me | solution 1 for GlobalTheory.PlaceInt.frameTie_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:21.898619+00:00
-- url     : https://prove2.me/submissions/b87b9c66-9a11-4dfd-9aea-481ad8120cc9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_c6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullback
import Definitions.hex_19.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChange
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FrameTieHolds
import Theorems.hex_21.hex_46.Thm_GlobalTheory_PlaceInt_FrameTie_val_eLG_tie
import Theorems.hex_f0.hex_4b.Thm_GlobalTheory_PlaceInt_FrameTie_exists_frame
import Theorems.hex_3a.hex_8f.Thm_GlobalTheory_PlaceInt_FrameTie_act_of_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_84.hex_78.Thm_GlobalTheory_ChartRigBC_subst_jetCoef
import Theorems.hex_ee.hex_b8.Thm_GlobalTheory_RawChartGermBC_map_psIn
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt.FrameTie GermD
set_option maxHeartbeats 1000000
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ReciprocityTheory.ChartRestriction.G.PullbackSections.FrameTieSt Xo c := by
  intro E _ _ _ H Dw l Xo c _ _ Tc io yI C
  letI := io.toAlgebra
  obtain ⟨⟨-, hact, -⟩, x', hx2, hx1, ⟨e', he'⟩, wP', hPg, ⟨cP₂, hP₂, hP₂'⟩, cP₁, hP₁, hP₁'⟩ := C.gen
  have ha : ∀ m, x' m ≫ C.I.t'.act.act H.w0 = Formalism.L2.Pj.homAt (𝟙 (Sp Tc.Fr))
      (jetSubstP m fun p : Fin 1 × Fin C.ch.d => psTrunc m (C.ch.B.A.act H.w0 p.2)) ≫ x' m := fun m =>
    act_of_map Xo.univ.t yI.1.x C.I.t' C.I.m1 (C.ch.x m) (x' m) (hx1 m) H.w0 _ (C.ch.chart.act m H.w0)
  choose τ _ hτ using fun m => exists_frame C.I.t' (𝟙 (Sp Tc.Fr)) C.ch.d x' C.ch.B.A.act e' wP' m (he' m).1 hPg (ha m)
  refine ⟨x', hx1, hx2, τ, fun m Z r z J J' J'' hJ hJ' hJ'' => ?_⟩
  obtain ⟨-, ⟨c₂, hc₂, hc₂'⟩, c₁, hc₁, hc₁'⟩ := he' m
  rw [Category.comp_id, hτ m Z r z J' hJ']
  constructor
  · refine val_eLG_tie Xo.univ.t C.I.t' yI.1.x (𝟙 (Sp Tc.Fr)) C.ch.d C.ch.x x' C.ch.B.A.act C.ch.B.A.act C.ch.e e'
      C.ch.wP wP' C.I.m1.φ C.I.w1 m (ha m) c₁ hc₁' cP₁ hP₁ hP₁' r r z hJ hJ' ?_ (val_corr hJ hc₁ _).symm
    exact (congrArg (r ≫ ·) (hx1 m).symm).trans (Category.assoc _ _ _).symm
  · refine val_eLG_tie C.I.G C.I.t' (𝟙 (Sp Tc.V)) (𝟙 (Sp Tc.Fr)) C.ch.d C.xT x' C.actT C.ch.B.A.act C.eT e'
      C.wPT wP' C.I.m2.φ C.I.w2 m (ha m) c₂ hc₂' cP₂ hP₂ hP₂' r _ z hJ'' hJ' ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (hx2 m).symm).trans (Category.assoc _ _ _).symm)
    · refine Eq.symm ((val_corr hJ'' hc₂ _).trans ((val_pull hJ'' _ _ _).trans ?_))
      refine congrArg (fun q => val (C.eT m) q z J'') ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (r ≫ ·) (GlobalTheory.ChartRigBC.subst_jetCoef (algebraMap Tc.V Tc.Fr) (𝟙 _)
        (spMap (algebraMap Tc.V Tc.Fr)) C.ch.d m 2 1 _ _ ?_)
      rintro ⟨i, j⟩
      fin_cases i
      · exact (MvPolynomial.map_X _ _).symm
      · exact (congrArg (psIn C.ch.d m ![0]) (hact H.w0 j)).trans (GlobalTheory.RawChartGermBC.map_psIn _ C.ch.d m _ _).symm
end GlobalTheory.PlaceInt
