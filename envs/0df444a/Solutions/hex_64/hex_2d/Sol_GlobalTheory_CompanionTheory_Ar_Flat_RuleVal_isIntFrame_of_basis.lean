-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.isIntFrame_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:38.971954+00:00
-- url     : https://prove2.me/submissions/b5e6f4e1-82c7-4081-aaba-0bc9308facd1

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_b5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsEigFrameOfFrPt
import Definitions.hex_1b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormLeOneIffLogValuation
import Theorems.hex_09.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_ofAt_left
import Theorems.hex_91.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_toAt_left
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_exists_lift_int
import Theorems.hex_ed.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_ofAt_toAt
import Theorems.hex_14.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_one_left_at
import Theorems.hex_28.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_pre_prod
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
theorem _root_.solution (T : Formalism.L2.Pj.CDVR) (io : c.F →+* T.Fr) (G : SAB H (Sp T.V)) (t' : SAB H (Sp T.Fr))
    {y' : Sp T.Fr ⟶ Xo.XF c} (m : SABMap t' Xo.univ.t (under y'))
    (m2 : SABMap t' G (spMap (algebraMap T.V T.Fr))) (τ' : E →+* ℂ) {N n : ℕ} (hn : N = n)
    (ub : Fin N → (epsOver T.V T.V ⟶ G.G)) (htan : ∀ i, IsTan (ub i))
    (heig : ∀ i, Formalism.L2.Pj.IsEigV c io G τ' (ub i))
    (hbas : ∀ w : epsOver T.V T.V ⟶ G.G, IsTan w → Formalism.L2.Pj.IsEigV c io G τ' w →
      ∃! a : Fin N → T.V, ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsComb ub a w)
    (v : Vecs y' n)
    (hv : ∀ i, ∃ u' : Sp (DualNumber T.Fr) ⟶ t'.G.left, u' ≫ m.φ = (v i).left ∧
      u' ≫ m2.φ = spMap (Formalism.L2.Pj.dualMap (algebraMap T.V T.Fr)) ≫ (ub (i.cast hn.symm)).left) :
    IsIntFrame m m2 (io.comp (tauIn c τ')) v := by
  subst hn
  obtain ⟨σV, hσ⟩ := exists_lift_int T (io.comp (tauIn c τ'))
  have hσa : ∀ a, algebraMap T.V T.Fr (σV a) = io (tauIn c τ' a) := fun a => RingHom.congr_fun hσ a
  have hinj := IsFractionRing.injective T.V T.Fr
  refine ⟨σV, fun i => ofAt T.V ≫ ub i, hσ, ⟨fun i => ⟨?_, fun a => ?_⟩, fun w hw => ?_⟩, fun a => ?_⟩
  · show _ ≫ (ofAt T.V ≫ ub i).left = _
    rw [ofAt_left, one_left_at]
    exact htan i
  · rw [Category.assoc, ofAt_left, ofAt_left]
    exact heig i a (σV a) (hσa a)
  · have htan' : IsTan (toAt T.V ≫ w) := by
      show _ ≫ (toAt T.V ≫ w).left = _
      rw [toAt_left, ← one_left_at]
      exact hw.1
    have heig' : Formalism.L2.Pj.IsEigV c io G τ' (toAt T.V ≫ w) := fun a z hz => by
      have hz' : z = σV a := hinj (hz.trans (hσa a).symm)
      subst hz'
      rw [Category.assoc, toAt_left, toAt_left]
      exact hw.2 a
    obtain ⟨a, ⟨u, hu1, hu2⟩, huniq⟩ := hbas _ htan' heig'
    refine ⟨a, ⟨fun i => ofAt T.V ≫ u i, fun i => ?_, ?_⟩, fun b hb => huniq b ?_⟩
    · rw [ofAt_left, ofAt_left]
      exact hu1 i
    · rw [← pre_prod, ← hu2, ← Category.assoc, ofAt_toAt, Category.id_comp]
    · obtain ⟨u', h1, h2⟩ := hb
      refine ⟨fun i => toAt T.V ≫ u' i, fun i => ?_, ?_⟩
      · rw [toAt_left, h1, ofAt_left]
        rfl
      · rw [← pre_prod, ← h2]
  · obtain ⟨u', h1, h2⟩ := hv a
    refine ⟨u', h1, ?_⟩
    rw [ofAt_left, h2]
    rfl
end GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
