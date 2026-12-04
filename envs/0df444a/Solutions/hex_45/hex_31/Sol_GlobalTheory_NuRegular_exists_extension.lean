-- Prove2me | solution 1 for GlobalTheory.NuRegular.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:00.564255+00:00
-- url     : https://prove2.me/submissions/86e8a7cc-2f7f-47b1-b89d-2863d223c1f7

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Theorems.hex_74.hex_b9.Thm_GlobalTheory_NuRegular_vge_descend
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_8f.Thm_GlobalTheory_ExpansionTotal_globalFns
import Theorems.hex_2d.hex_77.Thm_GlobalTheory_ExpansionTotal_main
import Theorems.hex_4e.hex_f8.Thm_GlobalTheory_FieldBaseChange_expandsG_iff
import Theorems.hex_9d.hex_f5.Thm_GlobalTheory_FieldBaseChange_expands_iff
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_IntegralSection_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_30.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open GlobalTheory GlobalTheory.NuRegular
open GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)}
namespace GlobalTheory.NuRegular
theorem _root_.solution (hϖ : Irreducible ϖ) (hv : ValOver ϖ F v) {D : DegData V (maximalIdeal V)}
    {Q : D.toPre.X → ℤ} (hQ : IsQ D.toPre ϖ Q) {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) {k : ℕ}
    (hk : 1 ≤ k) (s : U.SecK k)
    (h : ∀ t, U.toUnifPre.ExpandsG F k (extendSec U.toUnifPre F k s) t → NuGe D Q F v k t 0) :
    ∃ σ : LB.Sec (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ))),
      GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK V)) (fun _ => (k : ℤ)) s
        (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)) σ (pullback.fst G.hom (jK V)) 1 := by
  obtain ⟨E, hE⟩ := ((U.expand k hk).1 s).exists
  have hG : GlobalFnsSt := GlobalTheory.ExpansionTotal.globalFns
  let vK : AddValuation (FractionRing V) (WithTop ℚ) := v.comap (algebraMap (FractionRing V) F)
  have hvK : ValOver ϖ (FractionRing V) vK := fun c n hc => hv c n hc
  obtain ⟨r, hr, x, hx, e₁, e₂⟩ := (expands_iff U.toUnifPre k s E).1 hE
  have hr' : algebraMap (FractionRing V) F (algebraMap V (FractionRing V) r) ≠ 0 := by
    rw [map_ne_zero]; exact (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).2 hr
  have hx := h (famPull D.toPre (FractionRing V) F hG k E) ((expandsG_iff U.toUnifPre F k _ _).2
    ⟨1, fun _ => (algebraMap (FractionRing V) F (algebraMap V (FractionRing V) r))⁻¹, fun _ => x, fun _ => hx,
      by
        rw [Fin.sum_univ_one, e₁]
        refine Eq.symm ((congrArg _ (map_smulₛₗ (extendSec U.toUnifPre F k) _ _)).trans ?_)
        rw [smul_smul, inv_mul_cancel₀ hr', one_smul],
      fun α => by rw [Fin.sum_univ_one, e₂, map_smulₛₗ, smul_smul, inv_mul_cancel₀ hr', one_smul]; rfl⟩)
  exact GlobalTheory.IntegralSection.main V ϖ hϖ D vK hvK A G U.toUnifPre k s E hE fun α =>
    vge_descend hϖ hv hvK (E.s α) (n1e V ϖ hϖ D Q hQ F v k _ hx α)
end GlobalTheory.NuRegular
