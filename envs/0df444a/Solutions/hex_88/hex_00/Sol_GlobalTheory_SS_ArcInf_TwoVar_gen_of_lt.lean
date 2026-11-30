-- Prove2me | solution 1 for GlobalTheory.SS.ArcInf.TwoVar.gen_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:35.978905+00:00
-- url     : https://prove2.me/submissions/77300cb7-8800-42c9-8be3-81f7c43b8e75

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgOverHomSurjective
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineUnitChartSmoothGroupSchemeStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasicOpenFactorFieldPointAffineOpenStatement
import Definitions.hex_00.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcQuotientTwoVariableCoordsStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SubstTwoVariablesIdentitiesStatement
import Definitions.hex_90.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLeadingQuotientWeightedArcsStatement
import Definitions.hex_c2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfinitePowCharEqOneOfAdditiveFamilyStatement
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOneParameterSubgroupOfRationalFamilyStatement
import Definitions.hex_e4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcExtendsOfRegularSecondAxisStatement
import Definitions.hex_4c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesGenericRelationChainStatement
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedOrderSlopeComparisonStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_01.hex_72.Thm_GlobalTheory_SS_ArcInf_const_of_le
import Theorems.hex_bc.hex_f6.Thm_GlobalTheory_SS_ArcInf_le_order_mon
import Theorems.hex_9d.hex_6c.Thm_GlobalTheory_SS_ArcInf_coeff_mon
import Theorems.hex_8d.hex_86.Thm_GlobalTheory_SS_ArcInf_ne_zero_of_coeff
import Theorems.hex_a8.hex_5f.Thm_GlobalTheory_SS_ArcInf_coeff_ne_of_order
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_35.hex_7d.Thm_GlobalTheory_T_exists_leading_quotient_weighted_arcs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] (a : algOver k (FractionRing (PowerSeries k)) ⟶ G)
variable {a}
variable {A : Type} [CommRing A] [Algebra k A] {j : algOver k A ⟶ G} {ε : A →ₐ[k] k} {r : ℕ} {f : Fin r → A}
  {h : Fin r → MvPowerSeries (Fin 2) k} {d : MvPowerSeries (Fin 2) k}
variable [IsAlgClosed k]
namespace GlobalTheory.SS.ArcInf
namespace TwoVar
theorem _root_.solution (hc : IsChart G j ε f) (ht : TwoVar j f a h d) (hd : d ≠ 0) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hq : ∀ i, MvPowerSeries.weightedOrder (![m, n] : Fin 2 → ℕ) d < MvPowerSeries.weightedOrder (![m, n] : Fin 2 → ℕ) (h i))
    (z : PowerSeries k) (hz : z.order = m) :
    ∃ S : Set k, S.Finite ∧ ∀ t, t ∉ S → Rel a z (PowerSeries.C t * PowerSeries.X ^ n) 1 := by
  obtain ⟨Pd, P, hPd, hP, hg⟩ := GlobalTheory.T.exists_leading_quotient_weighted_arcs k m n hm hn r h d hd (fun i => (hq i).le)
  have hz0 := coeff_ne_of_order hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff m z) (n := m) hm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact hz0 hs.symm
  refine ⟨insert 0 ((fun t => s ^ n * t) '' {t | Pd.IsRoot t}),
    ((Polynomial.finite_setOf_isRoot hPd).image _).insert _, fun t hS => ?_⟩
  have e : s ^ n * (t / s ^ n) = t := mul_div_cancel₀ _ (pow_ne_zero _ hs0)
  have ht0 : t ≠ 0 := fun e => hS (Or.inl e)
  have hp : Pd.eval (t / s ^ n) ≠ 0 := fun e' => hS (Or.inr ⟨_, e', e⟩)
  obtain ⟨hD, y, hy⟩ := hg s (t / s ^ n) z _ hs0 hz.ge (le_order_mon t n) hs.symm (by rw [coeff_mon, e]) hp
  obtain ⟨χ, h1, h2⟩ := ht.rel hc (const_of_le hm hz.ge) (const_of_le hn (le_order_mon t n)) (ne_zero_of_coeff hz0)
    (ne_zero_of_coeff (n := n) (by rwa [coeff_mon])) hD y (fun i => (hy i).1)
  have : χ = ε := hc.hom_ext fun i => by
    have := (hy i).2
    rw [(hP i).2 (hq i), Polynomial.eval_zero, mul_eq_zero] at this
    rw [h1, hc.2.2.2, this.resolve_right hp]
  rwa [this, hc.2.1] at h2
end TwoVar
end GlobalTheory.SS.ArcInf
