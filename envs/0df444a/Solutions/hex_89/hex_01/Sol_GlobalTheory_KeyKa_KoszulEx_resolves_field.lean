-- Prove2me | solution 1 for GlobalTheory.KeyKa.KoszulEx.resolves_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:07:37.173318+00:00
-- url     : https://prove2.me/submissions/378d158c-d23b-44a6-b1c1-43cc2c528fda

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsUnitField
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_AlternatingSumChooseMulSubPow
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAVStatement
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_JacNeZeroIffSpanEqMaximalIdeal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
import Theorems.hex_9a.hex_70.Thm_GlobalTheory_KeyKa_KoszulEx_gs_mem_iff
import Theorems.hex_36.hex_06.Thm_GlobalTheory_KeyKa_KoszulEx_gs_sub
import Theorems.hex_ee.hex_1c.Thm_GlobalTheory_KeyKa_KoszulEx_isUnit_gs
import Theorems.hex_14.hex_f7.Thm_GlobalTheory_KeyKa_KoszulEx_exists_cast
import Theorems.hex_44.hex_55.Thm_GlobalTheory_KeyKa_KoszulEx_valT_coords
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_KeyKa_KoszulEx_coords_sum
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_9e.hex_7f.Thm_GlobalTheory_KeyKa_KoszulCx_coords_mul
import Theorems.hex_33.hex_50.Thm_GlobalTheory_KeyKa_KoszulCx_valH_cst
import Theorems.hex_f2.hex_f7.Thm_GlobalTheory_KeyKa_jac_ne_zero_iff_span_eq_maximalIdeal
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_T_koszul_sections_exact_algClosed_polarisedAV
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulEx
variable {R : Type} [CommRing R]
namespace GlobalTheory.KeyKa.KoszulEx
theorem _root_.solution (hL : Out.Laws) (K : Type) [Field K] [IsAlgClosed K] (x : KeyIn K) (n l d : ℕ)
    (s : Fin x.P.g → RR x n) (b : ∀ j, Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (z : Fin d → Pt x)
    (ch : Fin d → x.P.L.ι) (hn : 1 ≤ n) (hl : x.P.g * n < l) (hb : ∀ j ≤ x.P.g, IsBasis x (b j)) (hz : EtZ x s z ch)
    (m) (hm : IsMul x l s b m) :
    Resolves (N := fun j => (l - j * n) ^ x.P.g) m
      (Matrix.of fun a k => valT (T := K) (z a).left (x.P.L.U (ch a)) ((b 0 k).f (ch a))) := by
  classical
  obtain ⟨hz₁, hz₂, hz₃, hz₄, hz₅⟩ := hz
  let p : Sp K := IsLocalRing.closedPoint K
  have hp : ∀ q : Sp K, q = p := fun q => Subsingleton.elim (α := PrimeSpectrum K) q p
  let y : Fin d → x.P.A.left := fun a => (z a).left p
  have hy : Function.Injective y := fun a a' e => by_contra fun h => hz₄ a a' h p e
  have hyU : ∀ a, y a ∈ x.P.L.U (ch a) := fun a => hz₁ a (show p ∈ ⊤ from trivial)
  have hzero : ∀ t, (∀ i, t ∉ Out.nonzeroLocus (s i)) → ∃ a, y a = t := fun t ht => by
    obtain ⟨a, q, hq⟩ := hz₅ t ht
    exact ⟨a, (congrArg (z a).left (hp q)).symm.trans hq⟩
  have hmax : ∀ a, Ideal.span (Set.range fun i => gs (𝟙 _) (y a) (x.P.L.U (ch a)) ((s i).f (ch a))) =
      IsLocalRing.maximalIdeal (x.P.A.left.presheaf.stalk (y a)) := fun a =>
    (GlobalTheory.KeyKa.jac_ne_zero_iff_span_eq_maximalIdeal K x n s (z a) (ch a) p (hz₁ a) (hz₂ a)).1 (hz₃ a).ne_zero
  have hzero' : ∀ a i, y a ∉ Out.nonzeroLocus (s i) := fun a i h => by
    refine (IsLocalRing.mem_maximalIdeal _).1 ((gs_mem_iff (K := K) (z a).left _ (hz₁ a) p _).2 (hz₂ a i)) ?_
    exact isUnit_gs (s i) (y a) h (ch a) (hyU a)
  choose c₀ hc₀ using fun t : x.P.A.left => exists_chart x.P.isLB t
  let c : x.P.A.left → x.P.L.ι := Function.extend y ch c₀
  have hc : ∀ a, c (y a) = ch a := fun a => hy.extend_apply _ _ a
  have hcU : ∀ t, t ∈ x.P.L.U (c t) := fun t => by
    by_cases h : ∃ a, y a = t
    · obtain ⟨a, rfl⟩ := h
      rw [hc]; exact hyU a
    · rw [show c t = c₀ t from Function.extend_apply' _ _ _ h]; exact hc₀ t
  have hfin : FinZ x s := (Set.finite_range y).subset fun t ht => hzero t ht
  obtain ⟨h₁, h₂, h₃⟩ := GlobalTheory.T.koszul_sections_exact_algClosed_polarisedAV hL K x n l s b m c hn hl hfin hb hm hcU
  have hl0 : l = l - 0 * n := by simp
  refine ⟨h₁, fun t => ?_, fun v hv => ?_⟩
  · obtain ⟨sg, hsg⟩ := h₂ fun q => gs (𝟙 _) q (x.P.L.U (c q)) (AbLaw.cst x.P.A.hom (x.P.L.U (c q)) (Function.extend y t 0 q))
    obtain ⟨sg', hsg'⟩ := exists_cast x hl0 sg
    obtain ⟨v, hv, -⟩ := hb 0 (Nat.zero_le _) sg'
    refine ⟨v, funext fun a => (valT_coords x (b 0) v _ hv (z a) (ch a) (hz₁ a)).symm.trans ?_⟩
    have e := hsg (y a) (hzero' a)
    rw [hc a, hmax a, hy.extend_apply] at e
    have e' := (gs_mem_iff (K := K) (z a).left _ (hz₁ a) p _).1 ((gs_sub (y a) _ (hyU a) _ _).symm ▸ e)
    replace e' := sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((EtBaseChange.valT_eq (T := K) _ _ (hz₁ a) _).symm.trans e'))
    refine (congrArg (valT (T := K) (z a).left (x.P.L.U (ch a))) (hsg' (ch a))).trans ?_
    exact (EtBaseChange.valT_eq (T := K) _ _ (hz₁ a) _).trans (e'.trans
      ((EtBaseChange.valT_eq (T := K) _ _ (hz₁ a) _).symm.trans (KoszulCx.valH_cst x (z a) _ (hz₁ a) _)))
  · let sg' : RR x (l - 0 * n) := comb x.P.A.hom v (b 0)
    have hv' : Coords x (b 0) v sg'.f := fun _ => rfl
    obtain ⟨sg, hsg⟩ := exists_cast x hl0.symm sg'
    obtain ⟨ta, hta⟩ := h₃ sg fun t ht => by
      obtain ⟨a, rfl⟩ := hzero t ht
      rw [hc a, hmax a]
      refine (gs_mem_iff (K := K) (z a).left _ (hz₁ a) p _).2 ?_
      refine (congrArg (valT (T := K) (z a).left (x.P.L.U (ch a))) (hsg (ch a))).trans ?_
      exact (valT_coords x (b 0) v _ hv' (z a) (ch a) (hz₁ a)).trans (congrFun hv a)
    choose w hw using fun i : Fin x.P.g => (hb 1 i.pos (ta i)).exists
    refine ⟨w, (hb 0 (Nat.zero_le _) sg').unique hv' ?_⟩
    have e := coords_sum x (b 0) _ _ fun i : Fin x.P.g =>
      KoszulCx.coords_mul x (b 0) (b 1) (m i 0 1) _ _ _ (hm i 0 i.pos) (hw i)
    exact fun i => (hsg i).symm.trans ((hta i).trans (e i))
end GlobalTheory.KeyKa.KoszulEx
