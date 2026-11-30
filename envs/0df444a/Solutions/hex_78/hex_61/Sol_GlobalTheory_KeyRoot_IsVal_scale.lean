-- Prove2me | solution 1 for GlobalTheory.KeyRoot.IsVal.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:14:54.304564+00:00
-- url     : https://prove2.me/submissions/5e3f8b05-3c12-44ec-9ff1-49b18a92e99b

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_ed.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieBaseChange
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_16.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomDescendsToSubfieldContainingFinset
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBOfKeyViaField
import Definitions.hex_4e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCommonCountable
import Theorems.hex_1b.hex_10.Thm_GlobalTheory_KeyRoot_IsVal_unique
import Theorems.hex_38.hex_2c.Thm_GlobalTheory_KeyRoot_exists_isValAt
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_KeyRoot_Descent_field
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_KeyRoot_g_eq
import Theorems.hex_45.hex_4d.Thm_GlobalTheory_KeyRoot_exists_scale
import Theorems.hex_ef.hex_41.Thm_GlobalTheory_KeyRoot_det_cast
import Theorems.hex_80.hex_94.Thm_GlobalTheory_KeyRoot_IsValAt_scale
import Theorems.hex_cb.hex_19.Thm_GlobalTheory_KeyRoot_scale_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KeyPBScale_keyPB_scale
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyRoot
variable {t : KeyIn ℂ → ℂ}
namespace GlobalTheory.KeyRoot
namespace IsVal
theorem _root_.solution (hD : Descent) (ht : InFamilies t) (hN : FromNormal t) {K : Type} [Field K] [CharZero K]
    {P : Out.PolAV (Sp K)} {hg rig hr th hth v hv th' hth' v' hv'} {a : K} {M : Matrix (Fin P.g) (Fin P.g) K}
    (h₁ : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) (h₂ : ∀ i, IsLieComb (M i) v (v' i)) {u u' : K}
    (h : IsVal t ⟨P, hg, rig, hr, th, hth, v, hv⟩ u) (h' : IsVal t ⟨P, hg, rig, hr, th', hth', v', hv'⟩ u') :
    a ^ 8 * u' = M.det ^ 4 * u := by
  have ha := scale_ne_zero hth' h₁
  have := P.isAb.comm
  have hM : M.det ≠ 0 := (((LieComb.lieComb_algebra K P.A P.g v hv.1).2.2.2.2 M v' hv h₂).1 hv').ne_zero
  obtain ⟨k, y, _, hs, hy⟩ := hD.field (⟨P, hg, rig, hr, th, hth, v, hv⟩ : KeyIn K)
    (insert a (Set.range fun p : Fin P.g × Fin P.g => M p.1 p.2)) ((Set.countable_range _).insert a)
  have e : P.g = y.P.g := g_eq hy
  let a₀ : k := ⟨a, hs (Set.mem_insert _ _)⟩
  let M₀ : Matrix (Fin y.P.g) (Fin y.P.g) k := fun i j =>
    ⟨M (i.cast e.symm) (j.cast e.symm), hs (Set.mem_insert_of_mem _ ⟨(_, _), rfl⟩)⟩
  have hd : M.det = k.subtype M₀.det := det_cast k.subtype e M₀
  have ha₀ : a₀ ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hM₀ : M₀.det ≠ 0 := fun h => hM (by rw [hd, h, map_zero])
  obtain ⟨s', hs', w', hw', k₁, k₂⟩ := exists_scale y ha₀ hM₀
  obtain ⟨u₀, hu₀⟩ := exists_isValAt ht k y
  have hy' := KeyPBScale.keyPB_scale k K k.subtype y.P y.g_pos y.rig y.rig_gen y.th y.th_ne y.v y.basis s' hs' w' hw' a₀ M₀ P e hg rig
    hr th hth v hv th' hth' v' hv' k₁ k₂ h₁ h₂ hy
  rw [h.unique ⟨k, _, ‹_›, k.subtype, y, u₀, hy, hu₀, rfl⟩, h'.unique ⟨k, _, ‹_›, k.subtype, _, _, hy',
    IsValAt.scale ht hN (hg := y.g_pos) (hr := y.rig_gen) (hth := y.th_ne) (hv := y.basis) ha₀ hM₀ k₁ k₂ hu₀, rfl⟩,
    hd, map_mul, map_div₀, map_pow, map_pow]
  change a ^ 8 * (_ / a ^ 8 * _) = _
  field_simp
end IsVal
end GlobalTheory.KeyRoot
