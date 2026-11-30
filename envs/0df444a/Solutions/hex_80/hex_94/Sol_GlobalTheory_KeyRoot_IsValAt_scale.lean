-- Prove2me | solution 1 for GlobalTheory.KeyRoot.IsValAt.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:32:16.145134+00:00
-- url     : https://prove2.me/submissions/bd9d6166-0c03-42d2-a872-7e43edcdb4b8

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
import Theorems.hex_9e.hex_60.Thm_P2M_GlobalTheory_KeyRoot_cancel__0bb429e135ec
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_KeyRoot_g_eq
import Theorems.hex_45.hex_4d.Thm_GlobalTheory_KeyRoot_exists_scale
import Theorems.hex_76.hex_3d.Thm_GlobalTheory_KeyRoot_normalAt_scale
import Theorems.hex_ef.hex_41.Thm_GlobalTheory_KeyRoot_det_cast
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KeyPBScale_keyPB_scale
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_52.hex_70.Thm_GlobalTheory_keyPB_id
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyRoot
variable {t : KeyIn ℂ → ℂ}
namespace GlobalTheory.KeyRoot
namespace IsValAt
theorem _root_.solution (ht : InFamilies t) (hN : FromNormal t) {k : Type} [Field k] {P : Out.PolAV (Sp k)}
    {hg rig hr th hth v hv th' hth' v' hv'} {a : k} (ha : a ≠ 0)
    {M : Matrix (Fin P.g) (Fin P.g) k} (hM : M.det ≠ 0)
    (h₁ : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i)
    (h₂ : ∀ i, IsLieComb (M i) v (v' i)) {u : k} (h : IsValAt t ⟨P, hg, rig, hr, th, hth, v, hv⟩ u) :
    IsValAt t ⟨P, hg, rig, hr, th', hth', v', hv'⟩ (M.det ^ 4 / a ^ 8 * u) := by
  intro f x' hx'
  obtain ⟨c, hc⟩ := exists_keyPB_ring (⟨P, hg, rig, hr, th, hth, v, hv⟩ : KeyIn k) f
  have e : c.P.g = P.g := g_eq hc
  have hd := det_cast f e M
  have ha' : f a ≠ 0 := (map_ne_zero f).2 ha
  obtain ⟨s', hs', w', hw', k₁, k₂⟩ := exists_scale c ha' (hd ▸ (map_ne_zero f).2 hM)
  have hc' := KeyPBScale.keyPB_scale k ℂ f P hg rig hr th hth v hv th' hth' v' hv' a M c.P e c.g_pos c.rig c.rig_gen c.th c.th_ne
    c.v c.basis s' hs' w' hw' h₁ h₂ k₁ k₂ hc
  obtain ⟨τ, N, p, q, d, hpq, hd0, -, hn⟩ := hN.1 c
  have e₁ := hN.2 ⟨c.P, c.g_pos, c.rig, c.rig_gen, s', hs', w', hw'⟩ _ _ _ _ _ hpq (mul_ne_zero ha' hd0)
    (normalAt_scale (hg := c.g_pos) (hr := c.rig_gen) (hth := c.th_ne) (hv := c.basis) (hth' := hs') (hv' := hw')
      k₁ k₂ hn)
  have e₂ := (h f c hc).symm.trans (hN.2 _ _ _ _ _ _ hpq hd0 hn)
  rw [ht ℂ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ x' Function.injective_id (keyPB_id _ _) (cancel' hc' hx' rfl) rfl,
    RingHom.id_apply, e₁, map_mul, e₂, Matrix.det_mul, hd, map_div₀, map_pow, map_pow]
  field_simp
end IsValAt
end GlobalTheory.KeyRoot
