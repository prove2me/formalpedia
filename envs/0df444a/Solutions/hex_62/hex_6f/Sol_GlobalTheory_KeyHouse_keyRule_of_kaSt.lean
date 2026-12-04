-- Prove2me | solution 1 for GlobalTheory.KeyHouse.keyRule_of_kaSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:49.303928+00:00
-- url     : https://prove2.me/submissions/a05fe6fb-e434-42f7-8fe1-3e4efd213878

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedKeyInvariantRuleCharZeroStatement
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleExistsOfAlgebraicInvariants
import Theorems.hex_2c.hex_59.Thm_GlobalTheory_KeyHouse_g_eq_of_keyPB
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_KeyHouse_pow_eq_pow
import Theorems.hex_27.hex_46.Thm_GlobalTheory_KeyHouse_exists_unit_of_pow
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_KeyHouse_exists_prime_of_not_isUnit
import Theorems.hex_b1.hex_8d.Thm_GlobalTheory_KeyHouse_isUnit_of_surjective
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_33.hex_4a.Thm_GlobalTheory_T_exists_normalised_key_invariant_rule_char_zero
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyHouse
namespace GlobalTheory.KeyHouse
theorem _root_.solution : Out.Laws → ThetaUnifAV → Key.Chi.InversionStatement → Key.PhHoloStatement → GlobalTheory.TorusAlgebraic → KaSt → KeyDesc → ∃ N : ℕ → ℕ, (∀ g, 1 ≤ N g) ∧ KeyRule N 1 charHalf := by
  intro hL hU hI hP hT hK hD
  have hall : ∀ g p : ℕ, p.Prime → ∃ (n M : ℕ) (κ : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ),
      1 ≤ n ∧ 1 ≤ M ∧ (1 ≤ g → ¬ p ∣ M ∧ KaRuleK g n M κ ∧ NormalValue g n κ) := by
    intro g p hp
    by_cases hg : 1 ≤ g
    · obtain ⟨c, M, hc, hM, hpM, hr⟩ := hK (2 * g) p (by omega) hp
      obtain ⟨κ, h₁, h₂⟩ := GlobalTheory.T.exists_normalised_key_invariant_rule_char_zero hL hU hI hP hT g c M hg hr
      exact ⟨2 * c, M, κ, by omega, hM, fun _ => ⟨hpM, h₁, h₂⟩⟩
    · exact ⟨1, 1, fun _ _ _ _ => 1, le_rfl, le_rfl, fun h => absurd h hg⟩
  choose N M κ hN hM hκ using fun g => hall g 2 Nat.prime_two
  refine ⟨N, hN, fun K _ _ x => κ x.P.g K x, ?_, ?_, ?_, ?_⟩
  · intro K _ _ P hg rig hr th hth v hv th' hth' v' hv' a Mx h₁
    exact (hκ P.g h₁).2.1.1 K P hg rig hr th hth v hv th' hth' v' hv' a Mx rfl
  · intro K K' _ _ _ _ f x x' hg h
    dsimp only
    rw [show κ x'.P.g K' x' = κ x.P.g K' x' by rw [g_eq_of_keyPB h]]
    exact (hκ _ hg).2.1.2.1 K K' f x x' rfl h
  · intro R K _ _ _ _ _ _ _ x xK hg h
    dsimp only
    rw [show κ xK.P.g K xK = κ x.P.g K xK by rw [g_eq_of_keyPB h]]
    obtain ⟨-, h₁, h₂⟩ := hκ _ hg
    by_cases hu : IsUnit (M x.P.g : R)
    · obtain ⟨u, hu₁, hu₂⟩ := h₁.2.2.1 R K x xK rfl hu h
      refine ⟨u, hu₁, fun k _ _ r xk hr hk => ?_⟩
      rw [show κ xk.P.g k xk = κ x.P.g k xk by rw [g_eq_of_keyPB hk]]
      exact hu₂ k r xk hr hk
    · obtain ⟨p, hp, hpu⟩ := exists_prime_of_not_isUnit (hM _) hu
      obtain ⟨n', M', κ', hn', -, h'⟩ := hall x.P.g p hp
      obtain ⟨hpM, h₁', h₂'⟩ := h' hg
      obtain ⟨u, hu₁, -⟩ := h₁'.2.2.1 R K x xK rfl (hpu _ hpM) h
      have e := pow_eq_pow hU hD h₁ h₁' h₂ h₂' K xK (g_eq_of_keyPB h)
      rw [hu₁, ← map_pow, ← Units.val_pow_eq_pow_val u] at e
      obtain ⟨w, hw⟩ := exists_unit_of_pow hn' e
      exact ⟨w, hw, fun k _ _ r xk hr _ => absurd (isUnit_of_surjective hr (hM _)) hu⟩
  · intro x τ a b hg hab hx
    have := (hκ _ hg).2.2 x τ 1 a b 1 rfl hab one_ne_zero (by simp) hx
    apply Units.ext
    simpa using this
end GlobalTheory.KeyHouse
