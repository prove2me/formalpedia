-- Prove2me | solution 1 for GlobalTheory.KeyPow.keyRule_charHalf_of_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:16:13.691465+00:00
-- url     : https://prove2.me/submissions/087fe920-ff14-4d5c-b493-1d2b46d616b6

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaLawZeroOfEven
import Definitions.hex_8f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonzeroLocusConstMul
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsKeyPow
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LatticeBlocks
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalFormStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyRuleCharHalfOfCharZero
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_KeyPow_IsKeyPow_dim_eq
import Theorems.hex_b3.hex_d8.Thm_GlobalTheory_KeyPow_IsKeyPow_two_le_dim
import Theorems.hex_05.hex_0c.Thm_GlobalTheory_KeyPow_exists_int_half
import Theorems.hex_e3.hex_27.Thm_GlobalTheory_KeyPow_even_dot_double
import Theorems.hex_fc.hex_cb.Thm_GlobalTheory_KeyPow_exists_isKeyPow
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_KeyPow_exists_thetaLaw_zero_of_even
import Theorems.hex_86.hex_7d.Thm_GlobalTheory_KeyPow_keyPB_of_isKeyPow
import Theorems.hex_37.hex_63.Thm_GlobalTheory_KeyPow_normalAt_pow
import Theorems.hex_de.hex_87.Thm_GlobalTheory_KeyPow_value_at_normalForm
import Theorems.hex_99.hex_ad.Thm_GlobalTheory_PowChange_isKeyPow_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dd.hex_92.Thm_GlobalTheory_T_theta_law_symplectic_normal_form
import Theorems.hex_52.hex_70.Thm_GlobalTheory_keyPB_id
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Key.Chi.InversionStatement → ∀ N : ℕ → ℕ,
    GlobalTheory.KeyPow.KeyRule N 2 GlobalTheory.KeyPow.charZero' →
      GlobalTheory.KeyPow.KeyRule (fun g => 2 * N (2 * g)) 1 GlobalTheory.KeyPow.charHalf := by
  intro hinv N ⟨κ, hH, hF, hU, hN⟩
  have hex : ∀ (R : Type) [CommRing R] (x : KeyIn R), ∃ y, IsKeyPow y x 2 :=
    fun R _ x => GlobalTheory.KeyPow.exists_isKeyPow R x 2 (by norm_num)
  choose sq hsq using hex
  have indep : ∀ (K : Type) [Field K] [CharZero K] (x y : KeyIn K), IsKeyPow y x 2 →
      (κ K (sq K x) : K) = κ K y := fun K _ _ x y hy =>
    hF K K (RingHom.id K) y (sq K x) hy.two_le_dim
      (GlobalTheory.KeyPow.keyPB_of_isKeyPow K K (RingHom.id K) x y x (sq K x) 2 (GlobalTheory.keyPB_id K x) hy (hsq K x))
  refine ⟨fun K _ _ x => κ K (sq K x), ?_, ?_, ?_, ?_⟩
  · intro K _ _ P hg rig hr th hth v hv th' hth' v' hv' a M _ h₁ h₂
    have hy := hsq K ⟨P, hg, rig, hr, th, hth, v, hv⟩
    obtain ⟨t, ht, w, hw, M', hp, ht', hw', hd⟩ :=
      GlobalTheory.PowChange.isKeyPow_change K P hg rig hr th hth v hv th' hth' v' hv' a M 2 _ h₁ h₂ hy
    have key := hH K _ (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).g_pos _
      (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).rig_gen _ (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).th_ne _
      (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).basis t ht w hw (a ^ 2) M' hy.two_le_dim ht' hw'
    have hdim : (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).P.g = 2 * P.g := hy.dim_eq
    dsimp only
    rw [indep K _ _ hp]
    rw [hd, ← pow_mul, ← pow_mul] at key
    rw [← hdim, show 8 * (2 * N (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).P.g) =
      2 * (8 * N (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).P.g) by ring,
      show 4 * (2 * N (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).P.g) =
      2 * (4 * N (sq K ⟨P, hg, rig, hr, th, hth, v, hv⟩).P.g) by ring]
    exact key
  · intro K K' _ _ _ _ f x x' _ h
    exact hF K K' f _ _ (hsq K x).two_le_dim (GlobalTheory.KeyPow.keyPB_of_isKeyPow K K' f x _ x' _ 2 h (hsq K x) (hsq K' x'))
  · intro R K _ _ _ _ _ _ _ x xK _ h
    obtain ⟨u, hu, hu'⟩ := hU R K (sq R x) (sq K xK) (hsq R x).two_le_dim
      (GlobalTheory.KeyPow.keyPB_of_isKeyPow R K _ x _ xK _ 2 h (hsq R x) (hsq K xK))
    exact ⟨u, hu, fun k _ _ r xk hr hk =>
      hu' k r (sq k xk) hr (GlobalTheory.KeyPow.keyPB_of_isKeyPow R k r x _ xk _ 2 hk (hsq R x) (hsq k xk))⟩
  · intro x τ a b _ hab hx
    obtain ⟨n, rfl⟩ := exists_int_half hab.1
    obtain ⟨n', rfl⟩ := exists_int_half hab.2
    have hy := hsq ℂ x
    obtain ⟨e, τ', M', hd, hn⟩ := GlobalTheory.KeyPow.normalAt_pow x _ 2 τ 1 (fun i => (n i : ℝ) / 2) (fun i => (n' i : ℝ) / 2) 1 hy hx
    obtain ⟨sp, hsp, hlaw⟩ := GlobalTheory.KeyPow.exists_thetaLaw_zero_of_even hinv _ _ _ (even_dot_double e n n')
    obtain ⟨M'', c, hc, hq, hn'⟩ := GlobalTheory.T.theta_law_symplectic_normal_form (sq ℂ x) τ' M' (1 ^ 2) sp _ _ 0 0 hsp hlaw (by simp)
      (by simpa using hn)
    have hq' : M''.det ^ 4 / c ^ 8 = 1 := by rw [hq, hd]; simp
    have hM : M''.det ≠ 0 := fun h => by simp [h] at hq'
    have := GlobalTheory.KeyPow.value_at_normalForm N 2 (κ ℂ) (sq ℂ x).P.g 0 0 hy.two_le_dim (hH ℂ)
      (fun z hz τ h => hN z τ _ _ (hz ▸ hy.two_le_dim) ⟨rfl, rfl⟩ h) (sq ℂ x) rfl _ M'' c hc hM
      (by simpa using hn')
    rw [hq', _root_.one_pow] at this
    exact Units.ext this
end GlobalTheory.KeyPow
