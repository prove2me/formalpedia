-- Prove2me | solution 1 for GlobalTheory.lStar_numerics_at_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:02:35.656669+00:00
-- url     : https://prove2.me/submissions/143e3a9f-e021-40e1-8863-9395b90b9a41

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_40.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimeThresholdNumericsAlongFamily
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_bc.hex_6e.Thm_Formalism_MainNotions_TwistedPlaces_Den_ge
import Theorems.hex_68.hex_2c.Thm_Formalism_MainNotions_TwistedPlaces_Den_pos
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five
import Theorems.hex_ad.hex_78.Thm_Formalism_MainNotions_TwistedPlaces_lStar_mul_Den
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_a7.hex_d6.Thm_Formalism_MainNotions_TwistedPlaces_m_le_k
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_ef.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseSizes_lStar_pos
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ), Fm.x1 < x → ∀ (a : Fm.Ix x),
    ((Fm.D x a).R.t : ℝ) ≤ (Fm.L x a).etaSz ∧ 0 < (Fm.L x a).etaSz ∧ 0 ≤ (Fm.L x a).sc.b / LevelStarExponents.lStar (Fm.L x a) ∧
    0 ≤ (Fm.L x a).Sc ∧ 1 < LevelStarExponents.lStar (Fm.L x a) ∧
    2 * (Fm.L x a).etaSz + (Fm.D x a).R.t + 8 * ((Fm.L x a).sc.b / LevelStarExponents.lStar (Fm.L x a)) + 7 < LevelStarExponents.lStar (Fm.L x a) ∧
    ((Fm.L x a).sc.b + (Fm.L x a).Sc + 2 * (Fm.L x a).etaSz + 3) * LevelStarExponents.lStar (Fm.L x a) ≤
      2 * (Fm.L x a).sc.b * (LevelStarExponents.lStar (Fm.L x a) - 1) := by
  intro eps Fm x hx a
  have P := Fm.params x hx a
  set L := Fm.L x a with hLdef
  have e : Formalism.MainNotions.TwistedPlaces.lStar L = LevelStarExponents.lStar L := rfl
  have hls := Formalism.MainNotions.TwistedPlaces.lStar_pos L
  have h7 := Formalism.MainNotions.TwistedPlaces.seven_lt_lStar L P
  have hmD := Formalism.MainNotions.TwistedPlaces.lStar_mul_Den L
  have hDen := Formalism.MainNotions.TwistedPlaces.Den_ge L
  have hDp := Formalism.MainNotions.TwistedPlaces.Den_pos L
  rw [e] at hls h7 hmD
  have h1 := P.lstar1
  have h2 := P.lstar2
  have hb := Formalism.MainNotions.TwistedPlaces.one_le_b L
  have he := L.etaSz_pos
  have hS := L.Sc_pos
  have ht := Formalism.MainNotions.TwistedPlaces.t_ge_one (Fm.D x a)
  have hk := Formalism.MainNotions.TwistedPlaces.k_ge_five (Fm.D x a)
  have hmk := Formalism.MainNotions.TwistedPlaces.m_le_k (Fm.D x a)
  have hm1 := Formalism.MainNotions.TwistedPlaces.m_ge_one (Fm.D x a)
  have hn := Formalism.MainNotions.TwistedPlaces.n_ge_one (Fm.D x a)
  have hL1 := Formalism.MainNotions.TwistedPlaces.L_ge_one L
  have hbl : 0 ≤ L.sc.b / LevelStarExponents.lStar L := div_nonneg (by linarith) hls.le
  have h8 : 8 * L.sc.b / LevelStarExponents.lStar L = 8 * (L.sc.b / LevelStarExponents.lStar L) := by ring
  rw [h8] at h2

  have hDen2 : 2 * ((Fm.D x a).R.m : ℝ) ≤ Formalism.MainNotions.TwistedPlaces.Den L := by
    unfold Formalism.MainNotions.TwistedPlaces.Den
    have hn2 : (1 : ℝ) ≤ ((Fm.D x a).R.n : ℝ) ^ 2 := by nlinarith
    have hLg0 : (0 : ℝ) ≤ Formalism.MainNotions.TwistedPlaces.large₂ L := by linarith
    have h0 : (0 : ℝ) ≤ ((Fm.D x a).R.n : ℝ) * ((Fm.D x a).R.t : ℝ) ^ 2 *
        (((Fm.D x a).R.N (Fm.D x a).R.m : ℝ) + (Fm.D x a).R.t) * Formalism.MainNotions.TwistedPlaces.large₂ L ^ 2 := by positivity
    have hA : (2 : ℝ) ≤ L.Sc + (Fm.D x a).R.t + Formalism.MainNotions.TwistedPlaces.large₂ L := by linarith
    have hB : (1 : ℝ) ≤ ((Fm.D x a).R.k : ℝ) * ((Fm.D x a).R.n : ℝ) ^ 2 := by nlinarith
    have : 2 * ((Fm.D x a).R.k : ℝ) * ((Fm.D x a).R.n : ℝ) ^ 2 ≤
        ((Fm.D x a).R.k : ℝ) * ((Fm.D x a).R.n : ℝ) ^ 2 * (L.Sc + (Fm.D x a).R.t + Formalism.MainNotions.TwistedPlaces.large₂ L) := by
      nlinarith
    nlinarith
  have hlb : 2 * LevelStarExponents.lStar L ≤ L.sc.b := by nlinarith
  have hb' := Formalism.MainNotions.TwistedPlaces.b'_pos L
  have hq : L.sc.b / LevelStarExponents.lStar L * LevelStarExponents.lStar L = L.sc.b := div_mul_cancel₀ _ hls.ne'
  refine ⟨P.t_le_eta, he, hbl, hS.le, by linarith, h2, ?_⟩
  nlinarith
end GlobalTheory
