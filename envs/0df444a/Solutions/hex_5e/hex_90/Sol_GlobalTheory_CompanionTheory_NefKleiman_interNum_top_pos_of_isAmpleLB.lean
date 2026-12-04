-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NefKleiman.interNum_top_pos_of_isAmpleLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:14:13.63862+00:00
-- url     : https://prove2.me/submissions/e954177d-0a24-49e5-a3d0-97b0de675448

import Mathlib
import Definitions.hex_04.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_NefPsEffUpTo
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySubsingletonCohAmplePsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
import Theorems.hex_c4.hex_b1.Thm_GlobalTheory_CompanionTheory_NefKleiman_eventually_eval_neg_of_coeff_neg
import Theorems.hex_f9.hex_3d.Thm_GlobalTheory_DiffVanish_exists_polynomial_chi_twistZ
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_IsAmpleLB_isBig
import Theorems.hex_2a.hex_86.Thm_GlobalTheory_diffVanish_chiPic_of_isProjOver
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory.CompanionTheory.NefKleiman
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefKleiman
namespace GlobalTheory.CompanionTheory.NefKleiman
theorem _root_.solution : ∀ (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X]
    [Algebra k Γ(X, ⊤)] (hp : IsProjOver (strHom k X)) (n : ℕ)
    (hd : topologicalKrullDim X = (n : WithBot ℕ∞)) (A : LB X) (hA : IsAmpleLB A),
    0 < interNum k (GlobalTheory.structureModule X) (fun _ : Fin n => A) := by
  intro k _ X _ _ hp n hd A hA
  have hv := diffVanish_chiPic_of_isProjOver (d := n) (algebraMap_eq_strHom k X)
    (structureModule X) hp (by rw [suppDim_structureModule, hd])
  obtain ⟨p, hdeg, heval, hcoeff⟩ := hv.exists_polynomial_chi_twistZ ℝ hA.isLB
  obtain ⟨D, hD, c, hc, hfreq⟩ := (IsAmpleLB.isBig k X hp A hA).growth
  have hDn : D = n := by
    rw [hd] at hD
    exact_mod_cast hD.symm
  subst hDn
  have hser := eventually_subsingleton_coh_twistZ_of_isProjOver (algebraMap_eq_strHom k X)
    (structureModule X) hp hA
  have hchi : ∀ᶠ m : ℕ in atTop, (lbH0 k (lbPow A m) : ℝ) = p.eval (m : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hser] with m hm
    have h1 := heval (m : ℤ)
    have h2 := chi_eq_hdim_zero k hm
    push_cast at h1
    rw [h1, h2]
    rfl
  by_contra hneg
  push_neg at hneg
  have hcD : p.coeff D ≤ 0 := by
    rw [hcoeff]
    have : ((interNum k (structureModule X) fun _ : Fin D => A : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hneg
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  have hq := eventually_eval_neg_of_coeff_neg (p - Polynomial.C c * Polynomial.X ^ D) D
    ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg
      ((Polynomial.natDegree_C_mul_X_pow_le c D))))
    (by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      linarith)
  obtain ⟨m, h1, h2, h3⟩ := (hfreq.and_eventually (hchi.and hq)).exists
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h3
  linarith
end GlobalTheory.CompanionTheory.NefKleiman
