-- Prove2me | solution 1 for GlobalTheory.ArcDetect.exists_fam_cfOf_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:46:43.40997+00:00
-- url     : https://prove2.me/submissions/b43776a7-6abe-4e91-b40f-77db585cee8e

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_0c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecEqOfSecBCIdOne
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FreqRealNonnegIntegral
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_24.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFjNeZeroAtSplitPoint
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
import Definitions.hex_af.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumReCmTypeEqHalfTrace
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArcStatement
import Definitions.hex_ee.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffNeZeroOfFourierJacobiArcDatumStatement
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataAtSplitIsotropicPointStatement
import Definitions.hex_0b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZero
import Theorems.hex_1e.hex_64.Thm_GlobalTheory_ArcDatumExists_exists_arcDatum
import Theorems.hex_b0.hex_5e.Thm_GlobalTheory_ArcDetect_detect_of_tie
import Theorems.hex_46.hex_19.Thm_GlobalTheory_ArcDetect_exists_place
import Theorems.hex_f3.hex_71.Thm_GlobalTheory_ArcDetect_exists_split
import Theorems.hex_ff.hex_b1.Thm_GlobalTheory_ArcDetect_laU_dominant
import Theorems.hex_3e.hex_d3.Thm_GlobalTheory_ArcDetect_sum_spread_le
import Theorems.hex_e7.hex_c0.Thm_GlobalTheory_ArcQ_nonempty_unfWit_of_isUnf
import Theorems.hex_af.hex_b4.Thm_GlobalTheory_FjFreq_freq_real_nonneg_integral
import Theorems.hex_fc.hex_d0.Thm_GlobalTheory_T_cmLetters_isLieBasis_along_arc
import Theorems.hex_fd.hex_f1.Thm_GlobalTheory_T_exists_cmArcData_at_splitIsotropicPoint
import Theorems.hex_3f.hex_90.Thm_GlobalTheory_TransvPrinc_transvIn_of_hasPrinc
import Theorems.hex_f2.hex_b3.Thm_GlobalTheory_sum_re_cmType_eq_half_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcDetect
theorem solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : Unf Xo c c.F.val.toRingHom r) (k : U.Comp) (Xx : DataX E r) (hX : Xx.toData = U.X k) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (a' : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (c₁ w : ℝ), ModelsAt Xo c → IsUnf U → l.A = 1 → 3 ≤ r → GlobalTheory.FrameNorm.HasPrinc U l.M → Dom a' n → (∀ k, ∀ gm ∈ (U.X k).Γ, (U.X k).χ (laU U a' n k) gm = 1) → 𝔄 ≠ 0 → Xx.Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ 𝔄, ∃ u ∈ Xx.L', v = a • u} → Xx.g = l.M → 0 < c₁ → ((absA Dw a' : ℝ) + (fdeg E : ℝ) * n + r ≤ w) → ∀ F ∈ sec Xo c a' n, (∀ k', rdU U F k' ∈ (U.X k').SS (laU U a' n k')) → rdU U F k ∉ (U.X k).SSgt (laU U a' n k) c₁ → ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (_ : Algebra c.F K₁) (d : ArcDatum Xo c K₁), Fam (nQ E r l.M Xx.NA Xx.NC c₁ w) (LaQ E r Dw.q l.M Xx.NA Xx.NC c₁ w) c₁ d ∧ cfOf d.yF d.μ d.jj F ≠ 0 := by
  intro hK E _ _ _ H Dw l Xo c r U k Xx hX 𝔄 a' n c₁ w hM hU hA hr hP hD hχ h𝔄 hΛ hg hc hw F hF hS hS'
  letI : Algebra (FractionRing ℂ) ℂ := FractionRing.liftAlgebra ℂ ℂ
  haveI : IsScalarTower ℂ (FractionRing ℂ) ℂ := FractionRing.isScalarTower_liftAlgebra ℂ ℂ
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : (0 : ℝ) ≤ (absA Dw a' : ℝ) + (fdeg E : ℝ) * n := by positivity
  obtain ⟨ξ, ν, x, lam, hξ, hν, hx, hsp, htor, hfj⟩ := exists_split (U.X k) Xx hX (laU U a' n k) (rdU U F k) c₁ w
    Dw.q l.M (hU.2.1 k).1 hg (laU_dominant U hD k) hc (by linarith)
    ((sum_spread_le (by omega) U hU a' n k).trans (by linarith)) (by linarith) (hχ k) (hS k) hS'
  obtain ⟨ν₀, hν1, hν2, hν3, hν4⟩ := GlobalTheory.FjFreq.freq_real_nonneg_integral E r (U.X k) _ _ (hS k).1 ξ hξ ν x hx hfj
  obtain rfl : ν = fun τ => (τ.1 ν₀).re := funext hν2
  rw [GlobalTheory.sum_re_cmType_eq_half_trace] at hν
  obtain ⟨Uw⟩ := GlobalTheory.ArcQ.nonempty_unfWit_of_isUnf E H Dw l Xo c _ r U hU
  have htv := GlobalTheory.TransvPrinc.transvIn_of_hasPrinc E H Dw l Xo c _ r U a' n hP hχ k
  obtain ⟨K₁, _, _, _, em, a, e, th, jj, s, hem, hs, htie⟩ := GlobalTheory.T.exists_cmArcData_at_splitIsotropicPoint hK E H Dw l Xo c r U Uw k ξ x Xx hX 𝔄
    _ _ c₁ lam (nQ E r l.M Xx.NA Xx.NC c₁ w) ν₀ hU hA hr hξ hx h𝔄 hΛ hsp le_rfl (Nat.succ_pos _) htor hν1 hν3
    (fun s h1 h2 => hν4 s h1 (htv ξ hξ s h1 h2)) hν
  obtain ⟨Wp, hWp⟩ := exists_place 2 Nat.prime_two
  obtain ⟨Y, hY, hYp⟩ := hM 2 Wp Nat.prime_two hWp
  obtain ⟨χ, W, -, hd⟩ := GlobalTheory.ArcDatumExists.exists_arcDatum hK.laws hK.laws2 E H Dw l Xo c K₁ Wp Y hY a
  obtain ⟨d, d1, d2, d3, d4, d5, -, d7, d8, d9⟩ := hd e
    (GlobalTheory.T.cmLetters_isLieBasis_along_arc hK E H Dw l Xo c K₁ a e th jj _ _ c₁ s _ _ Y χ W) th s.th_nz.ne_zero 0 jj
  obtain ⟨Wp', Y', a₁, χ', W', e', yF, th', i12, i3, mu, jj'⟩ := d
  dsimp only at d1 d2 d3 d4 d5 d7
  subst d1 d3 d7
  cases d2
  cases d4
  cases d5
  obtain ⟨mo, hmo⟩ := detect_of_tie hK ⟨Wp', Y', a₁, χ', W', e', yF, th', i12, i3, mu, jj'⟩ s em _ hem U Uw k ξ x a' n
    ⟨d8, d9, hYp⟩ rfl hU hP hD hχ hξ hx htie F hF (fun k' => (hS k').1) (by rw [hs]; exact hfj)
  exact ⟨K₁, _, _, _, ⟨Wp', Y', a₁, χ', W', e', yF, th', i12, i3, mo, jj'⟩, ⟨⟨d8, d9, hYp⟩, ⟨s⟩⟩, hmo⟩
