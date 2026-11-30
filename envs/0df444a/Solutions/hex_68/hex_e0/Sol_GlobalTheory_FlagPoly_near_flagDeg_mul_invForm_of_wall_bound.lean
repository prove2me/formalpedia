-- Prove2me | solution 1 for GlobalTheory.FlagPoly.near_flagDeg_mul_invForm_of_wall_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:46:41.695057+00:00
-- url     : https://prove2.me/submissions/54275975-308e-4487-99a8-de2e57fc6ded

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_7d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariantStatement
import Definitions.hex_f3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminantStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultiple
import Theorems.hex_42.hex_85.Thm_GlobalTheory_FlagPoly_ev_invForm_scale
import Theorems.hex_68.hex_de.Thm_GlobalTheory_T_antisymmetric_discriminant_invariant
import Theorems.hex_49.hex_c8.Thm_GlobalTheory_T_flag_degree_eq_discriminant_multiple
import Theorems.hex_0d.hex_c5.Thm_GlobalTheory_T_small_on_walls_near_discriminant
import Theorems.hex_c2.hex_4e.Thm_GlobalTheory_T_wall_set_compact_dominant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ), 1 ≤ j → j < N → ∃ C : ℝ, 0 < C ∧ ∀ (P h : Pol ι N) (vol e : ℝ), 0 < vol → 0 ≤ e → P.IsHomogeneous (dimFl ι N + 1) → h.IsHomogeneous (dimFl ι N + 1) → AntiL j (P - MvPolynomial.C vol * h) → (∀ τ lam, Dom lam → GapZero j τ lam → ev lam h = 0) → (∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), |ev lam P| ≤ e) → ∃ (al be : ι → ℝ) (E : Pol ι N), E.IsHomogeneous (dimFl ι N + 1) ∧ CoefLe E (C * e) ∧ ∀ lam, ev lam P = vol * (ev lam h + ((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ev lam (invForm j al be)) + ev lam E := by
  intro ι _ _ N j hj hjN
  obtain ⟨K, hK, hlem⟩ := GlobalTheory.T.small_on_walls_near_discriminant ι N j hj hjN
  obtain ⟨c, hc, hdeg⟩ := GlobalTheory.T.flag_degree_eq_discriminant_multiple ι N
  refine ⟨K, hK, ?_⟩
  intro P h vol e hvol he hP hh hanti hzero hwall
  have hR : (P - MvPolynomial.C vol * h).IsHomogeneous (dimFl ι N + 1) := hP.sub (hh.C_mul vol)
  have hevR : ∀ lam, ev lam (P - MvPolynomial.C vol * h) = ev lam P - vol * ev lam h := by
    intro lam
    simp only [ev, map_sub, map_mul, eval_C]
  obtain ⟨al, be, hco⟩ := hlem (P - MvPolynomial.C vol * h) e he hR hanti (by
    intro τ lam hlam
    rw [hevR, hzero τ lam ((GlobalTheory.T.wall_set_compact_dominant ι N j τ hj hjN).2.1 lam hlam) hlam.2.1]
    simpa using hwall τ lam hlam)
  have hD : (0 : ℝ) < (dimFl ι N : ℝ) + 1 := by positivity
  refine ⟨fun τ => (vol * ((dimFl ι N : ℝ) + 1) * c)⁻¹ * al τ,
    fun τ => (vol * ((dimFl ι N : ℝ) + 1) * c)⁻¹ * be τ,
    P - MvPolynomial.C vol * h - delPol ι N * invForm j al be,
    hR.sub (GlobalTheory.T.antisymmetric_discriminant_invariant ι N j al be).2, hco, ?_⟩
  intro lam
  rw [ev_invForm_scale, hdeg lam]
  have : ev lam (P - MvPolynomial.C vol * h - delPol ι N * invForm j al be)
      = ev lam P - vol * ev lam h - ev lam (delPol ι N) * ev lam (invForm j al be) := by
    simp only [ev, map_sub, map_mul, eval_C]
  rw [this]
  field_simp
  ring
end GlobalTheory.FlagPoly
