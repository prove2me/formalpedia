-- Prove2me | solution 1 for RootFieldNumerics.root_model_points_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:52.83238+00:00
-- url     : https://prove2.me/submissions/7401573f-b6ab-452f-8f8e-d7294e382c55

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_d0.hex_63.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelPointsIntegral
import Theorems.hex_17.hex_d3.Thm_RootFieldNumerics_GeoComb_degree_word
import Theorems.hex_e9.hex_e5.Thm_RootFieldNumerics_GeoComb_monoLines_word
import Theorems.hex_9a.hex_7e.Thm_RootFieldNumerics_GeoComb_map_prod_lin
import Theorems.hex_88.hex_12.Thm_RootFieldNumerics_GeoComb_linA_eq
import Theorems.hex_ce.hex_39.Thm_RootFieldNumerics_GeoComb_coef_mul
import Theorems.hex_a2.hex_d0.Thm_RootFieldNumerics_GeoComb_line_smooth
import Theorems.hex_8a.hex_54.Thm_RootFieldNumerics_GeoComb_line_deg
import Theorems.hex_d2.hex_19.Thm_RootFieldNumerics_GeoComb_geoFun_monomial
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_T_log_integral_multilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics
open GeoComb
namespace RootFieldNumerics
theorem _root_.solution : ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N) (t : ℝ) (lam : Fin (dimFl Ψ N) → Wt Ψ N) (s : Fin (dimFl Ψ N) → ℝ) (q : ℕ) (n : Fin (dimFl Ψ N) → Option (Ψ × Fin N) → ℤ), (∀ k j, (n k j : ℝ) = q * M.coef (lam k) (s k) j) → ptsIntegral M.P (fun k z => Real.log ((combLine (M.line t) (n k)).h z)) (fun _ => 1) = M.δ * (q : ℝ) ^ dimFl Ψ N * M.geoFun (∏ k, linA (lam k) (s k)) := by
  intro II hII Ψ _ N M t lam s q n hn
  classical
  have hP : IsArithVar M.P (dimFl Ψ N + 1) := M.arith
  have hsm : ∀ j, IsSmoothHerm (M.line t j) := line_smooth M t
  obtain ⟨hexp, hperm⟩ :=
    GlobalTheory.T.log_integral_multilinear II hII M.K M.ι M.P (dimFl Ψ N) (Option (Ψ × Fin N)) (M.line t) n hP hsm
  have hterm : ∀ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
      ptsIntegral M.P (fun k z => Real.log ((M.line t (w k)).h z)) (fun _ => 1) =
        M.δ * (M.kA : ℝ) ^ ((∑ k, Finsupp.single (w k) 1 : Option (Ψ × Fin N) →₀ ℕ) none) *
          M.geoMono (∑ k, Finsupp.single (w k) 1) := by
    intro w
    obtain ⟨σ, hσ⟩ := monoLines_word (M.line 1) w
    have hmono_sm : ∀ k, IsSmoothHerm (monoLines (M.line 1) (∑ k, Finsupp.single (w k) 1) (dimFl Ψ N) k) := by
      intro k
      rw [hσ k]
      exact line_smooth M 1 _
    rw [hperm (monoLines (M.line 1) (∑ k, Finsupp.single (w k) 1) (dimFl Ψ N)) (fun k => M.line t (w k))
      σ⁻¹ hmono_sm (fun k => hsm _)
      (fun k => by
        rw [hσ, show σ (σ⁻¹ k) = k by simp]
        exact line_deg M t 1 _)]
    have hδ : (M.δ : ℝ) ≠ 0 := by exact_mod_cast M.δ_pos.ne'
    have hk : (M.kA : ℝ) ≠ 0 := by exact_mod_cast M.kA_pos.ne'
    rw [RootModel.geoMono, if_pos (degree_word w)]
    field_simp
  rw [hexp]
  simp_rw [linA_eq]
  rw [map_prod_lin, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [hterm w, geoFun_monomial]
  have hc : (∏ k, (n k (w k) : ℝ)) *
      (M.kA : ℝ) ^ ((∑ k, Finsupp.single (w k) 1 : Option (Ψ × Fin N) →₀ ℕ) none) =
        (q : ℝ) ^ dimFl Ψ N * ∏ k, cf (lam k) (s k) (w k) := by
    rw [Finsupp.finset_sum_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp_rw [hn, mul_assoc, coef_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination ((M.δ : ℝ) * M.geoMono (∑ k, Finsupp.single (w k) 1)) * hc
end RootFieldNumerics
