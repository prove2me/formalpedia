-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GrNorm.exists_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:12:16.001397+00:00
-- url     : https://prove2.me/submissions/a3e747aa-3755-45ca-b467-e07670470782

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Theorems.hex_a0.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_coeff_of_mem_flagStep
import Theorems.hex_98.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_coeff_eq_of_li
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GrNorm
open scoped ComplexOrder Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.GrNorm
theorem _root_.solution (A : Subring Ω) {b b' : Fin r → E} (hb : LinearIndependent Ω b)
    (hm : ∀ k, b' k ∈ Submodule.span A (Set.range b)) (hf : ∀ k : Fin r, b' k ∈ flagStep Ω b (k + 1)) :
    ∃ P : Fin r → Fin r → A, (∀ k, b' k = ∑ l, (P l k : Ω) • b l) ∧ ∀ l k, k < l → P l k = 0 := by
  have h1 : ∀ k, ∃ c : Fin r → A, ∑ l, c l • b l = b' k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (hm k)
  choose c hc using h1
  have h2 : ∀ k l, (c k l : Ω) • b l = c k l • b l := fun _ _ => rfl
  refine ⟨fun l k => c k l, fun k => ?_, fun l k hkl => ?_⟩
  · rw [← hc k]
    exact Finset.sum_congr rfl fun l _ => rfl
  · obtain ⟨d, hd, hx⟩ := exists_coeff_of_mem_flagStep (hf k)
    have e : (fun l => (c k l : Ω)) = d := coeff_eq_of_li hb (by rw [← hx, ← hc k]; rfl)
    have : (c k l : Ω) = 0 := by
      rw [congrFun e l]
      exact hd l hkl
    exact Subtype.ext this
end GlobalTheory.CompanionTheory.Ar.GrNorm
