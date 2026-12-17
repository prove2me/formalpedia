-- Prove2me | solution 1 for GlobalTheory.CovHt.denseBoundedHtAb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:20.105954+00:00
-- url     : https://prove2.me/submissions/561816e4-56ca-45cb-868b-3aeac06db13d

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePointsStatement
import Definitions.hex_ac.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValuesStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseClosedPointsBoundedHeight
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_Mean4O_Setup_CoreWith_ab_eq
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_Mean4O_Setup_Core_ample_ab
import Theorems.hex_30.hex_04.Thm_GlobalTheory_T_dense_points_regular_bounded_values
import Theorems.hex_32.hex_c1.Thm_GlobalTheory_T_regular_functions_bound_close_points
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CovHt
namespace GlobalTheory.CovHt
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ c : O.s.Comp,
    ∃ S : Set (O.var c).X, (∀ b ∈ S, IsClosed ({b} : Set (O.var c).X)) ∧ Dense S ∧
      ∃ C : ℝ, ∀ b ∈ S, (O.met.ab c).ht b ≤ C := by
  intro _ _ D O hO c
  have hamp := hO.ample_ab c
  obtain ⟨x, P, h⟩ := hO
  have e := h.ab_eq
  have hmod : ∃ (M : Model (O.var c)) (L : GlobalTheory.HermLB M.p) (q : ℕ+), (O.met.ab c).Induced M L q 0 := by
    obtain ⟨M, L, q, hi, -⟩ := P.ab_model c
    exact ⟨M, L, q, e ▸ hi⟩
  have hsm : ∀ σ, (cxSt D.what₂.LL).mSmooth (O.var c) σ (O.met.ab c).D ((O.met.ab c).m σ) := by
    rw [e]; exact P.ab_smooth c
  obtain ⟨N, f, hU, hK⟩ := GlobalTheory.T.regular_functions_bound_close_points _ _ _ (O.met.ab c) hamp hmod hsm
  obtain ⟨S, hcl, hd, hreg, a, b, hb, hloc⟩ := GlobalTheory.T.dense_points_regular_bounded_values _ (O.var c) N f hU
  obtain ⟨K, hK'⟩ := hK a b hb
  exact ⟨S, hcl, hd, K, fun y hy => hK' y (hcl y hy) (hreg y hy) (hloc y hy).1 (hloc y hy).2⟩
end GlobalTheory.CovHt
