-- Prove2me | solution 1 for GlobalTheory.UpTie.finrank_domSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:01:36.627486+00:00
-- url     : https://prove2.me/submissions/8a0b435b-f6b9-4935-9978-6c0975e95d92

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_81.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomial
import Theorems.hex_7c.hex_ef.Thm_GlobalTheory_UpTie_exists_bddSec_of_mem_domSpan
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_UpperModel_upper
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa), FiniteDimensional ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) ∧ Module.finrank ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) ≤ Fl.δ * (Xa.T + 2 * nd X + 6).choose (nd X) := by
  intro E _ _ _ r X Xa Fl
  have hr : Module.rank ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) ≤
      ((Fl.δ * (Xa.T + 2 * nd X + 6).choose (nd X) : ℕ) : Cardinal) := by
    refine rank_le fun s hs => ?_
    have hs' := (hs.map' _ (Submodule.ker_subtype _)).comp s.equivFin.symm s.equivFin.symm.injective
    choose f hf hfe using fun q : Fin s.card =>
      exists_bddSec_of_mem_domSpan X _ (s.equivFin.symm q).1.2
    refine GlobalTheory.UpperModel.upper E r X Xa Fl s.card f hf fun u hu => ?_
    funext q
    refine Fintype.linearIndependent_iff.1 hs' u ?_ q
    funext x
    simp only [Function.comp, Submodule.subtype_apply, hfe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    by_cases hx : x ∈ X.dom
    · simpa [hx] using hu x hx
    · simp [hx]
  exact ⟨Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le hr⟩
