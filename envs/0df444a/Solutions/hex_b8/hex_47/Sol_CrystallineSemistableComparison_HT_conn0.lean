-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.conn0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:43:23.605929+00:00
-- url     : https://prove2.me/submissions/403fec31-68c4-41f2-9e8c-84ce24d7ec4e

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
import Theorems.hex_0d.hex_41.Thm_CrystallineSemistableComparison_HT_key0
import Theorems.hex_5b.hex_0f.Thm_CrystallineSemistableComparison_HT_coords0
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (P : HTPre l K) {M : Model l K} (hM : M.Sm) {d : ℕ} (hD : M.Dual d)
    (hne : ∃ (v : M.V (2 * d)) (φ : Module.Dual K (Hdg M.q d (2 * d))), P.h M d (2 * d) v φ ≠ 0) (n j : ℕ) (hj : n + j = 2 * d)
    {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V n)) (z : Fin a → ℂ_[l])
    (hz : ∀ p q, p + q = d → (∀ ψ, ∑ k, z k * P.h M p n (b k) ψ = 0) ∨ j < q) : z = 0 := by
  obtain ⟨r, g, hg, htr, hspan⟩ := hD.2 n j hj
  obtain ⟨v, φ, hu⟩ : ∃ (v : M.V (n + j)) (φ : Module.Dual K (Hdg M.q d (n + j))), P.h M d (n + j) v φ ≠ 0 := by
    have key : ∀ k, k = 2 * d → ∃ (v : M.V k) (φ : Module.Dual K (Hdg M.q d k)), P.h M d k v φ ≠ 0 := by
      rintro k rfl
      exact hne
    exact key _ hj
  have hv : v ∈ Submodule.span ℚ_[l] (Set.range g) := by rw [hg]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[l]).mp hv
  obtain ⟨s0, hs0⟩ : ∃ s, P.h M d (n + j) (g s) φ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    rw [← hc, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_eq_zero fun s _ => by rw [P.lin, hall, mul_zero]
  have hall : ∀ s, P.h M d (n + j) (g s) φ ≠ 0 := by
    intro s h0
    obtain ⟨σ, ζ, -, he⟩ := htr s0 s
    have := P.equi M hM d (n + j) σ (g s0) φ
    rw [he, P.lin, h0, mul_zero, mul_zero] at this
    exact hs0 ((map_eq_zero_iff _ (GaloisFrobeniusFixed.σC σ.1).injective).1 this.symm)
  refine coords0 (qC l) _ hspan b z ?_
  rintro f ⟨s, y, hf⟩
  exact (mul_eq_zero.mp (key0 P hM b z hz (g s) y f hf φ)).resolve_right (hall s)
end CrystallineSemistableComparison.HT
