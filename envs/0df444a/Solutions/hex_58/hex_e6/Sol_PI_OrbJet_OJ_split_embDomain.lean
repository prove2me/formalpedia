-- Prove2me | solution 1 for PI.OrbJet.OJ.split_embDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:55.536495+00:00
-- url     : https://prove2.me/submissions/8552feb4-74d0-4d70-9a64-a1e603929f3a

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}
namespace PI.OrbJet.OJ
theorem _root_.solution (φ : Lt ↪ Lt') (μ : XZ Lt N0 N1 →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.embDomain (xzEmb φ) μ) =
      (Finsupp.embDomain (pEmb φ (ℕ × Fin N0)) (Finsupp.sumFinsuppEquivProdFinsupp μ).1,
        Finsupp.embDomain (pEmb φ (Fin N0 × Fin N1)) (Finsupp.sumFinsuppEquivProdFinsupp μ).2) := by
  refine Prod.ext ?_ ?_
  · ext y
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    by_cases hy : y ∈ Set.range (pEmb φ (ℕ × Fin N0))
    · obtain ⟨y0, rfl⟩ := hy
      rw [Finsupp.embDomain_apply_self, Finsupp.fst_sumFinsuppEquivProdFinsupp,
        show (Sum.inl (pEmb φ (ℕ × Fin N0) y0) : XZ Lt' N0 N1) = xzEmb φ (Sum.inl y0) from rfl,
        Finsupp.embDomain_apply_self]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hy, Finsupp.embDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inl x => exact hy ⟨x, Sum.inl_injective hx⟩
      | inr x => cases hx
  · ext y
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases hy : y ∈ Set.range (pEmb φ (Fin N0 × Fin N1))
    · obtain ⟨y0, rfl⟩ := hy
      rw [Finsupp.embDomain_apply_self, Finsupp.snd_sumFinsuppEquivProdFinsupp,
        show (Sum.inr (pEmb φ (Fin N0 × Fin N1) y0) : XZ Lt' N0 N1) = xzEmb φ (Sum.inr y0) from rfl,
        Finsupp.embDomain_apply_self]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hy, Finsupp.embDomain_of_notMem_range]
      rintro ⟨x, hx⟩
      cases x with
      | inl x => cases hx
      | inr x => exact hy ⟨x, Sum.inr_injective hx⟩
end PI.OrbJet.OJ
