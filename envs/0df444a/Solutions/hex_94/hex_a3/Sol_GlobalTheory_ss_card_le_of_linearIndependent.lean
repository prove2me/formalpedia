-- Prove2me | solution 1 for GlobalTheory.ss_card_le_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:39.611328+00:00
-- url     : https://prove2.me/submissions/ca8614ab-c8f3-493b-9d11-6394832e8b68

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
import Theorems.hex_c7.hex_57.Thm_GlobalTheory_ss_finite_dimensional
import Theorems.hex_13.hex_59.Thm_GlobalTheory_CuspNet_rank_span_restrict_ss_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Topology
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
theorem _root_.solution (hM2 : MahlerCompactnessCriterion (E := E)) {r : ℕ} (X : DataX E r)
    (la : Wt X.Ψ r) :
    ∃ N : Finset (Frame X.Ψ r), (∀ y ∈ N, y ∈ X.dom) ∧
      (∀ P ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la P x ≤ 4 * X.pnorm la P y) ∧
      (∀ (ι : Type) (P : ι → Frame X.Ψ r → ℂ), (∀ i, P i ∈ X.SS la) →
        LinearIndependent ℂ (fun i => X.dom.domRestrict (P i)) → Cardinal.mk ι ≤ N.card) ∧
      FiniteDimensional ℂ (Submodule.span ℂ
        ((fun P : Frame X.Ψ r → ℂ => X.dom.domRestrict P) '' X.SS la)) ∧
      Module.finrank ℂ (Submodule.span ℂ
        ((fun P : Frame X.Ψ r → ℂ => X.dom.domRestrict P) '' X.SS la)) ≤ N.card := by
  obtain ⟨N, hN, hb⟩ := ss_finite_dimensional hM2 X la
  have hrk := CuspNet.rank_span_restrict_ss_le X.toData la N hN hb
  refine ⟨N, hN, hb, fun ι P hP hli => ?_, ?_, Module.finrank_le_of_rank_le hrk⟩
  · refine le_trans ?_ hrk
    have h : LinearIndependent ℂ (fun i => (⟨X.dom.domRestrict (P i),
        Submodule.subset_span ⟨P i, hP i, rfl⟩⟩ : Submodule.span ℂ
          ((fun P : Frame X.Ψ r → ℂ => X.dom.domRestrict P) '' X.SS la))) :=
      LinearIndependent.of_comp (Submodule.subtype _) hli
    exact h.cardinal_le_rank
  · exact Module.rank_lt_aleph0_iff.1 (hrk.trans_lt (Cardinal.natCast_lt_aleph0))
end GlobalTheory
