-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.inj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:22.26289+00:00
-- url     : https://prove2.me/submissions/d96b2564-0696-4997-98fd-7a42b1f0f52e

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
import Theorems.hex_a2.hex_61.Thm_CrystallineSemistableComparison_HT_top_ne
import Theorems.hex_b8.hex_47.Thm_CrystallineSemistableComparison_HT_conn0
import Theorems.hex_4f.hex_80.Thm_CrystallineSemistableComparison_HT_reduce
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual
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
theorem _root_.solution (P : HTPre l K) (E : EtSide (Model.Sm (l := l) (K := K))) (hT : KTop) (hF : KForm)
    (h1 : ∀ M : Model l K, ∃ v : M.T 0, ∀ k, v.lev k = GlobalTheory.EtC.one (l ^ k) M.spc) :
    ∀ M : Model l K, M.Sm → (∀ n, P.Inj M n) ∧ ∀ d, M.Conn d → P.Top M d := by
  have hne := fun (M : Model l K) (hM : M.Sm) d (hc : M.Conn d) => (h1 M).elim fun o ho => top_ne P E hT hF hM o ho d hc
  intro M hM
  refine ⟨reduce P E (fun M hM d hc n => ?_) M hM, fun d hc => ?_⟩
  · intro k b z hz
    have hD := E.dual M hM d hc
    by_cases hn : 2 * d < n
    · have := hD.1 n hn
      exact funext fun i => absurd (Subsingleton.elim (b i) 0) (b.ne_zero i)
    · exact conn0 P hM hD (hne M hM d hc) n (2 * d - n) (by omega) b z fun p q _ => Or.inl (hz p)
  · intro k b z hz
    refine conn0 P hM (E.dual M hM d hc) (hne M hM d hc) (2 * d) 0 rfl b z fun p q h => ?_
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · obtain rfl : p = d := h
      exact Or.inl hz
    · exact Or.inr hq
end CrystallineSemistableComparison.HT
