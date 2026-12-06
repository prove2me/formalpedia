-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.top_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:43:24.176593+00:00
-- url     : https://prove2.me/submissions/bde9706c-f941-419a-8e4a-0b49536f1de9

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
import Theorems.hex_b1.hex_bb.Thm_CrystallineSemistableComparison_HT_pure_pow
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_a7.hex_02.Thm_CrystallineSemistableComparison_Pb_isO1_etale
import Theorems.hex_b4.hex_fe.Thm_CrystallineSemistableComparison_Pb_isO1_exists
import Theorems.hex_c3.hex_83.Thm_CrystallineSemistableComparison_Pb_isTwistingSheaf_pullback
import Theorems.hex_82.hex_d8.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheaf_isTwistingSheaf_pullback
import Theorems.hex_87.hex_86.Thm_GlobalTheory_CompanionTheory_RootsC_rootsEx
import Theorems.hex_b6.hex_0d.Thm_P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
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
theorem _root_.solution (P : HTPre l K) (E : EtSide (Model.Sm (l := l) (K := K))) (hT : KTop) (hF : KForm) {M : Model l K} (hM : M.Sm)
    (o : M.T 0) (ho : ∀ k, o.lev k = GlobalTheory.EtC.one (l ^ k) M.spc) (d : ℕ) (hc : M.Conn d) :
    ∃ (v : M.V (2 * d)) (φ : Module.Dual K (Hdg M.q d (2 * d))), P.h M d (2 * d) v φ ≠ 0 := by
  have := hc.1
  have := hc.2
  obtain ⟨D, hD⟩ := Pb.isO1_exists M.p hM.1.1
  have hK : Pb.IsTautologicalLine M.q (genD D) := Pb.isTwistingSheaf_pullback (OK l K).subtype M.p D hD
  have he := Pb.isO1_etale hD
  obtain ⟨N, i, -, -, hi⟩ := hD
  have hs := Pb.sSup_𝒱D D N i hi
  obtain ⟨r⟩ := GlobalTheory.CompanionTheory.RootsC.rootsEx l
  obtain ⟨hv, c, hcc, -⟩ := P.first_chern_class_exists M hM D he hs
  obtain ⟨v, hv⟩ := hv r
  obtain ⟨w, hw⟩ := pure_pow P E hF hM o ho (P.c1 M hM D he hs r v c hv hcc) d
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (hT M.q d _ hK c hcc)
  exact ⟨_, φ, by rw [hw.1, hφ, map_one]; exact one_ne_zero⟩
end CrystallineSemistableComparison.HT
