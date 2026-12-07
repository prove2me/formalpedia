-- Prove2me | solution 1 for PositivityTheory.ThKW.LatB.split_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:09.226479+00:00
-- url     : https://prove2.me/submissions/ec88bd2a-f2f3-46fd-b102-bc9cd978528c

import Definitions.hex_5e.hex_6d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepB_A
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeNotDvdRelIndexSplitPlace
import Definitions.hex_3e.hex_3a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBS
import Theorems.hex_48.hex_e5.Thm_PositivityTheory_ThKW_LatB_fin_of_place
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.IndefR.DatumF GlobalTheory.FinLatF GlobalTheory.FinWeil
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)}
namespace PositivityTheory.ThKW.LatB
theorem _root_.solution {e : AEF F E} (he : IsSplitIdemF σ e) :
    (algebraMap (AF F) (AEF F E) (pairA F 0 1) * e = e) ∧
      (algebraMap (AF F) (AEF F E) (pairA F 0 1) * cAF σ e = cAF σ e) ∧ cAF σ e * cAF σ e = cAF σ e := by
  obtain ⟨hee, hec, v, ε, ⟨α, rfl, -⟩, hs⟩ := he
  have hce : cAF σ e * cAF σ e = cAF σ e := by rw [← map_mul, hee]
  refine ⟨fin_of_place (α := α) ?_, fin_of_place (α := α) ?_, hce⟩
  · rw [← hs, add_mul, hee, mul_comm, hec, add_zero]
  · rw [← hs, add_mul, hec, hce, zero_add]
end PositivityTheory.ThKW.LatB
