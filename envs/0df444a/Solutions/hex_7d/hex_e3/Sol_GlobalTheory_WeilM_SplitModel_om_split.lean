-- Prove2me | solution 1 for GlobalTheory.WeilM.SplitModel.om_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:29.809325+00:00
-- url     : https://prove2.me/submissions/c9b6a48a-ff33-4144-b2ee-b43c9df2e637

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_b3.hex_15.Thm_GlobalTheory_WeilM_SplitModel_om_impl
import Theorems.hex_67.hex_d5.Thm_GlobalTheory_WeilM_SplitModel_mem_sp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Invertible (2 : K)]
variable [Fintype K]
variable [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K]
namespace GlobalTheory.WeilM.SplitModel
theorem _root_.solution (ψ : AddChar K ℂ) (lam : Kˣ →* ℂ) (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) :
    IsSplitting (sbClass K) ψ (darb J hJ) (actB (sw K)) (om lam J) :=
  ⟨fun _ _ _ => mem_sp _ _, fun g w φ _ => om_impl ψ lam J hJ g w φ, fun _ _ _ => Set.mem_univ _⟩
end GlobalTheory.WeilM.SplitModel
