-- Prove2me | solution 1 for GlobalTheory.WeilM.SplitModel.isWeilPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:34:26.023707+00:00
-- url     : https://prove2.me/submissions/4f95c42d-4a73-4308-a6f7-19632edb2d97

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_52.hex_ec.Thm_GlobalTheory_WeilM_SplitModel_isWeilB
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_WeilM_IsUWeilB_isWeilB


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
theorem _root_.solution (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (χA χB : (K × K)ˣ →* Circle)
    (hA : ResEtaPow (R := K) (E := K × K) ⊥ χA 1) (hB : ResEtaPow (R := K) (E := K × K) ⊥ χB 1) :
    IsWeilPair (sw K) (sbClass K) ψ (xi K) (J₁ K) (J₁ K) (darb (J₁ K) herm_one) χA χB
      ((om (lamOf χB) (J₁ K)).noncommCoprod (om (lamOf χA) (J₁ K)) (om_comm _ _)) := by
  refine ⟨?_, darb (J₁ K) herm_one, fun x => ?_, ?_⟩
  · rw [MonoidHom.noncommCoprod_comp_inr]; exact isWeilB ψ hψ χA hA
  · congr 1
  · rw [MonoidHom.noncommCoprod_comp_inl]; exact isWeilB ψ hψ χB hB
end GlobalTheory.WeilM.SplitModel
