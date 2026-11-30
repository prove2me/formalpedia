-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.measurableSet_perLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:17.927339+00:00
-- url     : https://prove2.me/submissions/4afee9fb-b07c-43c2-b0ef-c1b566379366

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_21.hex_57.Thm_GlobalTheory_RootEx_UnfoldShape_relIndex_mul_mulVol
import Theorems.hex_a1.hex_ed.Thm_GlobalTheory_RootEx_UnfoldShape_continuous_col
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_RootEx_ChainLattice_isLattice_chainLat_and_comap
import Theorems.hex_38.hex_ef.Thm_GlobalTheory_RootEx_LatOpen_isOpen_and_relIndex_ne_zero
import Theorems.hex_5f.hex_0f.Thm_GlobalTheory_RootEx_UnfoldShape_mem_perLat
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution {ϖ : 𝒪[k]} (h0 : (ϖ : k) ≠ 0) {L : Submodule 𝒪[k] (n → k)}
    (hL : Submodule.IsLattice k L) :
    MeasurableSet (perLat ϖ n' c L : Set ({rs : (n ⊕ Fin c) × (n' ⊕ Fin (c + 1)) // Free 1 rs} → k)) := by
  have := secondCountable k
  have ho := (GlobalTheory.RootEx.LatOpen.isOpen_and_relIndex_ne_zero k _ _ ((GlobalTheory.RootEx.ChainLattice.isLattice_chainLat_and_comap k n c).1 ϖ h0 L hL)).1
  have : (perLat ϖ n' c L : Set ({rs : (n ⊕ Fin c) × (n' ⊕ Fin (c + 1)) // Free 1 rs} → k)) = ⋂ i : Fin c,
      (fun e => (ϖ : k) ^ (i.val + 1) • col (n' := n') e i) ⁻¹' (chainLat ϖ c L : Set (n ⊕ Fin c → k)) := by
    ext e
    simp only [SetLike.mem_coe, mem_perLat, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => ho.preimage ((continuous_col (n := n) (n' := n') i).const_smul ((ϖ : k) ^ (i.val + 1)))).measurableSet
end GlobalTheory.RootEx.UnfoldShape
