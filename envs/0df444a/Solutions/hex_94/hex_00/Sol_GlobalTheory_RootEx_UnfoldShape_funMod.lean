-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.funMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:28.738242+00:00
-- url     : https://prove2.me/submissions/45423c69-24dc-43e8-a3a6-0fc6780740af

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
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_RootEx_UnfoldShape_suppIn_opE
import Theorems.hex_2e.hex_da.Thm_GlobalTheory_RootEx_UnfoldShape_periodicMod_opE
import Theorems.hex_eb.hex_0e.Thm_GlobalTheory_RootEx_UnfoldShape_formula
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_RootEx_UnfoldShape_psi_pow_ringChar
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_RootEx_ChainLattice_isLattice_chainLat_and_comap
import Theorems.hex_98.hex_d0.Thm_GlobalTheory_RootEx_UnfoldShape_exists_isReps_of_fg
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_RootEx_UnfoldShape_mem_chainLat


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
theorem _root_.solution {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1)
    {ν : Measure k} (hν : IsUnitVol ν) (L' : Submodule 𝒪[k] (n' → k)) : FunMod ϖ ψ ν n c L' := by
  classical
  intro L hL Ψ _ hS hP
  have h0 := coe_ne_zero hϖ
  have hT : ∃ T : Fin c → Finset (n ⊕ Fin c → k),
      ∀ i, IsReps ϖ (chainLat ϖ c L ⊓ Yle k n c (i.val + 1)) (T i) := by
    have := fun i : Fin c => GlobalTheory.RootEx.UnfoldShape.exists_isReps_of_fg k _ ϖ hϖ (chainLat ϖ c L ⊓ Yle k n c (i.val + 1))
      (Submodule.FG.of_le ((GlobalTheory.RootEx.ChainLattice.isLattice_chainLat_and_comap k n c).1 ϖ h0 L hL).fg inf_le_left)
    choose T hT using this
    exact ⟨T, hT⟩
  refine ⟨suppIn_opE ψ ν hS, periodicMod_opE ψ ν hP, hT, fun hle =>
    ⟨fun T hT x₀ hx => formula hϖ hψ hν hL hle hS hP T hT x₀ hx, fun x₀ => ?_⟩⟩
  by_cases hx : MapsInto x₀ L' L
  · obtain ⟨T, hT⟩ := hT
    refine ⟨_, sum_mem fun w hw => ?_, formula hϖ hψ hν hL hle hS hP T hT x₀ hx⟩
    refine mul_mem (Subring.subset_closure (Or.inr ⟨_, rfl⟩)) (Subring.subset_closure (Or.inl ?_))
    rw [Set.mem_setOf_eq, ← map_pow, ← Circle.coe_pow, psi_pow_ringChar hϖ hψ, Circle.coe_one, map_one]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := (mem_chainLat.1 ((hT i).1 _ (Fintype.mem_piFinset.1 hw i)).1).2 i
    rw [ha, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]
    exact a.2
  · refine ⟨0, zero_mem _, ?_⟩
    rw [mul_zero]
    by_contra h
    exact hx (suppIn_opE ψ ν hS x₀ h)
end GlobalTheory.RootEx.UnfoldShape
