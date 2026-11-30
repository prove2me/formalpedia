-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.vol_perLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:52.613781+00:00
-- url     : https://prove2.me/submissions/2108d5ba-5929-40cb-aac9-b094319c3159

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
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_74.hex_11.Thm_GlobalTheory_RootEx_UnfoldShape_measurableSet_perLat
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_RootEx_UnfoldShape_volFree_invariant
import Theorems.hex_38.hex_ef.Thm_GlobalTheory_RootEx_LatOpen_isOpen_and_relIndex_ne_zero
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_RootEx_PerIndex_relIndex_perLat
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_RootEx_UnfoldShape_mem_chainLat
import Theorems.hex_2e.hex_fa.Thm_GlobalTheory_RootEx_UnfoldShape_volFree_perLat_stdLat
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
@[to_additive p2mRestoredAdd]
private theorem p2mRestoredMul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H L : Subgroup G) (hHL : H ≤ L) [(H.subgroupOf L).FiniteIndex]
    (hH : MeasurableSet (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (H.relIndex L : ENNReal) * μ H = μ L := by
  obtain ⟨s, hs, -⟩ := (H.subgroupOf L).exists_isComplement_left 1
  have hs' : Finite s := hs.finite_left_iff.mpr inferInstance
  have hU : (⋃ a : s, (a.val : L) • (H : Set G)) = (L : Set G) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_smul_set, SetLike.mem_coe]
    constructor
    · rintro ⟨a, h, hh, rfl⟩
      exact L.mul_mem a.val.2 (hHL hh)
    · intro hx
      obtain ⟨⟨b, h⟩, hbh, -⟩ := hs.existsUnique ⟨x, hx⟩
      refine ⟨b, (h.val : G), Subgroup.mem_subgroupOf.mp h.2, ?_⟩
      have := congrArg Subtype.val hbh
      exact this
  have hdisj : Pairwise (Function.onFun Disjoint fun a : s => (a.val : L) • (H : Set G)) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, hh1, rfl⟩ ⟨h2, hh2, he⟩
    apply hab
    have hh1' : (⟨h1, hHL hh1⟩ : L) ∈ H.subgroupOf L := Subgroup.mem_subgroupOf.mpr hh1
    have hh2' : (⟨h2, hHL hh2⟩ : L) ∈ H.subgroupOf L := Subgroup.mem_subgroupOf.mpr hh2
    have e : (a.val : L) * ⟨h1, hHL hh1⟩ = (b.val : L) * ⟨h2, hHL hh2⟩ := Subtype.ext he.symm
    have := (hs.existsUnique ((a.val : L) * ⟨h1, hHL hh1⟩)).unique
      (y₁ := (a, ⟨_, hh1'⟩)) (y₂ := (b, ⟨_, hh2'⟩)) rfl e.symm
    exact congrArg Prod.fst this
  calc (H.relIndex L : ENNReal) * μ H = ∑' a : s, μ ((a.val : L) • (H : Set G)) := by
        simp [measure_smul, hs.encard_left, Subgroup.relIndex]
    _ = μ (⋃ a : s, (a.val : L) • (H : Set G)) :=
        (measure_iUnion hdisj fun a => hH.const_smul _).symm
    _ = μ L := by rw [hU]
#print axioms p2mRestoredMul
#print axioms p2mRestoredAdd

theorem _root_.solution {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ν : Measure k} (hν : IsUnitVol ν)
    {L : Submodule 𝒪[k] (n → k)} (hL : Submodule.IsLattice k L) (hle : L ≤ stdLat k n) :
    volFree ν n n' c (perLat ϖ n' c L) ≠ ⊤ ∧ (((volFree ν n n' c).real (perLat ϖ n' c L) : ℝ) : ℂ) =
      (resCard k : ℂ) ^ expo c (Fintype.card n) /
        (L.toAddSubgroup.relIndex (stdLat k n).toAddSubgroup : ℂ) ^ c := by
  have := hν.1
  have := secondCountable k
  have := volFree_invariant (n := n) (n' := n') (c := c) ν
  have h0 := coe_ne_zero hϖ
  have hi := (GlobalTheory.RootEx.LatOpen.isOpen_and_relIndex_ne_zero k n L hL).2
  have hidx := GlobalTheory.RootEx.PerIndex.relIndex_perLat k n n' c ϖ h0 L
  have hbox := GlobalTheory.RootEx.UnfoldShape.volFree_perLat_stdLat k n n' c ϖ hϖ ν hν
  have hHL : perLat ϖ n' c L ≤ perLat ϖ n' c (stdLat k n) := fun e he i =>
    mem_chainLat.2 ⟨hle (mem_chainLat.1 (he i)).1, (mem_chainLat.1 (he i)).2⟩
  have : ((perLat ϖ n' c L).addSubgroupOf (perLat ϖ n' c (stdLat k n))).FiniteIndex :=
    ⟨by rw [← AddSubgroup.relIndex, hidx]; exact pow_ne_zero _ hi⟩
  have h := p2mRestoredAdd _ _ hHL (measurableSet_perLat h0 hL) (volFree ν n n' c)
  refine ⟨ne_top_of_le_ne_top (by rw [hbox]; simp) (measure_mono hHL), ?_⟩
  rw [hbox, hidx] at h
  have h2 := congrArg (fun x : ENNReal => (x.toReal : ℂ)) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow] at h2
  push_cast at h2
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 hi)), ← h2, mul_comm]
  rfl
end GlobalTheory.RootEx.UnfoldShape
