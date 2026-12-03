-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapInt.real_ordBall_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:58:29.502093+00:00
-- url     : https://prove2.me/submissions/64562b14-6905-4dd1-9a66-eabe7ae28cf2

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_BorelUMod_UpLatIndex_ordBall_mono
import Theorems.hex_0e.hex_ec.Thm_GlobalTheory_BorelUMod_UpLatIndex_relIndex_ordBall
import Theorems.hex_af.hex_c4.Thm_GlobalTheory_BorelUMod_isOpen_vball


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options

section
open MeasureTheory
open scoped Pointwise ENNReal Classical NNReal
namespace ProofImport.RelIndex
@[to_additive addRelIndexMulMeasure
]
theorem relIndexMulMeasure {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H L : Subgroup G) (hHL : H ≤ L) [(H.subgroupOf L).FiniteIndex]
    (hH : MeasurableSet (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (H.relIndex L : ENNReal) * μ H = μ L := by
  classical
  obtain ⟨s, hs, -⟩ := (H.subgroupOf L).exists_isComplement_left 1
  have hfin : Finite s := hs.finite_left_iff.mpr inferInstance
  have hU : (L : Set G) = ⋃ a : s, ((a : L) : G) • (H : Set G) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · intro hx
      have hy : (⟨x, hx⟩ : L) ∈ s * ((H.subgroupOf L : Subgroup L) : Set L) := by
        rw [hs.mul_eq]; exact Set.mem_univ _
      obtain ⟨a, ha, h, hh, hah⟩ := hy
      refine ⟨⟨a, ha⟩, (h : G), Subgroup.mem_subgroupOf.mp hh, ?_⟩
      have := congrArg Subtype.val hah
      simpa using this
    · rintro ⟨a, z, hz, rfl⟩
      exact L.mul_mem (a : L).2 (hHL hz)
  have hdisj : Pairwise (Function.onFun Disjoint fun a : s => ((a : L) : G) • (H : Set G)) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, he⟩
    apply hab
    have key := hs.1 (a₁ := (a, ⟨⟨z₁, hHL hz₁⟩, Subgroup.mem_subgroupOf.mpr hz₁⟩))
      (a₂ := (b, ⟨⟨z₂, hHL hz₂⟩, Subgroup.mem_subgroupOf.mpr hz₂⟩)) (Subtype.ext (by simpa using he.symm))
    exact congrArg Prod.fst key
  calc (H.relIndex L : ENNReal) * μ H = ∑' a : s, μ (((a : L) : G) • (H : Set G)) := by
        simp [measure_smul, hs.encard_left, Subgroup.relIndex]
    _ = μ L := by
        rw [hU, measure_iUnion hdisj (fun _ => hH.const_smul _)]
end ProofImport.RelIndex
end

set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot MeasureTheory
open GlobalTheory.BorelUMod GlobalTheory.BorelUMod.UpLatIndex GlobalTheory.LineUMod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapInt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable [CompleteSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapInt
theorem _root_.solution (h : IsUnramInv ϖ σ q) (μ : Measure L) [μ.IsAddHaarMeasure] (n : ℕ) :
    μ.real (ordBall L (-(n : ℤ))) = ((q : ℝ) ^ 2) ^ n * μ.real (ordBall L 0) := by
  have hq : q ≠ 0 := by have := h.2.2.2.2.2.1; omega
  have hk : -(n : ℤ) ≤ 0 := by omega
  have e := relIndex_ordBall h hk
  haveI : ((ordBall L 0).addSubgroupOf (ordBall L (-(n : ℤ)))).FiniteIndex :=
    ⟨ne_of_eq_of_ne e (pow_ne_zero _ (pow_ne_zero _ hq))⟩
  have := _root_.ProofImport.RelIndex.addRelIndexMulMeasure (ordBall L 0) (ordBall L (-(n : ℤ))) (ordBall_mono hk)
    (isOpen_vball h.2.2.2.1 0).measurableSet μ
  have e2 : (0 - -(n : ℤ)).toNat = n := by omega
  rw [Measure.real, ← this, e, e2, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_pow,
    Measure.real]
end GlobalTheory.CompanionTheory.SwapInt
