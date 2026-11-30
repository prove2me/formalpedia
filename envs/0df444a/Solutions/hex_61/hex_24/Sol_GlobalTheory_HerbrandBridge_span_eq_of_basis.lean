-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.span_eq_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:31.468473+00:00
-- url     : https://prove2.me/submissions/93a53d7f-2c1f-401b-93cd-d37c62746aa6

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDetStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationPreimageIffEvalMemStatement
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalQuotientRingVectorAtPointsInjectiveStatement
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEvalStatement
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenSublatticeIffEvalFlatStatement
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
open GlobalTheory GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
variable {C : Type} [Field C]
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)}
    (hv : ∀ x, x ∈ Int0 v ↔ x ∈ w.valuationSubring) {E E' W : Type} [AddCommGroup E]
    [Module (Int0 v) E] [AddCommGroup E'] [Module (Int0 v) E'] [AddCommGroup W] [Module C W]
    [Module w.valuationSubring W] [IsScalarTower w.valuationSubring C W] {ι : Type} [Fintype ι]
    (M : Submodule (Int0 v) E) (b : Module.Basis ι (Int0 v) M) (π : E' →ₗ[Int0 v] E) (g : E' → W)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hsmul : ∀ (c : Int0 v) x, g (c • x) = (c : C) • g x)
    (hwd : ∀ x x', π x = π x' → g x = g x') (xs : ι → E') (hxs : ∀ i, π (xs i) = b i)
    (X : Submodule w.valuationSubring W) (hX : ∀ y, y ∈ X ↔ ∃ x, π x ∈ M ∧ g x = y) :
    Submodule.span w.valuationSubring (Set.range fun i => g (xs i)) = X := by
  let gh : E' →+ W := AddMonoidHom.mk' g hadd
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (hX _).2 ⟨xs i, by rw [hxs i]; exact (b i).2, rfl⟩
  · intro y hy
    obtain ⟨x, hxM, rfl⟩ := (hX y).1 hy
    have hrep := b.sum_repr ⟨π x, hxM⟩
    have hπ : π x = π (∑ i, b.repr ⟨π x, hxM⟩ i • xs i) := by
      have h2 : π x = ∑ i, b.repr ⟨π x, hxM⟩ i • (b i : E) := by
        have := congrArg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      rw [map_sum]
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hxs i]
    rw [hwd _ _ hπ]
    have : g (∑ i, b.repr ⟨π x, hxM⟩ i • xs i) = ∑ i, ((b.repr ⟨π x, hxM⟩ i : Int0 v) : C) • g (xs i) := by
      change gh _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hsmul _ _
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hc : ((b.repr ⟨π x, hxM⟩ i : Int0 v) : C) ∈ w.valuationSubring := (hv _).1 (Subtype.prop _)
    have : ((b.repr ⟨π x, hxM⟩ i : Int0 v) : C) • g (xs i) =
        (⟨_, hc⟩ : w.valuationSubring) • g (xs i) := by
      rw [algebra_compatible_smul C (⟨_, hc⟩ : w.valuationSubring) (g (xs i))]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.HerbrandBridge
