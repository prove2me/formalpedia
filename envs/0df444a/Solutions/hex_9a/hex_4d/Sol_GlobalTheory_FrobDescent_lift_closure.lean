-- Prove2me | solution 1 for GlobalTheory.FrobDescent.lift_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:51.296882+00:00
-- url     : https://prove2.me/submissions/2c139114-29d5-4a70-bbd0-f5be994281b8

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobDescent
theorem _root_.solution {LL : FinExt l} (D : Subring (RW LL)) (T : Set (OCb l))
    (h : ∀ y ∈ T, ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (WittVector.teichmuller l y) : RW LL) ∈ D) :
    ∀ y ∈ Subring.closure T, ∃ w : Ainf l, w.coeff 0 = y ∧
      ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l w : RW LL) ∈ D := by
  let j : Ainf l →+* RW LL :=
    (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] RW LL).toRingHom.comp (inclW l)
  have : Subring.closure T ≤ (D.comap j).map (WittVector.constantCoeff : Ainf l →+* OCb l) :=
    Subring.closure_le.2 fun y hy =>
      ⟨WittVector.teichmuller l y, h y hy, WittVector.teichmuller_coeff_zero l y⟩
  intro y hy
  obtain ⟨w, hw, e⟩ := this hy
  exact ⟨w, e, hw⟩
end GlobalTheory.FrobDescent
