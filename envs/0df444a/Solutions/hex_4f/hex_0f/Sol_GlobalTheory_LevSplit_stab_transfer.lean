-- Prove2me | solution 1 for GlobalTheory.LevSplit.stab_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:41.963157+00:00
-- url     : https://prove2.me/submissions/888e3d10-0718-435d-abfc-6230aa3d7a67

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LevSplit
theorem _root_.solution {R : Type} [CommRing R] {S : Subring R} (H₀ H₁ : Submodule S (Fin n → R)) (N : ℕ) (u : S)
    (h01 : ∀ y ∈ H₀, (N : R) • y ∈ H₁) (h10 : ∀ y ∈ H₁, (N : R) • y ∈ H₀) (M : Matrix (Fin n) (Fin n) R)
    (hM : ((u : R) * N) • (M - 1) = M - 1) (h : ∀ y ∈ H₁, M *ᵥ y ∈ H₁) : ∀ y ∈ H₀, M *ᵥ y ∈ H₀ := by
  intro y hy
  have h1 : (M - 1) *ᵥ ((N : R) • y) ∈ H₁ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact H₁.sub_mem (h _ (h01 y hy)) (h01 y hy)
  have h2 := H₀.smul_mem (u * u) (h10 _ h1)
  have e : M *ᵥ y = y + (u * u) • (N : R) • (M - 1) *ᵥ ((N : R) • y) := by
    have : (M - 1) *ᵥ y = (u * u) • (N : R) • (M - 1) *ᵥ ((N : R) • y) := by
      conv_lhs => rw [← hM, ← hM]
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Subring.smul_def, smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast; ring
    rw [← this, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [e]; exact H₀.add_mem hy h2
end GlobalTheory.LevSplit
