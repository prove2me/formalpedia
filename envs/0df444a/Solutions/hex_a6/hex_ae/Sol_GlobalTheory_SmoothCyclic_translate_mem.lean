-- Prove2me | solution 1 for GlobalTheory.SmoothCyclic.translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:23:19.892193+00:00
-- url     : https://prove2.me/submissions/ab23feba-802e-4069-bb02-4b3f9050036a

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Theorems.hex_1e.hex_38.Thm_GlobalTheory_SmoothCyclic_conj_lie
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SmoothCyclic_expProd_conj
import Theorems.hex_d9.hex_dd.Thm_GlobalTheory_SmoothCyclic_expProd_memJ
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_SmoothCyclic_rep_mul
import Theorems.hex_2e.hex_e3.Thm_GlobalTheory_SmoothCyclic_exists_invJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmoothCyclic
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ∈ smSub ε σ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) : σ g w ∈ smSub ε σ := by
  intro k Xs hXs
  obtain ⟨A, hA⟩ := exists_invJ hg
  have hm : ∀ i, A * Xs i * g ∈ lieJ ε := fun i => conj_lie hA hg (hXs i)
  have h := ((σ g).restrictScalars ℝ).contDiff.comp (hw k (fun i => A * Xs i * g) hm)
  convert h using 2 with t
  show σ _ (σ g w) = σ g (σ _ w)
  rw [rep_mul hσ (expProd_memJ hXs t) hg, rep_mul hσ hg (expProd_memJ hm t), expProd_conj hA,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.1 hA, Matrix.one_mul]
end GlobalTheory.SmoothCyclic
