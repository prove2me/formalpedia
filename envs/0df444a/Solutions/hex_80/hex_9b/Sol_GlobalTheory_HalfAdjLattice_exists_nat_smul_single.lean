-- Prove2me | solution 1 for GlobalTheory.HalfAdjLattice.exists_nat_smul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:19:28.897636+00:00
-- url     : https://prove2.me/submissions/093b24ae-21ae-44ef-8fad-22bf7a368653

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Theorems.hex_d0.hex_3d.Thm_GlobalTheory_HalfAdjLattice_uniform_nat
import Theorems.hex_26.hex_a2.Thm_GlobalTheory_HalfAdjLattice_exists_nat_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}
namespace GlobalTheory.HalfAdjLattice
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (hΛ : Submodule.IsLattice D.host.E Λ) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, (m : D.host.E) • (Pi.single j 1 : Fin n → D.host.E) ∈ Λ := by
  refine uniform_nat (fun j m => (m : D.host.E) • (Pi.single j 1 : Fin n → D.host.E) ∈ Λ) (fun j k m h => ?_)
    (fun j => exists_nat_smul_mem hΛ _)
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
  exact Λ.nsmul_mem h m
end GlobalTheory.HalfAdjLattice
