-- Prove2me | solution 1 for GlobalTheory.CapHC.Tm_levi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:30:37.845897+00:00
-- url     : https://prove2.me/submissions/354fb6ea-06c2-4761-9c2f-8e6f9cca6757

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Theorems.hex_64.hex_fa.Thm_GlobalTheory_CapHC_levi_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CapHC
theorem _root_.solution {r m : ℕ} {X : Fin (r + m) → Fin (r + m) → A} (hX : GlRel X) (w : ℂ) (s t : Fin m)
    {y : A} (hy : y ∈ upperSpan X) : Tm X w (Fin.natAdd r s) (Fin.natAdd r t) * y ∈ upperSpan X := by
  unfold Tm
  rw [add_mul]
  refine add_mem ?_ (levi_mul_mem hX s t hy)
  split_ifs
  · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ w hy
  · rw [zero_mul]; exact zero_mem _
end GlobalTheory.CapHC
