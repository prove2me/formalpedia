-- Prove2me | solution 1 for GlobalTheory.CapHC.qminor_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:40.727961+00:00
-- url     : https://prove2.me/submissions/554a6f70-e448-46e9-a4b3-9e584406f80e

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal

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
theorem _root_.solution {n t t' : ℕ} (X : Fin n → Fin n → A) (h : t' = t) (a b : Fin t → Fin n) (u : ℂ) :
    qminor X (a ∘ finCongr h) (b ∘ finCongr h) u = qminor X a b u := by
  subst h; rfl
end GlobalTheory.CapHC
