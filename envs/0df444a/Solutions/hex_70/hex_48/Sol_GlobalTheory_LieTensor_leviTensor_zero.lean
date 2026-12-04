-- Prove2me | solution 1 for GlobalTheory.LieTensor.leviTensor_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:23:43.705575+00:00
-- url     : https://prove2.me/submissions/6f13249c-e29c-4030-9d07-9e7b2fe415a9

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms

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
open GlobalTheory GlobalTheory.LieTensor
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.LieTensor
theorem _root_.solution {c N : ℕ} {n : Fin c → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N) (π : ∀ i, CuspSub E (n i))
    (ψ : Sm E N) : LeviTensor e π ψ 0 := by
  have : (fun m => (lie E N (toL (0 : Matrix (Fin N) (Fin N) (Cinf E))) ψ).1 (leviEmb (Ad E) e m)) = 0 := by
    funext m
    rw [show toL (0 : Matrix (Fin N) (Fin N) (Cinf E)) = 0 from rfl, map_zero]
    rfl
  unfold LeviTensor
  rw [this]
  exact zero_mem _
end GlobalTheory.LieTensor
