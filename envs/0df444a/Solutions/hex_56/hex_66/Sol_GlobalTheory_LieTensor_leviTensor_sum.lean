-- Prove2me | solution 1 for GlobalTheory.LieTensor.leviTensor_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:17:58.504001+00:00
-- url     : https://prove2.me/submissions/bb5c5f03-b4f0-4512-bf79-295c85d972bb

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Theorems.hex_70.hex_48.Thm_GlobalTheory_LieTensor_leviTensor_zero
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_LieTensor_leviTensor_add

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
theorem _root_.solution {c N : ℕ} {n : Fin c → ℕ} {e : (Σ i, Fin (n i)) ≃ Fin N} {π : ∀ i, CuspSub E (n i)}
    {ψ : Sm E N} {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin N) (Fin N) (Cinf E))
    (h : ∀ i ∈ s, LeviTensor e π ψ (A i)) : LeviTensor e π ψ (∑ i ∈ s, A i) :=
  Finset.sum_induction A (LeviTensor e π ψ) (fun _ _ => leviTensor_add) (leviTensor_zero e π ψ) h
end GlobalTheory.LieTensor
