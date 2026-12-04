-- Prove2me | solution 1 for GlobalTheory.LieTensor.map_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:49.326525+00:00
-- url     : https://prove2.me/submissions/c24421f9-a0a0-4a4e-b3de-e2f25d28ed08

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {c N : ℕ} {n : Fin c → ℕ}
    (e : (Σ i, Fin (n i)) ≃ Fin N) (x : ∀ i, GL (Fin (n i)) R) :
    Matrix.GeneralLinearGroup.map p (leviEmb R e x) = leviEmb S e fun i => Matrix.GeneralLinearGroup.map p (x i) := by
  ext a b
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective b
  change p ((leviEmb R e x).val _ _) = _
  by_cases h : i = j
  · subst h
    rw [leviEmb_apply_same, leviEmb_apply_same]
    rfl
  · rw [leviEmb_apply_ne _ _ _ h, leviEmb_apply_ne _ _ _ h, map_zero]
end GlobalTheory.LieTensor
