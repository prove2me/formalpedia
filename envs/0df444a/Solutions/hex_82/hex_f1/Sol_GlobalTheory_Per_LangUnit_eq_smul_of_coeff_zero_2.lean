-- Prove2me | solution 2 for GlobalTheory.Per.LangUnit.eq_smul_of_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:44:38.765491+00:00
-- url     : https://prove2.me/submissions/077bbea2-172f-4444-ad53-afe48468c073

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfUnitFrobeniusEqMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.LangUnit
open GlobalTheory.Cyc.FontW
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [CommRing k] [CharP k p] [PerfectRing k p]
namespace GlobalTheory.Per.LangUnit
theorem _root_.solution {A : WittVector p k} (hA : A.coeff 0 = 0) : ∃ Z, A = p • Z := by
  have h0 : A ∈ Ideal.span {(p : WittVector p k)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, WittVector.constantCoeff_apply]
    exact hA
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h0
  exact ⟨u, by rw [← hu, nsmul_eq_mul, mul_comm]⟩
end GlobalTheory.Per.LangUnit
