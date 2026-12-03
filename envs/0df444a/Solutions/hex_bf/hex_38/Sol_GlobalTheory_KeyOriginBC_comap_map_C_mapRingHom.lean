-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.comap_map_C_mapRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:33:39.796239+00:00
-- url     : https://prove2.me/submissions/05171a15-02f1-4f47-8805-8c99babee546

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOnePrimeOverConstantIdeal
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOneContractionOfEtalePrime
import Definitions.hex_27.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreBaseChangeInjective
import Definitions.hex_ef.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTorsorEtaleHeightOneAbhyankar
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_AbhyankarLocal_toNorm_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbhyankarLocal.toNorm_coe



set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (p₁ : Ideal A₁) :
    (p₁.map (Polynomial.C : A₁ →+* A₁[X])).comap (Polynomial.mapRingHom f) =
      (p₁.comap f).map (Polynomial.C : A →+* A[X]) := by
  ext g
  simp only [Ideal.mem_comap, Ideal.mem_map_C_iff, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
end GlobalTheory.KeyOriginBC
