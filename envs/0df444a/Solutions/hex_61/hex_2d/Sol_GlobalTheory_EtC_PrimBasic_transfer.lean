-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:22:38.636138+00:00
-- url     : https://prove2.me/submissions/5df6b500-62a1-47a2-8b28-b6ee11cd4809

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Theorems.hex_d8.hex_7a.Thm_P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial
namespace GlobalTheory.EtC.PrimBasic
theorem _root_.solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (P : ℤ[X])
    (hP : aeval (μc q) P = 0) : aeval ζ.1 P = 0 := by
  have hμ := μc_prim q
  have h1 : cyclotomic q ℤ = minpoly ℤ (μc q) := cyclotomic_eq_minpoly hμ (NeZero.pos q)
  have hd : cyclotomic q ℤ ∣ P := h1 ▸ minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (NeZero.pos q)) hP
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, ζ.2.2, zero_mul]
end GlobalTheory.EtC.PrimBasic
