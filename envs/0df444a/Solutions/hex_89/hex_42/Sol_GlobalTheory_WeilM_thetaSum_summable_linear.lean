-- Prove2me | solution 1 for GlobalTheory.WeilM.thetaSum_summable_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:23:40.287217+00:00
-- url     : https://prove2.me/submissions/0806fd61-a547-44ff-a1b3-bd8cd241266f

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Theorems.hex_ee.hex_6b.Thm_GlobalTheory_WeilM_summable_norm_of_mem_schA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]
open NumberField IsDedekindDomain
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.WeilM
namespace _root_.GlobalTheory.WeilM
theorem _root_.solution (κ : Type) [Fintype κ] :
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      Summable fun ξ : κ → F => Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))) ∧
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      Summable fun ξ : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))‖) ∧
    (∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ, ∀ Ψ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      _root_.GlobalTheory.WeilM.thetaSum F (Φ + Ψ) =
        _root_.GlobalTheory.WeilM.thetaSum F Φ + _root_.GlobalTheory.WeilM.thetaSum F Ψ) ∧
    (∀ (c : ℂ), ∀ Φ ∈ _root_.GlobalTheory.WeilM.schA F κ,
      _root_.GlobalTheory.WeilM.thetaSum F (c • Φ) = c * _root_.GlobalTheory.WeilM.thetaSum F Φ) :=
  ⟨fun _ hΦ => _root_.GlobalTheory.WeilM.summable_of_mem_schA F hΦ,
    fun _ hΦ => _root_.GlobalTheory.WeilM.summable_norm_of_mem_schA F hΦ,
    fun _ hΦ _ hΨ => _root_.GlobalTheory.WeilM.thetaSum_add F hΦ hΨ,
    fun c Φ _ => _root_.GlobalTheory.WeilM.thetaSum_smul F c Φ⟩
end _root_.GlobalTheory.WeilM
end GlobalTheory.WeilM
