-- Prove2me | solution 1 for GlobalTheory.NormalisedTranslate.algEntire_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:51.548277+00:00
-- url     : https://prove2.me/submissions/234f3278-8c32-4e18-b08e-4111755abb30

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Theorems.hex_30.hex_f3.Thm_GlobalTheory_NormalisedTranslate_delta_ne_zero
import Theorems.hex_55.hex_a2.Thm_GlobalTheory_NormalisedTranslate_le_Qbar
import Theorems.hex_27.hex_0e.Thm_GlobalTheory_NormalisedTranslate_wPh_mem
import Theorems.hex_46.hex_62.Thm_GlobalTheory_NormalisedTranslate_kap_mem
import Theorems.hex_c5.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_diff
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8b.hex_78.Thm_GlobalTheory_AlgTranslate_coefIn_translate
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul
import Theorems.hex_9d.hex_44.Thm_GlobalTheory_taylor_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.NormalisedTranslate
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace GlobalTheory.NormalisedTranslate
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.VecP χ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → (∀ t : VC D N N', (∃ m : ℕ, 0 < m ∧ m • t ∈ La D (tor0 D cc δ) L L') → AlgEntire D (U D (tor0 D cc δ) t (B.eNat χ N N' L L'))) ∧ ∀ (p k : ℕ), p.Prime → ∀ x : VC D N N', p ^ k • x ∈ La D (tor0 D cc δ) L L' → AlgEntire D (Wop D (tor0 D cc δ) p x (B.eNat χ N N' L L')) ∧ ∀ w ∈ La D (tor0 D cc δ) L L', kap D (tor0 D cc δ) w x ∈ Qbar := by
  intro D cc δ B χ hcc hδ hV N N' L L' hA
  obtain ⟨hTh, -, M, hM, hC⟩ := hV N N' L L' hA
  have hq : CoefIn D (B.eNat χ N N' L L') Qbar := fun α => le_Qbar M (hC α)
  have hI := hermitian_form_integral_values D cc hcc δ hδ (delta_ne_zero B) N N' L L' hA
  have h1 : ∀ t : VC D N N', (∃ m : ℕ, 0 < m ∧ m • t ∈ La D (tor0 D cc δ) L L') →
      AlgEntire D (U D (tor0 D cc δ) t (B.eNat χ N N' L L')) := fun t ht =>
    ⟨IO.U_diff _ t hTh.1,
      GlobalTheory.AlgTranslate.coefIn_translate D cc δ ⟨hcc, hδ⟩ N N' L L' hA.2.2.1 hA.2.2.2 _ hTh hq t ht⟩
  refine ⟨h1, fun p k hp x hx => ⟨?_, fun w hw => kap_mem _ hI (pow_ne_zero k hp.ne_zero) hw hx⟩⟩
  obtain ⟨hd, hc⟩ := h1 x ⟨p ^ k, pow_pos hp.pos k, hx⟩
  refine ⟨hd.const_mul _, fun α => ?_⟩
  have e := GlobalTheory.ThetaConj.taylor_mul D (wPh D (tor0 D cc δ) p x) hd α
  exact e ▸ mul_mem (wPh_mem _ hI hp hx) (hc α)
end GlobalTheory.NormalisedTranslate
