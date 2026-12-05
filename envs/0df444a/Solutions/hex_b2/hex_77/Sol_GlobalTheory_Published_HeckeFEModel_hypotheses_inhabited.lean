-- Prove2me | solution 1 for GlobalTheory.Published.HeckeFEModel.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:50.820819+00:00
-- url     : https://prove2.me/submissions/9e9e4627-688b-4fe0-ad0b-9fe592e389aa

import Mathlib
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_a4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Theorems.hex_88.hex_ef.Thm_GlobalTheory_Published_HeckeFEModel_exists_exponents
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_Published_HeckeFEModel_hasInf_inv
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_Published_HeckeFEModel_isUnitary_inv
import Theorems.hex_db.hex_d8.Thm_GlobalTheory_Published_HeckeFEModel_isCMType_embedding
import Theorems.hex_dc.hex_9b.Thm_GlobalTheory_Published_HeckeFEModel_exists_unitary
import Theorems.hex_97.hex_93.Thm_GlobalTheory_DefU_NonTriv_expT_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HeckeFEModel
namespace GlobalTheory.Published.HeckeFEModel
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] :
    ∃ (χ : HChar E) (n : InfinitePlace E → ℤ) (a : HeightOneSpectrum (𝓞 E) →₀ ℕ),
      IsCMType (fun w : InfinitePlace E => w.embedding) ∧ IsUnitary χ ∧
      Formalism.L2.Host.HChar.HasInf χ (fun w : InfinitePlace E => w.embedding) n ∧ (∃ i, n i ≠ 0) ∧ (∀ v, ExpAt χ v (a v)) ∧
      (CompletedLBoundedInStrips → ∃ Λ Λ' : ℂ → ℂ, IsCompletedL χ n Λ ∧ IsCompletedL χ⁻¹ (fun i => -n i) Λ') := by
  obtain ⟨χ, hu, hi⟩ := exists_unitary E
  obtain ⟨a, ha⟩ := exists_exponents χ
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  refine ⟨χ, _, a, isCMType_embedding, hu, hi, ⟨w, GlobalTheory.DefU.NonTriv.expT_ne_zero⟩, ha, fun h => ?_⟩
  obtain ⟨Λ, h1, -⟩ := h E _ _ isCMType_embedding χ _ hu hi ⟨w, GlobalTheory.DefU.NonTriv.expT_ne_zero⟩
  obtain ⟨Λ', h2, -⟩ := h E _ _ isCMType_embedding χ⁻¹ _ (isUnitary_inv hu) (hasInf_inv hi)
    ⟨w, neg_ne_zero.2 GlobalTheory.DefU.NonTriv.expT_ne_zero⟩
  exact ⟨Λ, Λ', h1, h2⟩
end GlobalTheory.Published.HeckeFEModel
