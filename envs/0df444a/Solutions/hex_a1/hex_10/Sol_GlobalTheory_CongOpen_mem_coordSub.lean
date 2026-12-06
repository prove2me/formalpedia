-- Prove2me | solution 1 for GlobalTheory.CongOpen.mem_coordSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:15.6545+00:00
-- url     : https://prove2.me/submissions/6bd141c2-58e9-4c39-8d4f-a008cffb5398

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhds
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongOpen
variable (L : Type) [Field L] [NumberField L]
local notation "A" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {L} {d : ℕ} (b : Module.Basis (Fin d) ℤ (𝓞 L))
namespace GlobalTheory.CongOpen
theorem _root_.solution {t : AfE ℚ L} :
    t ∈ coordSub b ↔ ∃ z : Fin d → A, (∀ i, z i ∈ intAd ℚ) ∧ ∑ i, ((b i : 𝓞 L) : L) ⊗ₜ[ℚ] z i = t :=
  Iff.rfl
end GlobalTheory.CongOpen
