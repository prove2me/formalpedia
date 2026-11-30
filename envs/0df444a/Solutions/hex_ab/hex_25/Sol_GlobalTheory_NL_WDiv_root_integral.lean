-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.root_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:00.036162+00:00
-- url     : https://prove2.me/submissions/e51be810-7be6-4658-86b4-591776e07d7b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
namespace GlobalTheory.NL.WDiv
theorem _root_.solution {l : ℕ} [Fact l.Prime] (LL : FinExt l) {ζ : ↥LL.1} {N : ℕ} (hN : 0 < N)
    (h : ζ ^ N = 1) : ∃ μ : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 μ = ζ :=
  ⟨⟨ζ, IsIntegral.of_pow hN (h ▸ isIntegral_one)⟩, rfl⟩
end GlobalTheory.NL.WDiv
