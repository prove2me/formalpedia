-- Prove2me | solution 1 for GlobalTheory.PfBCI.isSmooth_locProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:28.947802+00:00
-- url     : https://prove2.me/submissions/714a27aa-779e-4faa-9419-9bb8f9a67eb8

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCovBySubmodule
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.PfBCI
theorem _root_.solution {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n) (w : HeightOneSpectrum (𝓞 E))
    (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E))) : IsSmooth (locProd h w σ) :=
  GlobalTheory.SmGL.isSmooth_parInd _ _
end GlobalTheory.PfBCI
