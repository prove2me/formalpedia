-- Prove2me | solution 1 for GlobalTheory.Published.StrongApprox.mem_SUAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:16.508107+00:00
-- url     : https://prove2.me/submissions/0284a988-0850-405f-b613-4af7caa39f9e

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.Published.StrongApprox
theorem _root_.solution {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {g : HA (AF F) σ J} :
    g ∈ SUAdelic σ J ↔ ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)).det = 1 :=
  Iff.trans (show _ ↔ Matrix.GeneralLinearGroup.det (HA.mat (AF F) σ J g) = 1 from Iff.rfl) Units.ext_iff
end GlobalTheory.Published.StrongApprox
