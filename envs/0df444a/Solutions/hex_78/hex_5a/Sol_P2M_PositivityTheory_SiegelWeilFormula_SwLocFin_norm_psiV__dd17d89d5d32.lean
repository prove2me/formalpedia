-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_norm_psiV__dd17d89d5d32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:56:15.164364+00:00
-- url     : https://prove2.me/submissions/40639667-6d8f-4b63-a7af-5d8b232c37dd

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_54.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_AdelicCharacterLocalNontrivial
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) (x : Fv F v) : ‖psiV F ψ v x‖ = 1 :=
  hψ.2.1 _
end PositivityTheory.SiegelWeilFormula.SwLocFin
