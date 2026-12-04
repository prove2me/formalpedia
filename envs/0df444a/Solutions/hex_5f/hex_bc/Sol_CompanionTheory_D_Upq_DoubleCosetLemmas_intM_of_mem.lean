-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.intM_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:02:16.194413+00:00
-- url     : https://prove2.me/submissions/f3560805-9e4d-48ef-92ec-24b6fc849441

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
theorem _root_.solution {n : ℕ} {k : GL (Fin n) (Cv v)} (hk : k ∈ KGL v n) : IntM k.1 := by
  obtain ⟨k₀, rfl⟩ := hk
  exact fun i j => (k₀.1 i j).2
end CompanionTheory.D.Upq.DoubleCosetLemmas
