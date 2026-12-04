-- Prove2me | solution 1 for GlobalTheory.WeylGL.intM_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:46:28.104314+00:00
-- url     : https://prove2.me/submissions/aa454ce5-65a9-4a5d-ad58-1f1d9129d21b

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {ϖ : P.adicCompletion E}
namespace GlobalTheory.WeylGL
theorem _root_.solution {g : GL (Fin n) (P.adicCompletion E)} (hg : g ∈ GLint (Fin n) (Ov E P)) : IntM g := by
  obtain ⟨x, rfl⟩ := hg
  intro i j
  exact ((x : Matrix (Fin n) (Fin n) (Ov E P)) i j).2
end GlobalTheory.WeylGL
