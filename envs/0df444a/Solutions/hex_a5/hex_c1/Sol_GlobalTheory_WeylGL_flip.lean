-- Prove2me | solution 1 for GlobalTheory.WeylGL.flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:55:55.802335+00:00
-- url     : https://prove2.me/submissions/f601e888-2dee-4a69-ac96-53a0d84ae0f5

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
theorem _root_.solution {g x : GL (Fin n) (P.adicCompletion E)} {M : Matrix (Fin n) (Fin n) (P.adicCompletion E)} (hg : (g : Matrix _ _ _) = M)
    (hx : ∃ c ∈ GLint (Fin n) (Ov E P), ∃ d ∈ GLint (Fin n) (Ov E P), x = c * g * d) :
    ∃ c ∈ GLint (Fin n) (intL (P.adicCompletion E)), ∃ d ∈ GLint (Fin n) (intL (P.adicCompletion E)),
      ((c * x * d : GL (Fin n) (P.adicCompletion E)) : Matrix _ _ _) = M := by
  have e : intL (P.adicCompletion E) = Ov E P := rfl
  rw [e]
  obtain ⟨c, hc, d, hd, rfl⟩ := hx
  refine ⟨c⁻¹, Subgroup.inv_mem _ hc, d⁻¹, Subgroup.inv_mem _ hd, ?_⟩
  rw [← hg]; congr 1; group
end GlobalTheory.WeylGL
