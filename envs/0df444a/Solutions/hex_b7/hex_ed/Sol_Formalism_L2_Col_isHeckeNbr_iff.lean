-- Prove2me | solution 1 for Formalism.L2.Col.isHeckeNbr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:49.755045+00:00
-- url     : https://prove2.me/submissions/177d2156-a711-467a-9438-b5245a5dbcc6

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (i : ℕ) (N N' : Submodule (𝓞 E) (Sp E n)) :
    IsHeckeNbr P.asIdeal i N N' ↔ P.asIdeal • N' ≤ N ∧ (conjPrime₂ P).asIdeal • N ≤ N' ∧
      Nonempty ((N ⧸ (N' ⊓ N).comap N.subtype) ≃ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal)) := by
  unfold IsHeckeNbr
  rw [conjIdeal_asIdeal]
end Formalism.L2.Col
