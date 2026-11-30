-- Prove2me | solution 1 for UpperTheory.V.Fr.Space.At.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:05:15.029613+00:00
-- url     : https://prove2.me/submissions/5e0f04c4-863b-4b2f-8575-496c564a4b5d

import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
open UpperTheory.V.Fr.Space
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)} {n : ℕ}
  {Q Q' : Type} [CommRing Q] [Algebra (ResidueField O) Q] [CommRing Q'] [Algebra (ResidueField O) Q']
namespace UpperTheory.V.Fr.Space
namespace At
theorem _root_.solution {S : Space O F 3} {ξ : S.A →+* Q} {y a : F.G0 → Q} (h : S.At ξ y a) (φ : Q →ₐ[ResidueField O] Q') :
    S.At ((φ : Q →+* Q').comp ξ) (fun g => φ (y g)) (fun g => φ (a g)) where
  fpt := h.fpt.comp φ
  low x hx := by
    have : ξ x = 0 := h.low hx
    show φ (ξ x) = 0
    rw [this, map_zero]
  hy g := congrArg φ (h.hy g)
  ha g := congrArg φ (h.ha g)
end At
end UpperTheory.V.Fr.Space
