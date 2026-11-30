-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.BallG.isCompact_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:52:55.732134+00:00
-- url     : https://prove2.me/submissions/0a31ef99-0ac3-44a1-b80d-c29a963d08ef

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Theorems.hex_ef.hex_01.Thm_UpperTheory_V_Z_Tf_Orb_gLTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc UpperTheory.ConvolutionTheory.Loc.BallG
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
namespace UpperTheory.ConvolutionTheory.Loc.BallG
theorem _root_.solution {r : ValueGroupWithZero E} (hr : r < 1) : IsCompact (ball n r) := by
  have h0 : IsCompact {M : Matrix (Fin n) (Fin n) E | Bd r M} :=
    isCompact_pi_infinite (s := fun _ : Fin n => {x : Fin n → E | ∀ j, x j ∈ {y | valuation E y ≤ r}})
      fun _ => isCompact_pi_infinite fun _ => IsNonarchimedeanLocalField.isCompact_closedBall E r
  have h1 : IsCompact {M : Matrix (Fin n) (Fin n) E | Bd r (M - 1)} :=
    (Homeomorph.subRight (1 : Matrix (Fin n) (Fin n) E)).isCompact_preimage.mpr h0
  have h2 := (UpperTheory.V.Z.Tf.Orb.gLTop E n).2.2.2.2 _ _ h1 h1
  convert h2 using 1
  ext g
  exact ⟨fun hg => ⟨hg, (ballSub n r hr).inv_mem hg⟩, fun hg => hg.1⟩
end UpperTheory.ConvolutionTheory.Loc.BallG
