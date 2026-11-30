-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_dOf_spec_782197887620
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:51.047083+00:00
-- url     : https://prove2.me/submissions/05b247dc-3436-442e-a9e5-339c80e7b5eb

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
attribute [instance] RcgAt.grpRCG RcgAt.finRCG
open Formalism.BasicNotions.Examples₂.TwB
variable {R : Ranks} (H : Host R) (F : Type) [Field F] [NumberField F]
  {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
variable (dg : ∀ l : ℕ, DeltaGap H cc (pOf H l))
namespace Formalism.BasicNotions.Examples₂.TwB
theorem _root_.solution (l : ℕ) : IsOpen ((dOf H dg l).ker : Set (Formalism.ConjugateSelfDual.G H.E Ω)) ∧ AntiHom cc (dOf H dg l) ∧
    RamExactly (dOf H dg l) (placesOver H.E (pOf H l)) ∧
    ∀ v ∈ placesOver H.E (pOf H l), ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      Nat.card ((Ine (F := H.E) A).map (dOf H dg l)) = 15 := (dg l).choose_spec.choose_spec.choose_spec
end Formalism.BasicNotions.Examples₂.TwB
