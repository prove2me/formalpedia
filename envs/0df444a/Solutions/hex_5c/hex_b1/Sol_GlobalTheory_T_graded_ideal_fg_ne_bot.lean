-- Prove2me | solution 1 for GlobalTheory.T.graded_ideal_fg_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:04.712811+00:00
-- url     : https://prove2.me/submissions/d72b5875-b9b9-4d72-b6a3-f7308a96a297

import Mathlib
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBotStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_23.hex_69.Thm_GlobalTheory_LieSmooth_grIdeal_fg_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : Submodule (𝓞 K) V) (r : ℕ) (v : Fin r → V) (i : Fin r), E.FG → LinearIndependent K v → Submodule.span K (Set.range v) ≤ Submodule.span K (E : Set V) → (grIdeal E v i).FG ∧ grIdeal E v i ≠ ⊥ := by
  first | exact @GlobalTheory.LieSmooth.grIdeal_fg_ne_bot | exact GlobalTheory.LieSmooth.grIdeal_fg_ne_bot | (intros; apply GlobalTheory.LieSmooth.grIdeal_fg_ne_bot <;> assumption)
end _root_.GlobalTheory.T
