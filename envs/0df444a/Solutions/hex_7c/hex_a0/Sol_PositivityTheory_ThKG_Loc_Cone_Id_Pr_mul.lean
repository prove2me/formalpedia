-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.Pr.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:20.53783+00:00
-- url     : https://prove2.me/submissions/0643fe34-c23e-4664-a282-ab695b29e0d7

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
variable (hσ : ∀ x, σ (σ x) = x)
namespace PositivityTheory.ThKG.Loc.Cone.Id
namespace Pr
theorem _root_.solution {P : Finset (Pl F)} {𝔞 𝔟 : FI E} (ha : 𝔞 ≠ 0) (hb : 𝔟 ≠ 0) (h : Pr P 𝔞) (h' : Pr P 𝔟) : Pr P (𝔞 * 𝔟) :=
  fun w hw => by rw [FractionalIdeal.count_mul _ _ ha hb, h w hw, h' w hw, add_zero]
end Pr
end PositivityTheory.ThKG.Loc.Cone.Id
