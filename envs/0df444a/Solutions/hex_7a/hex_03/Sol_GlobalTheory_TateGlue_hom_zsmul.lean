-- Prove2me | solution 1 for GlobalTheory.TateGlue.hom_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:04:19.565712+00:00
-- url     : https://prove2.me/submissions/8216e360-573d-4135-a1a2-78611bedd0db

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {A G : Type} [AddCommGroup A] [CommGroup G] (f : A → G) (hf : ∀ x y, f (x + y) = f x * f y)
    (z : ℤ) (x : A) : f (z • x) = f x ^ z := by
  let φ : Multiplicative A →* G := MonoidHom.mk' (fun x => f x.toAdd) (fun a b => hf _ _)
  change φ (Multiplicative.ofAdd (z • x)) = φ (Multiplicative.ofAdd x) ^ z
  rw [ofAdd_zsmul, map_zpow]
end GlobalTheory.TateGlue
