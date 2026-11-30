-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.IsHeckeMap.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:52.303843+00:00
-- url     : https://prove2.me/submissions/85a2a310-7414-42e2-a24c-5bd7cf843e6f

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.Hecke
namespace IsHeckeMap
theorem _root_.solution {g : D.La →ₗ[D.O] D.La} {c k N : ℕ} {F : RepFam b N} {F' : RepFam b (N * k)}
    {π : F'.X ⟶ F.X} (h : IsHeckeMap g c k N F F' π) : π ≫ F.s = F'.s :=
  h.1
end IsHeckeMap
end GlobalTheory.UPel.HT.Hecke
