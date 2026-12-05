-- Prove2me | solution 1 for GlobalTheory.T.exists_nsmul_veryAmple_sub_isEffectivePicClass
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:13.051652+00:00
-- url     : https://prove2.me/submissions/32c15ea8-cda8-4e62-8ac9-eea1fec5836e

import Mathlib
import Definitions.hex_b8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulVeryAmpleSubIsEffectivePicClass
import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulVeryAmpleSubIsEffectivePicClassStatement
import Theorems.hex_60.hex_30.Thm_GlobalTheory_EffBound_exists_nsmul_sub_eff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) [Nonempty Y] (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H) (M : LB Y) (hH : H.IsLB) (hM : M.IsLB), GlobalTheory.AbLaw.VeryAmpleBy f H s → ∃ c : ℕ, GlobalTheory.EffBound.Eff (c • GlobalTheory.CechPic.cls H hH - GlobalTheory.CechPic.cls M hM) := by
  first | exact @GlobalTheory.EffBound.exists_nsmul_sub_eff | exact GlobalTheory.EffBound.exists_nsmul_sub_eff | (intros; apply GlobalTheory.EffBound.exists_nsmul_sub_eff <;> assumption)
