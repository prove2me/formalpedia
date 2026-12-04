-- Prove2me | solution 1 for GlobalTheory.CBGal.Model.triv_oddOr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:31:07.740493+00:00
-- url     : https://prove2.me/submissions/7706e9da-5959-462b-8284-8c81f8c8b83f

import Mathlib
import Definitions.hex_eb.hex_18.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OddOrSlightlyRegIffOfEven
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne
import Theorems.hex_34.hex_4d.Thm_GlobalTheory_CBGal_Model_not_slightlyReg_rank_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
open GlobalTheory.CBGal
open GlobalTheory GlobalTheory.CBGal GlobalTheory.CBGal.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CBGal.Model
theorem _root_.solution : OddOrSlightlyReg (CuspSub.triv E (le_refl 1)) ∧ ¬ SlightlyReg (CuspSub.triv E (le_refl 1)) :=
  ⟨OddOrSlightlyReg.of_odd _ odd_one, not_slightlyReg_rank_one _⟩
end GlobalTheory.CBGal.Model
