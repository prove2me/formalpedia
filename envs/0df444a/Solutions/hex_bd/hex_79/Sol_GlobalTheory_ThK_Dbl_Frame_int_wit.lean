-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Frame.int_wit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:08.454774+00:00
-- url     : https://prove2.me/submissions/b1c09925-5691-4eb5-b5ea-c86048c11e20

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
variable {S β : Type} [CommRing S] [Fintype β] [DecidableEq β]
namespace GlobalTheory.ThK.Dbl.Frame
theorem _root_.solution {A : Subring S} {a : S} (ha : a ∈ A) {T : GL β S} (h : Int A T.1) (h' : Int A (T⁻¹).1) :
    Int A (wit a T).1 ∧ Int A ((wit a T)⁻¹).1 := by
  have o : Int A (1 : Matrix β β S) := fun i j => by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  constructor <;> rintro (i | i) (j | j)
  exacts [o i j, mul_mem ha (h i j), o i j, mul_mem (sub_mem ha (one_mem _)) (h i j),
    mul_mem (sub_mem (one_mem _) ha) (o i j), mul_mem ha (o i j), h' i j, neg_mem (h' i j)]
end GlobalTheory.ThK.Dbl.Frame
