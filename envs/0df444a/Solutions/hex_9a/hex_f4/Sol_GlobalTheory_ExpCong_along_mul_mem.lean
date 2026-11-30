-- Prove2me | solution 1 for GlobalTheory.ExpCong.along_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:03:53.794319+00:00
-- url     : https://prove2.me/submissions/0d64752a-7176-4480-9171-9480277c3b01

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_a9.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofDApply
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_27.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpSNegMulExpS
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_5b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGroupedOfSublist
import Theorems.hex_ff.hex_3f.Thm_GlobalTheory_ExpCong_along_nil
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_ExpCong_along_cons
import Theorems.hex_7d.hex_fa.Thm_GlobalTheory_ExpCong_along_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.ExpCong
variable {A k ι : Type} [CommRing A] [CommRing k] (D : ι → A → A) (c : A →+* k)
namespace GlobalTheory.ExpCong
theorem _root_.solution (hadd : ∀ a f g, D a (f + g) = D a f + D a g)
    (hmul : ∀ a f g, D a (f * g) = f * D a g + g * D a f) (S : Set k) (J : AddSubgroup k)
    (hSJ : ∀ s ∈ S, ∀ j ∈ J, s * j ∈ J) (w : List ι) (f g : A)
    (hf : ∀ v, v.Sublist w → c (along D v f) ∈ S) (hg : ∀ v, v.Sublist w → c (along D v g) ∈ J) :
    c (along D w (f * g)) ∈ J := by
  induction w generalizing f g with
  | nil =>
    rw [along_nil, map_mul]
    exact hSJ _ (hf [] (List.Sublist.refl _)) _ (hg [] (List.Sublist.refl _))
  | cons a w ih =>
    rw [along_cons, hmul, along_add D hadd, map_add, mul_comm g]
    refine J.add_mem (ih _ _ ?_ ?_) (ih _ _ ?_ ?_)
    · exact fun v hv => hf v (hv.cons a)
    · exact fun v hv => hg (a :: v) (hv.cons_cons a)
    · exact fun v hv => hf (a :: v) (hv.cons_cons a)
    · exact fun v hv => hg v (hv.cons a)
end GlobalTheory.ExpCong
