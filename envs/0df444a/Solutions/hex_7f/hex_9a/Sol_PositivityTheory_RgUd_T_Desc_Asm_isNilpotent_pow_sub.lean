-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Asm.isNilpotent_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:09:21.559736+00:00
-- url     : https://prove2.me/submissions/426fe417-f741-41a3-8f93-cc901995687b

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.Asm
theorem _root_.solution {x y : Matrix (Fin n) (Fin n) k} (hc : Commute x y) (h : IsNilpotent (x - y)) (j : ℕ) :
    IsNilpotent (x ^ j - y ^ j) := by
  set S := ∑ i ∈ Finset.range j, x ^ i * y ^ (j - 1 - i) with hS
  have e : S * (x - y) = x ^ j - y ^ j := hc.geom_sum₂_mul j
  have hx : Commute S x := Commute.sum_left _ _ _ fun i _ =>
    ((Commute.refl x).pow_left i).mul_left (hc.symm.pow_left _)
  have hy : Commute S y := Commute.sum_left _ _ _ fun i _ =>
    (hc.pow_left i).mul_left ((Commute.refl y).pow_left _)
  rw [← e]
  exact Commute.isNilpotent_mul_left (hx.sub_right hy) h
end PositivityTheory.RgUd.T.Desc.Asm
