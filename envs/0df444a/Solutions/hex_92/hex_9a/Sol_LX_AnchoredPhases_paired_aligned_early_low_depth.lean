-- Prove2me | solution 1 for LX.AnchoredPhases.paired_aligned_early_low_depth
-- status  : ACCEPTED   (prove)
-- author  : @chaos-ghost
-- created : 2026-11-02T20:47:15.450223+00:00
-- url     : https://prove2.me/submissions/53da7fd3-8efd-4b98-b94e-3269863cffec

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_49.hex_5d.Def_LX_AffineCrossings
import Definitions.hex_f4.hex_61.Def_LX_AnchoredPhases
import Definitions.hex_af.hex_12.Def_LX_BackwardDepth
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_aa.hex_b9.Def_LX_FiniteInversionBalance
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_b6.hex_b9.Def_LX_FixedCountReflection
import Definitions.hex_81.hex_2c.Def_LX_ForwardPrefixContraction
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_31.hex_13.Def_LX_MinimumHeightRanks
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
import Theorems.hex_03.hex_47.Thm_LX_AnchoredPhases_near_top_prefix_forward
import Theorems.hex_54.hex_7e.Thm_LX_AnchoredPhases_near_top_prefix_tail_offset
import Theorems.hex_ba.hex_5e.Thm_LX_AnchoredPhases_reanchor_height

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCoordinates
end LX.Core.FiniteCoordinates
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.FiniteDropBudget
end LX.FiniteDropBudget
namespace LX.ForwardCarrier
end LX.ForwardCarrier
namespace LX.PairCore
end LX.PairCore
namespace List
end List

section
/-!
The L/R/X Cayley graph on `Equiv.Perm (Fin n)`. Right multiplication acts
on positions: `L` rotates the list to the left, `R` to the right, and `X`
exchanges its first two entries. The extended diameter avoids the convention
that a disconnected graph has natural-valued diameter zero.
-/
namespace LX.Core



















@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_cons {n : ℕ} [NeZero n] (a : Letter) (w : List Letter) :
    eval (n := n) (a :: w) = a.eval * eval w := by simp [eval]

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by simp [eval]






end LX.Core

end

section
/-! Signed affine crossing data obtained from an actual balanced phase lift.
The row-sum identity is proved from bijectivity of endpoint residues. -/
namespace LX.Core.AffineLift
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]






















@[simp] theorem crossing_self (d : Fin n → ℤ) (i : Fin n) : crossing d i i = 0 := by
  simp [crossing, crossingNumerator]









end LX.Core.AffineLift

end

section
/-! Physical positions, a paid cursor, and literal L/R/X words.
Every physical operation is proved to induce the same visible generator.
A realized balanced lift ends at the original target in its exact orientation. -/
namespace LX.Core.PhysicalModel
open scoped Fin.IntCast Fin.NatCast Fin.CommRing
open AffineLift



variable {n : ℕ} [NeZero n]















@[simp] theorem visible_initial : visible (initial (n := n)) = 1 := by
  simp [visible, initial]


end LX.Core.PhysicalModel

end

section
/-! Extend a finite permutation to a contiguous window of a larger ambient
permutation, fixing every external label. No ambient size is changed. -/
namespace LX.Core.FiniteWindow
variable {n b : ℕ}



















@[simp] theorem permutation_embed (W : Window n b) (p : State b) (i : Fin b) :
    permutation W p (embed W i)=embed W (p i) := p.extendDomain_apply_image (windowEquiv W) i



@[simp] theorem permutation_symm (W : Window n b) (p : State b) :
    (permutation W p).symm=permutation W p.symm := rfl







end LX.Core.FiniteWindow

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem mem_descendingPositions (p : State n) (i : Fin n) :
    i ∈ descendingPositions p ↔ (p i).val < i.val := by
  simp [descendingPositions]









@[simp] theorem descending_positions_one : descendingPositions (1 : State n) = ∅ := by
  ext i
  simp




















end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {n : ℕ}



@[simp] theorem inversion_indicator_self (p : State n) (i : Fin n) :
    inversionIndicator p i i=0 := by simp [inversionIndicator]















end LX.Core.FiniteCuts

end

section
namespace LX.Core.FiniteCuts
open scoped Fin.NatCast Fin.CommRing
variable {n : ℕ}



@[simp] theorem mem_fixedPositions (p : State n) (i : Fin n) :
    i ∈ fixedPositions p ↔ p i=i := by simp [fixedPositions]









end LX.Core.FiniteCuts

end

section
namespace LX.Core



@[simp] theorem Letter.eval_inverse {n : ℕ} [NeZero n] (c : Letter) :
    c.inverse.eval (n := n) = (c.eval)⁻¹ := by
  cases c <;> simp [inverse, Letter.eval, L, R, X]








end LX.Core

end

section
/-! Directed LX words. No inverse generator is included in the alphabet.
The target bound is a proposition, not an axiom or an assumed estimate. -/
namespace LX









@[simp] theorem eval_nil {n : ℕ} [NeZero n] : eval (n := n) [] = 1 := rfl

@[simp] theorem eval_append {n : ℕ} [NeZero n] (u v : List Letter) :
    eval (n := n) (u ++ v) = eval u * eval v := by
  simp [eval]





























end LX

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]







theorem cyclic_offset_reanchor (p : State n) (a b i : Fin n) :
    cyclicOffset p b i=cyclicOffset p a i-cyclicOffset p a b := by
  unfold cyclicOffset
  abel




























end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.AffineLift
variable {n : ℕ} [NeZero n]

theorem cyclic_offset_normalized (p : State n) (a i : Fin n) :
    cyclicOffset p a i=permutation p a i-i := by
  unfold cyclicOffset
  change p i-i-(p a-a)=p i+(a-p a)-i
  abel










end LX.AnchoredPhases

end

section
namespace LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.AffineLift LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

theorem offset_zero_iff_source_fixed (p : State n) (a i : Fin n) :
    cyclicOffset p a i=0 ↔ permutation p a i=i := by
  rw [cyclic_offset_normalized,sub_eq_zero]









end LX.AnchoredPhases

end

namespace LX.AnchoredPhases
end LX.AnchoredPhases
open LX
open LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

/-- Among two nonhead phases of equal height with cheap finishes, the
larger gap has an early low-depth position. No rank-peak bound is needed. -/
theorem solution (p : State n) (a b : Fin n)
    (hh : 2 ≤ height p a) (hheight : height p b=height p a)
    (hheada : p 0 ≠ p a-a) (hheadb : p 0 ≠ p b-b)
    (hlasta : ∀ i : Fin n,p i-i=p a-a → i.val ≤ a.val)
    (hlastb : ∀ i : Fin n,p i-i=p b-b → i.val ≤ b.val)
    (hfa : a.val+(-p a).val=(a-p a).val)
    (hfb : b.val+(-p b).val=(b-p b).val)
    (hgb : 0 < (b-p b).val) (hgap : (b-p b).val < (a-p a).val) :
    ∃ i : Fin n,backwardDepth (_root_.LX.AnchoredPhases.displacement p a) i < height p a-1 ∧
      i.val ≤ (a-p a).val := by
  classical
  by_contra hnone
  let G := (a-p a).val
  let V := (b-p b).val
  let t := G-V
  have hpre (i : Fin n) (hi : i.val ≤ G) : height p a-1 ≤ backwardDepth (_root_.LX.AnchoredPhases.displacement p a) i := by
    by_contra hd
    exact hnone ⟨i,by omega,hi⟩
  have hhead : permutation p a 0 ≠ 0 := by
    intro he
    apply hheada
    change p 0+(a-p a)=0 at he
    linear_combination he
  have hfix (i : Fin n) (hi : permutation p a i=i) : i.val ≤ G := by
    have hr : p i-i=p a-a := by
      change p i+(a-p a)=i at hi
      linear_combination hi
    have hb := hlasta i hr
    omega
  have hoffval : (cyclicOffset p a b).val=t := by
    have he : cyclicOffset p a b=(a-p a)-(b-p b) := by unfold cyclicOffset; ring
    rw [he,Fin.coe_sub_iff_le.mpr (show b-p b ≤ a-p a from hgap.le)]
  have hcount : belowCount p a t=t := by
    have he := reanchor_height p a b
    rw [hoffval,hheight] at he
    omega
  let A := Finset.univ.filter fun i : Fin n => (cyclicOffset p a i).val < t
  let T := Finset.Ioc (b-p b) (a-p a)
  have hT : T.card=t := by dsimp only [T,t,G,V]; rw [Fin.card_Ioc]
  have hA : A.card=t := hcount
  have hsub : T ⊆ A := by
    intro i hi
    have hi' := Finset.mem_Ioc.mp hi
    have hil : V < i.val := hi'.1
    have hir : i.val ≤ G := hi'.2
    have hbnd := near_top_prefix_tail_offset p a G hh hhead hfix hpre i hir
    have hle : (cyclicOffset p a i).val ≤ t := by omega
    have hne : (cyclicOffset p a i).val ≠ t := by
      intro he
      have hoff : cyclicOffset p a i=cyclicOffset p a b := Fin.ext (by omega)
      have hbi : permutation p b i=i := by
        apply (offset_zero_iff_source_fixed p b i).mp
        rw [cyclic_offset_reanchor p a b i,hoff,sub_self]
      have hr : p i-i=p b-b := by
        change p i+(b-p b)=i at hbi
        linear_combination hbi
      have hib := hlastb i hr
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have heq : A=T := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hzero : (0 : Fin n) ∉ A := by rw [heq]; simp [T]
  have hheadlo : t ≤ (cyclicOffset p a 0).val := by
    by_contra he
    exact hzero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have hheadne : (cyclicOffset p a 0).val ≠ t := by
    intro he
    have hoff : cyclicOffset p a 0=cyclicOffset p a b := Fin.ext (by omega)
    have hz : cyclicOffset p b 0=0 := by rw [cyclic_offset_reanchor p a b 0,hoff,sub_self]
    apply hheadb
    simpa only [cyclicOffset,sub_zero,sub_eq_zero] using hz
  have hn1 : 1 < n := by have := (a-p a).isLt; omega
  have hv1 : (1 : Fin n).val=1 := by simp [Nat.mod_eq_of_lt hn1]
  have hq0 : (permutation p a 0).val=(cyclicOffset p a 0).val := by
    rw [cyclic_offset_normalized,sub_zero]
  have hp := near_top_prefix_forward p a (G+1) hh hhead (fun j hj => hpre j (by omega))
  have hfix1 : permutation p a 1=1 := (hp 0 (by simp)).2 1
    (by simp only [Fin.val_zero,hv1]; omega) (by rw [hv1]; omega)
  have hoff1 : cyclicOffset p a 1=0 := (offset_zero_iff_source_fixed p a 1).mpr hfix1
  have hmem : (1 : Fin n) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hoff1,Fin.val_zero]
    omega
  rw [heq] at hmem
  have hv := (Finset.mem_Ioc.mp hmem).1
  change (b-p b).val < (1 : Fin n).val at hv
  omega
