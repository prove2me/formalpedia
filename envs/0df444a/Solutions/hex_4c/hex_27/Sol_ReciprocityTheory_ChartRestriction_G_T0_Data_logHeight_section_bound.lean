-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.logHeight_section_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T04:34:31.627803+00:00
-- url     : https://prove2.me/submissions/977fbfb5-1ec5-49ed-a124-dbca5452e470

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_63.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UniformizerOfResidueIndep
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_e7.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormByPlaces
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_e7.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FsumEqSum
import Definitions.hex_a9.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightGeneratorLowerBound
import Theorems.hex_51.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_multiplicity_mul_logHeight_le
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_3a.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_Ep_ne
import Theorems.hex_4a.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fsum_eq_sum
import Theorems.hex_e5.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_primes_properties
import Theorems.hex_e3.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_nP_split
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (hF1d : d.TrivialPlaceHyp) (f : ∀ c, A c)
    (hf : ∀ c, f c ∈ 𝒜 c d.wL ∧ f c ≠ 0) :
    d.h0f h d.wL f ≤ d.mahlerMeasureHeight h f + d.cc / d.i * d.h0f h (d.n1 • d.wde) d.et +
      d.D * (Real.log (d.N + 1 : ℕ) + 1 / 2) * (d.cc / d.i) * (d.aG h (d.n1 • d.wde) d.et : ℝ) := by
  classical
  unfold h0f mahlerMeasureHeight aG
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have x2 := d.good_primes_properties hd h c
  have hfin : {p | p ∈ d.HtOne ∧ (d.nP h c d.wL (f c) p ≠ 0 ∨ d.nPMM h c (f c) p ≠ 0 ∨
      d.Ep h c p ≠ 0 ∨ d.nP h c (d.n1 • d.wde) (d.et c) p ≠ 0)}.Finite := by
    refine (((x2.2.2.1 _ _ (hf c).1 (hf c).2).union (x2.2.2.2 _ (hf c).1 (hf c).2)).union
      ((d.Ep_ne hd h c _ (hf c).1 (hf c).2).union
        (x2.2.2.1 _ _ (hd.et_mem c) (hd.et_ne c)))).subset ?_
    rintro p ⟨hp, h1 | h1 | h1 | h1⟩
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · exact Or.inl (Or.inr ⟨hp, h1⟩)
    · exact Or.inr (Or.inl ⟨hp, h1⟩)
    · exact Or.inr (Or.inr ⟨hp, h1⟩)
  set S := hfin.toFinset
  have mem : ∀ p, p ∈ d.HtOne → (d.nP h c d.wL (f c) p ≠ 0 ∨ d.nPMM h c (f c) p ≠ 0 ∨
      d.Ep h c p ≠ 0 ∨ d.nP h c (d.n1 • d.wde) (d.et c) p ≠ 0) → p ∈ S := fun p hp h1 => by
    simp only [S, Set.Finite.mem_toFinset]; exact ⟨hp, h1⟩
  rw [fsum_eq_sum _ S (fun p => (d.nP h c d.wL (f c) p : ℝ) * ReciprocityTheory.MultiplicativeHeights.h0 (d.gen p))
      (fun p hp h0 => mem p hp (Or.inl fun e => h0 (by simp [e]))),
    fsum_eq_sum _ S (fun p => (d.nPMM h c (f c) p : ℝ) * ReciprocityTheory.MultiplicativeHeights.h0 (d.gen p))
      (fun p hp h0 => mem p hp (Or.inr (Or.inl fun e => h0 (by simp [e])))),
    fsum_eq_sum _ S (fun p => (d.nP h c (d.n1 • d.wde) (d.et c) p : ℝ) * ReciprocityTheory.MultiplicativeHeights.h0 (d.gen p))
      (fun p hp h0 => mem p hp (Or.inr (Or.inr (Or.inr fun e => h0 (by simp [e]))))),
    fsum_eq_sum _ S (fun p => d.nP h c (d.n1 • d.wde) (d.et c) p * (d.dg (d.gen p) : ℤ))
      (fun p hp h0 => mem p hp (Or.inr (Or.inr (Or.inr fun e => h0 (by simp [e])))))]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ d.HtOne
  · simp only [Set.indicator_of_mem hp]
    have e := d.nP_split hd h c hp (f c)
    have k := d.multiplicity_mul_logHeight_le hd h hF1d c hp
    rw [e]; push_cast
    push_cast at k
    linarith
  · simp [Set.indicator_of_notMem hp]
end ReciprocityTheory.ChartRestriction.G.T0.Data
