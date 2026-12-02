-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.irreducible_factor_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:10.100502+00:00
-- url     : https://prove2.me/submissions/b02be37e-d2f9-4dc0-a24f-17d8794f37b8

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_e1.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HeightKerScaledSubstitutionLeOne
import Definitions.hex_98.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IrreducibleFactorStructure
import Definitions.hex_cd.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightLeTorusHeightSubst
import Definitions.hex_d0.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IrreducibleFactorHeightBound
import Theorems.hex_88.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_lineSection_eq_ratio_smul
import Theorems.hex_89.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_lineEval_eq_zero_iff
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_b9.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_eq_zero_of_xhom_zero
import Theorems.hex_3c.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_height_ker_scaledSubstitution_le_one
import Theorems.hex_57.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_irreducible_factor_structure
import Theorems.hex_fd.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_scaledSubstitution_of_homogeneous
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_bb.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_T0_hTX5_C_mul_X_pow_mul_pow
import Theorems.hex_01.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_T0_logHeight_le_torusHeight_subst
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
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (F : ι → KTp K d.D d.N)
    (hF : ∀ c, algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (F c) = d.fZ h c) (c : ι)
    (hpos : 0 < ReciprocityTheory.MultiplicativeHeights.h0 (F c)) :
    ∃ (F1 : MvPolynomial (UXVar d.D d.N) K) (m deF : ℕ), 1 ≤ m ∧ 1 ≤ deF ∧
      m * deF ≤ d.delc c ∧ Irreducible F1 ∧ XHom deF F1 ∧ UDegLE ((d.D + 1) * d.delc c) F1 ∧
      ReciprocityTheory.MultiplicativeHeights.h0 (F c) ≤ m * hT F1 ∧
      ∀ (n : ℕ) (Q : MvPolynomial (UXVar d.D d.N) K), XHom n Q → (d.evc c Q = 0 ↔ F1 ∣ Q) := by
  obtain ⟨F1, κ, a, m, deF, hκ, hm, hmd, hirr, hx, hu, hG, hphiG, hmh⟩ :=
    d.irreducible_factor_structure hd h F hF c hpos
  have hy : d.affineCoord c (d.jc c) ≠ 0 := by
    intro h0
    apply hd.w_base c
    have e := d.lineSection_eq_ratio_smul hd c (d.jc c)
    rw [h0, zero_smul] at e
    exact e
  have hx0 : d.linearSubstitution c (MvPolynomial.X (Sum.inr 0)) ≠ 0 := by
    intro h0
    have e := congrArg (MvPolynomial.eval (fun p : Fin (d.D + 2) × Fin (d.N + 1) =>
      if p = (0, d.jc c) then (1 : Ω c) else 0)) h0
    simp [linearSubstitution] at e
    exact hy e
  have hκ' : d.linearSubstitution c (MvPolynomial.C κ) ≠ 0 := by
    simp [linearSubstitution, hκ]
  have hF1 : d.linearSubstitution c F1 = 0 := by
    rw [hG, map_mul, map_mul, map_pow, map_pow] at hphiG
    simp only [mul_eq_zero, pow_eq_zero_iff', hκ', hx0, false_and, false_or] at hphiG
    exact hphiG.1
  have hF1ne : F1 ≠ 0 := hirr.ne_zero
  have hspan : (Ideal.span {F1}).IsPrime := (Ideal.span_singleton_prime hF1ne).mpr hirr.prime
  have hle : Ideal.span {F1} ≤ RingHom.ker (d.scaledSubstitution c) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, d.scaledSubstitution_of_homogeneous c deF F1 hx, hF1,
      map_zero, mul_zero]
  have hPp : (RingHom.ker (d.scaledSubstitution c)).IsPrime := RingHom.ker_isPrime _
  have heq : Ideal.span {F1} = RingHom.ker (d.scaledSubstitution c) := by
    by_contra hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    have h2 := d.height_ker_scaledSubstitution_le_one hd c
    have h3 : (Ideal.span {F1}).height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot]
      exact hF1ne
    have h4 : 1 ≤ (Ideal.span {F1}).height := Order.one_le_iff_ne_zero.mpr h3
    have h5 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (by gcongr) (h1.trans h2)
    exact absurd h5 (by norm_num)
  have hdeF : 1 ≤ deF := by
    by_contra h0
    have h0' : deF = 0 := by omega
    exact hF1ne (d.eq_zero_of_xhom_zero c F1 (fun s hs => (hx s hs).trans h0') hF1)
  have hkey : ∀ (n : ℕ) (Q : MvPolynomial (UXVar d.D d.N) K), XHom n Q →
      (d.evc c Q = 0 ↔ F1 ∣ Q) := by
    intro n Q hQ
    rw [d.lineEval_eq_zero_iff hd c n Q hQ, ← Ideal.mem_span_singleton, heq, RingHom.mem_ker,
      d.scaledSubstitution_of_homogeneous c n Q hQ]
    constructor
    · intro h0
      rw [h0, map_zero, mul_zero]
    · intro h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd (pow_eq_zero_iff'.mp h1).1 (MvPolynomial.X_ne_zero _)
      · exact MvPolynomial.rename_injective _ (Option.some_injective _) (by rw [h1, map_zero])
  have hFne : F c ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [ReciprocityTheory.MultiplicativeHeights.h0, ReciprocityTheory.MultiplicativeHeights.gaussAbs, ReciprocityTheory.MultiplicativeHeights.blockSphereMean] at hpos
  have hh : ReciprocityTheory.MultiplicativeHeights.h0 (F c) ≤ m * hT F1 := by
    have e1 := logHeight_le_torusHeight_subst (F c) hFne _ hmh
    rw [hG, hTX5_C_mul_X_pow_mul_pow κ hκ _ a m F1 hF1ne] at e1
    exact e1
  exact ⟨F1, m, deF, hm, hdeF, hmd, hirr, hx, hu, hh, hkey⟩
end ReciprocityTheory.ChartRestriction.G.T0.Data
