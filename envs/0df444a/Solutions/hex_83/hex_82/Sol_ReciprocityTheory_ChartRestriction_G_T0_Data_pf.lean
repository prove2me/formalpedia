-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:18.925886+00:00
-- url     : https://prove2.me/submissions/6f16ccbd-2d34-4a27-924c-e11726258e88

import Definitions.hex_4a.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDA
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_e7.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormByPlaces
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_a7.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDB
import Theorems.hex_27.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf_arch
import Theorems.hex_f6.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_nPa_support
import Theorems.hex_8b.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_of_nPa
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_fb.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_algK_eq
import Theorems.hex_e5.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_primes_properties
import Theorems.hex_96.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_factorization
import Theorems.hex_df.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf_fin
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_51.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_logHeight_prod_pow
import Theorems.hex_eb.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_multi_C
import Theorems.hex_d3.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_multi_mul
import Theorems.hex_1e.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_multi_pow
import Theorems.hex_9b.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_multi_prod
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_40.hex_2c.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gauss_height_additivity
import Theorems.hex_08.hex_e8.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_abs_log_support_finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory IsDedekindDomain
  ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (a : Ω c) (ha : a ≠ 0) :
    (∑ᶠ la, (d.nLa h c la (algebraMap (Ω c) (OmS (Ω c) d.D d.N) a) : ℝ) * logNorm la) /
        (Module.finrank ℚ K : ℝ) +
      ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), (d.nPa h c p a : ℝ) * h0 (d.gen p) =
      meanK (fun sg => ∫ z, d.lsum c sg a z ∂(blockSphereProb d.D (d.N + 1))) := by
  letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
  set y := algebraMap (Ω c) (OmS (Ω c) d.D d.N) a with hydef
  have hy : y ≠ 0 := (map_ne_zero _).2 ha
  obtain ⟨κ, hκ, hN⟩ := (d.norm_factorization hd h).1 c a ha
  have hSfin := d.nPa_support hd h c a ha
  set T := hSfin.toFinset with hTdef
  set n : Ideal (KTp K d.D d.N) → ℤ := fun p => d.nPa h c p a with hndef
  set g : Ideal (KTp K d.D d.N) → KTf K d.D d.N :=
    fun p => algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (d.gen p) with hgdef
  have hN' : Algebra.norm (KTf K d.D d.N) y =
      algebraMap K (KTf K d.D d.N) κ * ∏ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), g p ^ (n p) := hN
  have hTmem : ∀ p, p ∈ T ↔ p ∈ d.HtOne ∧ n p ≠ 0 := fun p => by
    rw [hTdef, Set.Finite.mem_toFinset]; rfl
  have hprod : ∏ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), g p ^ (n p) = ∏ p ∈ T, g p ^ (n p) := by
    apply finprod_cond_eq_prod_of_cond_iff
    intro p hp
    rw [hTmem]
    constructor
    · intro h1; exact ⟨h1, fun h0' => hp (by rw [h0', zpow_zero])⟩
    · exact fun h1 => h1.1
  have hNm0 : Algebra.norm (KTf K d.D d.N) y ≠ 0 := by
    by_cases hfin : Module.Finite (KTf K d.D d.N) (OmS (Ω c) d.D d.N)
    · exact Algebra.norm_ne_zero_iff.2 hy
    · rw [Algebra.norm_eq_one_of_not_module_finite hfin]; exact one_ne_zero
  have hinj := IsFractionRing.injective (KTp K d.D d.N) (KTf K d.D d.N)
  have hgen : ∀ p ∈ T, d.gen p ≠ 0 := by
    intro p hp h0'
    apply hNm0
    rw [hN', hprod, Finset.prod_eq_zero hp (by
      simp only [g, h0', map_zero]; exact zero_zpow _ ((hTmem p).1 hp).2), mul_zero]
  set e : Ideal (KTp K d.D d.N) → Fin (d.D + 1) → ℕ :=
    fun p b => if b = 0 then 0 else d.dg (d.gen p) with hedef
  have hmh : ∀ p ∈ T, IsMultiHomogeneous (e p) (d.gen p) := fun p hp =>
    (d.good_primes_properties hd h c).2.1 p ((hTmem p).1 hp).1 (d.good_of_nPa h c p a ((hTmem p).1 hp).2)
  set PA' : KTp K d.D d.N := ∏ p ∈ T, d.gen p ^ (n p).toNat with hPA'def
  set PA : KTp K d.D d.N := C κ * PA' with hPAdef
  set PB : KTp K d.D d.N := ∏ p ∈ T, d.gen p ^ (-n p).toNat with hPBdef
  have hPA0' : PA' ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hgen p hp)
  have hPA0 : PA ≠ 0 := mul_ne_zero (by rw [Ne, C_eq_zero]; exact hκ) hPA0'
  have hPB0 : PB ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hgen p hp)
  have hPAm' := multi_prod T (fun p => (n p).toNat • e p) (fun p => d.gen p ^ (n p).toNat)
    (fun p hp => multi_pow (hmh p hp) _)
  have hPAm := multi_mul (multi_C κ) hPAm'
  have hPBm := multi_prod T (fun p => (-n p).toNat • e p) (fun p => d.gen p ^ (-n p).toNat)
    (fun p hp => multi_pow (hmh p hp) _)
  have hAB : Algebra.norm (KTf K d.D d.N) y * algebraMap (KTp K d.D d.N) (KTf K d.D d.N) PB =
      algebraMap (KTp K d.D d.N) (KTf K d.D d.N) PA := by
    rw [hN', hprod, d.algK_eq, hPAdef, hPBdef, hPA'def]
    simp only [map_mul, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hg0 : g p ≠ 0 := fun h0' => hgen p hp (hinj (by rw [map_zero]; exact h0'))
    show g p ^ n p * g p ^ (-n p).toNat = g p ^ (n p).toNat
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hg0]
    congr 1; omega
  have hh0 : h0 PA - h0 PB = ∑ p ∈ T, (n p : ℝ) * h0 (d.gen p) := by
    have h1 : h0 PA = h0 PA' :=
      (gauss_height_additivity K (d.D + 1) (d.N + 1) _ _ PA' PA' (Nat.succ_pos _) hPA0' hPA0' hPAm' hPAm').2 κ hκ
    rw [h1, hPA'def, hPBdef, logHeight_prod_pow (Nat.succ_pos _) T e d.gen (fun p => (n p).toNat) hgen hmh,
      logHeight_prod_pow (Nat.succ_pos _) T e d.gen (fun p => (-n p).toNat) hgen hmh,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have : ((n p).toNat : ℝ) - ((-n p).toNat : ℝ) = n p := by
      have := Int.toNat_sub_toNat_neg (n p)
      exact_mod_cast this
    rw [← sub_mul, this]
  have hsum : ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne), (d.nPa h c p a : ℝ) * h0 (d.gen p) =
      ∑ p ∈ T, (n p : ℝ) * h0 (d.gen p) := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro p hp
    rw [hTmem]
    constructor
    · intro h1; exact ⟨h1, fun h0' => hp (by simp [hndef] at h0' ⊢; simp [h0'])⟩
    · exact fun h1 => h1.1
  have hsplit : h0 PA - h0 PB = ((∑ᶠ w : FinitePlace K,
      (Real.log (gaussAbs w PA) - Real.log (gaussAbs w PB))) +
      ∑ sg : K →+* ℂ, (blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PA) -
        blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PB))) /
        (Module.finrank ℚ K : ℝ) := by
    unfold h0
    rw [finsum_sub_distrib (gauss_abs_log_support_finite PA hPA0) (gauss_abs_log_support_finite PB hPB0),
      Finset.sum_sub_distrib]
    ring
  have hfinp : ∑ᶠ w : FinitePlace K, (Real.log (gaussAbs w PA) - Real.log (gaussAbs w PB)) =
      -∑ᶠ la, (d.nLa h c la y : ℝ) * logNorm la := by
    have := finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w => Real.log (gaussAbs w PA) - Real.log (gaussAbs w PB))
    rw [← this, ← finsum_neg_distrib]
    apply finsum_congr
    intro la
    exact d.pf_fin hd h c y hy PA PB hPA0 hPB0 hAB la
  have harch : ∑ sg : K →+* ℂ, (blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PA) -
        blockSphereMean (d.D + 1) (d.N + 1) (MvPolynomial.map sg PB)) =
      ∑ sg : K →+* ℂ, ∫ z, d.lsum c sg a z ∂(blockSphereProb d.D (d.N + 1)) :=
    Finset.sum_congr rfl fun sg _ => d.pf_arch hd h c a ha PA PB hPA0 hPB0 _ _ hPAm hPBm hAB sg
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  unfold meanK
  rw [hsum, ← hh0, hsplit, hfinp, harch, hcard]
  field_simp
  ring
end ReciprocityTheory.ChartRestriction.G.T0.Data
