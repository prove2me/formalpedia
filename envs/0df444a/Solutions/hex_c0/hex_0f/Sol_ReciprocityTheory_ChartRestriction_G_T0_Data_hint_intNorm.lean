-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.hint_intNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:35:55.093235+00:00
-- url     : https://prove2.me/submissions/14183524-8636-4a3f-bfaa-b5cd71870446

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_60.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ComponentFormProperties
import Definitions.hex_9a.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormPts
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_08.hex_3b.Def_ReciprocityTheory_SemistableReduction_AevalIsWeightedHomogeneous
import Definitions.hex_e7.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintIntOfBounds
import Definitions.hex_4c.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintLogFinprod
import Theorems.hex_c0.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_T0_hintMH_C_mul
import Theorems.hex_d9.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_hintMH_map
import Theorems.hex_4d.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_evT_eq
import Theorems.hex_02.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_good_split
import Theorems.hex_ef.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_good_of_ne
import Theorems.hex_47.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_log_finprod
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_f5.hex_09.Thm_GaussValuationUniqueness_sub_apply
import Theorems.hex_97.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_at_sg
import Theorems.hex_96.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_factorization
import Theorems.hex_0f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_omS_finite
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_09.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_ae_tail
import Theorems.hex_00.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_T0_hint_logInt_tail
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
open NumberField MeasureTheory ReciprocityTheory.MultiplicativeHeights
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (sg : K →+* ℂ) (g : Ω c) (hg : g ≠ 0) :
    Integrable (fun z : ReciprocityTheory.MultiplicativeHeights.BlockSphere d.D (d.N + 1) =>
      ∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)), Real.log ‖P g‖)
      (ReciprocityTheory.MultiplicativeHeights.blockSphereProb d.D (d.N + 1)) := by
  letI : Algebra (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.KTtoS h c).toAlgebra
  haveI : FiniteDimensional (KTf K d.D d.N) (OmS (Ω c) d.D d.N) := (d.omS_finite hd h c).1
  obtain ⟨κ, hκ, hN⟩ := (d.norm_factorization hd h).1 c g hg
  obtain ⟨a, b, ha, hb, hsplit⟩ := d.hint_good_split hd h c _
    (fun p _ hp => d.hint_good_of_ne c p hp)
  rw [hsplit] at hN
  have hNm0 : Algebra.norm (KTf K d.D d.N) (algebraMap (Ω c) (OmS (Ω c) d.D d.N) g) ≠ 0 :=
    Algebra.norm_ne_zero_iff.2 ((map_ne_zero_iff _ (algebraMap (Ω c) _).injective).2 hg)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero, mul_zero] at hN
    exact hNm0 hN
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, mul_zero] at hN
    exact hNm0 hN
  set a' : KTp K d.D d.N := MvPolynomial.C κ * a with ha'
  have hkey : Algebra.norm (KTf K d.D d.N) (algebraMap (Ω c) (OmS (Ω c) d.D d.N) g) *
      algebraMap (KTp K d.D d.N) (KTf K d.D d.N) b = algebraMap (KTp K d.D d.N) (KTf K d.D d.N) a' := by
    have hbne : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0
    rw [hN, ha', map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    field_simp
  have hmapb : MvPolynomial.map sg b ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective sg sg.injective)).2 hb0
  have hmapa : MvPolynomial.map sg a' ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective sg sg.injective)).2
      (mul_ne_zero (by simpa using hκ) ha0)
  have hn : 0 < d.N + 1 := Nat.succ_pos _
  obtain ⟨βb, hβb0, hβb⟩ := hintMH_map hb sg
  obtain ⟨βa, hβa0, hβa⟩ := hintMH_map (hintMH_C_mul κ ha) sg
  have hIa := hint_logInt_tail hn hmapa hβa hβa0 0
  have hIb := hint_logInt_tail hn hmapb hβb hβb0 0
  refine (hIa.sub hIb).congr ?_
  filter_upwards [d.norm_at_sg hd h c sg, hint_ae_tail hn hmapb hβb hβb0 0] with z hz hbz
  obtain ⟨hfin, -, hcl1, -⟩ := hz
  have hbz' : d.evT sg 0 (d.tOf z) b ≠ 0 := by rw [hint_evT_eq]; exact hbz
  have hprod := hcl1 g a' b 0 hg hb0 hkey hbz'
  have hPg : ∀ P ∈ d.ST c sg (d.tOf z), P g ≠ 0 := fun P _ =>
    (map_ne_zero_iff P P.injective).2 hg
  have hprod0 : (∏ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)), P g) ≠ 0 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
    exact Finset.prod_ne_zero_iff.2 fun P hP => hPg P (hfin.mem_toFinset.1 hP)
  have haz : d.evT sg 0 (d.tOf z) a' ≠ 0 := by
    intro h0; rw [h0, zero_div] at hprod; exact hprod0 hprod.symm
  simp only [Pi.sub_apply]
  rw [hint_log_finprod _ hfin _ hPg, ← hprod, norm_div, Real.log_div (norm_ne_zero_iff.2 haz)
    (norm_ne_zero_iff.2 hbz'), hint_evT_eq, hint_evT_eq]
end ReciprocityTheory.ChartRestriction.G.T0.Data
