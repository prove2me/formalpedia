-- Prove2me | solution 1 for GlobalTheory.JetOneTan.jetOne_tan_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:18:06.754073+00:00
-- url     : https://prove2.me/submissions/fbeff00b-b980-4448-bbf6-81e23e518ad1

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_bf.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqTan
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetOrderOneTangentDecomp
import Theorems.hex_a7.hex_5b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqJet_mem_pow_of_trunc_eq_zero
import Theorems.hex_51.hex_41.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqTan_eq_zero_of_tan
import Theorems.hex_2a.hex_7f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqTan_jetTan_alt
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetOneTan
namespace GlobalTheory.JetOneTan
theorem _root_.solution : ∀ {S : Type} [CommRing S] {ρ : Type} [Fintype ρ] [DecidableEq ρ],
    (∀ r : ρ, (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) (Ideal.Quotient.mk _ (MvPolynomial.X r)) = 0) ∧
    ∀ p : Jet S ρ (0 + 1), (jetTrunc : Jet S ρ (0 + 1) →ₐ[S] Jet S ρ 0) p = 0 →
      (∀ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).fst = 0) ∧
      p = ∑ r, ((jetTan r : Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).snd •
        (Ideal.Quotient.mk _ (MvPolynomial.X r) : Jet S ρ (0 + 1)) := by
  intro S _ ρ _ _
  refine ⟨fun r => ?_, fun p hp => ?_⟩
  · show Ideal.Quotient.mk _ (MvPolynomial.X r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.subset_span ⟨r, rfl⟩
  have hI : p ∈ Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqJet.Ij S ρ (0 + 1) := by
    have := Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqJet.mem_pow_of_trunc_eq_zero p hp
    rwa [pow_one] at this
  have hfst : ∀ r, ((Formalism.L2.Pj.jetTan r : Formalism.L2.Pj.Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).fst = 0 := by
    intro r
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun (R := Formalism.L2.Pj.Jet S ρ (0 + 1))).1 hI
    rw [← hc, map_sum, TrivSqZeroExt.fst_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqTan.jetTan_alt, TrivSqZeroExt.fst_mul]
    split_ifs
    · rw [DualNumber.fst_eps, mul_zero]
    · rw [TrivSqZeroExt.fst_zero, mul_zero]
  refine ⟨hfst, ?_⟩
  rw [← sub_eq_zero]
  refine Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqTan.eq_zero_of_tan _ ?_ fun l => ?_
  · refine Ideal.sub_mem _ hI (Ideal.sum_mem _ fun r _ => ?_)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
  · rw [map_sub, map_sum]
    have e : ∀ r ∈ (Finset.univ : Finset ρ),
        (Formalism.L2.Pj.jetTan l : Formalism.L2.Pj.Jet S ρ (0 + 1) →ₐ[S] DualNumber S)
          (((Formalism.L2.Pj.jetTan r : Formalism.L2.Pj.Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).snd •
            (Ideal.Quotient.mk _ (MvPolynomial.X r) : Formalism.L2.Pj.Jet S ρ (0 + 1))) =
        if l = r then ((Formalism.L2.Pj.jetTan r : Formalism.L2.Pj.Jet S ρ (0 + 1) →ₐ[S] DualNumber S) p).snd •
          (DualNumber.eps : DualNumber S) else 0 := by
      intro r _
      rw [map_smul]
      have := Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqTan.jetTan_alt (R := S) l r
      erw [this]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · exact smul_zero _
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
    ext
    · rw [TrivSqZeroExt.fst_sub, hfst, TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero, sub_zero,
        TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, _root_.mul_one, sub_self,
        TrivSqZeroExt.snd_zero]
end GlobalTheory.JetOneTan
