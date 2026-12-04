-- Prove2me | solution 1 for GlobalTheory.ClassScalarValue.val_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:07:20.786153+00:00
-- url     : https://prove2.me/submissions/b03fc789-3e2d-41f3-bed3-627ec74a2210

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuationStatement
import Definitions.hex_d9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisorStatement
import Definitions.hex_7b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicCharacterEqProdUnramifiedValueZpowStatement
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Theorems.hex_60.hex_d3.Thm_GlobalTheory_ClassScalarValue_cP_cP
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_ClassScalarValue_above_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_Host_HChar_resFin_apply
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_82.hex_f3.Thm_GlobalTheory_CharLocProd_val_algebraMap
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClassScalarValue
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.Pj GlobalTheory.IdemSupport
open scoped TensorProduct Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.ClassScalarValue
theorem _root_.solution (hv : ∀ (k : D.host.E) (Q : HeightOneSpectrum (𝓞 D.host.E)),
      (cP Q).valuation D.host.E (star k) = Q.valuation D.host.E k)
    (χ : HChar D.host.E) {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : cP P ≠ P)
    (h : ∀ k, χ.resFin (P.under (𝓞 D.host.F)) k = 1) (h1 : χ.UnrAt P) (h2 : χ.UnrAt (cP P)) :
    χ.val P * χ.val (cP P) = 1 := by
  classical
  obtain ⟨π, hπ, hπ'⟩ : ∃ π : 𝓞 D.host.E, P.intValuation π = WithZero.exp (-1 : ℤ) ∧ π ∉ (cP P).asIdeal := by
    obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
    by_cases hm : π ∈ (cP P).asIdeal
    · have hn : ¬ P.asIdeal ≤ (cP P).asIdeal := fun hle => hP (eq_of_le hle).symm
      obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 hn
      have hbb : P.intValuation (b ^ 2) < P.intValuation π := by
        have := (P.intValuation_le_pow_iff_mem (b ^ 2) 2).2 (Ideal.pow_mem_pow hb 2)
        refine this.trans_lt ?_
        rw [hπ, WithZero.exp_lt_exp]; norm_num
      refine ⟨π + b ^ 2, (Valuation.map_add_eq_of_lt_left _ hbb).trans hπ, fun hs => hb' ?_⟩
      exact (cP P).isPrime.mem_of_pow_mem 2 ((Ideal.add_mem_iff_right _ hm).1 hs)
    · exact ⟨π, hπ, hm⟩
  have a1 : P.valuation D.host.E (π : D.host.E) = WithZero.exp (-1 : ℤ) :=
    (P.valuation_of_algebraMap (K := D.host.E) π).trans hπ
  have a2 : (cP P).valuation D.host.E (π : D.host.E) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := D.host.E) (cP P)).2 hπ'
  have a3 : P.valuation D.host.E (star (π : D.host.E)) = 1 := by
    rw [← a2, ← hv _ (cP P), cP_cP]
  obtain ⟨t, ht⟩ := (D.sp.cm.fixed ((π : D.host.E) * star (π : D.host.E))).1 (by rw [star_mul, star_star])
  have b1 : P.valuation D.host.E (algebraMap D.host.F D.host.E t) = WithZero.exp (-1 : ℤ) := by
    rw [ht, map_mul, a1, a3, mul_one]
  have b2 : (cP P).valuation D.host.E (algebraMap D.host.F D.host.E t) = WithZero.exp (-1 : ℤ) := by
    rw [ht, map_mul, a2, hv, a1, one_mul]
  have t0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at b1
    exact WithZero.exp_ne_zero b1.symm
  have := h (Units.mk0 t t0)
  rw [HChar.resFin_apply, above_eq, Finset.prod_pair hP.symm] at this
  have key : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), χ.UnrAt Q → ∀ k : D.host.Eˣ,
      Q.valuation D.host.E (k : D.host.E) = WithZero.exp (-1 : ℤ) → χ.locK Q k = χ.val Q := fun Q hQ k hk =>
    χ.val_eq hQ (atFin Q k) ((GlobalTheory.CharLocProd.val_algebraMap Q (k : D.host.E)).trans hk)
  rwa [key P h1 _ b1, key _ h2 _ b2] at this
end GlobalTheory.ClassScalarValue
