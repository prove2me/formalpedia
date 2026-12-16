-- Prove2me | solution 2 for GlobalTheory.LocMod.SplitUnif.exists_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:37:38.670576+00:00
-- url     : https://prove2.me/submissions/6f6ac0a4-e786-437a-885a-86da2a2a570d

import Mathlib
import Definitions.hex_48.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointBaseLatticeCoordsIntegralLastInPrime
import Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeConjOfIdemSum
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_24.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqMulOfValLtOne
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.SplitUnif
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (v : HeightOneSpectrum (𝓞 F)) (T b : 𝓞 F) (h1 : T ∈ v.asIdeal) (h2 : T ∉ v.asIdeal ^ 2)
    (hb : b ∈ v.asIdeal) : ∃ c ∈ v.adicCompletionIntegers F,
      algebraMap F (v.adicCompletion F) (b : F) = algebraMap F (v.adicCompletion F) (T : F) * c := by
  have hT : T ≠ 0 := by
    rintro rfl
    exact h2 (Ideal.zero_mem _)
  have hTF : (T : F) ≠ 0 := by
    intro h
    apply hT
    exact_mod_cast h
  have key : v.intValuation b ≤ v.intValuation T := by
    have hb1 := (v.intValuation_le_pow_iff_mem b 1).mpr (by simpa using hb)
    have hT2 := (v.intValuation_le_pow_iff_mem T 2).not.mpr h2
    rw [v.intValuation_eq_exp_neg_multiplicity hT] at hT2 ⊢
    refine hb1.trans ?_
    simp only [WithZero.exp_le_exp] at hT2 ⊢
    omega
  refine ⟨algebraMap F (v.adicCompletion F) ((b : F) / (T : F)), ?_, ?_⟩
  · change Valued.v (algebraMap F (v.adicCompletion F) ((b : F) / (T : F))) ≤ 1
    erw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_div₀]
    have e1 : v.valuation F (b : F) = v.intValuation b := v.valuation_of_algebraMap b
    have e2 : v.valuation F (T : F) = v.intValuation T := v.valuation_of_algebraMap T
    rw [e1, e2]
    exact div_le_one_of_le₀ key zero_le'
  · rw [← map_mul, mul_div_cancel₀ _ hTF]
