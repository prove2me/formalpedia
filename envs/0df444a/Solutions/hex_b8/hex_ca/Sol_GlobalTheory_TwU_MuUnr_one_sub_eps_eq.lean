-- Prove2me | solution 1 for GlobalTheory.TwU.MuUnr.one_sub_eps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:29.638684+00:00
-- url     : https://prove2.me/submissions/4864b5e1-6917-4fbc-8da0-112726b2ee94

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_80.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfFibres
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Theorems.hex_c5.hex_e2.Thm_GlobalTheory_TwU_MuUnr_exists_pow_eq_span
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.MuUnr
namespace GlobalTheory.TwU.MuUnr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ s : 𝓞 F, s ∈ v.asIdeal ∧ ∃ c ∈ RInt F E,
      1 - Formalism.UG.P.afsplitEps E v = (algebraMap F E (s : F) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * c := by
  obtain ⟨n, s, hn, hs⟩ := exists_pow_eq_span v
  have hsv : s ∈ v.asIdeal := Ideal.pow_le_self hn.ne' (hs ▸ Ideal.mem_span_singleton_self s)
  have hsw : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → s ∉ w.asIdeal := fun w hw h => by
    have h1 : v.asIdeal ^ n ≤ w.asIdeal := by rw [hs, Ideal.span_le, Set.singleton_subset_iff]; exact h
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le h1))).symm
  have hs0 : (s : F) ≠ 0 := by
    intro h0
    have : s = 0 := by exact_mod_cast h0
    subst this
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hs
    exact v.ne_bot (pow_eq_zero_iff hn.ne' |>.1 hs)
  let a : FiniteAdeleRing (𝓞 F) F := algebraMap F _ (s : F)⁻¹ * (1 - Formalism.UG.P.afsplitI v 1)
  have ha : a ∈ intAd F := by
    intro w
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v ((((s : F)⁻¹ : F) : HeightOneSpectrum.adicCompletion F w) * ((1 : HeightOneSpectrum.adicCompletion F w) - Formalism.UG.P.afsplitI v 1 w)) ≤ 1
    by_cases hw : w = v
    · subst hw
      rw [Formalism.UG.P.afsplitI_self, sub_self, mul_zero, map_zero]
      exact zero_le'
    · rw [Formalism.UG.P.afsplitI_ne v w hw, sub_zero, mul_one, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_inv₀,
        show ((s : F)) = algebraMap (𝓞 F) F s from rfl, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 (hsw w hw), inv_one]
  refine ⟨s, hsv, (1 : E) ⊗ₜ[F] a, Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩), ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
    Formalism.UG.P.afsplitEps, show (1 : E ⊗[F] HeightOneSpectrum.adicCompletion F v) = 1 ⊗ₜ[F] 1 from rfl, Formalism.UG.P.afsplitIE_tmul,
    Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
  congr 1
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, (algebraMap F (FiniteAdeleRing (𝓞 F) F)).map_one, one_mul]
end GlobalTheory.TwU.MuUnr
