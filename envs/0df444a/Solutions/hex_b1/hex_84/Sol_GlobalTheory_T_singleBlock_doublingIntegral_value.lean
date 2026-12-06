-- Prove2me | solution 1 for GlobalTheory.T.singleBlock_doublingIntegral_value
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:51.429349+00:00
-- url     : https://prove2.me/submissions/d910c5e0-8556-4544-aa8f-c4a2d0a78a71

import Mathlib
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValue
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_e3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValueStatement
import Theorems.hex_ca.hex_cb.Thm_Formalism_DoubleCosetMeasures_Final_glRed
import Theorems.hex_ad.hex_20.Thm_Formalism_DoubleCosetMeasures_Final_lemmaUSplit
import Theorems.hex_66.hex_34.Thm_Formalism_DoubleCosetMeasures_Final_volJadd
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_db.hex_ad.Thm_GlobalTheory_Mem_NrmCompl_exists_isNrm
import Theorems.hex_23.hex_14.Thm_GlobalTheory_Mem_SingleQ_finite_kF
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_Mem_SingleQ_isCompact_GLint
import Theorems.hex_d2.hex_fd.Thm_GlobalTheory_Mem_SingleQ_isMaximal_span
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_Mem_SingleQ_isOpen_OP
import Theorems.hex_3d.hex_b2.Thm_GlobalTheory_Mem_SingleQ_isUnitAt_det
import Theorems.hex_a3.hex_2f.Thm_GlobalTheory_Mem_SingleQ_isUnrM_one
import Theorems.hex_25.hex_7a.Thm_GlobalTheory_Mem_SingleQ_localZ_map
import Theorems.hex_a8.hex_13.Thm_GlobalTheory_Mem_SingleQ_map_rowsH
import Theorems.hex_0b.hex_30.Thm_GlobalTheory_Mem_SingleQ_measurableSet_intMat
import Theorems.hex_05.hex_35.Thm_GlobalTheory_Mem_SingleQ_measurable_rowsH
import Theorems.hex_69.hex_90.Thm_GlobalTheory_Mem_SingleQ_one_mem_typeSp
import Theorems.hex_91.hex_62.Thm_GlobalTheory_Mem_SingleQ_parJ_zero
import Theorems.hex_73.hex_05.Thm_GlobalTheory_Mem_SingleQ_phiQ_rowEq
import Theorems.hex_19.hex_28.Thm_GlobalTheory_Mem_SingleQ_preimage_rowsH
import Theorems.hex_ad.hex_b8.Thm_GlobalTheory_Mem_SingleQ_rowsH_surj
import Theorems.hex_c7.hex_9b.Thm_GlobalTheory_Mem_SingleQ_vol_II
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_T_card_GL_finiteField_eq_pow_mul_prod
import Theorems.hex_73.hex_16.Thm_GlobalTheory_T_card_residueRing_completion_chosenUniformiser
import Theorems.hex_52.hex_3e.Thm_GlobalTheory_T_exists_addHaar_completionIntegralMatrices_vol_one
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_T_exists_haar_GL_completion_integers_vol_one
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_T_isLocalAt_completionIntegers_chosenUniformiser
import Theorems.hex_d8.hex_fd.Thm_P2M_GlobalTheory_Mem_SingleQ_absNorm_ne_zero__d8776d6682fe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.Mem.SingleQ
section Loc
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
end Loc
end GlobalTheory.Mem.SingleQ
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.Mem.SingleQ
section Loc
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
end Loc
end GlobalTheory.Mem.SingleQ
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.Mem.SingleQ
section Main
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
theorem vol_Jset (r : ℕ) [MeasurableSpace (P.adicCompletion L)] [BorelSpace (P.adicCompletion L)]
    (ν₁ : Measure (Matrix (Fin r) (Fin r) (P.adicCompletion L))) [ν₁.IsAddLeftInvariant]
    (h1 : ν₁ (intMat (OP P) r r) = 1) :
    (ν₁ (Jset (GLint (OP P) r))).toReal = Formalism.MainNotions.ZetaProductPairs.qE (qP P : ℝ) 1 r := by
  haveI := isMaximal_span (piP_mem P) (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P)
  letI : Field (kF (OP P) _ (piP_mem P)) := Ideal.Quotient.field _
  letI : Fintype (kF (OP P) _ (piP_mem P)) := @Fintype.ofFinite _ (finite_kF P)
  have hc : Nat.card (kF (OP P) _ (piP_mem P)) = qP P := GlobalTheory.T.card_residueRing_completion_chosenUniformiser L P (piP_mem P)
  have h := Formalism.DoubleCosetMeasures.Final.volJadd (P.adicCompletion L) (OP P) (isOpen_OP P) _ (piP_mem P) (Units.ne_zero _)
    (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P) (finite_kF P) r ν₁ (GLint (OP P) r) (fun g hg => hg.1) le_rfl
  rw [Formalism.DoubleCosetMeasures.Final.glRed (P.adicCompletion L) (OP P) _ (piP_mem P) (Units.ne_zero _) (GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser L P)
    (finite_kF P) r, h1, mul_one, hc] at h
  have hG := GlobalTheory.T.card_GL_finiteField_eq_pow_mul_prod (kF (OP P) _ (piP_mem P)) r
  rw [Fintype.card_eq_nat_card, hc] at hG
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hG] at h'
  have hq : (qP P : ℝ) ^ (r * r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast absNorm_ne_zero₂ P)
  exact mul_right_cancel₀ hq (by rw [h', mul_comm])
end Main
end GlobalTheory.Mem.SingleQ
end
end
section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.Mem.SingleQ
theorem stepAt_one : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P →
    ∀ (δ ν : (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → IsNu P ν → ∀ r t : ℕ, 1 ≤ t →
    StepAt P δ (fun _ => ν) r t 0 (zVal1 (qP P) r t : ℂ) := by
  intro L _ _ P _ δ ν hδ hν r t _
  obtain ⟨nrm, hnrm⟩ := GlobalTheory.Mem.NrmCompl.exists_isNrm L P
  letI : MeasurableSpace (P.adicCompletion L) := borel _
  haveI : BorelSpace (P.adicCompletion L) := ⟨rfl⟩
  refine ⟨nrm, hnrm, ?_⟩
  have hchar : ∀ k : GLint (OP P) r,
      (((ν * δ) (GeneralLinearGroup.det (k : GL (Fin r) (P.adicCompletion L))) : ℂˣ) : ℂ) *
        (((nrm (((GeneralLinearGroup.det (k : GL (Fin r) (P.adicCompletion L))) : (P.adicCompletion L)ˣ) :
          P.adicCompletion L)) ^ (((r + t : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (((δ.comp (GeneralLinearGroup.det.comp (GLint (OP P) r).subtype))⁻¹ k : ℂˣ) : ℂ) *
        (starRingEnd ℂ) (((1 : GLint (OP P) r →* ℂˣ) k : ℂˣ) : ℂ) = 1 := by
    intro k
    have hu := isUnitAt_det P k.2
    have hd : (((δ (GeneralLinearGroup.det (k : GL (Fin r) (P.adicCompletion L)))) : ℂˣ) : ℂ) ≠ 0 :=
      Units.ne_zero _
    rw [MonoidHom.mul_apply, Units.val_mul, hν.unr _ hu, (hnrm _).1 hu, Real.one_rpow]
    simp [Units.val_inv_eq_inv_val, hd]
  obtain ⟨μ, hμ, hμ1⟩ := GlobalTheory.T.exists_haar_GL_completion_integers_vol_one L P r
  obtain ⟨ν₁, hν₁, hs₁, hν₁1⟩ := GlobalTheory.T.exists_addHaar_completionIntegralMatrices_vol_one L P r r
  obtain ⟨ν₂, hν₂, hs₂, hν₂1⟩ := GlobalTheory.T.exists_addHaar_completionIntegralMatrices_vol_one L P t r
  haveI := hν₁
  haveI := hν₂
  haveI := hs₁
  haveI := hs₂
  haveI hA1 : MeasurableAdd (Matrix (Fin r) (Fin r) (P.adicCompletion L)) :=
    inferInstanceAs (MeasurableAdd (Fin r → Fin r → P.adicCompletion L))
  haveI hA2 : MeasurableAdd (Matrix (Fin t) (Fin r) (P.adicCompletion L)) :=
    inferInstanceAs (MeasurableAdd (Fin t → Fin r → P.adicCompletion L))
  haveI hA3 : MeasurableAdd (Matrix (Fin (r + t)) (Fin r) (P.adicCompletion L)) :=
    inferInstanceAs (MeasurableAdd (Fin (r + t) → Fin r → P.adicCompletion L))
  haveI hA4 : MeasurableAdd (Matrix (Fin r) (Fin r) (P.adicCompletion L) × Matrix (Fin t) (Fin r) (P.adicCompletion L)) :=
    ⟨fun c => by
      first
      | exact ((measurable_const_add c.1).comp measurable_fst).prodMk ((measurable_const_add c.2).comp measurable_snd)
      | exact ((measurable_const_add c.1).comp measurable_fst).prod_mk ((measurable_const_add c.2).comp measurable_snd),
     fun c => by
      first
      | exact ((measurable_add_const c.1).comp measurable_fst).prodMk ((measurable_add_const c.2).comp measurable_snd)
      | exact ((measurable_add_const c.1).comp measurable_fst).prod_mk ((measurable_add_const c.2).comp measurable_snd)⟩
  have hc : ∀ g, mcoef (OP P) μ (fun _ : GL (Fin r) (P.adicCompletion L) => (1 : ℂ)) g = 1 := by
    intro g
    simp [mcoef, setIntegral_const, Measure.real, hμ1]
  show IsStep (OP P) _ nrm δ (fun _ => ν) r t 0 _
  unfold IsStep
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  refine ⟨ℂ, inferInstance, inferInstance, 1, isUnrM_one (OP P) nrm r _, fun _ => 1,
    one_mem_typeSp (OP P) _ nrm δ r, μ, (ν₁.prod ν₂).map (rowsH r t), hμ, ?_, hc 1, ?_, ?_, ?_⟩
  · rw [parJ_zero]; exact hμ1
  · exact isAddLeftInvariant_map (rowsH r t) (measurable_rowsH r t) (rowsH_surj r t)
  · show Measure.map (rowsH r t) (ν₁.prod ν₂) (intMat (OP P) (r + t) r) = 1
    rw [Measure.map_apply (measurable_rowsH r t) (measurableSet_intMat (isOpen_OP P) _ _), preimage_rowsH,
      Measure.prod_prod, hν₁1, hν₂1, one_mul]
  · have hlam : ∀ (g : GL (Fin r) (P.adicCompletion L)) (k : GLint (OP P) r),
        mcoef (OP P) μ (fun _ => (1 : ℂ)) (g * k) =
          (((1 : GLint (OP P) r →* ℂˣ) k : ℂˣ) : ℂ) * mcoef (OP P) μ (fun _ => (1 : ℂ)) g := by
      intro g k; rw [hc, hc]; simp
    have hρ : ∀ k, ‖(((δ.comp (GeneralLinearGroup.det.comp (GLint (OP P) r).subtype))⁻¹ k : ℂˣ) : ℂ)‖ = 1 := by
      intro k; simp [hδ.unitary]
    have key := Formalism.DoubleCosetMeasures.Final.lemmaUSplit (P.adicCompletion L) r t (OP P) (isOpen_OP P) _ (Units.ne_zero (piP P))
      (GLint (OP P) r) (isCompact_GLint P r) (fun k hk => hk.1)
      ((δ.comp (GeneralLinearGroup.det.comp (GLint (OP P) r).subtype))⁻¹) hρ (ν * δ) nrm 1
      hchar
      (mcoef (OP P) μ fun _ => (1 : ℂ)) hlam μ ν₁ ν₂
    have hΦ : (phiQ (OP P) ((piP P : (P.adicCompletion L)ˣ) : P.adicCompletion L) δ r t 0 ∘ rowEq r t) =
        phiU (OP P) _ (GLint (OP P) r) ((δ.comp (GeneralLinearGroup.det.comp (GLint (OP P) r).subtype))⁻¹) :=
      funext (phiQ_rowEq (OP P) _ δ r t)
    rw [← hΦ, ← localZ_map, map_rowsH] at key
    refine Eq.trans ?_ key.symm
    rw [hμ1, vol_Jset P r ν₁ hν₁1, vol_II P r t ν₂ hν₂1, hc 1]
    simp [zVal1]
end GlobalTheory.Mem.SingleQ
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P → ∀ (δ ν : (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → IsNu P ν → ∀ r t : ℕ, 1 ≤ t → StepAt P δ (fun _ => ν) r t 0 (zVal1 (qP P) r t : ℂ) := by
  first | exact @GlobalTheory.Mem.SingleQ.stepAt_one | exact GlobalTheory.Mem.SingleQ.stepAt_one | (intros; apply GlobalTheory.Mem.SingleQ.stepAt_one <;> assumption)
