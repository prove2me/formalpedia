-- Prove2me | solution 1 for GlobalTheory.HatNF.RadBound.span_bd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:32:41.958608+00:00
-- url     : https://prove2.me/submissions/6e12eb68-0a71-48bb-872c-1cf2068e0cf7

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_25.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoidStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersMemNormalFormProductSpanStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpanStatement
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelationsStatement
import Definitions.hex_55.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctionsStatement
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpanStatement
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersProdMulMultiplierLeibnizStatement
import Definitions.hex_75.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorRadialPointwiseBound
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_HatNF_RadBound_Bd_add
import Theorems.hex_03.hex_b2.Thm_GlobalTheory_HatNF_RadBound_Bd_mono
import Theorems.hex_47.hex_a3.Thm_GlobalTheory_HatNF_RadBound_Bd_zero
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_HatNF_RadBound_fst_add
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_HatNF_RadBound_fst_mul
import Theorems.hex_9b.hex_c8.Thm_GlobalTheory_HatNF_RadBound_fst_smul
import Theorems.hex_b4.hex_40.Thm_GlobalTheory_HatNF_RadBound_fst_zero
import Theorems.hex_e2.hex_9b.Thm_GlobalTheory_HatNF_RadBound_nv_add
import Theorems.hex_d5.hex_c1.Thm_GlobalTheory_HatNF_RadBound_nv_nonneg
import Theorems.hex_69.hex_c8.Thm_GlobalTheory_HatNF_RadBound_nv_pow
import Theorems.hex_dd.hex_a5.Thm_GlobalTheory_HatNF_RadBound_nv_smul
import Theorems.hex_e8.hex_ff.Thm_GlobalTheory_HatNF_RadBound_nv_zero
import Theorems.hex_b0.hex_3d.Thm_GlobalTheory_T_pointwiseBounded_of_mem_boundedFactors_monoid
import Theorems.hex_c0.hex_95.Thm_GlobalTheory_T_pointwise_bounded_radial_ops_closure_and_functions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RadBound
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
theorem solution {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'} {μ : Measure (Mt P.k P.r)}
    {L : LevelData (RA P Bs) P.r} {st : Start (RA P Bs)} {l0 : ℕ} {d : Q.NFData P (RA P Bs)}
    (hD : P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0) (hN : IsNF X d) (T : Set (RA P Bs)) (i j n : ℕ)
    (y : RA P Bs) (hy : y ∈ nfSpan d T i j n) :
    Bd (fun q : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' × ((Fin P.r → ℂ) × Q.Mx P.k P.r) =>
        q.2 ∈ Q.DomR P.k P.r Bs.z Bs.z')
      (fun H : List (RA P Bs) => H.length = n ∧ ∀ h ∈ H, h ∈ T) (fun H q => nv (H.prod.1 q.1) q.2)
      (fun q => (dR P Bs q.2.1 q.2.2)⁻¹ ^ i * (gR P Bs q.2.1 q.2.2)⁻¹ ^ j) (fun q => nv (y.1 q.1) q.2) := by
  have hb := (GlobalTheory.T.pointwise_bounded_radial_ops_closure_and_functions Wp Wq P Bs X μ L st l0 d hD hN).2.2.2.2.2.2.2
  have hw : ∀ q : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' × ((Fin P.r → ℂ) × Q.Mx P.k P.r),
      q.2 ∈ Q.DomR P.k P.r Bs.z Bs.z' →
      0 ≤ (dR P Bs q.2.1 q.2.2)⁻¹ ^ i * (gR P Bs q.2.1 q.2.2)⁻¹ ^ j := by
    intro q hq
    have h1 := (hb q.1 q.2 hq).1
    have h2 := (hb q.1 q.2 hq).2.1
    positivity
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hbm, H, hl, hH, rfl⟩ := hy
    obtain ⟨C, hC, hCb⟩ := GlobalTheory.T.pointwiseBounded_of_mem_boundedFactors_monoid Wp Wq P Bs X μ L st l0 d hD hN b hbm
    refine ⟨C, [H], hC, by simpa using ⟨hl, hH⟩, fun q hq => ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fst_mul]
    refine (hCb _ _ hq).trans (le_of_eq ?_)
    rw [nv_pow (fun Φ => (hb Φ q.2 hq).2.2.1), nv_pow (fun Φ => (hb Φ q.2 hq).2.2.2)]
    ring
  | zero => simpa only [fst_zero, nv_zero] using Bd.zero
  | add y z _ _ hy hz =>
    refine Bd.mono (K := 1) (u := fun _ => 1) zero_le_one (fun _ _ => zero_le_one)
      (Bd.add (fun _ _ => nv_nonneg _ _) hw hy hz) (fun q _ => ?_) (fun _ _ => (one_mul _).symm)
    rw [fst_add, one_mul, one_mul]
    exact nv_add _ _ _
  | smul c y _ hy =>
    refine Bd.mono (K := ‖c‖) (u := fun _ => 1) (norm_nonneg _) (fun _ _ => zero_le_one)
      hy (fun q _ => ?_) (fun _ _ => (one_mul _).symm)
    rw [fst_smul, nv_smul, mul_one]
