-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.idem_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:34.300507+00:00
-- url     : https://prove2.me/submissions/49ee70b5-7579-4d17-a037-5fe7069bc15d

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ker_MovLev_mul_at
import Theorems.hex_1f.hex_77.Thm_GlobalTheory_Ker_MovLev_idem_at
import Theorems.hex_0c.hex_ab.Thm_GlobalTheory_Ker_MovLev_val_coe
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_Ker_MovLev_hat_int
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_Ker_MovLev_hat_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (I : Ideal (𝓞 F)) {t : 𝓞 F} (ht : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → t ∉ v.asIdeal)
    {L Λ : Submodule (𝓞 E) (Fin n → E)} (h : ∀ v ∈ L, algebraMap (𝓞 F) (𝓞 E) t • v ∈ Λ)
    {z : Fin n → RA F E} (hz : z ∈ hat F (L : Set (Fin n → E))) :
    algebraMap (Af F) (RA F E) (idem I) • z ∈ hat F (Λ : Set (Fin n → E)) := by
  have hv1 : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → Valued.v (algebraMap F (Af F) (t : F) v) = 1 :=
    fun v hv => by rw [val_coe]; exact v.intValuation_eq_one_iff.2 (ht v hv)
  have hb : ∀ v : HeightOneSpectrum (𝓞 F), (if I ≤ v.asIdeal then (algebraMap F (Af F) (t : F) v)⁻¹ else 0) ∈
      v.adicCompletionIntegers F := fun v => by
    split_ifs with hv
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv1 v hv, inv_one]
    · exact zero_mem _
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Af F, (∀ v, b v ∈ v.adicCompletionIntegers F) ∧
      ∀ v, b v = if I ≤ v.asIdeal then (algebraMap F (Af F) (t : F) v)⁻¹ else 0 := ⟨ofInt _ hb, hb, fun _ => rfl⟩
  have e : idem I = b * algebraMap F (Af F) (t : F) := by
    refine FiniteAdeleRing.ext F fun v => ?_
    rw [mul_at, idem_at, hb2]
    split_ifs with hv
    · refine (inv_mul_cancel₀ fun h0 => ?_).symm
      have := hv1 v hv
      rw [h0, map_zero] at this
      exact zero_ne_one this
    · rw [zero_mul]
  rw [e, map_mul, mul_smul]
  exact hat_int hb1 (hat_mul h hz)
end GlobalTheory.Ker.MovLev
