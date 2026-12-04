-- Prove2me | solution 1 for GlobalTheory.UnifConj.unif_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:12.56203+00:00
-- url     : https://prove2.me/submissions/48bb79ef-5a4e-415e-8370-78a7182d09d5

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_19.hex_c2.Thm_GlobalTheory_UnifConj_under_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnifConj
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (P P' : HeightOneSpectrum (𝓞 E)) (hne : P ≠ P')
    (h : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal = P.asIdeal * P'.asIdeal) (a : 𝓞 F) (ha : a ∈ v.asIdeal)
    (ha2 : a ∉ v.asIdeal ^ 2) :
    algebraMap (𝓞 F) (𝓞 E) a ∈ P.asIdeal ∧ algebraMap (𝓞 F) (𝓞 E) a ∉ P.asIdeal ^ 2 := by
  have hle : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal ≤ P.asIdeal := by rw [h]; exact fun t ht => (Ideal.mul_le_inf ht).1
  refine ⟨hle (Ideal.mem_map_of_mem _ ha), fun hm => ?_⟩
  obtain ⟨J, hJ⟩ : v.asIdeal ∣ Ideal.span {a} := Ideal.dvd_span_singleton.2 ha
  have hJv : ¬ J ≤ v.asIdeal := fun hh => ha2 (by
    rw [← Ideal.span_singleton_le_iff_mem, hJ, pow_two]; exact Ideal.mul_mono_right hh)
  have hE := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 E))) hJ
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, h] at hE
  rw [← Ideal.dvd_span_singleton, hE, pow_two, mul_assoc, mul_dvd_mul_iff_left P.ne_bot, Ideal.dvd_iff_le] at hm
  rcases P.isPrime.mul_le.1 hm with h' | h'
  · exact hne (HeightOneSpectrum.ext (P'.isMaximal.eq_of_le P.isPrime.ne_top h')).symm
  · apply hJv
    rw [← under_eq v P _ h]
    exact Ideal.map_le_iff_le_comap.1 h'
end GlobalTheory.UnifConj
