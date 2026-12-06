-- Prove2me | solution 1 for GlobalTheory.SobClass.ClassMeas.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:13:53.997616+00:00
-- url     : https://prove2.me/submissions/dc82d92f-52d7-4b83-8443-fd8daebcc2bf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass GlobalTheory.SobClass.ClassMeas
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.SobClass.ClassMeas
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (a : FiniteAdeleRing (𝓞 F) F) (ha : ∀ v, a v ∈ v.adicCompletionIntegers F) :
    ∃ (q : 𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) (b : FiniteAdeleRing (𝓞 F) F), (∀ v, b v ∈ v.adicCompletionIntegers F) ∧
      a - algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) q.out = m * b := by
  obtain ⟨r, y, hy, e⟩ := Formalism.UG.P.integral_adele_approximation_holds F (m : 𝓞 F) (by exact_mod_cast (by omega : m ≠ 0)) a ha
  obtain ⟨s, hs⟩ : ∃ s, s * (m : 𝓞 F) = r - (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) r).out := by
    rw [← Ideal.mem_span_singleton', ← Ideal.Quotient.eq]
    exact (Quotient.out_eq _).symm
  refine ⟨Ideal.Quotient.mk _ r, y + algebraMap (𝓞 F) _ s, fun v => add_mem (hy v) (HeightOneSpectrum.coe_mem_adicCompletionIntegers v s), ?_⟩
  have := congrArg (algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F)) hs
  rw [map_mul, map_sub, map_natCast] at this
  rw [map_natCast] at e
  rw [e]
  linear_combination -this
end GlobalTheory.SobClass.ClassMeas
