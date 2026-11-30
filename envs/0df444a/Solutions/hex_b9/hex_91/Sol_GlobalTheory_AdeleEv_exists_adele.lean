-- Prove2me | solution 1 for GlobalTheory.AdeleEv.exists_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:55.509081+00:00
-- url     : https://prove2.me/submissions/95acbfad-b527-40e5-8731-c84b4391361a

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_LadicPlace_exists_place_of_embedding
import Theorems.hex_df.hex_e4.Thm_GlobalTheory_exists_continuous_extension_adicCompletion
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
open GlobalTheory GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AdeleEv
theorem _root_.solution (F : Type) [Field F] [NumberField F] (τ : F →+* PadicAlgCl l) (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K] (hK : ∀ x, τ x ∈ K) :
    ∃ ev : FiniteAdeleRing (𝓞 F) F →+* PadicAlgCl l, (∀ x, ev (algebraMap F _ x) = τ x) ∧ (∀ a, ev a ∈ K) ∧
      ∀ a : FiniteAdeleRing (𝓞 F) F, (∀ v, a v ∈ v.adicCompletionIntegers F) → ‖ev a‖ ≤ 1 := by
  obtain ⟨v, hv⟩ := GlobalTheory.LadicPlace.exists_place_of_embedding F l τ
  obtain ⟨j, hj, e⟩ := GlobalTheory.exists_continuous_extension_adicCompletion F l τ v hv
  have e' : ∀ x, j (algebraMap F (v.adicCompletion F) x) = τ x := fun x => DFunLike.congr_fun e x
  have hd := HeightOneSpectrum.denseRange_algebraMap F v
  let pr : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
    { toFun := fun a => a v, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨j.comp pr, fun x => e' x, fun a => ?_, fun a ha => ?_⟩
  · have hc : IsClosed (K : Set (PadicAlgCl l)) := K.toSubmodule.closed_of_finiteDimensional
    exact hd.induction_on (p := fun y => j y ∈ K) (a v) (hc.preimage hj) fun x => by rw [e']; exact hK x
  · have hc : IsClosed {y : v.adicCompletion F | ‖j y‖ ≤ 1} := isClosed_le hj.norm continuous_const
    have ho : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := Valued.isOpen_valuationSubring _
    refine hc.closure_subset_iff.2 ?_ (hd.open_subset_closure_inter ho (ha v))
    rintro _ ⟨h1, x, rfl⟩
    have h2 : v.valuation F x ≤ 1 := by
      have := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) v).1 h1
      rwa [show algebraMap F (v.adicCompletion F) x = (x : v.adicCompletion F) from rfl,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
    show ‖j _‖ ≤ 1
    rw [e']
    by_contra h
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, norm_zero] at h
      exact h zero_le_one
    have h3 : ‖τ x⁻¹‖ < 1 := by
      rw [map_inv₀, norm_inv]
      exact inv_lt_one_of_one_lt₀ (not_le.1 h)
    have h4 := (hv _).2 h3
    rw [map_inv₀] at h4
    exact absurd ((inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))).1 h4) (not_lt.2 h2)
end GlobalTheory.AdeleEv
