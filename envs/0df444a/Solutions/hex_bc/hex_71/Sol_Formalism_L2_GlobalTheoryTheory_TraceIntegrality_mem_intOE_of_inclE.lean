-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_intOE_of_inclE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:59.338062+00:00
-- url     : https://prove2.me/submissions/7d10f2f7-29c9-4e32-814f-5857a5c0d837

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_b3.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isIntegral_of_trace_pow_mul
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_int_of_adele
import Theorems.hex_d9.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_tensInt_le_pureClosure
import Theorems.hex_8f.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_trT_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsScalarTower ℚ F E] (x : E)
    (hx : inclE (F := F) (FiniteAdeleRing (𝓞 F) F) x ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) :
    x ∈ (algebraMap (𝓞 E) E).range := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E

  have htrO : ∀ a : E, a ∈ intOE E → Algebra.trace F E a ∈ (algebraMap (𝓞 F) F).range := by
    rintro a ⟨a, rfl⟩
    have : IsIntegral ℤ (Algebra.trace F E (a : E)) := Algebra.isIntegral_trace a.2
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 this
    exact ⟨y, hy⟩

  have htr : ∀ z ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F),
      trT F E (FiniteAdeleRing (𝓞 F) F) z ∈ intAd F := by
    intro z hz
    have := tensInt_le_pureClosure _ _ hz
    clear hz
    induction this using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, r, hr, rfl⟩ := hy
      rw [trT_tmul]
      refine (intAd F).mul_mem ?_ hr
      obtain ⟨o, ho⟩ := htrO a ha
      rw [← ho]
      intro v
      show ((o : F) : v.adicCompletion F) ∈ _
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact HeightOneSpectrum.valuation_le_one v o
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | neg y _ h1 => rw [map_neg]; exact neg_mem h1
  have hint : IsIntegral ℤ x := by
    apply isIntegral_of_trace_pow_mul E x
    intro n b
    have hw : inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x ^ n * (b : E)) ∈
        tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F) := by
      rw [map_mul, map_pow]
      refine Subring.mul_mem _ (Subring.pow_mem _ hx n) (Subring.subset_closure (Or.inl ⟨⟨(b : E), b, rfl⟩, rfl⟩))
    have h1 := htr _ hw
    have e1 : trT F E (FiniteAdeleRing (𝓞 F) F) (inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x ^ n * (b : E))) =
        algebraMap F (FiniteAdeleRing (𝓞 F) F) (Algebra.trace F E (x ^ n * (b : E))) := by
      show trT F E _ ((x ^ n * (b : E)) ⊗ₜ 1) = _
      rw [trT_tmul, mul_one]
    rw [e1] at h1
    obtain ⟨o, ho⟩ := mem_int_of_adele F _ h1
    rw [← Algebra.trace_trace (R := ℚ) (S := F) (T := E), ← ho]
    have : IsIntegral ℤ (Algebra.trace ℚ F (o : F)) := Algebra.isIntegral_trace o.2
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 this
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E)).1 hint
  exact ⟨y, hy⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
