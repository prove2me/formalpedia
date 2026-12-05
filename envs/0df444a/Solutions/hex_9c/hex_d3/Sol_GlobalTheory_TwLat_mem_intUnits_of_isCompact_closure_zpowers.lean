-- Prove2me | solution 1 for GlobalTheory.TwLat.mem_intUnits_of_isCompact_closure_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:41.99278+00:00
-- url     : https://prove2.me/submissions/e2c38818-55ad-4334-ab56-823fc0506c77

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
import Definitions.hex_c7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsCompactClosureZpowers
import Definitions.hex_ae.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsOfIsCompactClosureZpowersMul
import Theorems.hex_37.hex_3e.Thm_GlobalTheory_TwLat_isIntegral_of_isIntegral_mulMat
import Theorems.hex_ec.hex_57.Thm_GlobalTheory_TwLat_mulU_val
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_isIntegral_of_isCompact_closure_zpowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.TwLat
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ} (b : Module.Basis (Fin m) K.E B.A)
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → (∀ x, GlobalTheory.UnitLemma.val K.O x = ordL (e x)) → ∀ (B : GlobalTheory.UnitLemma.InvAlg K) (m : ℕ) (b : Module.Basis (Fin m) K.E B.A) (a : B.Aˣ), IsCompact (closure (Subgroup.zpowers (GlobalTheory.TwLat.mulU e b a) : Set (GLw m w))) → a ∈ GlobalTheory.UnitLemma.intUnits K.O B.A := by
  intro E _ _ _ _ w _ K e _ hint _ B m b a hc
  have h1 : IsIntegral (w.adicCompletionIntegers E) (mulMat e b (a : B.A)) := by
    rw [← mulU_val]
    exact GlobalTheory.isIntegral_of_isCompact_closure_zpowers E w m _ hc
  have hc' : IsCompact (closure (Subgroup.zpowers (mulU e b a⁻¹) : Set (GLw m w))) := by
    rw [map_inv, Subgroup.zpowers_inv]; exact hc
  have h2 : IsIntegral (w.adicCompletionIntegers E) (mulMat e b ((a⁻¹ : B.Aˣ) : B.A)) := by
    rw [← mulU_val]
    exact GlobalTheory.isIntegral_of_isCompact_closure_zpowers E w m _ hc'
  exact ⟨isIntegral_of_isIntegral_mulMat e b hint _ h1, isIntegral_of_isIntegral_mulMat e b hint _ h2⟩
