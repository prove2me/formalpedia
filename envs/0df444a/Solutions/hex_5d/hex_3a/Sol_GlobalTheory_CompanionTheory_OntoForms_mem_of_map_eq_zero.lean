-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.mem_of_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:26.223463+00:00
-- url     : https://prove2.me/submissions/87859c29-9cb9-46e9-8253-5f7bdbefea2c

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_CompanionTheory_OntoForms_exists_module
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_CompanionTheory_OntoForms_eq_zero_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] (f : M →ₗ[A] N)
    (hf : Function.Surjective f) (a : ℕ) (P : Submodule A (⋀[A]^a M))
    (hP : ∀ (v : Fin a → M) k, f (v k) = 0 → ιMulti A a v ∈ P)
    (hI : ∀ c : A, algebraMap A B c = 0 → ∀ ω : ⋀[A]^a M, c • ω ∈ P)
    (T : ⋀[A]^a M →ₗ[A] ⋀[B]^a N)
    (hT : ∀ v, T (ιMulti A a v) = ιMulti B a fun k => f (v k))
    (ω : ⋀[A]^a M) (h0 : T ω = 0) : ω ∈ P := by
  have hQ : ∀ c : A, algebraMap A B c = 0 → ∀ q : (⋀[A]^a M) ⧸ P, c • q = 0 := by
    intro c hc q
    obtain ⟨ω', rfl⟩ := P.mkQ_surjective q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hI c hc ω'
  obtain ⟨inst, hinst⟩ := exists_module hs hQ
  letI := inst
  haveI : IsScalarTower A B ((⋀[A]^a M) ⧸ P) := .of_algebraMap_smul hinst
  have h := eq_zero_of_map hs f hf a P.mkQ
    (fun v k hv => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hP v k hv) T hT ω h0
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
end GlobalTheory.CompanionTheory.OntoForms
