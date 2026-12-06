-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.exists_prime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:54.914674+00:00
-- url     : https://prove2.me/submissions/61ceebc5-ec2c-4720-af20-2398162a7a70

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_ce.hex_a0.Thm_GlobalTheory_Mem_Col2_LevRead_resPhi_algebraMap
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Mem_Col2_LevRead_resPhi_eq_zero_iff
import Theorems.hex_9e.hex_be.Thm_GlobalTheory_Mem_Col2_LevRead_residue_phi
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
include hφ
theorem solution : ∃ (w : HeightOneSpectrum (𝓞 E)) (ρ : 𝓞 E ⧸ w.asIdeal →+* Formalism.L2.Forms.kv F v), w.under (𝓞 F) = v ∧
    (∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1) ∧
    ∀ (z : AfE F E) (c : 𝓞 E ⧸ w.asIdeal), HasRes w (adAt F w z) c →
      ∃ h : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F, IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, h⟩ = ρ c := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨w, hw0⟩ : ∃ w : HeightOneSpectrum (𝓞 E), ∀ r, r ∈ w.asIdeal ↔ resPhi φ r = 0 :=
    ⟨⟨RingHom.ker (resPhi φ), RingHom.ker_isPrime _, fun h => by
      have h1 : algebraMap (𝓞 F) (𝓞 E) a ∈ RingHom.ker (resPhi φ) := (resPhi_algebraMap φ hφ a).2 ha
      rw [h, Ideal.mem_bot] at h1
      exact ha0 (by simpa using h1)⟩, fun _ => Iff.rfl⟩
  have hw := fun r => (hw0 r).trans (resPhi_eq_zero_iff φ r)
  have hu : w.under (𝓞 F) = v := HeightOneSpectrum.ext (Ideal.ext fun a => (hw0 _).trans (resPhi_algebraMap φ hφ a))
  refine ⟨w, Ideal.Quotient.lift _ (resPhi φ) fun r hr => (hw0 r).1 hr, hu, hw, ?_⟩
  rintro z _ ⟨r, rfl, hr⟩
  rw [Ideal.Quotient.lift_mk]
  exact residue_phi φ hφ hw hr
