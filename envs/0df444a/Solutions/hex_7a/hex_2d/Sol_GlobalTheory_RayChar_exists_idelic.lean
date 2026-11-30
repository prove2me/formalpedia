-- Prove2me | solution 1 for GlobalTheory.RayChar.exists_idelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:32.343445+00:00
-- url     : https://prove2.me/submissions/0df0f14a-138d-4b3a-9f0b-f9ca997b6062

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_ed.hex_bf.Thm_GlobalTheory_RayChar_exists_extend
import Theorems.hex_33.hex_54.Thm_GlobalTheory_RayChar_exists_diag
import Theorems.hex_ec.hex_bf.Thm_GlobalTheory_RayChar_idl_diag
import Theorems.hex_ea.hex_d0.Thm_GlobalTheory_RayChar_exists_quot
import Theorems.hex_06.hex_a8.Thm_GlobalTheory_RayChar_diag_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
variable {A : Type} [CommGroup A]
namespace GlobalTheory.RayChar
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} (hm : 𝔪 ≠ ⊥) (f : idealsPrimeTo 𝔪 →* A)
    (hf : ∀ (x : 𝓞 E) (J : idealsPrimeTo 𝔪), x - 1 ∈ 𝔪 →
      (J.1 : FractionalIdeal (𝓞 E)⁰ E) = (Ideal.span {x} : Ideal (𝓞 E)) → f J = 1) :
    ∃ ψ : Ideles E →* A, (∀ a : congrIdl 𝔪, ψ a = f (idlPrime 𝔪 a)) ∧ ∀ d ∈ (diagUnits E).range, ψ d = 1 := by
  refine exists_extend _ _ (exists_diag hm) (f.comp (idlPrime 𝔪)) ?_
  rintro ⟨_, hk⟩ ⟨k, rfl⟩
  obtain ⟨α, β, hβ, h1, h2, e⟩ := exists_quot hm k hk
  have hβE : (β : E) ≠ 0 := by exact_mod_cast hβ
  have hαE : (α : E) ≠ 0 := e ▸ mul_ne_zero k.ne_zero hβE
  have ha := hf α (idlPrime 𝔪 ⟨_, diag_mem hm h1 hαE⟩) h1
    ((idl_diag _).trans (FractionalIdeal.coeIdeal_span_singleton α).symm)
  have hb := hf β (idlPrime 𝔪 ⟨_, diag_mem hm h2 hβE⟩) h2
    ((idl_diag _).trans (FractionalIdeal.coeIdeal_span_singleton β).symm)
  have e' : (⟨_, diag_mem hm h1 hαE⟩ : congrIdl 𝔪) = ⟨_, hk⟩ * ⟨_, diag_mem hm h2 hβE⟩ :=
    Subtype.ext (by
      show diagUnits E _ = diagUnits E _ * diagUnits E _
      rw [← map_mul]
      exact congrArg _ (Units.ext e.symm))
  rwa [e', map_mul, map_mul, hb, mul_one] at ha
end GlobalTheory.RayChar
