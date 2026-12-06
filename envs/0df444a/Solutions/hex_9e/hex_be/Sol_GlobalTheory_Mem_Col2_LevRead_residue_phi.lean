-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.residue_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:27.439431+00:00
-- url     : https://prove2.me/submissions/9484a9a7-9805-4752-9901-9041d73f69a3

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_30.hex_30.Thm_GlobalTheory_Mem_Col2_LevRead_residue_eq_zero_iff
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_Mem_Col2_LevRead_phi_prV_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE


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
variable {w : HeightOneSpectrum (𝓞 E)}
  (hw : ∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1)
include hφ hw
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {z : AfE F E} {r : 𝓞 E}
    (hr : Valued.v (adAt F w z - algebraMap E (w.adicCompletion E) (algebraMap (𝓞 E) E r)) < 1) :
    ∃ h : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F,
      IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, h⟩ = resPhi φ r := by
  rw [← adAt_inclE F, ← map_sub] at hr
  have h1 := phi_prV_lt φ hφ hw hr
  rw [map_sub (prV (E := E) v), map_sub φ, afsplit_prV_inclE] at h1
  have h2 : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F := by
    have h3 : φ (prV (E := E) v z) - φ (inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E r)) ∈
      v.adicCompletionIntegers F := h1.le
    have := add_mem h3 (phi_int φ r)
    rwa [sub_add_cancel] at this
  refine ⟨h2, ?_⟩
  have e : resPhi φ r = IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, phi_int φ r⟩ := rfl
  rw [e, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact h1
end GlobalTheory.Mem.Col2.LevRead
