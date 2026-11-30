-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.eventually_mem_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:40.88344+00:00
-- url     : https://prove2.me/submissions/5fcc3590-9af0-41ec-8403-27c62b44dd41

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_e9.hex_cd.Thm_GlobalTheory_AdelicU_SelfDual_eventually_mem_intLoc
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_4b.hex_c4.Thm_GlobalTheory_AdelicU_SelfDual_mem_latLoc_iff_of_frame
import Theorems.hex_06.hex_00.Thm_GlobalTheory_AdelicU_SelfDual_map_mulVec_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (hL : Submodule.IsLattice E L) (y : Fin n → E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, (fun i => inclR (Fv F v) (y i)) ∈ latLoc F L v := by
  obtain ⟨k, S, Φ, h1, hS, hΦ⟩ := exists_frame L hL
  filter_upwards [Filter.eventually_all.2 fun j => eventually_mem_intLoc (F := F) ((Φ *ᵥ y) j)] with v hv
  refine (mem_latLoc_iff_of_frame h1 hS hΦ v _).2 fun j => ?_
  rw [map_mulVec_inclR]
  exact hv j
end GlobalTheory.AdelicU.SelfDual
