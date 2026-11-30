-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.eventually_latLoc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:03.833135+00:00
-- url     : https://prove2.me/submissions/65166b3d-eac6-45aa-9f94-9867c19353c0

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_35.hex_ed.Thm_GlobalTheory_AdelicU_SelfDual_eq_sum_col
import Theorems.hex_86.hex_0e.Thm_GlobalTheory_AdelicU_SelfDual_map_mul_eq_one
import Theorems.hex_4b.hex_c4.Thm_GlobalTheory_AdelicU_SelfDual_mem_latLoc_iff_of_frame
import Theorems.hex_b3.hex_ae.Thm_GlobalTheory_AdelicU_SelfDual_eventually_mem_latLoc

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
theorem _root_.solution (hL : Submodule.IsLattice E L) (hL' : Submodule.IsLattice E L') :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, latLoc F L v ≤ latLoc F L' v := by
  obtain ⟨k, S, Φ, h1, hS, hΦ⟩ := exists_frame L hL
  filter_upwards [Filter.eventually_all.2 fun j => eventually_mem_latLoc (F := F) hL' fun i => S i j] with v hv y hy
  rw [eq_sum_col (map_mul_eq_one (F := F) (Fv F v) h1) y]
  exact sum_mem fun j _ => (latLoc F L' v).smul_mem ⟨_, (mem_latLoc_iff_of_frame h1 hS hΦ v y).1 hy j⟩ (hv j)
end GlobalTheory.AdelicU.SelfDual
