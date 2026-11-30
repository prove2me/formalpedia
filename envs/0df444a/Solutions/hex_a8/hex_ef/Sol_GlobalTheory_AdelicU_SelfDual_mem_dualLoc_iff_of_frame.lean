-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.mem_dualLoc_iff_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:08:44.074635+00:00
-- url     : https://prove2.me/submissions/22f7a6be-78a2-4d97-baf2-1b3090920680

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_86.hex_0e.Thm_GlobalTheory_AdelicU_SelfDual_map_mul_eq_one
import Theorems.hex_4b.hex_c4.Thm_GlobalTheory_AdelicU_SelfDual_mem_latLoc_iff_of_frame
import Theorems.hex_78.hex_e6.Thm_GlobalTheory_AdelicU_SelfDual_hform_eq_sum
import Theorems.hex_f4.hex_3d.Thm_GlobalTheory_AdelicU_SelfDual_hform_col
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc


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
omit [NumberField E]
variable {σ J} {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E}
  {Φ : Matrix (Fin k) (Fin n) E}
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (h1 : S * Φ = 1) (hS : ∀ j, (fun i => S i j) ∈ L)
    (hΦ : ∀ x ∈ L, ∀ j, (Φ *ᵥ x) j ∈ (algebraMap (𝓞 E) E).range) (v : HeightOneSpectrum (𝓞 F))
    (y : Fin n → Fv F v ⊗[F] E) :
    y ∈ dualLoc σ J L v ↔ ∀ j, (((S.map (σ : E →+* E))ᵀ * J).map (inclR (Fv F v)) *ᵥ y) j ∈ intLoc F E v := by
  have e : ((S.map (σ : E →+* E))ᵀ * J).map (inclR (F := F) (Fv F v)) =
      ((((S.map (inclR (F := F) (Fv F v))).map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv F v) σ))ᵀ :
        Matrix (Fin k) (Fin n) (Fv F v ⊗[F] E)) * (JR (F := F) (Fv F v) J : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
        Matrix (Fin k) (Fin n) (Fv F v ⊗[F] E)) := by
    rw [Matrix.map_mul]; rfl
  rw [e]
  constructor
  · intro h j
    rw [← hform_col]
    exact h _ (tmul_mem_latLoc (one_mem _) (hS j))
  · intro h x hx
    change hform _ _ x y ∈ _
    rw [hform_eq_sum _ _ (map_mul_eq_one (F := F) (Fv F v) h1)]
    exact sum_mem fun j _ => mul_mem (sigR_mem_intLoc σ ((mem_latLoc_iff_of_frame h1 hS hΦ v x).1 hx j)) (h j)
end GlobalTheory.AdelicU.SelfDual
