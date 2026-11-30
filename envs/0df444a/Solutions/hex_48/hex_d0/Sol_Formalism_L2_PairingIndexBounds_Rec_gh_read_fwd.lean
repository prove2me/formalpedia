-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_read_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:47.248322+00:00
-- url     : https://prove2.me/submissions/91e448be-f920-43f6-818a-3929fe1c1645

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_06.hex_76.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_rsmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (I : Ideal R) {γ t : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0) (ht : t ∉ v.asIdeal)
    (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o) (Y : Submodule R (Matrix m n K)) {w : Matrix m n K}
    (hw : w ∈ I • Y) : ∃ s : R, s ∉ v.asIdeal ∧ s • ((algebraMap R K γ)⁻¹ • w) ∈ Y := by
  have hγ : algebraMap R K γ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hγ0
  refine Submodule.smul_induction_on hw (fun c hc z hz => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
  · obtain ⟨o, ho⟩ := hto c hc
    refine ⟨t, ht, ?_⟩
    have h' := congrArg (algebraMap R K) ho
    rw [map_mul, map_mul] at h'
    have : t • ((algebraMap R K γ)⁻¹ • (c • z)) = o • z := by
      rw [gh_rsmul t, gh_rsmul c, gh_rsmul o, smul_smul, smul_smul]
      congr 1
      rw [mul_right_comm, h', mul_comm (algebraMap R K γ), mul_assoc, mul_inv_cancel₀ hγ, mul_one]
    rw [this]; exact Y.smul_mem o hz
  · obtain ⟨s₁, hs₁, h₁⟩ := h₁
    obtain ⟨s₂, hs₂, h₂⟩ := h₂
    refine ⟨s₁ * s₂, fun h => (v.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have e1 : (s₁ * s₂) • ((algebraMap R K γ)⁻¹ • w₁) = s₂ • (s₁ • ((algebraMap R K γ)⁻¹ • w₁)) := by
      rw [mul_comm, mul_smul]
    have e2 : (s₁ * s₂) • ((algebraMap R K γ)⁻¹ • w₂) = s₁ • (s₂ • ((algebraMap R K γ)⁻¹ • w₂)) := by
      rw [mul_smul]
    rw [smul_add, smul_add, e1, e2]
    exact add_mem (Y.smul_mem _ h₁) (Y.smul_mem _ h₂)
end Formalism.L2.PairingIndexBounds.Rec
