-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrNuBound.exists_trace_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:51.423393+00:00
-- url     : https://prove2.me/submissions/22f7c72d-8222-4e30-a8ca-29291de422ef

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardHermitianMatricesModPow
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityBoundUnramified
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrNuBound
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.GunrNuBound
theorem _root_.solution {σ : R →+* R} {ϖ : R} {q : ℕ} {ε : ℤ} (h : IsUnrQuad R σ ϖ q ε) {c : R}
    (hc : ¬ ϖ ∣ c) : ∃ t : R, ¬ ϖ ∣ (t * c + σ (t * c)) := by
  by_contra hall
  push_neg at hall
  obtain ⟨u, ⟨d, hd⟩, -⟩ := h.basis
  have h1 : ϖ ∣ 1 * c + σ (1 * c) := hall 1
  have h2 : ϖ ∣ u * c + σ (u * c) := hall u
  have h3 : ϖ ∣ (d : R) * σ c := by
    have e : (d : R) * σ c = u * (1 * c + σ (1 * c)) - (u * c + σ (u * c)) := by
      rw [hd, map_mul, map_mul, map_one]; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left h1 u) h2
  have h4 : ϖ ∣ σ c := (Units.dvd_mul_left).1 h3
  have h5 : σ ϖ ∣ σ (σ c) := map_dvd σ h4
  rw [h.fix_ϖ, h.inv] at h5
  exact hc h5
end GlobalTheory.CompanionTheory.GunrNuBound
