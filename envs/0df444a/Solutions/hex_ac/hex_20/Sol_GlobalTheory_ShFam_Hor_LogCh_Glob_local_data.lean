-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.Glob.local_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:20:45.430262+00:00
-- url     : https://prove2.me/submissions/0ae73653-b2db-4c69-a0c9-80ad1af372d2

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvex
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Glob
variable {g r : ℕ}
variable {n : ℕ}
namespace GlobalTheory.ShFam.Hor.LogCh.Glob
theorem _root_.solution {B : Set (Fin n → ℂ)} {K : (Fin n → ℂ) → Set (Fin g → ℂ)} (hB : IsOpen B)
    (hloc : ∀ b₀ ∈ B, ∃ lam : (Fin n → ℂ) → Fin r → Fin g → ℂ, AnalyticAt ℂ lam b₀ ∧
      ∀ᶠ b in 𝓝 b₀, IsLatBasis (K b) (lam b)) {b₀ : Fin n → ℂ} (hb : b₀ ∈ B) :
    ∃ (V : Set (Fin n → ℂ)) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ), IsOpen V ∧ b₀ ∈ V ∧ V ⊆ B ∧
      AnalyticAt ℂ lam b₀ ∧ ContinuousOn lam V ∧ ∀ b ∈ V, IsLatBasis (K b) (lam b) := by
  obtain ⟨lam, han, hev⟩ := hloc b₀ hb
  have h := (han.eventually_analyticAt.and hev).and (hB.mem_nhds hb)
  obtain ⟨V, hVs, hV, hbV⟩ := eventually_nhds_iff.1 h
  exact ⟨V, lam, hV, hbV, fun x hx => (hVs x hx).2, han,
    fun x hx => (hVs x hx).1.1.continuousAt.continuousWithinAt, fun x hx => (hVs x hx).1.2⟩
end GlobalTheory.ShFam.Hor.LogCh.Glob
