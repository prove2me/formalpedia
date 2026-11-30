-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.bessel_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:29.930477+00:00
-- url     : https://prove2.me/submissions/9454eed0-db9c-4892-aa99-cff3f9fea78f

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_be.hex_14.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomBf
import Theorems.hex_2e.hex_de.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mul_block_mul
import Theorems.hex_cc.hex_8c.Thm_Formalism_MainNotions_LeviCoordinates_derivative_word_translate
import Theorems.hex_56.hex_e4.Thm_Formalism_MainNotions_LeviCoordinates_lie_algebra_conj_mem
import Theorems.hex_bd.hex_e9.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_translate
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_65.hex_34.Thm_Formalism_MainNotions_S_Pv_Mom_twT_conj_N
import Theorems.hex_a8.hex_6d.Thm_Formalism_MainNotions_S_Pv_Mom_twT_mem_UH
import Theorems.hex_82.hex_93.Thm_Formalism_MainNotions_S_Pv_Mom_twT_psi
import Theorems.hex_e9.hex_be.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mem_UH
import Theorems.hex_68.hex_bd.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mul_twT
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H))
    (hone : σ 1 = 1)
    (hmul : ∀ x ∈ UH (Hpk k r), ∀ y ∈ UH (Hpk k r), σ (x * y) = (σ x).comp (σ y))
    (hiso : ∀ x ∈ UH (Hpk k r), ∀ v, ‖σ x v‖ = ‖v‖)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {c : ℂ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} {B : H → Wp}
    (hB : IsBesselMapSm z (psi k r z c) σ π B) :
    IsBesselMapSm z (psi k r z (c * -Complex.I)) σ π (fun v => B (σ (twT k r) v)) := by
  have hsm : ∀ v ∈ smoothVecs (k := k) (r := r) σ, σ (twT k r) v ∈ smoothVecs (k := k) (r := r) σ :=
    fun v hv => smooth_vectors_translate σ hmul twT_mem_UH hv
  refine ⟨fun v hv w hw => ?_, fun a v hv => ?_, fun h hh m hm v hv => ?_, ?_⟩
  · show B (σ (twT k r) (v + w)) = B (σ (twT k r) v) + B (σ (twT k r) w)
    rw [map_add]; exact hB.1 _ (hsm v hv) _ (hsm w hw)
  · show B (σ (twT k r) (a • v)) = a • B (σ (twT k r) v)
    rw [map_smul]; exact hB.2.1 a _ (hsm v hv)
  · show B (σ (twT k r) (σ (h * m) v)) = psi k r z (c * -Complex.I) m • π h (B (σ (twT k r) v))
    have hhU : h ∈ UH (Hpk k r) := hh.1
    have hmU : m ∈ UH (Hpk k r) := hm.1
    have hm' := twT_conj_N hm
    have e1 : σ (twT k r) (σ (h * m) v) = σ (h * (twT k r * m * twTi k r)) (σ (twT k r) v) := by
      have a1 : σ (twT k r) (σ (h * m) v) = σ (twT k r * (h * m)) v := by
        rw [hmul _ twT_mem_UH _ (WeylGroupFacts.uh_mul hhU hmU)]; rfl
      have a2 : σ (h * (twT k r * m * twTi k r)) (σ (twT k r) v) =
          σ (h * (twT k r * m * twTi k r) * twT k r) v := by
        rw [hmul _ (WeylGroupFacts.uh_mul hhU hm'.1) _ twT_mem_UH]; rfl
      rw [a1, a2, twT_mul_block_mul (WeylGroupFacts.uw_block hh)]
    rw [e1, hB.2.2.1 h hh _ hm' _ (hsm v hv), twT_psi hz]
  · obtain ⟨C, Ws, hWs, hbd⟩ := hB.2.2.2
    refine ⟨C, Ws.map (List.map fun X => twTi k r * X * twT k r), ?_, fun v hv => ?_⟩
    · intro w hw X hX
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
      obtain ⟨X0, hX0, rfl⟩ := List.mem_map.1 hX
      exact lie_algebra_conj_mem twTi_mem_UH twT_mem_UH twTi_mul_twT (hWs w0 hw0 X0 hX0)
    · have h1 := hbd _ (hsm v hv)
      have e : ∀ w ∈ Ws, ‖dsigW (k := k) (r := r) σ w (σ (twT k r) v)‖ =
          ‖dsigW (k := k) (r := r) σ (w.map fun X => twTi k r * X * twT k r) v‖ := by
        intro w hw
        rw [derivative_word_translate σ hmul hone twTi_mem_UH twT_mem_UH twTi_mul_twT w (hWs w hw) v, hiso _ twT_mem_UH]
      rw [List.map_map]
      calc ‖B (σ (twT k r) v)‖ ≤ C * (Ws.map fun w => ‖dsigW (k := k) (r := r) σ w (σ (twT k r) v)‖).sum := h1
        _ = C * (Ws.map ((fun w => ‖dsigW (k := k) (r := r) σ w v‖) ∘ List.map fun X => twTi k r * X * twT k r)).sum := by
          congr 2
          exact List.map_congr_left e
end Formalism.MainNotions.S.Pv.Mom
