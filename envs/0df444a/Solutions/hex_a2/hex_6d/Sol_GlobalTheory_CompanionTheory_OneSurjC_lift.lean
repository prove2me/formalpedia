-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:04:00.528179+00:00
-- url     : https://prove2.me/submissions/d2da102a-29e6-40b1-8f72-528005aee036

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_d3.hex_43.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_sub
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_sub
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero
import Theorems.hex_48.hex_29.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_D_mem
import Theorems.hex_8b.hex_c1.Thm_GlobalTheory_CompanionTheory_OneSurjC_sgl_mem
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_kill
import Theorems.hex_bb.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_OneSurjC_DD__ec828d7952d5
import Theorems.hex_e4.hex_87.Thm_GlobalTheory_CompanionTheory_OneSurjC_down
import Theorems.hex_8d.hex_ad.Thm_CrystallineSemistableComparison_Auxfm_sgl_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {a p : ℕ} (hex : ∀ s < a, ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s) (x₀ : K.X p a)
    (h1 : K.dv p a x₀ = 0) (h2 : K.dh p a x₀ ∈ (K.col (p + 1)).B a) :
    ∃ x, x ∈ K.T (p + a) ∧ K.D x = 0 ∧ Vn K (a + 1) x ∧ x p a = x₀ := by
  obtain ⟨g, g1, g2, g3⟩ := kill (p + 1) a _ h2
  have hDe : K.D (K.sgl p a x₀) = K.sgl (p + 1) a (K.dh p a x₀) := by
    rw [K.D_sgl, h1, map_zero, smul_zero, add_zero]
  have hm : K.D (K.sgl p a x₀) - K.D g ∈ K.T (p + 1 + a) :=
    Submodule.sub_mem _ (by rw [hDe]; exact sgl_mem _ _ _) g1.D_mem
  have hv : Vn K a (K.D (K.sgl p a x₀) - K.D g) := by
    rw [hDe]
    have := (Vn.zero a).sub g3
    rw [zero_sub, neg_sub] at this
    exact this
  obtain ⟨w, w1, w2, w3⟩ := down a hex hm (by rw [map_sub, DD', DD', sub_zero]) hv
  refine ⟨K.sgl p a x₀ - g - w, ?_, ?_, fun p' q h => ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.sub_mem _ (sgl_mem _ _ _) fun a b h => g1 a b (by omega)) fun a b h => w1 a b (by omega)
  · rw [map_sub, map_sub, w3]
    abel
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, K.sgl_ne _ (by omega), g2 _ _ (by omega), w2 _ _ (by omega)]
    simp
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, K.sgl_self, g2 _ _ le_rfl, w2 _ _ le_rfl]
    simp
end GlobalTheory.CompanionTheory.OneSurjC
