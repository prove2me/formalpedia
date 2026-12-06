-- Prove2me | solution 2 for GlobalTheory.MomDelta.norm_disc_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:04.44002+00:00
-- url     : https://prove2.me/submissions/1aee89aa-e8b7-42b4-b35d-58f9e246c1ac

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRingEquivApplyEqMulOfTranscendental
import Definitions.hex_cc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEqStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnit
import Theorems.hex_5e.hex_c4.Thm_GlobalTheory_MomDelta_mem_scalePair
import Theorems.hex_07.hex_d2.Thm_P2M_GlobalTheory_MomDelta_g__scale_9732abbe7ed5
import Theorems.hex_55.hex_9f.Thm_P2M_GlobalTheory_MomDelta_g__scale_03563d68bf6e
import Theorems.hex_b5.hex_09.Thm_GlobalTheory_MomDelta_ok_scale
import Theorems.hex_d2.hex_59.Thm_GlobalTheory_MomOne_Basic_discr_eq
import Theorems.hex_b8.hex_ba.Thm_GlobalTheory_MomOne_Basic_isOK_okPair
import Theorems.hex_6c.hex_d4.Thm_GlobalTheory_MomOne_Basic_norm_nat_eq_one
import Theorems.hex_a7.hex_c3.Thm_GlobalTheory_MomOne_exists_model
import Theorems.hex_51.hex_cf.Thm_GlobalTheory_QuadraticZeta_discr_eq
import Theorems.hex_40.hex_7b.Thm_GlobalTheory_T_norm_discriminant_superlattice_odd_index_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomDelta
open GlobalTheory.MomOne
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomDelta
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {d : ℕ} (hd : d.Prime) (h16 : d % 16 = 7) (L' : PeriodPair) (N : ℕ)
    (hq : q ≠ 2) (hN : Nat.Coprime N (2 * q)) (hN0 : N ≠ 0)
    (h1 : ∀ z, InOK d z → (N : ℂ) * z ∈ L'.lattice) (h2 : ∀ x ∈ L'.lattice, InOK d x) :
    ‖ι (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2)‖ = ‖ι (discr d)‖ := by
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hL := Basic.isOK_okPair d hd.pos
  obtain ⟨M, hMι, hML, hOk, -⟩ := exists_model d q ι _ hd h16 hL
  have hIs : IsOK d M.L := hML ▸ hL
  subst hMι
  have hk := GlobalTheory.T.norm_discriminant_superlattice_odd_index_eq q (Mdl.mk M.ι (scalePair M.L N hc) (M.c / N) M.W) L' N hq (ok_scale M hOk N hc) hN
    (fun z hz => by
      have e : z = (N : ℂ) * (z / N) := by field_simp
      have hz' : (N : ℂ) * (z / N) ∈ (scalePair M.L N hc).lattice := by rw [← e]; exact hz
      rw [e]
      exact h1 _ ((hIs _).1 ((mem_scalePair M.L N hc _).1 hz')))
    (fun x hx => (mem_scalePair M.L N hc x).2 ((hIs x).2 (h2 x hx)))
  have e : (scalePair M.L N hc).g₂ ^ 3 - 27 * (scalePair M.L N hc).g₃ ^ 2
      = (M.L.g₂ ^ 3 - 27 * M.L.g₃ ^ 2) / (N : ℂ) ^ 12 := by
    rw [g₂_scale, g₃_scale]; field_simp
  have hnorm : ‖M.ι (N : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact Basic.norm_nat_eq_one (Nat.Coprime.symm (Nat.coprime_mul_iff_right.1 hN).2)
  refine hk.trans ?_
  show ‖M.ι ((scalePair M.L N hc).g₂ ^ 3 - 27 * (scalePair M.L N hc).g₃ ^ 2)‖ = _
  rw [e, map_div₀, norm_div, map_pow, norm_pow, hnorm, one_pow, div_one, (Basic.discr_eq hIs).1]
end GlobalTheory.MomDelta
