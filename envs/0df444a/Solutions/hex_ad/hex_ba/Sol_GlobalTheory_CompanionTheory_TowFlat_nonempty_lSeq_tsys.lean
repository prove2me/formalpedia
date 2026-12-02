-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.nonempty_lSeq_tsys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:24.853996+00:00
-- url     : https://prove2.me/submissions/0b0f7237-1010-4f1c-afa8-06a5beadb75a

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_3a.hex_0c.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_thetaE
import Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_rho
import Theorems.hex_83.hex_91.Thm_GlobalTheory_CompanionTheory_TowFlat_nu_eq
import Theorems.hex_65.hex_bf.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_delta
import Theorems.hex_a1.hex_e0.Thm_GlobalTheory_CompanionTheory_TowFlat_deltaG_congr
import Theorems.hex_e5.hex_16.Thm_GlobalTheory_CompanionTheory_TowFlat_rho_succT
import Theorems.hex_c2.hex_54.Thm_GlobalTheory_CompanionTheory_TowFlat_nu_rT
import Theorems.hex_f7.hex_76.Thm_GlobalTheory_CompanionTheory_TowFlat_delta_rT
import Theorems.hex_68.hex_0e.Thm_GlobalTheory_CompanionTheory_TowFlat_rho_selfT
import Theorems.hex_f7.hex_50.Thm_GlobalTheory_CompanionTheory_TowFlat_kill_H
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_CompanionTheory_LsRho_kill
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_comp_eq_smul
import Theorems.hex_f8.hex_18.Thm_GlobalTheory_CompanionTheory_TowFlat_ex_cn
import Theorems.hex_43.hex_f5.Thm_GlobalTheory_CompanionTheory_TowFlat_ex_mid
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_flat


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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution : ∀ (W : Type) [CommRing W] (l : ℕ) (Kt : ℕ → Cx.{1} W)
    (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))
    (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j)), (∀ c, FlatL l c (Kt c)) →
    (∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j)) →
    ∀ j, Nonempty (LSeq l (tsys l Kt ψ hψ j) (tsys l Kt ψ hψ (j + 1))) := by
  intro W _ l Kt ψ hψ hF hq j
  refine ⟨{
    ρ := fun c b => rhoT hF hq j c b
    ν := fun a c => nuT (ψ := ψ) hF j a c
    δ := fun b a => deltaG hF hq j a b (a + b) rfl
    kill := kill_H hF j
    ρ_self := fun c x => rho_selfT hF hq j c x
    ρ_succ := fun c b h x => rho_succT hψ hF hq j c b h x
    ν_ρ := fun a c h x => ?_
    ν_r := fun a c h y => nu_rT hψ hF j a c h y
    ex₁ := fun a b c hc x hx => ?_
    δ_r := fun b a x => ?_
    ex₂ := fun a b c hc x hx => ?_ }⟩
  · change nuT (ψ := ψ) hF j a c (rhoT hF hq j c a x) = _
    rw [nu_eq hF j h, theta_rho hF hq j h]
    exact mapH_comp_eq_smul _ _ _ j (fun _ => rfl) x
  · subst hc
    have hx' : rhoT hF hq j (a + b) b x = 0 := hx
    have h0 := theta_rho hF hq j (le_right (rfl : a + b = a + b)) x
    rw [hx', map_zero] at h0
    obtain ⟨y, hy⟩ := ex_mid (ses_flat (hF (a + b)) rfl (le_left rfl) (fun i => (hF (a + b) i).1)) j x h0.symm
    refine ⟨(thetaE hF hq j (le_left (rfl : a + b = a + b))).symm y, ?_⟩
    change nuT (ψ := ψ) hF j a (a + b) _ = x
    rw [nu_eq hF j (le_left rfl), theta_thetaE, hy]
  · change (tsys l Kt ψ hψ (j + 1)).r a (deltaG hF hq j (a + 1) b (a + 1 + b) rfl x) = deltaG hF hq j a b (a + b) rfl x
    rw [deltaG_congr hF hq j (a + 1) b (a + 1 + b) (a + b + 1) rfl (by omega) x]
    exact delta_rT hψ hF hq j a b (a + b) rfl (by omega) x
  · subst hc
    have hx' : deltaG hF hq j a b (a + b) rfl x = 0 := hx
    have h0 := theta_delta hF hq j a b (a + b) rfl x
    rw [hx', map_zero] at h0
    obtain ⟨y, hy⟩ := ex_cn _ j _ h0.symm
    refine ⟨y, ?_⟩
    change rhoT hF hq j (a + b) b y = x
    apply (theta_bij hF hq j (le_right (rfl : a + b = a + b))).1
    rw [theta_rho hF hq j (le_right rfl), hy]
end GlobalTheory.CompanionTheory.TowFlat
