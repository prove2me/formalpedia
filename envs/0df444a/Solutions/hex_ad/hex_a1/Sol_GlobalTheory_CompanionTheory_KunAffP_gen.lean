-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:36.098481+00:00
-- url     : https://prove2.me/submissions/eca8fb51-05e4-4fdf-9289-8129d172e24e

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K] {X X' P : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution (hU : FormUniq) (hN : OmNat) (hL : FormLaws) (hC : FormCup)
    (q : X ⟶ Spec (CommRingCat.of K)) (q' : X' ⟶ Spec (CommRingCat.of K)) (p₁ : P ⟶ X) (p₂ : P ⟶ X')
    (w : p₂ ≫ q' = p₁ ≫ q) (V : X.Opens) (V' : X'.Opens) (W : P.Opens) (h₁ : W ≤ p₁ ⁻¹ᵁ V) (h₂ : W ≤ p₂ ⁻¹ᵁ V')
    (h : ∀ T, inU (p₁ ≫ q) W T → inU q V ((smS p₁ rfl).G.obj T))
    (h' : ∀ T, inU (p₁ ≫ q) W T → inU q' V' ((smS p₂ w).G.obj T))
    {a a' c : ℕ} (hc : a + a' = c) (eA : Om K (Sec q V) a →ₗ[K] HV q V a a) (eB : Om K (Sec q' V') a' →ₗ[K] HV q' V' a' a')
    (e₁ : Om K (Sec (p₁ ≫ q) W) a →ₗ[K] HV (p₁ ≫ q) W a a) (e₂ : Om K (Sec (p₁ ≫ q) W) a' →ₗ[K] HV (p₁ ≫ q) W a' a')
    (e₃ : Om K (Sec (p₁ ≫ q) W) c →ₗ[K] HV (p₁ ≫ q) W c c) (iA : IsOm q V a eA) (iB : IsOm q' V' a' eB)
    (i₁ : IsOm (p₁ ≫ q) W a e₁) (i₂ : IsOm (p₁ ≫ q) W a' e₂) (i₃ : IsOm (p₁ ≫ q) W c e₃)
    (g₀ : Sec q V) (g : Fin a → Sec q V) (k₀ : Sec q' V') (k : Fin a' → Sec q' V')
    (x : CH.Cn ((inU q V).ι ⋙ G q a) a) (y : CH.Cn ((inU q' V').ι ⋙ G q' a') a') hx hy
    (ex : (CH.cx _).cls x hx = eA (form K g₀ g)) (ey : (CH.cx _).cls y hy = eB (form K k₀ k)) hz :
    (CH.cx _).cls (cupU (p₁ ≫ q) (inU (p₁ ≫ q) W) hc hc ((morV p₁ rfl a h).pullC a x) ((morV p₂ w a' h').pullC a' y)) hz =
      e₃ (form K (secMap p₁ rfl V W h₁ g₀ * secMap p₂ w V' W h₂ k₀)
        (Fin.append (fun j => secMap p₁ rfl V W h₁ (g j)) (fun j => secMap p₂ w V' W h₂ (k j)) ∘ Fin.cast hc.symm)) := by
  subst hc
  obtain ⟨φ₁, f₁, n₁⟩ := hN K X P q (p₁ ≫ q) p₁ rfl V W h₁ h
  obtain ⟨φ₂, f₂, n₂⟩ := hN K X' P q' (p₁ ≫ q) p₂ w V' W h₂ h'
  have t₁ : φ₁ = secMap p₁ rfl V W h₁ := AlgHom.ext f₁
  have t₂ : φ₂ = secMap p₂ w V' W h₂ := AlgHom.ext f₂
  rw [← t₁, ← t₂]
  have hx' : CH.d _ a ((morV p₁ rfl a h).pullC a x) = 0 := by
    rw [CH.Mor.d_pullC, hx, map_zero]
  have hy' : CH.d _ a' ((morV p₂ w a' h').pullC a' y) = 0 := by
    rw [CH.Mor.d_pullC, hy, map_zero]
  have c₁ : (CH.cx _).cls _ hx' = e₁ (form K (φ₁ g₀) fun j => φ₁ (g j)) := by
    rw [← ((hL K _ _ a).2 φ₁).1, ← n₁ a eA e₁ iA i₁, ← ex]
    exact (CrystallineSemistableComparison.P.mapH_cls (morV p₁ rfl a h).hom a x hx hx').symm
  have c₂ : (CH.cx _).cls _ hy' = e₂ (form K (φ₂ k₀) fun j => φ₂ (k j)) := by
    rw [← ((hL K _ _ a').2 φ₂).1, ← n₂ a' eB e₂ iB i₂, ← ey]
    exact (CrystallineSemistableComparison.P.mapH_cls (morV p₂ w a' h').hom a' y hy hy').symm
  have f₁' : IsForm (p₁ ≫ q) W (φ₁ g₀) (fun j => φ₁ (g j)) ((CH.cx _).cls _ hx') := c₁ ▸ i₁ _ _
  have f₂' : IsForm (p₁ ≫ q) W (φ₂ k₀) (fun j => φ₂ (k j)) ((CH.cx _).cls _ hy') := c₂ ▸ i₂ _ _
  obtain ⟨hz', f₃⟩ := hC K P (p₁ ≫ q) W a a' _ _ _ _ _ _ hx' hy' f₁' f₂'
  exact ((hU K P (p₁ ≫ q) W).2 (a + a') _ _).unique f₃ (i₃ _ _)
end GlobalTheory.CompanionTheory.KunAffP
