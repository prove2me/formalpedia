-- Prove2me | solution 1 for Formalism.IndefR.Fin.placeModelAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:31.731803+00:00
-- url     : https://prove2.me/submissions/c54f61b2-07a2-4738-acdc-1284ac2397af

import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Definitions.hex_c0.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourUniq
import Definitions.hex_58.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_HeisSt
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Theorems.hex_08.hex_44.Thm_Formalism_IndefR_Fin_symplO_off
import Theorems.hex_6d.hex_ac.Thm_Formalism_IndefR_Fin_placeModel_core
import Theorems.hex_5e.hex_64.Thm_Formalism_IndefR_Fin_cA_half_orth
import Theorems.hex_60.hex_4e.Thm_Formalism_IndefR_Fin_psi_neg_one
import Theorems.hex_7d.hex_08.Thm_Formalism_IndefR_Fin_symplO_swap
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution {D : D7} (h : PlaceLatDual D) : PlaceModelAt D := by
  intro ψ hψ S T ΛS ΛT hS hT P e he f₀ hf₀ hvac e₁ he₁
  obtain ⟨-, -, hP⟩ := h ψ hψ S T ΛS ΛT hS hT
  obtain ⟨hd2, hd3, hfin, hop⟩ := hP P e he
  have hcc : cA D (cA D e) = e := cA_cA e
  have vacE : ∀ u ∈ latAll S T ΛS ΛT, IsHalf e u → heisO ψ S T u f₀ = f₀ := fun u hu h' => hvac u hu (Or.inl h')
  have vacC : ∀ u ∈ latAll S T ΛS ΛT, IsHalf (cA D e) u → heisO ψ S T u f₀ = f₀ :=
    fun u hu h' => hvac u hu (Or.inr h')
  have offE : ∀ u : WO S T, (∀ i j, (e + cA D e) * u i j = 0) → ∀ a, IsHalf e a → symplO S T u a = 0 :=
    fun u hu a ha => symplO_off S T he.2 hu ha
  have offC : ∀ u : WO S T, (∀ i j, (e + cA D e) * u i j = 0) → ∀ a, IsHalf (cA D e) a → symplO S T u a = 0 :=
    fun u hu a ha => symplO_off S T (cA_half_orth he.2) (fun i j => by rw [hcc, add_comm]; exact hu i j) ha
  rcases he₁ with rfl | rfl
  · obtain ⟨Tm, h1, h2, h3, h4⟩ := placeModel_core ψ S T hψ e₁ he.2 (latAll S T ΛS ΛT) f₀ hf₀
      (fun x hx hxe y hy hye => (hd2 y hye).2 hy x hx hxe)
      (fun y hye h' => (hd2 y hye).1 h')
      (fun x hxe h' => (hd3 x hxe).1 h')
      (fun k hk => hfin k hk e₁ (Or.inl rfl)) (fun k hk => hfin k hk (cA D e₁) (Or.inr rfl))
      (fun x hx => hop e₁ (Or.inl rfl) x hx) (fun y hy => hop (cA D e₁) (Or.inr rfl) y hy)
      vacE vacC
    exact ⟨Tm, h1, h2, h3, fun Φ hΦ u hu hu0 => h4 Φ hΦ u (offE u hu) (offC u hu) hu0⟩
  · obtain ⟨Tm, h1, h2, h3, h4⟩ := placeModel_core ψ S T hψ (cA D e) (cA_half_orth he.2) (latAll S T ΛS ΛT) f₀ hf₀
      (by
        rw [hcc]
        intro x hx hxe y hy hye
        rw [symplO_swap S T y x]
        exact psi_neg_one ψ ((hd2 x hxe).2 hx y hy hye))
      (by
        rw [hcc]
        intro y hye h'
        refine (hd3 y hye).1 fun y' hy' hy'e => ?_
        have := psi_neg_one ψ (h' y' hy' hy'e)
        rwa [symplO_swap S T y y', neg_neg] at this)
      (by
        rw [hcc]
        intro x hxe h'
        refine (hd2 x hxe).1 fun y hy hye => ?_
        have := psi_neg_one ψ (h' y hy hye)
        rwa [← symplO_swap S T x y] at this)
      (fun k hk => hfin k hk (cA D e) (Or.inr rfl))
      (by rw [hcc]; exact fun k hk => hfin k hk e (Or.inl rfl))
      (fun x hx => hop (cA D e) (Or.inr rfl) x hx)
      (by rw [hcc]; exact fun y hy => hop e (Or.inl rfl) y hy)
      vacC
      (by rw [hcc]; exact vacE)
    refine ⟨Tm, h1, h2, h3, fun Φ hΦ u hu hu0 => h4 Φ hΦ u (offC u hu) ?_ hu0⟩
    rw [hcc]
    exact offE u hu
end Formalism.IndefR.Fin
