-- Prove2me | solution 1 for Formalism.IndefR.Fin.placeModelExistsSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:17.242876+00:00
-- url     : https://prove2.me/submissions/6ee75574-59f3-43fb-9604-35e331d163ef

import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Theorems.hex_bf.hex_11.Thm_Formalism_IndefR_Fin_isSplitIdem_cA
import Theorems.hex_60.hex_4e.Thm_Formalism_IndefR_Fin_psi_neg_one
import Theorems.hex_ad.hex_2a.Thm_Formalism_IndefR_Fin_vac_of_sum
import Theorems.hex_5e.hex_64.Thm_Formalism_IndefR_Fin_cA_half_orth
import Theorems.hex_0e.hex_b0.Thm_Formalism_IndefR_Fin_exists_placeModel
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
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (h : PlaceLatDual D) (hO : IdemSumOrth D) : PlaceModelExistsSum D := by
  intro ψ hψ S T ΛS ΛT hS hT P e he f₀ hf₀ hlat
  obtain ⟨hi, -, hP⟩ := h ψ hψ S T ΛS ΛT hS hT
  obtain ⟨hd2, hd3, hfin, hop⟩ := hP P e he
  obtain ⟨es, hes, hsum, horth⟩ := hO P e he
  have vacE : ∀ u ∈ latAll S T ΛS ΛT, IsHalf e u → heisO ψ S T u f₀ = f₀ := by
    rw [hsum]
    exact vac_of_sum ψ S T _ f₀ P es (fun i hi' => (hes i hi').1) (fun i hi' j hj hij => (horth i hi' j hj hij).2)
      (fun i hi' u hu => hi (es i) (hes i hi') u hu) (fun i hi' u hu hue => hlat.2 (es i) (hes i hi') u hu hue)
  have vacC : ∀ u ∈ latAll S T ΛS ΛT, IsHalf (cA D e) u → heisO ψ S T u f₀ = f₀ := by
    rw [hsum, map_sum]
    refine vac_of_sum ψ S T _ f₀ P (fun i => cA D (es i)) (fun i hi' => (isSplitIdem_cA (hes i hi')).1)
      (fun i hi' j hj hij => ?_) (fun i hi' u hu => hi _ (isSplitIdem_cA (hes i hi')) u hu)
      (fun i hi' u hu hue => hlat.2 _ (isSplitIdem_cA (hes i hi')) u hu hue)
    rw [← map_mul, (horth i hi' j hj hij).2, map_zero]
  have hcc : cA D (cA D e) = e := cA_cA e
  refine ⟨?_, ?_⟩
  · obtain ⟨Tm, hTm, -⟩ := exists_placeModel ψ S T e he.2 (latAll S T ΛS ΛT) f₀
      (fun x hx hxe y hy hye => (hd2 y hye).2 hy x hx hxe)
      (fun y hye h' => (hd2 y hye).1 h')
      (fun k hk => hfin k hk e (Or.inl rfl)) (fun k hk => hfin k hk (cA D e) (Or.inr rfl))
      (fun x hx => hop e (Or.inl rfl) x hx) (fun y hy => hop (cA D e) (Or.inr rfl) y hy)
      vacE vacC
    exact ⟨Tm, hTm⟩
  · obtain ⟨Tm, hTm, -⟩ := exists_placeModel ψ S T (cA D e) (cA_half_orth he.2) (latAll S T ΛS ΛT) f₀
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
      (fun k hk => hfin k hk (cA D e) (Or.inr rfl))
      (by rw [hcc]; exact fun k hk => hfin k hk e (Or.inl rfl))
      (fun x hx => hop (cA D e) (Or.inr rfl) x hx)
      (by rw [hcc]; exact fun y hy => hop e (Or.inl rfl) y hy)
      vacC
      (by rw [hcc]; exact vacE)
    exact ⟨Tm, hTm⟩
end Formalism.IndefR.Fin
