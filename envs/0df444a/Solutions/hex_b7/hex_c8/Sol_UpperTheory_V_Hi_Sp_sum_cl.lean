-- Prove2me | solution 1 for UpperTheory.V.Hi.Sp.sum_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:05.385039+00:00
-- url     : https://prove2.me/submissions/5ea4cd52-22fb-4b4b-a8f9-fce833ca1770

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_54.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwahoriProUnipotentFiniteIndex
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Theorems.hex_bf.hex_1b.Thm_UpperTheory_V_Hi_Sp_sum_comm
import Theorems.hex_bc.hex_a7.Thm_UpperTheory_V_Hi_ctrlEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Matrix UpperTheory.V.Hi
namespace UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)
private theorem raF_mem_pi_AF_inf_eig (φ : X.I.T →* Ωˣ) (c : ℕ) (u : X.Ub) (F : Fin m → X.Fn Ω (W.d + 1))
    (hF : F ∈ (Submodule.pi Set.univ fun _ => X.AF W.ξ) ⊓ X.I.eig (X.rpF Ω (W.d + 1) m) c φ) :
    X.raF (W.d + 1) τ u F ∈ (Submodule.pi Set.univ fun _ => X.AF W.ξ) ⊓ X.I.eig (X.rpF Ω (W.d + 1) m) c φ := by
  obtain ⟨hA, hN, hNm, hT⟩ := hF
  have hc := (ctrlEq Γ Ga Gp X O Ω W m τ).2.2 u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ γ g
    funext k
    show ((τ u).val *ᵥ fun j => F j (X.glob γ * g * ((u : Ga), 1)) k) i =
      ((W.ξ (X.glob γ).2).val *ᵥ (fun l => ((τ u).val *ᵥ fun j => F j (g * ((u : Ga), 1)) l) i)) k
    have e1 : ∀ j, F j (X.glob γ * g * ((u : Ga), 1)) = (W.ξ (X.glob γ).2).val *ᵥ F j (g * ((u : Ga), 1)) := by
      intro j
      rw [mul_assoc]
      exact hA j (Set.mem_univ j) γ _
    simp only [e1, mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · intro x hx
    rw [← hc, hN x hx]
  · intro y hy
    rw [← hc, hNm y hy]
  · intro t
    rw [← hc, hT t, LinearMap.map_smul]
end UpperTheory.V.Hi.Sp
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)
namespace UpperTheory.V.Hi.Sp
theorem _root_.solution (φ : X.I.T →* Ωˣ) (c : ℕ) (U U' : Subgroup X.Ub) {κ : Type} [Fintype κ] (u : κ → X.Ub) (F)
    (hF : F ∈ X.Cl τ W.ξ U c φ) (h : (∑ q, X.raF (W.d + 1) τ (u q)) F ∈ fixd (X.raF (W.d + 1) τ) U') :
    (∑ q, X.raF (W.d + 1) τ (u q)) F ∈ X.Cl τ W.ξ U' c φ := by
  have hS : ∀ G ∈ (Submodule.pi Set.univ fun _ => X.AF W.ξ) ⊓ X.I.eig (X.rpF Ω (W.d + 1) m) c φ,
      (∑ q, X.raF (W.d + 1) τ (u q)) G ∈
        (Submodule.pi Set.univ fun _ => X.AF W.ξ) ⊓ X.I.eig (X.rpF Ω (W.d + 1) m) c φ := by
    intro G hG
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun q _ => raF_mem_pi_AF_inf_eig X W τ φ c (u q) G hG
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨h4, h5⟩ := hS F ⟨h1, h3⟩
  exact ⟨⟨h4, h⟩, h5⟩
end UpperTheory.V.Hi.Sp
