-- Prove2me | solution 1 for UpperTheory.V.Hi.Sp.sum_clOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:35:20.540784+00:00
-- url     : https://prove2.me/submissions/299f0f87-a2bf-4525-af63-71e91b52c5c5

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_54.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwahoriProUnipotentFiniteIndex
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Theorems.hex_bf.hex_1b.Thm_UpperTheory_V_Hi_Sp_sum_comm
import Theorems.hex_b7.hex_c8.Thm_UpperTheory_V_Hi_Sp_sum_cl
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
private theorem UF_commute_sum_raF {κ : Type} [Fintype κ] (u : κ → X.Ub) (a : X.I.P) :
    Commute (X.UF m W a) (∑ q, X.raF (W.d + 1) τ (u q)) := by
  unfold Frame.UF Iwa.uOp
  refine Commute.smul_left ?_ _
  by_cases hfin : (Function.support fun q : X.I.N ⧸ (X.I.Nconj (a : Gp)).subgroupOf X.I.N =>
      X.rpF Ω (W.d + 1) m (↑(Quotient.out q) * (a : Gp))).Finite
  · rw [finsum_eq_sum _ hfin]
    exact Commute.sum_left _ _ _ fun q _ => UpperTheory.V.Hi.Sp.sum_comm X W τ u _
  · rw [finsum_of_infinite_support hfin]
    exact Commute.zero_left _
end UpperTheory.V.Hi.Sp
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)
namespace UpperTheory.V.Hi.Sp
theorem _root_.solution (φ : X.I.T →* Ωˣ) (c : ℕ) (U U' : Subgroup X.Ub) {κ : Type} [Fintype κ] (u : κ → X.Ub)
    (h : ∀ F ∈ fixd (X.raF (W.d + 1) τ) U, (∑ q, X.raF (W.d + 1) τ (u q)) F ∈ fixd (X.raF (W.d + 1) τ) U') (F)
    (hF : F ∈ X.ClOrd W τ U c φ) : (∑ q, X.raF (W.d + 1) τ (u q)) F ∈ X.ClOrd W τ U' c φ := by
  have hcomm := UF_commute_sum_raF X W τ u ⟨X.I.z, X.I.z_mem⟩
  refine Submodule.iSup_induction _ (motive := fun G => (∑ q, X.raF (W.d + 1) τ (u q)) G ∈ X.ClOrd W τ U' c φ)
    hF ?_ ?_ ?_
  · intro μ G hG
    obtain ⟨hG1, hG2⟩ := hG
    refine Submodule.mem_iSup_of_mem μ ⟨?_, ?_⟩
    · exact sum_cl X W τ φ c U U' u G hG1 (h G hG1.1.2)
    · exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm _ hG2
  · simp only [map_zero]
    exact zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact add_mem hx hy
end UpperTheory.V.Hi.Sp
