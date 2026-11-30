-- Prove2me | solution 1 for UpperTheory.V.Hi.Sp.uf_clOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:35:21.488165+00:00
-- url     : https://prove2.me/submissions/e6ad21d1-8949-426f-a539-edceb8d7c894

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_54.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwahoriProUnipotentFiniteIndex
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Theorems.hex_62.hex_ed.Thm_UpperTheory_V_Hi_uOpMul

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
private theorem UF_z_comm_and_preserves_N_fixed (a : X.I.P) (G : Fin m → X.Fn Ω (W.d + 1))
    (hG : G ∈ fixd (X.rpF Ω (W.d + 1) m) X.I.N) :
    X.UF m W ⟨X.I.z, X.I.z_mem⟩ (X.UF m W a G) = X.UF m W a (X.UF m W ⟨X.I.z, X.I.z_mem⟩ G) ∧
    X.UF m W ⟨X.I.z, X.I.z_mem⟩ G ∈ fixd (X.rpF Ω (W.d + 1) m) X.I.N := by
  have hz := uOpMul Gp X.I Ω _ (X.rpF Ω (W.d + 1) m) X.I.z a X.I.z_mem a.2 G hG
  have ha := uOpMul Gp X.I Ω _ (X.rpF Ω (W.d + 1) m) a X.I.z a.2 X.I.z_mem G hG
  have hza : X.I.z * (a : Gp) = a * X.I.z := X.I.comm _ (X.I.P_le _ X.I.z_mem) _ (X.I.P_le _ a.2)
  unfold Frame.UF
  simp only [LinearMap.smul_apply, LinearMap.map_smul]
  refine ⟨?_, ?_⟩
  · rw [hz.2.1, ha.2.1, hza]
    exact smul_comm _ _ _
  · exact Submodule.smul_mem _ _ hz.1
end UpperTheory.V.Hi.Sp
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)
namespace UpperTheory.V.Hi.Sp
theorem _root_.solution (φ : X.I.T →* Ωˣ) (c : ℕ) (U : Subgroup X.Ub)
    (h : ∀ a : X.I.P, ∀ F ∈ X.Cl τ W.ξ U c φ, X.UF m W a F ∈ X.Cl τ W.ξ U c φ) (a : X.I.P) (F)
    (hF : F ∈ X.ClOrd W τ U c φ) : X.UF m W a F ∈ X.ClOrd W τ U c φ := by
  refine Submodule.iSup_induction _ (motive := fun G => X.UF m W a G ∈ X.ClOrd W τ U c φ) hF ?_ ?_ ?_
  · intro μ G hG
    obtain ⟨hG1, hG2⟩ := hG
    have hN : G ∈ fixd (X.rpF Ω (W.d + 1) m) X.I.N := hG1.2.1
    refine Submodule.mem_iSup_of_mem μ ⟨h a G hG1, ?_⟩
    simp only [SetLike.mem_coe] at hG2 ⊢
    rw [Module.End.mem_maxGenEigenspace] at hG2 ⊢
    obtain ⟨k, hk⟩ := hG2
    refine ⟨k, ?_⟩
    have key : ∀ n : ℕ, ∀ y ∈ fixd (X.rpF Ω (W.d + 1) m) X.I.N,
        ((X.UF m W ⟨X.I.z, X.I.z_mem⟩ - (μ : Ω) • 1) ^ n) (X.UF m W a y) =
          X.UF m W a (((X.UF m W ⟨X.I.z, X.I.z_mem⟩ - (μ : Ω) • 1) ^ n) y) ∧
        ((X.UF m W ⟨X.I.z, X.I.z_mem⟩ - (μ : Ω) • 1) ^ n) y ∈ fixd (X.rpF Ω (W.d + 1) m) X.I.N := by
      intro n
      induction n with
      | zero =>
        intro y hy
        rw [pow_zero, Module.End.one_apply, Module.End.one_apply]
        exact ⟨rfl, hy⟩
      | succ n ih =>
        intro y hy
        obtain ⟨ih1, ih2⟩ := ih y hy
        obtain ⟨c1, c2⟩ := UF_z_comm_and_preserves_N_fixed X W a _ ih2
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih1]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        refine ⟨?_, ?_⟩
        · rw [c1, map_sub, map_smul]
        · exact sub_mem c2 (Submodule.smul_mem _ _ ih2)
    rw [(key k G hN).1, hk, map_zero]
  · simp only [map_zero]
    exact zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact add_mem hx hy
end UpperTheory.V.Hi.Sp
