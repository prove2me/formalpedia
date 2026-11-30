-- Prove2me | solution 1 for UpperTheory.V.Ws.sxNearArt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:25:08.684399+00:00
-- url     : https://prove2.me/submissions/f3231a4d-17fa-48fa-a67f-c00c337db2d0

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_be.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_NearOfAdjoin
import Definitions.hex_6f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_LaurPart
import Definitions.hex_d8.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_LaurDesc
import Definitions.hex_65.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_ScaleRD
import Definitions.hex_6f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_NearArt
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_2f.hex_87.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_eq_zero
import Theorems.hex_02.hex_75.Thm_UpperTheory_V_Ws_sxLaur
import Theorems.hex_b6.hex_24.Thm_UpperTheory_V_Ws_sxLaurDesc
import Theorems.hex_d2.hex_ff.Thm_UpperTheory_V_Ws_sxLaurPart
import Theorems.hex_72.hex_96.Thm_UpperTheory_V_Ws_sxScaleRD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {a : O →+* Λ} {R : Type} [CommRing R] [Algebra Λ R] [IsCO Λ R] {D : RD Φ R} {W : WPres Λ (ℤ × ℤ) R}, Φ.RUniv a D → D.Graded W → ∀ (D' : RD Φ W.A), D'.map (W.A.val : W.A →+* R) = D → ∀ (R' : Type) [CommRing R'] [Algebra Λ R'] [IsCO Λ R'] (τ : ℤ × ℤ →+ ℤ) (Q : RD Φ R'), IsNilpotent (maximalIdeal R') → Φ.Near a τ Q → ∃ f : W.A →ₐ[Λ] R', D'.map (f : W.A →+* R') = Q := by
  intro O Γ _ _ _ Φ Λ _ _ _ _ a R _ _ _ D W hU hG D' hD' R' _ _ _ τ Q hnil hQ
  have hc : ∀ i j, -((∑ p : Fin 4 × Fin 4, (τ (wt p.1 p.2)).natAbs : ℕ) : ℤ) ≤ τ (wt i j) := by
    intro i j
    have h1 : (τ (wt i j)).natAbs ≤ ∑ p : Fin 4 × Fin 4, (τ (wt p.1 p.2)).natAbs :=
      Finset.single_le_sum (f := fun p : Fin 4 × Fin 4 => (τ (wt p.1 p.2)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
    omega
  generalize (∑ p : Fin 4 × Fin 4, (τ (wt p.1 p.2)).natAbs) = c at hc
  obtain ⟨S, _, _, _, e, he⟩ := sxLaur (Λ := Λ) hnil c
  obtain ⟨Q', hQ', hr, hψ⟩ := sxScaleRD hnil he hc hQ
  obtain ⟨F, hF, -⟩ := hU.2 S Q' hQ'
  have hFr : ∀ g i j, e (F (D.r g i j)) = HahnSeries.single (τ (wt i j)) (Q.r g i j) := by
    intro g i j
    rw [← hr, ← hF]; rfl
  have hFψ : ∀ v i s, e (F (D.ψ v i s)) = HahnSeries.single 0 (Q.ψ v i s) := by
    intro v i s
    rw [← hψ, ← hF]; rfl
  have hz : ∀ s, ∃ y, e (F (W.z s)) = HahnSeries.single (τ (W.wt s)) y := by
    intro s
    rcases hG.var s with ⟨g, i, j, x, h1, h2, h3⟩ | ⟨v, i, t, x, h1, h2⟩
    · rw [h1, h2, map_sub, map_sub, hFr, AlgHom.commutes, he.alg]
      by_cases hij : i = j
      · rw [(wt_eq_zero i j).2 hij, map_zero]
        exact ⟨_, (HahnSeries.single_sub _ _ _).symm⟩
      · rw [h3 hij]
        exact ⟨Q.r g i j, by simp⟩
    · rw [h1, h2, map_sub, map_sub, hFψ, AlgHom.commutes, he.alg, map_zero]
      exact ⟨_, (HahnSeries.single_sub _ _ _).symm⟩
  obtain ⟨f, hf⟩ := sxLaurDesc W he τ F (sxLaurPart W hG.max he τ F hz)
  have er : ∀ g i j, ((D'.r g i j : W.A) : R) = D.r g i j := by
    intro g i j
    rw [← hD']; rfl
  have eψ : ∀ v i s, ((D'.ψ v i s : W.A) : R) = D.ψ v i s := by
    intro v i s
    rw [← hD']; rfl
  refine ⟨f, RD.ext ?_ ?_⟩
  · ext g i j
    have hm : D'.r g i j ∈ W.gr (wt i j) := by
      show ((D'.r g i j : W.A) : R) ∈ W.part (wt i j)
      rw [er]; exact hG.ent g i j
    have h := hf _ _ hm
    rw [er, hFr] at h
    exact (HahnSeries.single_injective _ h).symm
  · funext v i
    ext s
    have hm : D'.ψ v i s ∈ W.gr 0 := by
      show ((D'.ψ v i s : W.A) : R) ∈ W.part 0
      rw [eψ]; exact hG.chr v i s
    have h := hf _ _ hm
    rw [eψ, hFψ, map_zero] at h
    exact (HahnSeries.single_injective _ h).symm
end UpperTheory.V.Ws
