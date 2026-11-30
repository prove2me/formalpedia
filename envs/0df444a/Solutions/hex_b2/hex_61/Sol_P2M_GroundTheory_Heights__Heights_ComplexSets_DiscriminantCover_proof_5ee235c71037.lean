-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexSets_DiscriminantCover_proof_5ee235c71037
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T06:10:04.241022+00:00
-- url     : https://prove2.me/submissions/f085abba-4934-46b1-b524-18201a83a2bd

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_07.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveElementFibres
import Definitions.hex_b9.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSimpleRootBranch
import Definitions.hex_8c.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantCover
import Theorems.hex_47.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_SimpleRootBranch_proof_ccd25a0d5bfd
import Theorems.hex_e4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_analyticAt_eval_map_2cf0cf611716


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.ComplexSets
namespace DiscriminantCover
theorem _root_.solution (hP : PrimitiveElementFibres.Statement) :
    DiscriminantCover.Statement := by
  intro n d J A hJ hdim hA
  obtain ⟨c, m, Δ, Q, hmon, hdeg, hΔ, hgood⟩ := hP n d J A hJ hdim hA
  set ℓ : (Fin n → ℂ) → ℂ := fun x => ∑ j, c j * x j with hℓ

  have hdet : ∀ w, eval w Δ ≠ 0 → ∀ x ∈ fibre J A w,
      x = fun j => ((Q j).map (eval w)).eval (ℓ x) / eval w Δ := by
    intro w hw x hx
    funext j
    rw [eq_div_iff hw, mul_comm]
    exact ((hgood w hw).2.1 x hx).2 j
  refine ⟨Δ, hΔ, fun y hy => ?_⟩
  obtain ⟨hsep, hfib, hsurj⟩ := hgood y hy
  have hm0 : m.map (eval y) ≠ 0 := (hmon.map _).ne_zero
  have hinj : Set.InjOn ℓ (fibre J A y) := fun x hx x' hx' h => by
    rw [hdet y hy x hx, hdet y hy x' hx', h]
  have himg : ℓ '' fibre J A y = ↑(m.map (eval y)).roots.toFinset := by
    ext τ
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hm0]
    exact ⟨fun ⟨x, hx, hτ⟩ => hτ ▸ (hfib x hx).1, fun h => hsurj τ h⟩
  have hfin : (fibre J A y).Finite :=
    Set.Finite.of_finite_image (by rw [himg]; exact Finset.finite_toSet _) hinj
  refine ⟨hfin, ?_, fun x hx => ?_⟩
  · rw [← hinj.ncard_image, himg, Set.ncard_coe_finset,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hmon.natDegree_map, hdeg]

  have hroot : (m.map (eval y)).IsRoot (ℓ x) := (hfib x hx).1
  have hder : (m.map (eval y)).derivative.eval (ℓ x) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := ℓ x) (by simpa [Polynomial.aeval_def] using hroot)
    simpa [Polynomial.aeval_def] using this
  obtain ⟨U₀, B, ψ, hU₀o, hyU₀, hBo, hτB, hψd, hψy, hψ⟩ := SimpleRootBranch.proof d m y (ℓ x) hroot hder
  set U : Set (Fin d → ℂ) := U₀ ∩ {w | eval w Δ ≠ 0} with hU
  have hUo : IsOpen U := hU₀o.inter (isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const)
  set g : (Fin d → ℂ) → (Fin n → ℂ) :=
    fun w j => ((Q j).map (eval w)).eval (ψ w) / eval w Δ with hg

  have hkey : ∀ w ∈ U, g w ∈ fibre J A w ∧ ℓ (g w) = ψ w := by
    intro w hw
    have hr : (m.map (eval w)).IsRoot (ψ w) := ((hψ w hw.1).2 (ψ w) (hψ w hw.1).1).mpr rfl
    obtain ⟨x', hx', hℓx'⟩ := (hgood w hw.2).2.2 (ψ w) hr
    have hℓx'' : ℓ x' = ψ w := hℓx'
    have he : x' = g w := by rw [hdet w hw.2 x' hx']; simp only [hg]; rw [hℓx'']
    exact ⟨he ▸ hx', he ▸ hℓx'⟩
  have hℓc : Continuous ℓ := by simp only [hℓ]; fun_prop
  have hAc : Continuous fun z : Fin n → ℂ => A.mulVec z := continuous_const.matrix_mulVec continuous_id
  refine ⟨U, {z | A.mulVec z ∈ U ∧ ℓ z ∈ B}, g, hUo, ⟨hyU₀, hy⟩,
    (hUo.preimage hAc).inter (hBo.preimage hℓc), ⟨by rw [hx.2]; exact ⟨hyU₀, hy⟩, hτB⟩,
    fun w hw => ?_, ?_, fun w hw => (hkey w hw).1.2, ?_⟩
  ·
    have hψw : DifferentiableAt ℂ ψ w := (hψd w hw.1).differentiableAt (hU₀o.mem_nhds hw.1)
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun j => ?_)
    have hΔd : DifferentiableAt ℂ (fun w => eval w Δ) w :=
      (AnalyticOnNhd.eval_mvPolynomial Δ w trivial).differentiableAt
    have hF : DifferentiableAt ℂ (fun v : (Fin d → ℂ) × ℂ => ((Q j).map (eval v.1)).eval v.2) (w, ψ w) :=
      (analyticAt_eval_map (Q j) (w, ψ w)).differentiableAt
    have hQd : DifferentiableAt ℂ (fun w => ((Q j).map (eval w)).eval (ψ w)) w :=
      DifferentiableAt.comp (g := fun v : (Fin d → ℂ) × ℂ => ((Q j).map (eval v.1)).eval v.2)
        (f := fun v => (v, ψ v)) w hF (differentiableAt_fun_id.prodMk hψw)
    have hfun : (fun w => g w j) = fun w => ((Q j).map (eval w)).eval (ψ w) * (eval w Δ)⁻¹ := by
      funext v; simp only [hg, div_eq_mul_inv]
    rw [hfun]
    exact hQd.mul (hΔd.inv hw.2)
  · funext j
    rw [congrFun (hdet y hy x hx) j]
    simp only [hg, hψy]
  · ext z
    constructor
    · rintro ⟨hz, hzU, hzB⟩
      have hzf : z ∈ fibre J A (A.mulVec z) := ⟨hz, rfl⟩
      have hr := ((hgood _ hzU.2).2.1 z hzf).1
      have hℓz : ℓ z = ψ (A.mulVec z) := ((hψ _ hzU.1).2 (ℓ z) hzB).mp hr
      refine ⟨A.mulVec z, hzU, ?_⟩
      funext j
      rw [congrFun (hdet _ hzU.2 z hzf) j]
      simp only [hg]
      rw [hℓz]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hf, hℓg⟩ := hkey w hw
      exact ⟨hf.1, by rw [hf.2]; exact hw, by rw [hℓg]; exact (hψ w hw.1).1⟩
end DiscriminantCover
end GroundTheory.Heights₂.Heights.ComplexSets
