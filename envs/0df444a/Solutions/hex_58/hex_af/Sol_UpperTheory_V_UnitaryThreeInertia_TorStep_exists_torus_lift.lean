-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.exists_torus_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:38:25.294318+00:00
-- url     : https://prove2.me/submissions/e2c7fd3c-a29c-454e-84e2-028a273995ca

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_af.hex_ae.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_exists_procyc_lift
import Theorems.hex_12.hex_07.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isDiag_GG_mul
import Theorems.hex_4a.hex_ee.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_map_tor
import Theorems.hex_b1.hex_ed.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_diagonal
import Theorems.hex_7e.hex_1d.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_one
import Theorems.hex_b6.hex_42.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_GG_mul
import Theorems.hex_67.hex_94.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_tor
import Theorems.hex_10.hex_79.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isLocallyConstant_chr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {O D R R' : Type} [CommRing O] [IsLocalRing O] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CommRing R] [Algebra O R] [IsCO O R] [Finite R] [CommRing R'] [Algebra O R'] [IsCO O R']
    [Finite R'] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜] (p : R →ₐ[O] R') [IsLocalHom (p : R →+* R')]
    (I : Subgroup D) (φ : D) (hφ : (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (hd : ∀ n : ℕ, 0 < n → ∃ d : D →* Multiplicative (ZMod n), IsLocallyConstant d ∧ (∀ s ∈ I, d s = 1) ∧
      d φ = Multiplicative.ofAdd 1)
    (Ψ : D →* Oˣ) (hΨ : ∀ n : ℕ, IsLocallyConstant fun g => Ideal.Quotient.mk (maximalIdeal O ^ n) (Ψ g : O))
    (t' : D →* GG 3 R') (hlc : IsLocallyConstant t') (hdiag : ∀ g, (t' g).mat.IsDiag)
    (hI : ∀ s ∈ I, t' s = GG.ofGL (tor R' (chr Ψ R' s)))
    (hgr : ∀ a, ∃ x ∈ 𝒜 0, p x = (t' φ).mat a a) :
    ∃ t : D →* GG 3 R, push p t = t' ∧ IsLocallyConstant t ∧ (∀ g, (t g).mat.IsDiag) ∧
      (∀ s ∈ I, t s = GG.ofGL (tor R (chr Ψ R s))) ∧ ∀ g, GrMat 𝒜 (t g).mat := by
  haveI : Finite (GG 3 R) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  choose x hx0 hx using hgr
  have hdet : IsUnit (diagonal x).det := by
    have h1 : (diagonal x).map (p : R →+* R') = (t' φ).mat := by
      rw [Matrix.diagonal_map (map_zero _), ← (hdiag φ).diagonal_diag]
      congr 1
      funext a
      exact hx a
    apply IsUnit.of_map (p : R →+* R')
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (t' φ).left.isUnit
  obtain ⟨X, hX⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hmt : ∀ g, GG.map (p : R →+* R') (GG.ofGL (tor R (chr Ψ R g))) = GG.ofGL (tor R' (chr Ψ R' g)) := by
    intro g
    refine SemidirectProduct.ext ?_ rfl
    show GeneralLinearGroup.map _ (tor R (chr Ψ R g)) = tor R' (chr Ψ R' g)
    rw [map_tor]
    congr 1
    exact Units.ext (p.commutes _)
  let y₀ : GG 3 R := ⟨X, (t' φ).right⟩
  have hy₀ : GG.map (p : R →+* R') y₀ = t' φ := by
    refine SemidirectProduct.ext (Units.ext ?_) rfl
    show X.val.map (p : R →+* R') = (t' φ).mat
    rw [hX, Matrix.diagonal_map (map_zero _), ← (hdiag φ).diagonal_diag]
    congr 1
    funext a
    exact hx a
  have htd : ∀ t : Rˣ, (GG.ofGL (tor R t)).mat.IsDiag := fun t => Matrix.isDiag_diagonal _
  have htg : ∀ g, GrMat 𝒜 (GG.ofGL (tor R (chr Ψ R g))).mat := fun g => grMat_tor 𝒜 (Ψ g)
  let y : GG 3 R := GG.ofGL (tor R (chr Ψ R φ⁻¹)) * y₀
  have hyd : y.mat.IsDiag := isDiag_GG_mul (htd _) (by
    show X.val.IsDiag
    rw [hX]; exact Matrix.isDiag_diagonal _)
  have hyg : GrMat 𝒜 y.mat := grMat_GG_mul 𝒜 (htg _) (by
    show GrMat 𝒜 X.val
    rw [hX]; exact grMat_diagonal 𝒜 hx0)
  have hpow : ∀ k : ℕ, (y ^ k).mat.IsDiag ∧ GrMat 𝒜 (y ^ k).mat := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact ⟨Matrix.isDiag_one, grMat_one 𝒜⟩
    | succ k ih => rw [pow_succ]; exact ⟨isDiag_GG_mul ih.1 hyd, grMat_GG_mul 𝒜 ih.2 hyg⟩
  let u' : D →* GG 3 R' := twist (chr Ψ R')⁻¹ t' hdiag
  have hu' : ∀ g, u' g = (GG.ofGL (tor R' (chr Ψ R' g)))⁻¹ * t' g := fun g => by
    rw [← map_inv, ← map_inv]; rfl
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := exists_procyc_lift I φ hφ hd (GG.map (p : R →+* R')) u'
    (((isLocallyConstant_chr Ψ hΨ R').prodMk hlc).comp fun z => GG.ofGL (tor R' z.1⁻¹) * z.2)
    (fun s hs => by rw [hu', hI s hs, inv_mul_cancel]) y
    (by rw [hu', map_mul, hmt, hy₀, map_inv, map_inv, map_inv])
  have hud : ∀ g, (u g).mat.IsDiag := fun g => by
    obtain ⟨k, hk⟩ := hu4 g
    rw [hk]; exact (hpow k).1
  refine ⟨twist (chr Ψ R) u hud, MonoidHom.ext fun g => ?_,
    ((isLocallyConstant_chr Ψ hΨ R).prodMk hu1).comp fun z => GG.ofGL (tor R z.1) * z.2,
    fun g => isDiag_GG_mul (htd _) (hud g), fun s hs => ?_, fun g => grMat_GG_mul 𝒜 (htg g) ?_⟩
  · show GG.map _ (GG.ofGL (tor R (chr Ψ R g)) * u g) = t' g
    have : GG.map (p : R →+* R') (u g) = u' g := DFunLike.congr_fun hu3 g
    rw [map_mul, hmt, this, hu', mul_inv_cancel_left]
  · show GG.ofGL (tor R (chr Ψ R s)) * u s = _
    rw [hu2 s hs, mul_one]
  · obtain ⟨k, hk⟩ := hu4 g
    rw [hk]; exact (hpow k).2
end UpperTheory.V.UnitaryThreeInertia.TorStep
