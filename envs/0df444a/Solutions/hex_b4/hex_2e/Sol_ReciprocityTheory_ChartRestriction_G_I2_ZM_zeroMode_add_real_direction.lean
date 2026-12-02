-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.zeroMode_add_real_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:49.447038+00:00
-- url     : https://prove2.me/submissions/4b828855-aceb-4506-b650-3862512fea45

import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Theorems.hex_d8.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_differentiable
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_a6.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_add_realSpan
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    (w : Vsp X.dim) (k : Fin (dK (IR I))) (ζ : ℂ) :
    zmC hI s 0 (w + ζ • e (IR I) k) = zmC hI s 0 w := by
  set ψ : ℂ → ℂ := fun ζ => zmC hI s 0 (w + ζ • e (IR I) k) with hψ
  have hdiff : Differentiable ℂ ψ :=
    (zeroMode_differentiable hI hs).comp ((differentiable_const _).add (differentiable_id.smul_const _))
  have hreal : ∀ ζ (t : ℝ), ψ (ζ + t) = ψ ζ := fun ζ t => by
    simp only [hψ]
    rw [add_smul, ← add_assoc, show ((t : ℂ)) • e (IR I) k = t • e (IR I) k from
      (Complex.coe_smul t _)]
    exact zeroMode_add_realSpan hI hs _ (Submodule.smul_mem _ _ (e_mem _ k))
  have hder : ∀ ζ, deriv ψ ζ = 0 := fun ζ => by
    have h1 : HasDerivAt (fun z => ψ (ζ + z)) (deriv ψ ζ) ((0 : ℝ) : ℂ) := by
      have := (hdiff (ζ + ((0 : ℝ) : ℂ))).hasDerivAt
      simpa using (this.comp_const_add ζ ((0 : ℝ) : ℂ))
    have h2 := h1.comp_ofReal
    have h3 : (fun y : ℝ => ψ (ζ + (y : ℂ))) = fun _ => ψ ζ := funext fun y => hreal ζ y
    rw [h3] at h2
    exact (h2.unique (hasDerivAt_const _ _)).symm ▸ rfl
  have := is_const_of_deriv_eq_zero hdiff hder ζ 0
  simpa [hψ] using this
end ReciprocityTheory.ChartRestriction.G.I2.ZM
