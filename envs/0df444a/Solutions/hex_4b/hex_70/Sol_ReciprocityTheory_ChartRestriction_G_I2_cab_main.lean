-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:11.273668+00:00
-- url     : https://prove2.me/submissions/0646aa48-a529-466e-af1c-cef4ac0fc3d9

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_da.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_Hf_wmap_xi
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_eq_inner
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_56.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_I2_cabPoly_eval
import Theorems.hex_db.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_contDiff_top
import Theorems.hex_f6.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_iter_pow
import Theorems.hex_c3.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_jet_eq
import Theorems.hex_81.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_restrict
import Theorems.hex_73.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_differentiable_fd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} (hK : ∀ a ∈ IR I, ∀ b ∈ IR I, (Hf a b).im = 0)
    {c : ℕ} (σ : E →+* ℂ) {ξ : Vsp X.dim}
    (hξ : ∀ a ∈ I, Hf ξ a = 0) (β : EuclideanSpace ℂ (Fin (Col.gB (IR I))) → ℂ)
    (hβ : Differentiable ℂ β) {inst : DecidableEq (Fin (Col.gB (IR I)))}
    (hjet : ∀ α : Fin (Col.gB (IR I)) →₀ ℕ, α.degree ≤ c →
      polyDeriv (MvPolynomial.monomial α 1) (fun i => @EuclideanSpace.single _ ℂ _ inst i 1) β 0 =
        polyDeriv (MvPolynomial.monomial α 1) (fun i => @EuclideanSpace.single _ ℂ _ inst i 1)
          (fun t : EuclideanSpace ℂ (Fin (Col.gB (IR I))) =>
            MvPolynomial.eval (fun i => t i) (cabPoly (Col.wmap (IR I) ξ) c)) 0)
    (F0 : Vsp X.dim → ℂ) (hF0d : Differentiable ℂ F0)
    (hF0 : ∀ v, InPart σ v → F0 v = β (Col.wmap (IR I) v))
    (xs : Fin c → Vsp X.dim) (hxs : ∀ k, InPart σ (xs k)) :
    iteratedFDeriv ℂ c F0 0 xs = (c.factorial : ℂ) * ∏ k, Hf (xs k) ξ := by
  set W := Col.wmap (IR I)
  set η := W ξ
  have hg : Differentiable ℂ (β ∘ W) := hβ.comp W.differentiable
  have h1 : iteratedFDeriv ℂ c F0 0 xs = iteratedFDeriv ℂ c (β ∘ W) 0 xs :=
    cab_restrict (cabVP σ) (contDiff_of_differentiable_fd hF0d c) (contDiff_of_differentiable_fd hg c)
      (fun v hv => hF0 v hv) xs hxs
  have hβc : ContDiff ℂ (⊤ : WithTop ℕ∞) β := cab_contDiff_top hβ
  have h2 : iteratedFDeriv ℂ c (β ∘ W) 0 xs = iteratedFDeriv ℂ c β 0 (fun k => W (xs k)) := by
    rw [W.iteratedFDeriv_comp_right (hβc.of_le le_top) 0 (by exact_mod_cast le_top)]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let ℓ : EuclideanSpace ℂ (Fin (Col.gB (IR I))) →L[ℂ] ℂ := innerSL ℂ η
  have hℓ : ∀ t, ℓ t = Hf t η := by
    intro t; rw [Col.Hf_eq_inner]; rfl
  have hP : (fun t : EuclideanSpace ℂ (Fin (Col.gB (IR I))) =>
      MvPolynomial.eval (fun i => t i) (cabPoly η c)) = fun t => (ℓ t) ^ c := by
    funext t; rw [cabPoly_eval, hℓ]
  have hPd : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun t : EuclideanSpace ℂ (Fin (Col.gB (IR I))) =>
      MvPolynomial.eval (fun i => t i) (cabPoly η c)) := by
    rw [hP]; exact cab_contDiff_top (ℓ.differentiable.pow c)
  let _ := inst
  have h3 := cab_jet_eq hβc hPd hjet
  rw [h1, h2, h3, hP, cab_iter_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hℓ]; exact cab_Hf_wmap_xi hK hξ (xs k)
end ReciprocityTheory.ChartRestriction.G.I2
