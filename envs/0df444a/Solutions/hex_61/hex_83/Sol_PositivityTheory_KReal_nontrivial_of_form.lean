-- Prove2me | solution 1 for PositivityTheory.KReal.nontrivial_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:36.372986+00:00
-- url     : https://prove2.me/submissions/d6d7cada-2385-475c-974c-8c0a3a2bcfd8

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_9e.hex_78.Thm_PositivityTheory_KReal_Delta_dl_act
import Theorems.hex_72.hex_d2.Thm_PositivityTheory_KReal_Delta_dl_iA
import Theorems.hex_c3.hex_26.Thm_PositivityTheory_KReal_Delta_dl_iB
import Theorems.hex_0d.hex_8d.Thm_PI_FockOneDegW_Core_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open Delta
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s : ℕ} (c : ℂ) (b : Pol p q r 0 →ₗ[ℂ] Pol p q 0 s →ₗ[ℂ] ℂ)
    (hb : ∀ Z u v, b (fockAct1 p q r 0 Z u) v + b u (fockAct1 p q 0 s Z v) = c * Z.trace * b u v)
    (u0 : Pol p q r 0) (v0 : Pol p q 0 s) (hne : b u0 v0 ≠ 0) : Nontrivial (ThC p q r s c) := by
  classical
  set B' : Pol p q r 0 ⊗[ℂ] Pol p q 0 s →ₗ[ℂ] ℂ := TensorProduct.lift b with hB'
  have key : ∀ (Z : Mat p q) (t : Pol p q r 0 ⊗[ℂ] Pol p q 0 s),
      B' ((fockAct1 p q r 0 Z).rTensor _ t) + B' ((fockAct1 p q 0 s Z).lTensor _ t) = c * Z.trace * B' t := by
    intro Z t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simpa [hB'] using hb Z u v
    | add x y hx hy =>
      simp only [map_add]
      linear_combination hx + hy
  have hle : coinvSub (act1 p q r s) (chiTr c) ≤ LinearMap.ker (B' ∘ₗ (dl p q r s).toLinearMap) := by
    refine iSup_le fun Z => ?_
    intro x hx
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, AlgHom.toLinearMap_apply, act1, chiTr, dl_act, map_add, key, smul_eq_mul]
    ring
  refine ⟨⟨Submodule.Quotient.mk (p := coinvSub (act1 p q r s) (chiTr c))
    (rename (iA p q r s) u0 * rename (iB p q r s) v0), 0, ?_⟩⟩
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h2 := hle h
  rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, dl_iA, dl_iB,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hB', TensorProduct.lift.tmul] at h2
  exact hne h2
end PositivityTheory.KReal
