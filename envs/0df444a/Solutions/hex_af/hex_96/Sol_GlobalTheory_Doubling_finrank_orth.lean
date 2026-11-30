-- Prove2me | solution 1 for GlobalTheory.Doubling.finrank_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:30.808342+00:00
-- url     : https://prove2.me/submissions/6d2a4760-6072-4ea4-8d17-042341a197b6

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
import Theorems.hex_2b.hex_aa.Thm_GlobalTheory_Doubling_mem_conjSub
import Theorems.hex_99.hex_de.Thm_GlobalTheory_Doubling_finrank_conjSub
import Theorems.hex_5f.hex_b0.Thm_GlobalTheory_Doubling_mem_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (J : Matrix (Fin r) (Fin r) E)
    (hJ : J.det ≠ 0) (S : Submodule E (Fin r → E)) :
    Module.finrank E
      (⨅ x ∈ S, LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)) :
        Submodule E (Fin r → E)) + Module.finrank E S = r := by
  classical
  set T := conjSub c S
  have hTS : Module.finrank E T = Module.finrank E S := finrank_conjSub c hc S
  have hunit : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).2 (isUnit_iff_ne_zero.2 hJ)
  set Ψ : (Fin r → E) →ₗ[E] Module.Dual E (Fin r → E) :=
    (dotProductEquiv E (Fin r)).toLinearMap ∘ₗ J.vecMulLinear
  have hΨ : Function.Injective Ψ :=
    (dotProductEquiv E (Fin r)).injective.comp (Matrix.vecMul_injective_iff_isUnit.2 hunit)
  have hΨv : ∀ w v, Ψ w v = w ⬝ᵥ J.mulVec v := fun w v => by
    simp [Ψ, Matrix.dotProduct_mulVec]
  have hO : (⨅ x ∈ S, LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)) :
      Submodule E (Fin r → E)) = (T.map Ψ).dualCoannihilator := by
    ext v
    rw [mem_orth, Submodule.mem_dualCoannihilator]
    constructor
    · rintro h φ ⟨w, hw, rfl⟩
      rw [hΨv]
      have hw' := (mem_conjSub c S w).1 hw
      have := h _ hw'
      simpa only [hc] using this
    · intro h x hx
      have hx' : (fun i => c (x i)) ∈ T := by
        rw [mem_conjSub]; simpa only [hc] using hx
      have := h _ ⟨_, hx', rfl⟩
      rwa [hΨv] at this
  have hW : Module.finrank E (T.map Ψ) = Module.finrank E T :=
    (Submodule.equivMapOfInjective Ψ hΨ T).finrank_eq.symm
  have key := Subspace.finrank_add_finrank_dualCoannihilator_eq (T.map Ψ)
  rw [Module.finrank_fin_fun, hW, hTS] at key
  rw [hO]
  omega
end GlobalTheory.Doubling
