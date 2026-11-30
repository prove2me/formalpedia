-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qi2b.fin_quot_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:33:27.729436+00:00
-- url     : https://prove2.me/submissions/1c01bf65-3ac2-414e-b496-cfdbd66b30f6

import Mathlib
import Definitions.hex_d8.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinQuotAnn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qi2b
theorem _root_.solution :
    ∀ {Λ R M : Type} [inst : CommRing Λ] [IsNoetherianRing Λ]
    [inst_2 : CommRing R] [inst_3 : Algebra Λ R] [inst_4 : AddCommGroup M] [inst_5 : _root_.Module R M]
    [inst_6 : _root_.Module Λ M] [IsScalarTower Λ R M] [Module.Finite Λ M],
    Module.Finite Λ (R ⧸ Module.annihilator R M) := by
  intro Λ R M _ _ _ _ _ _ _ _ _
  let f : R →ₐ[Λ] Module.End Λ M := Algebra.lsmul Λ Λ M
  have hf : ∀ r : R, r ∈ Module.annihilator R M ↔ f r = 0 := by
    intro r
    rw [Module.mem_annihilator, LinearMap.ext_iff]
    rfl
  let g : (R ⧸ Module.annihilator R M) →ₐ[Λ] Module.End Λ M :=
    Ideal.Quotient.liftₐ _ f (fun r hr => (hf r).1 hr)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hf r).2 hx)
  haveI : IsNoetherian Λ (Module.End Λ M) := inferInstance
  exact Module.Finite.of_injective g.toLinearMap hg
end UpperTheory.Reformulated.B.Qi2b
