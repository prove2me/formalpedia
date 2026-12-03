-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.fin_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:46:01.252459+00:00
-- url     : https://prove2.me/submissions/1a2b4ea7-2ddb-46e2-9265-a800e6c27857

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_ba.hex_d4.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_add
import Theorems.hex_16.hex_07.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution {LL V : Type} [Field LL] [AddCommGroup V] [Module LL V] [FiniteDimensional LL V] {I : Type} {k : ℕ}
    (Ψ : I → V →ₗ[LL] (Fin k → LL)) (h : ∀ v, (∀ i, Ψ i v = 0) → v = 0) :
    ∃ (m : ℕ) (xs : Fin m → I), ∀ v, (∀ a, Ψ (xs a) v = 0) → v = 0 := by
  let f : I × Fin k → Module.Dual LL V := fun p => (LinearMap.proj p.2) ∘ₗ Ψ p.1
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent LL (Set.range f)
  have hfin : b.Finite := hli.setFinite
  have hpre : ∀ φ : b, ∃ p, f p = φ := fun φ => hbs φ.2
  haveI : Fintype b := hfin.fintype
  let eb := Fintype.equivFin b
  refine ⟨Fintype.card b, fun a => (Classical.choose (hpre (eb.symm a))).1, fun v hv => h v fun i => ?_⟩
  have hb : ∀ φ ∈ b, φ v = 0 := by
    intro φ hφ
    have hc := Classical.choose_spec (hpre (eb.symm (eb ⟨φ, hφ⟩)))
    have hψ : ((eb.symm (eb ⟨φ, hφ⟩) : b) : Module.Dual LL V) = φ := by rw [Equiv.symm_apply_apply]
    rw [← hψ, ← hc]
    show (Ψ _ v) _ = 0
    rw [hv (eb ⟨φ, hφ⟩)]
    rfl
  have hall : ∀ φ ∈ Submodule.span LL b, φ v = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx => exact hb x hx
    | zero => rfl
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  funext c
  exact hall (f (i, c)) (hspan ▸ Submodule.subset_span ⟨(i, c), rfl⟩)
end Formalism.MainNotions.N.KLift
