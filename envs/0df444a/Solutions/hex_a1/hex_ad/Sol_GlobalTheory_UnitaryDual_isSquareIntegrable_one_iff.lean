-- Prove2me | solution 1 for GlobalTheory.UnitaryDual.isSquareIntegrable_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:47.82024+00:00
-- url     : https://prove2.me/submissions/64f2b2af-940c-4e93-8b44-f4a16c192464

import Mathlib
import Definitions.hex_82.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSquareIntegrable_ca479af861b9c59c
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_6e.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsSquareIntegrableOfTrivial_41026cddd03fe9ef
import Theorems.hex_e9.hex_d6.Thm_GlobalTheory_UnitaryDual_subsingleton_quot_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory GlobalTheory.UnitaryDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.UnitaryDual
theorem _root_.solution (c : IrrCl (GL (Fin 1) k)) :
    IsSquareIntegrable (⟨1, c⟩ : IrrGL k) ↔ IsUnitarisable (IrrGL.rep ⟨1, c⟩) := by
  refine ⟨fun h => h.2.1, fun h => ⟨one_pos, h, ?_⟩⟩
  letI : MeasurableSpace (GL (Fin 1) k ⧸ Subgroup.center (GL (Fin 1) k)) := borel _
  haveI : BorelSpace (GL (Fin 1) k ⧸ Subgroup.center (GL (Fin 1) k)) := ⟨rfl⟩
  haveI := subsingleton_quot_one (k := k)
  refine ⟨Measure.haar, inferInstance, fun v ℓ _ => ?_⟩
  show ∫⁻ q : GL (Fin 1) k ⧸ Subgroup.center (GL (Fin 1) k), ‖ℓ (c.rep.ρ q.out v)‖ₑ ^ 2 ∂Measure.haar < ⊤
  have e : (fun q : GL (Fin 1) k ⧸ Subgroup.center (GL (Fin 1) k) => ‖ℓ (c.rep.ρ q.out v)‖ₑ ^ 2) =
      fun _ => ‖ℓ (c.rep.ρ (1 : GL (Fin 1) k ⧸ Subgroup.center (GL (Fin 1) k)).out v)‖ₑ ^ 2 :=
    funext fun q => by rw [Subsingleton.elim q 1]
  rw [e, lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) isCompact_univ.measure_lt_top
end GlobalTheory.UnitaryDual
