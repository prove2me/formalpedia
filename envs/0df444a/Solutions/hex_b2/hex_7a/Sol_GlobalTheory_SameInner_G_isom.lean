-- Prove2me | solution 1 for GlobalTheory.SameInner.G_isom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:33:17.20049+00:00
-- url     : https://prove2.me/submissions/980e9fc4-66b1-4b9f-ae1c-a1bb07b7aee9

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_SameInner_G_apply
import Theorems.hex_be.hex_67.Thm_GlobalTheory_SameInner_decomp
import Theorems.hex_5c.hex_42.Thm_GlobalTheory_SameInner_expand
import Theorems.hex_20.hex_3a.Thm_GlobalTheory_SameInner_perp_e
import Theorems.hex_e0.hex_31.Thm_GlobalTheory_SameInner_perp_f
import Theorems.hex_2f.hex_a7.Thm_GlobalTheory_SameInner_pr_sig_isom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f fa fb : Fin r → S.V}
variable (σ : S.V ≃ₗ[E] S.V) (hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y)
  (hσX : ∀ x ∈ Submodule.span E (Set.range e), σ x ∈ Submodule.span E (Set.range e))
  (hσX' : ∀ x ∈ Submodule.span E (Set.range e), σ.symm x ∈ Submodule.span E (Set.range e))
include hσ hσX'
theorem solution (ha : DualFr e fa) (hb : DualFr e fb) (v v' : S.V) :
    S.hT (G e fa fb σ v) (G e fa fb σ v') = S.hT v v' := by
  have h1 := expand ha (fun a => S.hT (fa a) v) (fun a => S.hT (e a) v) (fun a => S.hT (fa a) v')
    (fun a => S.hT (e a) v') (pr e fa v) (pr e fa v') (fun a => perp_e ha a v) (fun a => perp_f ha a v)
    (fun a => perp_e ha a v') (fun a => perp_f ha a v')
  have h2 := expand hb (fun a => S.hT (fa a) v) (fun a => S.hT (e a) v) (fun a => S.hT (fa a) v')
    (fun a => S.hT (e a) v') (pr e fb (σ (pr e fa v))) (pr e fb (σ (pr e fa v')))
    (fun a => perp_e hb a _) (fun a => perp_f hb a _) (fun a => perp_e hb a _) (fun a => perp_f hb a _)
  beta_reduce at h1 h2
  rw [← decomp e fa v, ← decomp e fa v'] at h1
  rw [G_apply, G_apply]
  simp only [LinearEquiv.coe_coe]
  rw [h2, h1, pr_sig_isom σ hσ hσX' hb (fun a => perp_e ha a v) (fun a => perp_e ha a v')]
