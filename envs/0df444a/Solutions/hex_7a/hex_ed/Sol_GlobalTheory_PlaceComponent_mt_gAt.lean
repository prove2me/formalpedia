-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.mt_gAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:19.572279+00:00
-- url     : https://prove2.me/submissions/622c9ba4-af0c-41bd-94f8-185842a34144

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_d5.hex_bc.Thm_GlobalTheory_PlaceComponent_mat_ext_ext_map
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceComponent
variable {D : D7}
namespace GlobalTheory.PlaceComponent
theorem _root_.solution (V : HSp D) (p : Place D) (g : GA D V) :
    Formalism.L2.Theta.mt V (gAt V p g) =
      idem D p • Formalism.L2.Theta.mt V g + (1 - idem D p) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) := by
  classical
  cases p with
  | inl v =>
    refine mat_ext_ext_map (R'' := AF D.host.F) D.sp.cm.sig V.gram (GlobalTheory.AdelicU.evFin D.host.F v)
      (GlobalTheory.AdelicU.singleFin v) (GlobalTheory.AdelicU.singleFin_mul v)
      (LinearMap.inr D.host.F (Ainf D.host.F) (Af D.host.F)) (fun _ _ => Prod.ext (mul_zero _).symm rfl) (fun a => ?_) g
    refine Prod.ext (zero_mul _).symm (GlobalTheory.AdelicU.af_ext fun u => ?_)
    change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV _ u (GlobalTheory.AdelicU.singleFin v _) =
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV _ u (GlobalTheory.AdelicU.singleFin v 1 * a.2)
    rw [map_mul]
    by_cases e : u = v
    · subst e
      rw [GlobalTheory.AdelicU.evalV_singleFin_self, GlobalTheory.AdelicU.evalV_singleFin_self, one_mul]
      rfl
    · rw [GlobalTheory.AdelicU.evalV_singleFin_ne e, GlobalTheory.AdelicU.evalV_singleFin_ne e, zero_mul]
  | inr τ =>
    refine mat_ext_ext_map (R'' := AF D.host.F) D.sp.cm.sig V.gram (GlobalTheory.AdelicU.evInf D.host.F (plTau D τ))
      (GlobalTheory.AutFunCompare.sgW (plTau D τ)) (GlobalTheory.AutFunCompare.sgW_mul _)
      (LinearMap.inl D.host.F (Ainf D.host.F) (Af D.host.F)) (fun _ _ => Prod.ext rfl (mul_zero _).symm) (fun a => ?_) g
    refine Prod.ext (funext fun u => ?_) (zero_mul _).symm
    change (Pi.single (M := fun w : InfinitePlace D.host.F => w.Completion) (plTau D τ) (a.1 (plTau D τ))) u =
      (Pi.single (M := fun w : InfinitePlace D.host.F => w.Completion) (plTau D τ) 1) u * a.1 u
    by_cases e : u = plTau D τ
    · subst e
      rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, zero_mul]
end GlobalTheory.PlaceComponent
