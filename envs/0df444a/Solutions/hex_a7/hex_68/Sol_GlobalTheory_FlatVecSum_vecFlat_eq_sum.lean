-- Prove2me | solution 1 for GlobalTheory.FlatVecSum.vecFlat_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:53:49.226371+00:00
-- url     : https://prove2.me/submissions/fa68ec06-d21c-4211-9d76-741358b5608d

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompTensorHalf
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_FlatVecSum_finite_H
import Theorems.hex_26.hex_3a.Thm_GlobalTheory_FlatVecSum_vecFlat_eq_sum_princ
import Theorems.hex_3e.hex_9f.Thm_GlobalTheory_FlatVecSum_eq_vecFlat_princ
import Theorems.hex_fd.hex_2c.Thm_GlobalTheory_FlatVecSum_levelLift_isLift_principalLevelDatum_realisation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_ac.hex_1f.Thm_GlobalTheory_TypeSupportLift_exists_lift_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (Vc Wc RealDat Face)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatVecSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType GlobalTheory.ExportType GlobalTheory.ConjTwist
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FlatVecSum
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F →
    ∀ (i : Fin D.R.m) (B : Base (Vc D i) (Wc D i)), B.Good → BaseOf R i B →
    Finite B.G.P.H ∧
    (∃ k : B.G.P.H → GA D (Wc D i), ∀ p, Lev.IsLevelLift (Wc D i) B.F.βT B.G.levT p.1 (k p) ∧ SuppAt (idem B.G.Pg) (Wc D i) (k p)) ∧
    ∀ [Fintype B.G.P.H] (k : B.G.P.H → GA D (Wc D i)), (∀ p, Lev.IsLevelLift (Wc D i) B.F.βT B.G.levT p.1 (k p)) →
      (∀ p, ∃ g0, Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) g0 (k p)) ∧
      ∀ (ψ : Twist D Circle) (t : T0) (f : WO (Vc D i) (Wc D i) → ℂ), ψ.Good → B.admitted ψ.Q → IsTupOf R B ψ t → IsFlatVec R i t f →
        B.vecFlat ψ = ∑ p : B.G.P.H, (((B.G.P.chi p)⁻¹ : ℂˣ) : ℂ) • R.ωP i t (1, k p) f := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F hC i B hB h
  refine ⟨finite_H _, ?_, fun k hk => ⟨fun p => ⟨_, levelLift_isLift_principalLevelDatum_realisation h (hk p)⟩, fun ψ t f hψ hQ ht hf => ?_⟩⟩
  · choose k hk using fun p : B.G.P.H => GlobalTheory.TypeSupportLift.exists_lift_supp B hB p.1
    exact ⟨k, hk⟩
  · rw [eq_vecFlat_princ h ht hC.lev hB hψ hQ hf]
    exact vecFlat_eq_sum_princ hB (D.sp.V_sig _) hψ hQ (h.isWeil hC.thP.ωP ht) k fun p => lifts_of_isLiftG0 (hk p)
end GlobalTheory.FlatVecSum
