-- Prove2me | solution 2 for GlobalTheory.StdAtPrimeLat.val_smul_mulVec_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:57:13.794991+00:00
-- url     : https://prove2.me/submissions/0aedf8a3-eefe-45e8-b1c4-2af5c5e7e6dc

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_3d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGood
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_8b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedEntriesIntegral
import Theorems.hex_7d.hex_5a.Thm_GlobalTheory_StdAtPrimeLat_val_intMul_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.StdAtPrime
open GlobalTheory GlobalTheory.StdAtPrimeLat
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.StdAtPrimeLat
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)) (m : ℕ)
    (hM : ∀ i j (Q : HeightOneSpectrum (𝓞 E)), Valued.v ((((m : FiniteAdeleRing (𝓞 E) E) * M i j)) Q) ≤ 1)
    (y : Fin n → FiniteAdeleRing (𝓞 E) E) (hy : ∀ j (Q : HeightOneSpectrum (𝓞 E)), Valued.v (y j Q) ≤ 1)
    (c : 𝓞 E) (i : Fin n) (Q : HeightOneSpectrum (𝓞 E)) :
    Valued.v ((((algebraMap E (FiniteAdeleRing (𝓞 E) E) (c : E)) * (m : FiniteAdeleRing (𝓞 E) E)) •
      (M *ᵥ y)) i Q) ≤ 1 := by
  let ev : FiniteAdeleRing (𝓞 E) E →+* Q.adicCompletion E := RestrictedProduct.evalRingHom _ Q
  have hev : ∀ x : FiniteAdeleRing (𝓞 E) E, x Q = ev x := fun _ => rfl
  have e : (((algebraMap E (FiniteAdeleRing (𝓞 E) E) (c : E)) * (m : FiniteAdeleRing (𝓞 E) E)) • (M *ᵥ y)) i =
      ∑ j, algebraMap E (FiniteAdeleRing (𝓞 E) E) (c : E) * (((m : FiniteAdeleRing (𝓞 E) E) * M i j) * y j) := by
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, hev, map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [← hev]
  refine val_intMul_le_one c _ Q ?_
  rw [hev, map_mul, Valuation.map_mul, ← hev, ← hev]
  exact mul_le_one' (hM i j Q) (hy j Q)
end GlobalTheory.StdAtPrimeLat
