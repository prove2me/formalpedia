-- Prove2me | solution 1 for GlobalTheory.CrysInertDescent.commute_aeval_mulVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:48:06.835434+00:00
-- url     : https://prove2.me/submissions/e5a1bd30-6069-42b0-8c71-5da1953dd6d1

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_f4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixesMaximalUnramifiedExtensionQlStatement
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodsExtensionSpanStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaMulGaloisCompositumStatement
import Definitions.hex_e5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpanStatement
import Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallinePeriodsLeSpanStatement
import Definitions.hex_ac.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
import Theorems.hex_37.hex_ee.Thm_GlobalTheory_CrysInertDescent_actVB_mulVB_inert
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrysInertDescent
theorem _root_.solution (P : LocPrime l) {LL : FinExt l} (T : QLat LL) (K : FinExt l) (i : Gl l)
    (hi : i ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l)) (c : ↥(K0 K)) (p : Polynomial ↥LL.1) :
    Commute (mulVB (K₀ := ↥(K0 K)) (B := P.R.B) (V := T.V) (LL := ↥LL.1) c)
      (Polynomial.aeval (actVB (P.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ i : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] P.R.B)) p) := by
  have h0 : Commute (mulVB (K₀ := ↥(K0 K)) (B := P.R.B) (V := T.V) (LL := ↥LL.1) c)
      (actVB (P.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ i) :=
    LinearMap.ext fun y => (actVB_mulVB_inert P T K i hi c y).symm
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.aeval_add]; exact hp.add_right hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right a _).mul_right (h0.pow_right n)
end GlobalTheory.CrysInertDescent
