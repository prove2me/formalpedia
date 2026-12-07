-- Prove2me | solution 1 for GlobalTheory.CrysInertDescent.mem_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:35.780662+00:00
-- url     : https://prove2.me/submissions/256fc60b-bf81-4ae4-92e4-32f2a228be4e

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
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_CrysInertDescent_sig_res
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_77.hex_dc.Thm_P2M_GlobalTheory_RegularRing_mem_DcrisK__8171cc138bb1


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
theorem _root_.solution (P : LocPrime l) {LL : FinExt l} (T : QLat LL) (K : FinExt l) (w : P.R.B ⊗[ℚ_[l]] T.V) :
    w ∈ DcrisK₀ (P.PD K) (T.ρ.comp (inclG K)) ↔ ∀ k : ↥(GK K), sigQ P T (inclG K k) w = w := by
  rw [mem_DcrisK₀]
  exact forall_congr' fun k => by rw [sig_res]
end GlobalTheory.CrysInertDescent
