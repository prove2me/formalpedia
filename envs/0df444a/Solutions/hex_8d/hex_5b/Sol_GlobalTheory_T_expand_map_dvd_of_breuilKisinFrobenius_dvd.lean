-- Prove2me | solution 1 for GlobalTheory.T.expand_map_dvd_of_breuilKisinFrobenius_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:27.493468+00:00
-- url     : https://prove2.me/submissions/2b7269bc-7e8b-4299-b9b1-69912da0bf66

import Mathlib
import Definitions.hex_60.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpandMapDvdOfBreuilKisinFrobeniusDvd
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_71.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpandMapDvdOfBreuilKisinFrobeniusDvdStatement
import Theorems.hex_68.hex_e3.Thm_GlobalTheory_expand_map_dvd_of_frobS_dvd
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (P Q : Polynomial (Wq l a)), P.Monic →
    (∀ i < P.natDegree, (l : Wq l a) ∣ P.coeff i) → frobS l a (P : (Wq l a)⟦X⟧) ∣ (Q : (Wq l a)⟦X⟧) →
    Polynomial.expand (Wq l a) l (P.map (sigma l a : Wq l a →+* Wq l a)) ∣ Q := by
  first | exact @GlobalTheory.expand_map_dvd_of_frobS_dvd | exact GlobalTheory.expand_map_dvd_of_frobS_dvd | (intros; apply GlobalTheory.expand_map_dvd_of_frobS_dvd <;> assumption)
end _root_.GlobalTheory.T
