-- Prove2me | solution 1 for GlobalTheory.NL.EvdR.dvd_part_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:44.343366+00:00
-- url     : https://prove2.me/submissions/6211c8b7-9c48-40a1-a51b-c79a01add4b1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.EvdR
variable {L A : Type*} [Field L] [CommRing A] (c : L →+* A) (t : A)
namespace GlobalTheory.NL.EvdR
theorem _root_.solution (M : ℕ) (f : PowerSeries L) (q : Polynomial L)
    (h : ∀ k < M, PowerSeries.coeff k f = q.coeff k) :
    t ^ M ∣ part c t M f - Polynomial.eval₂RingHom c t q := by
  have h1 : Polynomial.X ^ M ∣ PowerSeries.trunc M f - q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hk, h k hk, sub_self]
  have h2 := map_dvd (Polynomial.eval₂RingHom c t) h1
  rw [map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h2
  exact h2
end GlobalTheory.NL.EvdR
