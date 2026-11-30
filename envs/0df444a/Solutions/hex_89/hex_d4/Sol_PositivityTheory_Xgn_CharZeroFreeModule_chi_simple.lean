-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:39.767624+00:00
-- url     : https://prove2.me/submissions/c348dbd7-dc5e-4bee-be58-e93381605cb5

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_0d.hex_af.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_monic
import Theorems.hex_d1.hex_08.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_natDegree
import Theorems.hex_dc.hex_e1.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution [IsSimpleModule k[X] M] :
    Irreducible (chi k M) ∧ Nonempty (M ≃ₗ[k[X]] k[X] ⧸ Ideal.span {chi k M}) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule k[X] M›
  obtain ⟨q, rfl⟩ : ∃ q, I = Ideal.span {q} := ⟨_, (Ideal.span_singleton_generator I).symm⟩
  have hd : q ∣ chi k M := by
    have h := congrArg e (chi_smul (k := k) (e.symm 1))
    rw [map_smul, e.apply_symm_apply, map_zero, Algebra.smul_def, mul_one] at h
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h0 : chi k M ≠ 0 := chi_monic.ne_zero
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact h0 (zero_dvd_iff.mp hd)
  have hdeg : (chi k M).natDegree = q.natDegree := by
    rw [chi_natDegree, (e.restrictScalars k).finrank_eq, finrank_quotient_span_eq_natDegree]
  have ha : Associated q (chi k M) :=
    associated_of_dvd_of_natDegree_le hd h0 hdeg.le
  have hp : Prime q := (Ideal.span_singleton_prime hq0).mp hI.isPrime
  refine ⟨ha.irreducible hp.irreducible, ⟨e.trans (Submodule.quotEquivOfEq _ _ ?_)⟩⟩
  exact Ideal.span_singleton_eq_span_singleton.mpr ha
end PositivityTheory.Xgn.CharZeroFreeModule
