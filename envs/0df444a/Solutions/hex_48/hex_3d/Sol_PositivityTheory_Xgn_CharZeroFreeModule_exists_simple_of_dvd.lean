-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.exists_simple_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:34:22.059+00:00
-- url     : https://prove2.me/submissions/d95cd420-5989-4111-9d43-c1a0ffd5436d

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_0d.hex_af.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_monic
import Theorems.hex_d1.hex_08.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_natDegree
import Theorems.hex_30.hex_b6.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_equiv
import Theorems.hex_6d.hex_6b.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_prod
import Theorems.hex_89.hex_d4.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_simple
import Theorems.hex_21.hex_d1.Thm_PositivityTheory_Xgn_CharZeroFreeModule_exists_split
import Theorems.hex_fd.hex_8a.Thm_PositivityTheory_Xgn_CharZeroFreeModule_finrank_lt_of_split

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
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {k : Type} [Field k] (p : k[X]) (hp : Irreducible p) (hm : p.Monic)
    (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M] [IsSemisimpleModule k[X] M],
    Module.finrank k M = n → p ∣ chi k M →
    ∃ T : Submodule k[X] M, IsSimpleModule k[X] T ∧ chi k T = p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ _ hn hd
  rcases subsingleton_or_nontrivial M with hM | hM
  · exfalso
    have h1 : chi k M = 1 := by
      rw [← chi_monic.natDegree_eq_zero, chi_natDegree]
      exact Module.finrank_zero_of_subsingleton
    rw [h1] at hd
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule k[X] M
  obtain ⟨T, ⟨e⟩⟩ := exists_split S
  rw [chi_equiv e, chi_prod] at hd
  rcases hp.prime.dvd_or_dvd hd with h | h
  · exact ⟨S, hS, (eq_of_monic_of_associated hm chi_monic
      (hp.associated_of_dvd chi_simple.1 h)).symm⟩
  · obtain ⟨U, hU, hc⟩ := ih _ (hn ▸ finrank_lt_of_split e) T rfl h
    have e' := U.equivMapOfInjective T.subtype T.injective_subtype
    exact ⟨U.map T.subtype, IsSimpleModule.congr e'.symm, (chi_equiv e').symm.trans hc⟩
end PositivityTheory.Xgn.CharZeroFreeModule
