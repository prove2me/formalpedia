-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.equiv_of_chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:30.414885+00:00
-- url     : https://prove2.me/submissions/6e6a18d6-cebb-4529-a20c-d99f69129677

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
import Theorems.hex_0d.hex_af.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_monic
import Theorems.hex_d1.hex_08.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_natDegree
import Theorems.hex_30.hex_b6.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_equiv
import Theorems.hex_6d.hex_6b.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_prod
import Theorems.hex_89.hex_d4.Thm_PositivityTheory_Xgn_CharZeroFreeModule_chi_simple
import Theorems.hex_21.hex_d1.Thm_PositivityTheory_Xgn_CharZeroFreeModule_exists_split
import Theorems.hex_fd.hex_8a.Thm_PositivityTheory_Xgn_CharZeroFreeModule_finrank_lt_of_split
import Theorems.hex_48.hex_3d.Thm_PositivityTheory_Xgn_CharZeroFreeModule_exists_simple_of_dvd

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
theorem _root_.solution {k : Type} [Field k]
    (n : ℕ) : ∀ (M N : Type) [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M] [IsSemisimpleModule k[X] M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N] [IsSemisimpleModule k[X] N],
    Module.finrank k M = n → chi k M = chi k N → Nonempty (M ≃ₗ[k[X]] N) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ hn hc
  rcases subsingleton_or_nontrivial M with hM | hM
  · have h : Module.finrank k N = 0 := by
      rw [← chi_natDegree, ← hc, chi_natDegree]
      exact Module.finrank_zero_of_subsingleton
    haveI : Subsingleton N := Module.finrank_zero_iff.mp h
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule k[X] M
  obtain ⟨T, ⟨e⟩⟩ := exists_split S
  have h1 : chi k M = chi k S * chi k T := by rw [chi_equiv e, chi_prod]
  obtain ⟨S', hS', hc'⟩ := exists_simple_of_dvd (chi k S) chi_simple.1 chi_monic _ N rfl
    ⟨_, hc.symm.trans h1⟩
  obtain ⟨T', ⟨e'⟩⟩ := exists_split S'
  have h2 : chi k N = chi k S' * chi k T' := by rw [chi_equiv e', chi_prod]
  have h3 : chi k T = chi k T' := by
    rw [h1, h2, hc'] at hc
    exact mul_left_cancel₀ chi_monic.ne_zero hc
  obtain ⟨f⟩ := ih _ (hn ▸ finrank_lt_of_split e) T T' rfl h3
  obtain ⟨g⟩ := (chi_simple (k := k) (M := S)).2
  obtain ⟨g'⟩ := (chi_simple (k := k) (M := S')).2
  rw [hc'] at g'
  exact ⟨e.trans (((g.trans g'.symm).prodCongr f).trans e'.symm)⟩
end PositivityTheory.Xgn.CharZeroFreeModule
