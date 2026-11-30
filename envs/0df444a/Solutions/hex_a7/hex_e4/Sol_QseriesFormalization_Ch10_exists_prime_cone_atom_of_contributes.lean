-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_prime_cone_atom_of_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:03.582336+00:00
-- url     : https://prove2.me/submissions/a7b0f4ae-46c8-47c5-84be-5b1b054ec5fd

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_54.hex_08.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_norm_eq_neg_prime
import Theorems.hex_38.hex_ab.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_sameWindowSign
import Theorems.hex_a6.hex_6d.Thm_QseriesFormalization_Ch10_contributes_iff_oriented_mem_L
import Theorems.hex_12.hex_74.Thm_QseriesFormalization_Ch10_inCones_of_sameWindowSign_beta
import Theorems.hex_f6.hex_0a.Thm_QseriesFormalization_Ch10_exists_beta_of_mem_L
import Theorems.hex_09.hex_de.Thm_QseriesFormalization_Ch10_norm_beta


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c)
    (hcontrib : Contributes x c.toSectorCert) :
    ∃ k r : Int,
      beta k r = o.oriented ∧ InCones k r ∧
        E k r = ((p - 1) / 10 : Nat) := by
  have hL := (contributes_iff_oriented_mem_L hp hp10 hnorm o).mp hcontrib
  rcases exists_beta_of_mem_L o.oriented hL with ⟨k, r, hbeta⟩
  have hcones : InCones k r := by
    apply inCones_of_sameWindowSign_beta
    rw [hbeta]
    exact o.sameWindowSign
  have horient_norm := o.norm_eq_neg_prime hnorm
  have hlevel := norm_beta k r
  rw [hbeta, horient_norm] at hlevel
  refine ⟨k, r, hbeta, hcones, ?_⟩
  have hp_sub : p - 1 + 1 = p := by omega
  have hp_div : 10 * ((p - 1) / 10) = p - 1 := by omega
  exact_mod_cast (show E k r = ((p - 1) / 10 : Nat) by omega)
end QseriesFormalization.Ch10
