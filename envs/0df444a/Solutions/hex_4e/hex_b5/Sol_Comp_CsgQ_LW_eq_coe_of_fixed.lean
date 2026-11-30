-- Prove2me | solution 1 for Comp.CsgQ.LW_eq_coe_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T23:34:52.70096+00:00
-- url     : https://prove2.me/submissions/39551990-e875-44a1-9d58-44fdd0641d59

import Definitions.hex_0d.hex_99.Def_Comp_QualitativeFinset
import Definitions.hex_1c.hex_8c.Def_Comp_Reach
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_88.hex_41.Def_Comp_QualitativeLimitFinset
import Theorems.hex_11.hex_53.Thm_Comp_CsgQ_coe_lStepF
import Theorems.hex_9d.hex_42.Thm_Comp_CsgQ_coe_iter_le_LW
import Theorems.hex_f1.hex_43.Thm_OrderHom_eq_lfp_of_fixed_of_le


set_option autoImplicit true
open Comp
open Csg
open Comp.CsgQ
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq S] [DecidableEq A1] [DecidableEq A2]
namespace Comp.CsgQ
theorem _root_.solution (G : CsgQ S A1 A2) (h : G.WellFormed) (x y : Finset S) (s : S)
    (c : Finset A1) (n : ℕ) (hiter : (G.lStepF x y s)^[n] ∅ = c)
    (hfix : G.lStepF x y s c = c) :
    (G.toCSG h).LW ↑x ↑y s = ↑c := by
  have hLW : (G.toCSG h).LW (↑x : Set S) ↑y s = ((G.toCSG h).LStep ↑x ↑y s).lfp := rfl
  have hfixS : (G.toCSG h).LStep (↑x : Set S) ↑y s ↑c = (↑c : Set A1) := by
    rw [← coe_lStepF, hfix]
  have hle := coe_iter_le_LW G h x y s n
  rw [hiter] at hle
  rw [hLW] at hle
  rw [hLW]
  exact (OrderHom.eq_lfp_of_fixed_of_le _ hfixS hle).symm
end Comp.CsgQ
