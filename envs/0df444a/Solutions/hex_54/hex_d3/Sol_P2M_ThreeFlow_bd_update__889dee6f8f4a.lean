-- Prove2me | solution 1 for P2M_ThreeFlow_bd_update__889dee6f8f4a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:14:39.646212+00:00
-- url     : https://prove2.me/submissions/afe87afe-5f02-4a56-a78c-1aed889fbb29

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul
public import Theorems.hex_d2.hex_85.Thm_ThreeFlow_bd_update


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (e : E) (x : ZMod 3) (v : V) :
    M.bd (Function.update g e x) v = M.bd g v + kappa M (fun _ => 1) v e * (x - g e) := by
  have h := bd_update M g e x v
  rw [kappa_eq_mul M g, kappa_eq_mul M (Function.update g e x), Function.update_self] at h
  linear_combination h
end ThreeFlow
