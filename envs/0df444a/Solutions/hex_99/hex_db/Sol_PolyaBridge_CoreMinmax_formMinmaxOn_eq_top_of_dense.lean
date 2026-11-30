-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.formMinmaxOn_eq_top_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:01.348252+00:00
-- url     : https://prove2.me/submissions/5c6efea2-6355-4051-8413-e1ce545537ec

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_bb.hex_1a.Thm_PolyaBridge_CoreMinmax_core_formMinmax_le_trialSup

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V)) {j : ℕ} (hj : 0 < j) :
    formMinmaxOn B J S j = formMinmaxOn B J ⊤ j := by
  apply le_antisymm
  · unfold formMinmaxOn
    refine le_iInf fun W => le_iInf fun _ => le_iInf fun hWdim => ?_
    exact core_formMinmax_le_trialSup B J hJ S hS hj W hWdim
  · unfold formMinmaxOn
    refine le_iInf fun W => le_iInf fun _ => le_iInf fun hWdim => ?_
    exact iInf_le_of_le W
      (iInf_le_of_le (le_top : W ≤ ⊤) (iInf_le_of_le hWdim le_rfl))
end PolyaBridge.CoreMinmax
