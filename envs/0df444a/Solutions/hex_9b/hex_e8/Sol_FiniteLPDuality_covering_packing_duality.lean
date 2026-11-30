-- Prove2me | solution 1 for FiniteLPDuality.covering_packing_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:54.129387+00:00
-- url     : https://prove2.me/submissions/1ce15830-2bc3-4a4f-8870-6149e7833351

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_d4.hex_79.Thm_ErdosPaperI_FiniteLP_covering_packing_duality


set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality
namespace FiniteLPDuality
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (r : ι → ℝ) (hA : ∀ e t, 0 ≤ A e t) (hr : ∀ e, 0 ≤ r e)
    (hcol : ∀ t, ∃ e, 0 < A e t) :
    ∃ w : κ → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ e, (∑ t, A e t * w t) ≤ r e) ∧
      (∑ t, w t) = sInf {v : ℝ | ∃ x : ι → ℝ, (∀ e, 0 ≤ x e) ∧
        (∀ t, 1 ≤ ∑ e, A e t * x e) ∧ v = ∑ e, r e * x e} :=
  FiniteLP.covering_packing_duality A r hA hr hcol
end FiniteLPDuality
