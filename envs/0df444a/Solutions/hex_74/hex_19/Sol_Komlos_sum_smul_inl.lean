-- Prove2me | solution 1 for Komlos.sum_smul_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:36.883552+00:00
-- url     : https://prove2.me/submissions/e6d14be3-6272-4f8e-8e48-ecdd38294949

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (v : ι → E) : ∑ i ∈ s, ε i • ((v i, 0) : E × ℝ) = (∑ i ∈ s, ε i • v i, 0) := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> simp
end Komlos
