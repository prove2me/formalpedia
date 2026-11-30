-- Prove2me | solution 1 for Nikodym.Scaffold.decoding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:49:38.763547+00:00
-- url     : https://prove2.me/submissions/2a8ba3c4-1906-42e6-ad46-4e20cae3795c

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_6a.hex_d1.Thm_Nikodym_Scaffold_emb_sub
import Theorems.hex_9f.hex_b8.Thm_Nikodym_Scaffold_norm_emb_intCast_mul
import Theorems.hex_75.hex_ff.Thm_Nikodym_Scaffold_norm_emb_sq
import Theorems.hex_c5.hex_f6.Thm_Nikodym_Scaffold_trace_add
import Theorems.hex_71.hex_58.Thm_Nikodym_Scaffold_trace_intCast_mul
import Theorems.hex_43.hex_8a.Thm_Nikodym_Scaffold_trace_sub


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι] {σ : ι → R →+* ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : ℤ) (u u' w w' : R)
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0) :
    |Q| * ‖emb σ (w' - w)‖ ≤ ‖emb σ u‖ + ‖emb σ u'‖ := by
  set v : R := u' + (Q : R) * (w' - w) with hv
  -- `trace (v ^ 2) = trace (u ^ 2)`
  have hring : v ^ 2 = u ^ 2 + ((u' + (Q : R) * w') ^ 2 - (u + (Q : R) * w) ^ 2)
      - ((2 * Q : ℤ) : R) * (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) := by
    rw [hv]; push_cast; ring
  have htr : trace σ (v ^ 2) = trace σ (u ^ 2) := by
    rw [hring, trace_sub, trace_add, trace_sub, trace_intCast_mul, hx, hw]
    ring
  -- hence `‖emb v‖ = ‖emb u‖`
  have hnorm : ‖emb σ v‖ = ‖emb σ u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_emb_sq, norm_emb_sq, htr]
  -- and `Q (w' - w) = v - u'`
  have hQ : (Q : R) * (w' - w) = v - u' := by rw [hv]; ring
  calc |Q| * ‖emb σ (w' - w)‖ = ‖emb σ ((Q : R) * (w' - w))‖ := (norm_emb_intCast_mul Q _).symm
    _ = ‖emb σ v - emb σ u'‖ := by rw [hQ, emb_sub]
    _ ≤ ‖emb σ v‖ + ‖emb σ u'‖ := norm_sub_le _ _
    _ = ‖emb σ u‖ + ‖emb σ u'‖ := by rw [hnorm]
end Nikodym.Scaffold
