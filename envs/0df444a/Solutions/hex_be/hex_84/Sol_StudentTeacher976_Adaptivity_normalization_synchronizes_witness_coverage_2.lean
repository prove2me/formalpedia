-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.normalization_synchronizes_witness_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:09:59.5322+00:00
-- url     : https://prove2.me/submissions/89c7d9b5-04ef-4199-83b7-5e105160bacb

import Theorems.hex_34.hex_d4.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_values

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y : List Word) (hY : Y∈normalize W f X t H) :
    ValidWitness W (X.getD j []) (Y.getD j []) ↔
      ∃ V∈normalize W f X t H,ValidWitness W (X.getD j []) (V.getD j [])  := by
  constructor
  · exact fun hv => ⟨Y,hY,hv⟩
  · rintro ⟨V,hV,hv⟩
    have he := normalization_synchronizes_witness_values W f X t H hshape j hj V Y hV hY hv
    rwa [← he]
end
