-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HS_eq_HL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:59.771208+00:00
-- url     : https://prove2.me/submissions/809db3b9-612a-412f-be72-230a422a766b

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_c3.hex_d7.Thm_SumsDifferences_CoupledForms_lookup_zip_map
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (cv : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ) (fun j q => form (cv j) q) Ls.toFinset = HL Γ (Ls.map cv) := by
  classical
  refine pushEntropy_eq_of_comp (pw_nonneg Γ) (fun t => Ls.map t)
    (fun y => fun j => if j ∈ Ls.toFinset then ((Ls.zip y).lookup j).getD 0 else 0) ?_ ?_
  · intro q _
    simp only [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp [hj]
  · intro q _
    funext j
    by_cases hj : j ∈ Ls
    · simp only [List.mem_toFinset, hj, if_true, List.map_map]
      exact lookup_zip_map Ls (fun j => form (cv j) q) hj
    · simp [hj]
end SumsDifferences.CoupledForms
