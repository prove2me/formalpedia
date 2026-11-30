-- Prove2me | solution 1 for Auto.aux_caseOne_integral_multiset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:31.005948+00:00
-- url     : https://prove2.me/submissions/698fbd6e-cde9-4a9d-9de6-764733575147

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7b.hex_da.Thm_Auto_aux_caseOne_integrable_multiset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    (∫ x : ℝ, (P.map fun q => g q x).sum) =
      (P.map fun q => ∫ x : ℝ, g q x).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
      have hgP : ∀ q ∈ P, Integrable (g q) := by
        intro q hq
        exact hg q (by simp [hq])
      have hsumP : Integrable (fun x : ℝ => (P.map fun q => g q x).sum) :=
        aux_caseOne_integrable_multiset_sum P g hgP
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [integral_add (hg a (by simp)) hsumP, ih hgP]
end Auto
