-- Prove2me | solution 1 for Auto.aux_sequencePairDistance_succ_le_geometricDelta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:27:27.079354+00:00
-- url     : https://prove2.me/submissions/275d4493-2012-4827-8b2a-e54ecad35bd9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    sequencePairDistance (γ.scales i) + 1 ≤ (geometricDelta γ : WithTop ℕ) := by
  let d : WithTop ℕ := sequencePairDistance (γ.scales i)
  have hd : d < ⊤ := γ.finite_distance i
  have hdne : d ≠ ⊤ := ne_of_lt hd
  have hterm : d.untop hdne ≤
      ∑ r, (sequencePairDistance (γ.scales r)).untop
        (ne_of_lt (γ.finite_distance r)) := by
    simpa only [d] using
      (Finset.single_le_sum
        (f := fun r => (sequencePairDistance (γ.scales r)).untop
          (ne_of_lt (γ.finite_distance r)))
        (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hnat : d.untop hdne + 1 ≤ geometricDelta γ := by
    unfold geometricDelta
    omega
  change d + 1 ≤ (geometricDelta γ : WithTop ℕ)
  rw [← WithTop.coe_untop d hdne]
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr hnat
end Auto
