-- Prove2me | solution 1 for ALCS.ZeroClassProof.packRaw_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:15.709403+00:00
-- url     : https://prove2.me/submissions/25992698-30f4-4235-a2f9-9620bb0dcf6e

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
namespace ALCS.ZeroClassProof
theorem _root_.solution (n : ℕ) (t : ℝ) :
    packRaw S (Phillips.e n) t = block S n t := by
  classical
  by_cases hn : t ∈ window S n
  · rw [packRaw_on S _ hn]
    simp
  · rw [block_off S n hn]
    by_cases ht : ∃ j, t ∈ window S j
    · obtain ⟨j, hj⟩ := ht
      have hjn : j ≠ n := by
        intro heq
        subst j
        exact hn hj
      rw [packRaw_on S _ hj]
      simp [Phillips.e_apply, hjn]
    · exact packRaw_off S _ ht
end ALCS.ZeroClassProof
