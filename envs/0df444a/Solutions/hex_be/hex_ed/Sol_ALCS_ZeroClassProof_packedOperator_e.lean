-- Prove2me | solution 1 for ALCS.ZeroClassProof.packedOperator_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:41.461506+00:00
-- url     : https://prove2.me/submissions/70a2b626-164c-4847-8fbf-175f7dd937fd

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Theorems.hex_d0.hex_e2.Thm_ALCS_ZeroClassProof_Pulse_free_rep
public import Theorems.hex_53.hex_70.Thm_ALCS_ZeroClassProof_start_nonneg
public import Theorems.hex_76.hex_80.Thm_ALCS_ZeroClassProof_packing_ae
public import Theorems.hex_b4.hex_12.Thm_ALCS_ZeroClassProof_packRaw_e
public import Theorems.hex_f9.hex_b6.Thm_ALCS_concat_congr
public import Theorems.hex_da.hex_53.Thm_ALCS_delay
public import Theorems.hex_b9.hex_a3.Thm_ALCS_free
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
theorem _root_.solution (n : ℕ) :
    packedOperator S (Phillips.e n) = S.T (r S n) (x S n) := by
  let P := (data S n).pulse
  have hraw : packRaw S (Phillips.e n) =
      concat (start S n) (fun _ => (0 : U)) P.f := by
    funext t
    rw [packRaw_e]
    by_cases ht : t < start S n
    · have hoff : P.f (t - start S n) = 0 :=
        P.off _ (Or.inl (by linarith))
      simpa [concat, ht, block, P] using hoff
    · simp [concat, ht, block, P]
  have hw : ⇑(packing S (Phillips.e n)) =ᵐ[muPlus]
      concat (start S n) ⇑(0 : Lp U ∞ muPlus) ⇑P.input :=
    (packing_ae S _).trans
      ((Filter.EventuallyEq.of_eq hraw).trans
        (concat_congr (start S n) (Lp.coeFn_zero U ∞ muPlus) P.coe_input).symm)
  have hsum : start S n + (h S n + r S n) = 1 := by
    unfold start
    ring
  change S.Φ 1 (packing S (Phillips.e n)) = _
  rw [← hsum]
  rw [S.delay (start S n) (h S n + r S n) (start_nonneg S n)
    (add_nonneg (h_pos S n).le (r_pos S n).le) P.input _ hw]
  exact S.free (h S n) (r S n) (h_pos S n).le (r_pos S n).le
    P.input P.input P.free_rep
end ALCS.ZeroClassProof
