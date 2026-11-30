-- Prove2me | solution 1 for CrystallineSemistableComparison.exists_tilt_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:49:21.503532+00:00
-- url     : https://prove2.me/submissions/dbe8b3e4-41f9-43e6-afb1-c8c7e40ae017

import Mathlib
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
import Theorems.hex_43.hex_b7.Thm_CrystallineSemistableComparison_redPow_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open CrystallineSemistableComparison
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]
  [PerfectRing (IsLocalRing.ResidueField R) p]
namespace CrystallineSemistableComparison
theorem _root_.solution (f : R →+* O) (n : ℕ)
    (hn : ∀ y ∈ IsLocalRing.maximalIdeal R, f y ^ p ^ n ∈ span {(p : O)}) :
    ∃ s : IsLocalRing.ResidueField R →+* PreTilt O p, ∀ x : R, ∃ (a : O) (m : R),
      m ∈ IsLocalRing.maximalIdeal R ∧ (s (IsLocalRing.residue R x)).untilt - f x = p * a + f m := by
  let ψ : IsLocalRing.ResidueField R →+* ModP O p :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) (redPow (p := p) f n) (fun y hy => by
      rw [redPow_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hn y hy)
  let u := (iterateFrobeniusEquiv (IsLocalRing.ResidueField R) p n).symm
  let g : IsLocalRing.ResidueField R →+* ModP O p := ψ.comp u.toRingHom
  let s : IsLocalRing.ResidueField R →+* PreTilt O p := Perfection.lift p _ (ModP O p) g
  refine ⟨s, fun x => ?_⟩
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (u (IsLocalRing.residue R x))
  have h1 : IsLocalRing.residue R y ^ p ^ n = IsLocalRing.residue R x := by
    rw [hy, ← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv]
    exact (iterateFrobeniusEquiv _ p n).apply_symm_apply _
  have hm : y ^ p ^ n - x ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, h1, sub_self]
  have h2 : Ideal.Quotient.mk (span {(p : O)}) (PreTilt.untilt (s (IsLocalRing.residue R x))) =
      Ideal.Quotient.mk (span {(p : O)}) (f y ^ p ^ n) := by
    rw [PreTilt.mk_untilt_eq_coeff_zero, ← redPow_apply]
    show g (IsLocalRing.residue R x) = _
    show ψ (u (IsLocalRing.residue R x)) = _
    rw [← hy]
    rfl
  rw [Ideal.Quotient.eq, mem_span_singleton'] at h2
  obtain ⟨a, ha⟩ := h2
  refine ⟨a, y ^ p ^ n - x, hm, ?_⟩
  rw [map_sub, map_pow]
  linear_combination -ha
end CrystallineSemistableComparison
