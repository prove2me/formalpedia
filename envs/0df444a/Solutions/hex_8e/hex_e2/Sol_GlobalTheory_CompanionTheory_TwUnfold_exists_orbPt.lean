-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.exists_orbPt
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:57:19.038002+00:00
-- url     : https://prove2.me/submissions/28dc2b6b-dbdb-48a9-9b66-35adc102948d

import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Mathlib
import Mathlib.Tactic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
set_option maxHeartbeats 1000000

section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold

section
variable {G R : Type*} [Group G] [Group R] {ι : R →* G} {θR : Monoid.End R} {δ : R} {H : Subgroup G}

theorem aux_rep (S : Subgroup ι.range) (q : ι.range ⧸ S) : ι (repR ι q) = ((q.out : ι.range) : G) := by
  unfold GlobalTheory.CompanionTheory.TwUnfold.repR
  exact (q.out).2.choose_spec

theorem aux_comp (a b d : R) : twConj θR a (twConj θR b d) = twConj θR (b * a) d := by
  unfold PositivityTheory.Rg.Tf.Loc.twConj
  rw [map_mul, _root_.mul_inv_rev]
  simp only [mul_assoc]

theorem aux_one (d : R) : twConj θR 1 d = d := by
  unfold PositivityTheory.Rg.Tf.Loc.twConj
  rw [map_one, inv_one, one_mul, mul_one]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]
variable {ι : R →* G} {θR : Monoid.End R} {δ : R} {H : Subgroup G}
theorem _root_.solution (hι : Injective ι) (hH : ∀ g, g ∈ H ↔ ∃ t, ι t = g ∧ twConj θR t δ = δ) {d : R}
    (hd : TwConjugate θR δ d) : ∃ q : ι.range ⧸ H.subgroupOf ι.range, orbPt ι θR δ q = d  := by
  obtain ⟨g, hg⟩ := hd
  set x : ι.range := ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩⟩ with hx
  refine ⟨(QuotientGroup.mk x : ι.range ⧸ H.subgroupOf ι.range), ?_⟩
  set q : ι.range ⧸ H.subgroupOf ι.range := QuotientGroup.mk x with hq
  have mem : x⁻¹ * q.out ∈ H.subgroupOf ι.range := by
    have : (QuotientGroup.mk x : ι.range ⧸ H.subgroupOf ι.range) = QuotientGroup.mk q.out := by
      rw [QuotientGroup.out_eq']
    exact QuotientGroup.eq.mp this
  rw [Subgroup.mem_subgroupOf, hH] at mem
  obtain ⟨t, ht, hf⟩ := mem
  have e : repR ι q = g⁻¹ * t := by
    apply hι
    rw [aux_rep, map_mul, ht]
    show ((q.out : ι.range) : G) = ι g⁻¹ * ((ι g⁻¹)⁻¹ * ((q.out : ι.range) : G))
    rw [mul_inv_cancel_left]
  unfold GlobalTheory.CompanionTheory.TwUnfold.orbPt
  rw [e, _root_.mul_inv_rev, inv_inv, ← aux_comp]
  have hf' : twConj θR t⁻¹ δ = δ := by
    have := congrArg (twConj θR t⁻¹) hf
    rw [aux_comp, mul_inv_cancel, aux_one] at this
    exact this.symm
  rw [hf', hg]

