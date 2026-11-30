-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.orbPt_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:57:18.547153+00:00
-- url     : https://prove2.me/submissions/0da05725-1b3b-40c6-908a-c25a4ca72902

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
theorem _root_.solution (hH : ∀ g, g ∈ H ↔ ∃ t, ι t = g ∧ twConj θR t δ = δ) :
    Injective (orbPt ι θR δ (S := H.subgroupOf ι.range))  := by
  intro q q' h
  unfold GlobalTheory.CompanionTheory.TwUnfold.orbPt at h
  set a := repR ι q with ha
  set b := repR ι q' with hb
  have h1 : twConj θR (a⁻¹ * b) δ = δ := by
    have := congrArg (twConj θR b) h
    rw [aux_comp, aux_comp, inv_mul_cancel, aux_one] at this
    exact this
  have mem : (q.out)⁻¹ * q'.out ∈ H.subgroupOf ι.range := by
    rw [Subgroup.mem_subgroupOf, hH]
    refine ⟨a⁻¹ * b, ?_, h1⟩
    rw [map_mul, map_inv, ha, hb, aux_rep, aux_rep]
    rfl
  have := QuotientGroup.eq.mpr mem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

