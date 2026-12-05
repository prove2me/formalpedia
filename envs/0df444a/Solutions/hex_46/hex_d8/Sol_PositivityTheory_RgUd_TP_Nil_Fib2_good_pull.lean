-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.good_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:37.361253+00:00
-- url     : https://prove2.me/submissions/a2b11002-53f1-402e-a17e-42d3094f9b85

import Definitions.hex_c0.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_ExistsLiftOfLatticeAverage
import Definitions.hex_0b.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_Imports
import Definitions.hex_f0.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_FibreQuotientHolds
import Theorems.hex_c1.hex_e4.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_cc_smul
import Theorems.hex_c3.hex_37.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_comp_mem_univ
import Theorems.hex_cc.hex_30.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_hom_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
theorem solution (hZ : CR Z) {ζ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (h : Good Z ζ) (t : kˣ) : Good Z (pullH t ζ) := by
  refine ⟨fun z hz f hf => ?_, fun f hf h0 => ?_⟩
  · show ζ (fun p => f ((t : k) • p.1 + z, p.2)) = ζ (fun p => f ((t : k) • p.1, p.2))
    have hz' : ((t⁻¹ : kˣ) : k) • z ∈ Z := Z.smul_mem hz _
    have hf' : (fun p : Sp k n => f ((t : k) • p.1, p.2)) ∈ supportedIn (Set.univ : Set (Sp k n)) :=
      comp_mem_univ (e := homH t) hf
    have := h.1 _ hz' _ hf'
    rw [← this]
    congr 1
    funext p
    congr 2
    rw [smul_add, smul_smul, Units.mul_inv, one_smul]
  · show ζ (fun p => f (hom t p)) = 0
    refine h.2 _ (hom_mem hf t) fun p hp => h0 _ ⟨(cc_smul hZ (t : k) hp.1).1, Set.mem_univ _⟩
