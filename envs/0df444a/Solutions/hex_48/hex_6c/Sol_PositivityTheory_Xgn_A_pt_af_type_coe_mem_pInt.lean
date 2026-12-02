-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pt_af_type.coe_mem_pInt
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:26:43.992965+00:00
-- url     : https://prove2.me/submissions/9ec04f7a-3af2-4850-9692-7f7bc6cd883c

import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_68.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtAfType
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_af_type
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]
theorem _root_.solution (RC : Subalgebra o C) (p : ℕ) {c : RC} (h : c ∈ Ideal.span {(p : RC)}) :
    (c : C) ∈ pInt (C := C) RC p  := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  rw [← hd]
  unfold GlobalTheory.CompanionTheory.Ar.GR.pInt
  have : (((d * (p : RC) : RC)) : C) = d • (p : C) := by simp [Algebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)

