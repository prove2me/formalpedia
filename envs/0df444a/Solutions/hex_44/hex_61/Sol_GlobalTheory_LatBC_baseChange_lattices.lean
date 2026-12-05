-- Prove2me | solution 1 for GlobalTheory.LatBC.baseChange_lattices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:23:52.586698+00:00
-- url     : https://prove2.me/submissions/59eeaca4-5817-48e3-aa97-4d9f66c6b4be

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Theorems.hex_61.hex_98.Thm_GlobalTheory_LatBC_bc_grp
import Theorems.hex_de.hex_53.Thm_GlobalTheory_LatBC_bc_props
import Theorems.hex_2d.hex_0c.Thm_GlobalTheory_LatBC_latD_iff
import Theorems.hex_87.hex_0c.Thm_GlobalTheory_LatBC_latN_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open NumberField IsDedekindDomain GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization Formalism.L2.Host GlobalTheory.HeckeGal
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Frame l ι N) (lam : ι → ℕ → ℕ), Function.Injective F.emb → (∀ τ, Antitone (res N (lam τ))) → ∃ b : NablaT F.O N lam →ₛₗ[F.emb] NablaT (PadicAlgCl l) N lam, Function.Injective b ∧ (∀ y, y ∈ F.latN lam ↔ ∃ x, b x = y) ∧ (∀ y, y ∈ F.latD lam ↔ ∃ x ∈ tensSub (Formalism.CohomologicalDescent.DepthNonnegative.deltaIn F.O N lam), b x = y) ∧ (∀ g x, b (grp F.O N lam g x) = grp (PadicAlgCl l) N lam (fun τ => Matrix.GeneralLinearGroup.map F.emb (g τ)) (b x)) ∧ (∀ (n : ℕ) (x : Fin n → NablaT F.O N lam), LinearIndependent F.O x → LinearIndependent (PadicAlgCl l) fun a => b (x a)) ∧ Submodule.span (PadicAlgCl l) (Set.range b) = ⊤ := by
  intro l _ ι _ _ N F lam hinj hlam
  obtain ⟨h1, h5, h6⟩ := GlobalTheory.LatBC.bc_props F.emb N lam hinj
  exact ⟨GlobalTheory.LatBC.bc F.emb N lam, h1, GlobalTheory.LatBC.latN_iff F lam, GlobalTheory.LatBC.latD_iff F lam hlam,
    GlobalTheory.LatBC.bc_grp F.emb N lam, h5, h6⟩
