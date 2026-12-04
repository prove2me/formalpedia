-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_mono_cutHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:10:51.002035+00:00
-- url     : https://prove2.me/submissions/477cca0a-e96e-4032-98e2-dc3eaaa98263

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_dc.hex_ba.Thm_GlobalTheory_IsAmpleLB_exists_affine_finite_subset
import Theorems.hex_4d.hex_b3.Thm_GlobalTheory_QCoh_finite_assPoints
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
variable [AlgebraicGeometry.IsNoetherian X] (F : X.Modules) [IsFiniteQC F]
omit [AlgebraicGeometry.IsNoetherian X]
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution [IsLocallyNoetherian X] (h : IsAmpleLB L) :
    ∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow h.isLB n) s) ∧
      IsAffineOpen (nonzeroLocus s) :=
  have := h.compactSpace
  have ⟨n, hn, s, h₁, _, h₂⟩ := h.exists_affine_finite_subset (finite_assPoints F)
    (U := ⊤) (Set.subset_univ _)
  ⟨n, hn, s, (mono_cutHom_iff F _ s).2 h₁, h₂⟩
end IsAmpleLB
end GlobalTheory
