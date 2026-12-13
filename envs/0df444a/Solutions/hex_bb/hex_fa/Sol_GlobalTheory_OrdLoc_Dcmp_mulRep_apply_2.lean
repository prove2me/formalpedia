-- Prove2me | solution 2 for GlobalTheory.OrdLoc.Dcmp.mulRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:48.399781+00:00
-- url     : https://prove2.me/submissions/af253938-c326-4d7e-8885-801100b99769

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_d3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsAlgClosureAlgebraicClosureRat
import Definitions.hex_b3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantRed
import Definitions.hex_0c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoboundaryOfDualCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.V
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.Dcmp
open ReciprocityTheory.Gal (H0 H1 H2 Z2 B1 B2 ContAction charRep twDual cup20 TDual)
variable {n : ℕ} [NeZero n] {G : Type} [Group G] [TopologicalSpace G] {R : Type} [CommRing R] [Finite R]
  [Algebra (ZMod n) R] [TopologicalSpace R] [DiscreteTopology R]
omit [NeZero n] [TopologicalSpace G] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
theorem solution (γ : G →* Rˣ) (g : G) (x : R) : mulRep n γ g x = (γ g : R) * x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
