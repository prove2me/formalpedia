-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RgExhStableChains.mem_chainsIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:15.780402+00:00
-- url     : https://prove2.me/submissions/eecb184a-c1fa-4685-b9f6-09bc6462dbe9

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_4b.hex_18.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocallyFiniteLeviInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit KStab)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhStableChains
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution {lev : Fin n → ℕ} {d : ℕ} {S : Submodule ℂ V} {x : Cn n V} :
    x ∈ chainsIn lev d S ↔ SuppIn (inU lev) x ∧ Deg d x ∧ ∀ A, x A ∈ S := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold chainsIn; try unfold lev; try unfold SuppIn; first | tauto | simp_all | grind | aesop)
