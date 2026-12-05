-- Prove2me | solution 1 for GlobalTheory.WeilSchrodingerSkew.localLattice_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:02.285503+00:00
-- url     : https://prove2.me/submissions/33e65856-0a8b-43db-8938-a6791a30f345

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_36.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_localLattice_fg
import Theorems.hex_1d.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_smul_mem_latP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
theorem solution (hP : FactPrincipalDatum) (Λ : Submodule (𝓞 D.host.E) (Fin k → D.host.E))
    (hΛ : Λ.IsLattice D.host.E) : (lattice₂ D Λ).IsLattice D.host.E := by
  refine ⟨localLattice_fg D Λ hΛ.fg, ?_⟩
  have h0 : (D.host.AA⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 :=
    inv_ne_zero (Formalism.L2.Pj.AA_ne_zero hP D)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => h0 (FractionalIdeal.coeToSubmodule_eq_bot.1 h))
  rw [eq_top_iff]
  rintro v -
  have hv0 : v ∈ Submodule.span D.host.E (Λ : Set (Fin k → D.host.E)) := by rw [hΛ.span_eq_top]; trivial
  have hv : b • v ∈ Submodule.span D.host.E ((lattice₂ D Λ : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) :
      Set (Fin k → D.host.E)) := by
    induction hv0 using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (smul_mem_latP hP hb hz)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ ih =>
      rw [smul_comm]
      exact Submodule.smul_mem _ _ ih
  have := Submodule.smul_mem _ b⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul] at this
