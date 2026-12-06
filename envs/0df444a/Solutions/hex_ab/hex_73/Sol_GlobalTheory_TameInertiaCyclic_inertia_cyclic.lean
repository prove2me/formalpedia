-- Prove2me | solution 1 for GlobalTheory.TameInertiaCyclic.inertia_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:15.49943+00:00
-- url     : https://prove2.me/submissions/64cae145-ebfd-4667-a697-892fd883f097

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Theorems.hex_5b.hex_d9.Thm_GlobalTheory_TameInertiaCyclic_cyclic_mod
import Theorems.hex_44.hex_32.Thm_GlobalTheory_TameInertiaCyclic_map_mem_Kur
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertiaCyclic
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
variable {l : ℕ} [hl : Fact l.Prime]
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' : FinExt l) (h : K.1 ≤ K'.1) (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex) (hS : ∀ (g : ↥(GK K)) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'), (P.PD K).actB g (algebraMap ↥(K0 K') P.R.B c) = algebraMap ↥(K0 K') P.R.B c'), ¬ l ∣ ((pc P h hN hF hS).H.subgroupOf (pc P h hN hF hS).Iner).index → ∃ γ : (pc P h hN hF hS).Iner, ∀ g : (pc P h hN hF hS).Iner, ∃ (n : ℕ) (u : (pc P h hN hF hS).Iner), ((u : ↥(GK K)) ∈ (pc P h hN hF hS).H) ∧ g = γ ^ n * u := by
  intro l _ P K K' h hN hF hS hidx
  haveI : (pc P h hN hF hS).H.Normal := hN
  haveI : (pc P h hN hF hS).H.FiniteIndex := hF
  haveI : Nontrivial P.R.B := by
    by_contra h
    have : Subsingleton P.R.B := not_nontrivial_iff_subsingleton.mp h
    apply (P.PD K).not_mem_filtration_two
    rw [Subsingleton.elim (P.PD K).t 0, map_zero]
    exact Submodule.zero_mem _
  refine cyclic_mod K' ((GK K).subtype.comp (pc P h hN hF hS).Iner.subtype) ?_ ?_ _ ?_ hidx
  · intro g x hx
    refine (InfiniteGalois.fixedField_fixingSubgroup K'.1).le
      ((IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ => ?_)
    have h1 : (g : ↥(GK K))⁻¹ * ⟨σ, GK_le h hσ⟩ * (g : ↥(GK K)) ∈ GKin h :=
      hN.conj_mem' _ hσ _
    have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x hx
    have h3 := congrArg ((g : ↥(GK K)) : GQ l) h2
    simpa using h3
  · intro g x hx
    have h1 : (P.PD K).actB g (algebraMap ↥(K0 K') P.R.B ⟨x, hx⟩) = algebraMap ↥(K0 K') P.R.B ⟨x, hx⟩ :=
      g.2 ⟨x, hx⟩
    rw [P.PD_actB] at h1
    have h2 := P.actQ_Kur ((g : ↥(GK K)) : GQ l) ⟨x, hx.2⟩ ⟨_, map_mem_Kur _ hx.2⟩ rfl
    have h3 := (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).injective (h2.symm.trans h1)
    exact congrArg Subtype.val h3
  · intro g
    exact IntermediateField.mem_fixingSubgroup_iff K'.1 ((g : ↥(GK K)) : GQ l)
