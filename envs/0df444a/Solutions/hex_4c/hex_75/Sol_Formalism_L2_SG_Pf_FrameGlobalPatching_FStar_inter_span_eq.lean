-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.inter_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:04.031046+00:00
-- url     : https://prove2.me/submissions/1f1fd57e-2367-49a0-9184-70fe725bc9fb

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {O : Subring K} {n : ℕ}
theorem solution (N : Submodule O V) (f : Fin (n + 1) → V) (hN : ∀ a, f a ∈ N) (hLI : LinearIndependent K f)
    (hpr : ∀ x ∈ N, x ∈ Submodule.span K (Set.range f) → x ∈ Submodule.span O (Set.range f)) :
    (N : Set V) ∩ Submodule.span K (Set.range fun a : Fin n => f a.castSucc) =
      Submodule.span O (Set.range fun a : Fin n => f a.castSucc) := by
  ext x
  constructor
  · rintro ⟨hxN, hxS⟩
    have hx1 : x ∈ Submodule.span K (Set.range f) :=
      Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.castSucc, rfl⟩) hxS
    obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 (hpr x hxN hx1)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hxS
    have hz : ∑ b, (Fin.snoc (α := fun _ => K) (fun a : Fin n => (o a.castSucc : K) - d a)
        (o (Fin.last n) : K) b) • f b = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, sub_smul, Finset.sum_sub_distrib]
      have e1 : ∑ b, (o b : K) • f b = x := by rw [← ho]; simp only [Subring.smul_def]
      rw [Fin.sum_univ_castSucc] at e1
      rw [hd]
      rw [sub_add_eq_add_sub, e1, sub_self]
    have hg := Fintype.linearIndependent_iff.1 hLI _ hz
    have hl : (o (Fin.last n) : K) = 0 := by simpa [Fin.snoc_last] using hg (Fin.last n)
    have ex : x = ∑ a : Fin n, o a.castSucc • f a.castSucc := by
      rw [← ho, Fin.sum_univ_castSucc, Subring.smul_def (o (Fin.last n)), hl, zero_smul, add_zero]
    rw [SetLike.mem_coe, ex]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    refine ⟨?_, ?_⟩
    · exact (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hN a.castSucc)) hx
    · exact Submodule.span_le_restrictScalars O K _ hx
