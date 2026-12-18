-- Prove2me | solution 1 for SellSuppInfo.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:21:27.129368+00:00
-- url     : https://prove2.me/submissions/97d28d84-873a-4841-9ef2-1740786481ee

import Theorems.hex_e3.hex_4e.Thm_SellSuppInfo_value_vectors_compact_convex
import Theorems.hex_99.hex_94.Thm_SellSuppInfo_value_bounds_endpoints
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening

open SellSuppInfo Set

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (T : Set (Signal Ω)) (hT : T.Finite) (π : Signal Ω) (hπ : π ∈ T) :
    IsLeast (minmaxValues D T π) (Vlow D T π) := by
  classical
  letI := hT.fintype
  letI : Nonempty T := ⟨⟨π,hπ⟩⟩
  let i : T := ⟨π,hπ⟩
  let F := fun σ (j : T) => V D σ j.val
  let K := range F ∩ {x | x i = Vbar D π}
  have hc : IsCompact K := (value_vectors_compact_convex D (fun j : T => j.val)).1.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)
  let M := fun x : T → ℝ => Finset.univ.sup' Finset.univ_nonempty x
  have cm : Continuous M := Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ => continuous_apply j
  have mval (σ) : M (F σ) = maxValue D T σ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      exact le_ciSup (Set.finite_range _).bddAbove j
    · apply ciSup_le
      exact fun j => Finset.le_sup' (f := F σ) (Finset.mem_univ j)
  obtain ⟨τ,ht⟩ := (value_bounds_endpoints D π π).2.2
  have ne : K.Nonempty := ⟨F τ,⟨τ,rfl⟩,(Prod.mk.inj ht).1.symm⟩
  obtain ⟨x,⟨⟨σ,rfl⟩,hx⟩,hm⟩ := hc.exists_isMinOn ne cm.continuousOn
  change V D σ π = Vbar D π at hx
  have iffFull (s) : V D s π = Vbar D π ↔ Ujoin D s π = Ubar D :=
    sub_left_inj
  have least : IsLeast (minmaxValues D T π) (maxValue D T σ) := by
    refine ⟨⟨σ,(iffFull σ).mp hx,rfl⟩,?_⟩
    rintro v ⟨s,hs,rfl⟩
    have hh : M (F σ) ≤ M (F s) := hm ⟨⟨s,rfl⟩,(iffFull s).mpr hs⟩
    simpa only [mval] using hh
  unfold Vlow
  rw [least.csInf_eq]
  exact least
