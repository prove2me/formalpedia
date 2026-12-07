-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.modificationS_cadlag
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:32:30.579903+00:00
-- url     : https://prove2.me/submissions/2ca85df3-776c-413a-8b04-d4ed1627b92b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    ∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
      Tendsto (fun s : Kyprianou.Ch10.Time => Kyprianou.Ch10.Draft.modProcessS Y s ω) (nhdsWithin t (Set.Ici t))
        (𝓝 (Kyprianou.Ch10.Draft.modProcessS Y t ω)) := by
  intro ω t
  by_cases h : cadlagSkeleton (skeletonS Y ω)
  · have h' : cadlagSkeleton (skeletonS Y ω) := h
    obtain ⟨g, hg, hga⟩ := h
    have hext : ∀ s : Time, extS s (skeletonS Y ω) = g s := by
      intro s
      have hseq : Tendsto (fun n => ((ratSeqS s n : ℚ≥0) : Time)) atTop (𝓝[Ici s] s) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeqS_tendsto s)
        filter_upwards with n
        have hsp := (ratSeqS_spec s n).1
        show s ≤ ((ratSeqS s n : ℚ≥0) : Time)
        rw [← NNReal.coe_le_coe]
        exact_mod_cast le_of_lt hsp
      have hcomp : Tendsto (fun n => g ((ratSeqS s n : ℚ≥0) : Time)) atTop (𝓝 (g s)) :=
        Tendsto.comp (hg s).1 hseq
      have hlim : Tendsto (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop (𝓝 (g s)) :=
        hcomp.congr (fun n => hga (ratSeqS s n))
      show liminf (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop = g s
      exact hlim.liminf_eq
    have hfun : (fun s : Time => modProcessS Y s ω) = g := by
      funext s
      show (if cadlagSkeleton (skeletonS Y ω) then extS s (skeletonS Y ω) else 0) = g s
      rw [if_pos h', hext s]
    have ht : modProcessS Y t ω = g t := by
      show (if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0) = g t
      rw [if_pos h', hext t]
    rw [hfun, ht]
    exact (hg t).1
  · have hfun : (fun s : Time => modProcessS Y s ω) = fun _ => (0 : Mass) := by
      funext s
      show (if cadlagSkeleton (skeletonS Y ω) then extS s (skeletonS Y ω) else 0) = 0
      rw [if_neg h]
    have ht : modProcessS Y t ω = 0 := by
      show (if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0) = 0
      rw [if_neg h]
    rw [hfun, ht]
    exact tendsto_const_nhds
