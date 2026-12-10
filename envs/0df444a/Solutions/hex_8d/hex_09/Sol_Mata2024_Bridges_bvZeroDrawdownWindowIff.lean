-- Prove2me | solution 1 for Mata2024.Bridges.bvZeroDrawdownWindowIff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:21:41.041906+00:00
-- url     : https://prove2.me/submissions/1b0fb35e-8f9a-4191-af9f-63372afacaa5

import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hSum : ∀ t : ℝ≥0,Summable (fun s : Ioc (0:ℝ≥0) t => |X s-leftLim X s|))
    (hSplit : ∀ t : ℝ≥0, X t = b*(t:ℝ)+∑' s : Ioc (0:ℝ≥0) t,(X s-leftLim X s)) :
    (∀ t ∈ Ioc (0:ℝ≥0) T, leftLim X t ≤ X t) ↔
      ∀ t ≤ T, LevyExtrema.SBA.runSup X t = X t := by
  let S := LevyExtrema.SBA.runSup X
  have H := Noba2021.Bridges.runningSupForCadlag X hX h0
  constructor
  · intro hn
    have Hm (s t : ℝ≥0) (hst : s≤t) (ht : t≤T) : X s ≤ X t := by
      let i (x : Ioc (0:ℝ≥0) s) : Ioc (0:ℝ≥0) t := ⟨x.val,x.2.1,x.2.2.trans hst⟩
      have hi : Injective i := fun x y h => Subtype.ext (congrArg (fun z : Ioc (0:ℝ≥0) t => z.val) h)
      have hd (u : ℝ≥0) (hu : u≤T) :
          Summable (fun z : Ioc (0:ℝ≥0) u => X z-leftLim X z) := by
        have h (z : Ioc (0:ℝ≥0) u) : |X z-leftLim X z| = X z-leftLim X z :=
          abs_of_nonneg (sub_nonneg.mpr (hn z ⟨z.2.1,z.2.2.trans hu⟩))
        simpa only [h] using hSum u
      rw [hSplit s,hSplit t]
      have hR : (s:ℝ) ≤ t := by exact_mod_cast hst
      refine add_le_add (mul_le_mul_of_nonneg_left hR hb) ?_
      apply (hd s (hst.trans ht)).tsum_le_tsum_of_inj i hi
      · intro j _
        exact sub_nonneg.mpr (hn j ⟨j.2.1,j.2.2.trans ht⟩)
      · intro j
        exact le_rfl
      · exact hd t ht
    intro t ht
    apply le_antisymm _ (H.2.1 t).1
    apply csSup_le
    · exact ⟨X 0,⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact Hm s t hs.2 ht
  · intro he t ht
    obtain ⟨l,hl⟩ := (hX t).2
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht.1⟩
    rw [leftLim_eq_of_tendsto hl,← he t ht.2]
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Iio t)] with u hu
    exact ((H.2.1 u).1).trans (H.1 (mem_Iio.mp hu).le)
