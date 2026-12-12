-- Prove2me | solution 1 for DynApproxIdx.Main.native_seed_query_branch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T00:58:41.032466+00:00
-- url     : https://prove2.me/submissions/215cd034-3484-48dd-a724-2649221a083c

import Definitions.hex_ef.hex_47.Def_DynApproxIdx_Main_NativeSeedQueryBranch
import Theorems.hex_e8.hex_3a.Thm_DynApproxIdx_Main_native_interval_seed_prepare
import Theorems.hex_ad.hex_7c.Thm_DynApproxIdx_Main_native_interval_seed_position

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeIntervalLookup DynApproxIdx.Main.NativeSeedProbe
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 500000

theorem solution : NativeSeedQueryBranch.Spec := by
  intro σ a s valid ctx lo hi seedHit
  obtain ⟨u,prep,ready,loWord,hiWord,prepFrame,prepInput,prepOutput⟩ :=
    native_interval_seed_prepare σ a s valid ctx lo hi
  have fit := valid.1
  have endSeed : a.catalog.seedBase+a.catalog.seeds.size<cap σ := by
    have sr := fit.seedRange.2
    have up := fit.upper
    omega
  have seedValues : ∀ i (h:i<a.catalog.seeds.size),a.catalog.seeds[i]<cap σ :=
    fun i h=>fit.seedValues a.catalog.seeds[i] (by simpa using Array.getElem_mem h)
  obtain ⟨n,v,run,cost,traceBound,bit,index,positive,vinput,voutput,keep,machine⟩ :=
    native_interval_seed_position σ a.catalog.seedBase a.lo a.hi a.catalog.seeds u
      fit.seedRange.1 endSeed fit.numbers.2.2.2.1 fit.numbers.2.2.2.2 seedValues ready
  have bitOne : v.mem 22=1 := by simpa [seedHit] using bit
  have branch : BEval (cap σ) (.ifLt 0 (reg 22) .skip localSearch) v 1 v := by
    have z : (0:Expr).eval v.mem=0 := rfl
    have o : (reg 22).eval v.mem=1 := bitOne
    have smallZero : Expr.small (cap σ) v.mem (0:Expr) := by
      change 0<cap σ
      omega
    have smallReg : Expr.small (cap σ) v.mem (reg 22) := by
      change RangeTree.RAM.Outside 64 22 ∧ v.mem 22<cap σ
      have floor := fit.seedRange.1
      exact ⟨Or.inl (by decide),by rw [bitOne];omega⟩
    exact .yes ⟨smallZero,smallReg⟩ (by rw [z,o];omega) (.skip _)
  have eval : BEval (cap σ) NativeIntervalLookup.program s (4+(n+1)) v := by
    exact .seq prep (.seq run branch)
  have bound : 4+(n+1)≤a.work := by
    have floor := fit.seedRange.1
    change 4+(n+1) ≤ 18+8*Nat.clog 2 (a.catalog.seeds.size+1)+
      count a.catalog a.k*(NativeApproximateStart.work a.P.length a.k a.rows a.edit+18)
    omega
  have frameAll : NativeIntervalLookup.frame a.q s v := by
    intro j notScratch outside
    have probeClear : ¬NativeSeedProbe.scratch j := by
      intro h
      have qScratch : j∈NativeIntervalLookup.scratch := by
        simp [NativeIntervalLookup.scratch,NativeSeedProbe.scratch] at *
        tauto
      exact notScratch qScratch
    exact (keep j probeClear).trans (prepFrame j notScratch outside)
  refine ⟨4+(n+1),v,bound,eval,bitOne,?_,vinput.trans prepInput,voutput.trans prepOutput,frameAll⟩
  simpa using index
