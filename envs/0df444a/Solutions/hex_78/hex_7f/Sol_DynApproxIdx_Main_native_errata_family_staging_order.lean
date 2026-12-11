-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_family_staging_order
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:45:56.776079+00:00
-- url     : https://prove2.me/submissions/277939b8-6186-4b8f-be91-6c6c710d1a44

import Definitions.hex_4f.hex_03.Def_DynApproxIdx_Main_NativeErrataFamilyQueueOrder

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataFamilyQueueOrder
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (keep active prune data)
open DynApproxIdx.Main.NativeErrataCatalogTasks (advance familyFor)
open DynApproxIdx.Main.NativeErrataChildQueues (finalOrder)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident)

theorem solution : NativeErrataFamilyQueueOrder.Spec := by
  have plan (edit : Bool) (k l m : ℕ) (db : List ErrataBuckets.Entry) (nonempty : keep db=true) :
      let res:=prune edit (.layer k l (m+1) db)
      let dep:=StaticCatalogs.depthCatalogs (MajorityReference.heavy (db.map Prod.snd)) db
      res.1=(db::(StaticCatalogs.groups dep++StaticCatalogs.depthSuffixes dep)).filter keep ∧
      res.2=(queues edit k l m db).reverse.flatten := by
    
    cases edit <;> simp [nonempty,prune,advance,familyFor,StaticCatalogs.family,SubstitutionCoordinates.familyH,queues,lower,same,
      List.filter_append,List.map_append,List.filter_map,Function.comp_def,active,data,List.append_assoc]
  refine ⟨plan,?_⟩
  intro edit k l m db qs pending nonempty order
  have shape := (plan edit k l m db nonempty).2
  simp only [finalOrder,List.map_append,List.map_flatMap]
  rw [shape]
  have exactOrder : qs.reverse.flatMap (fun q=>List.map Resident.task q.children)=(queues edit k l m db).reverse.flatten := by
    rw [←order,←List.map_reverse]
    rfl
  rw [exactOrder]
