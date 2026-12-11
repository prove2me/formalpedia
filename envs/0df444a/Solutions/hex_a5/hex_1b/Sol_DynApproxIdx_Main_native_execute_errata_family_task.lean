-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_errata_family_task
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:59:21.669544+00:00
-- url     : https://prove2.me/submissions/d14a5f66-2f0c-497d-8062-3387b7ce3150

import Definitions.hex_d7.hex_1a.Def_DynApproxIdx_Main_NativeErrataFamilyTask
import Theorems.hex_cd.hex_bc.Thm_DynApproxIdx_Main_native_initialize_errata_family_staging_queues
import Theorems.hex_b1.hex_22.Thm_DynApproxIdx_Main_native_prepare_errata_layer_root_header
import Theorems.hex_6b.hex_0b.Thm_DynApproxIdx_Main_native_prepare_errata_family_depth_root
import Theorems.hex_a1.hex_73.Thm_DynApproxIdx_Main_native_publish_errata_suffix_catalog
import Theorems.hex_cc.hex_cf.Thm_DynApproxIdx_Main_native_publish_errata_depth_handles
import Theorems.hex_c4.hex_7f.Thm_DynApproxIdx_Main_native_init_errata_depth_bucket_pass
import Theorems.hex_13.hex_35.Thm_DynApproxIdx_Main_native_publish_errata_all_depth_suffixes
import Theorems.hex_e9.hex_62.Thm_DynApproxIdx_Main_native_close_errata_family

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataFamilyTask DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativePackedSymbolRouting (queue)
open DynApproxIdx.Main.NativeErrataRoutingBuild (data)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataFamilyTask.Spec := by
  constructor
  · intro back edit p lex name inv xs decode h dbs V A B C a prior base budget lowerReach reach pending queueAt costs O s ready
    obtain ⟨floor,fit,apart,gFit⟩:=ready.room
    obtain ⟨kFit,lFit,mFit⟩:=ready.live
    obtain ⟨t,setup,frameT,headers,ti,to_,heapT⟩:=native_initialize_errata_family_staging_queues.1 (cap p.root.σ)
      p.root.frame budget lowerReach reach queueAt s floor fit kFit lFit mFit ready.controls ready.queueWords
    have rootParams : wordsAt t.mem (p.root.frame+96) [p.root.g,p.root.src,p.root.dst] := by
      intro i ib
      exact (heapT _ (by simp [NativeErrataFamilyQueueSetup.scratch];omega)
        (Or.inr (by omega))).trans (ready.rootAt i ib)
    have low (j : ℕ) (r : j<64) (off : j∉NativeErrataFamilyQueueSetup.scratch) : t.mem j=s.mem j :=
      heapT _ off (Or.inl (by omega))
    have stackT : NativeErrataTaskStackIO.layout base pending.length p.root.frame t :=
      ⟨(low 59 (by decide) (by decide)).trans ready.stack.1,(low 61 (by decide) (by decide)).trans ready.stack.2.1,frameT⟩
    obtain ⟨r,init,rReady,ri,ro,heapR⟩:=native_prepare_errata_layer_root_header.1 (cap p.root.σ) p.root.frame p.root.g
      p.root.src p.root.dst p.root.table xs.length base pending.length t floor (by omega) apart gFit ready.args rootParams
      ((low 51 (by decide) (by decide)).trans ready.source.1) ((low 52 (by decide) (by decide)).trans ready.source.2) stackT
    obtain ⟨e,u,v,im,eb,rootRun,_,_,_,_,rootValid,_,_,_,_,vi,vo⟩:=native_prepare_errata_family_depth_root.1
      back edit p.root lex name inv (xs.map NativePublishTerminalCatalog.Entry.key) decode h (@dbs) V r
      (ready.root t r headers heapT rReady heapR)
    obtain ⟨w,emit,w63,rows,post,global,wi,wo,heapW⟩:=native_publish_errata_suffix_catalog.1 back (cap p.root.σ)
      p.root.frame p.root.table a prior xs v (ready.original u im v rootValid)
    have posted : OriginalPosted back p.root.frame a prior xs w := ⟨w63,rows,post,global⟩
    obtain ⟨f,y,fb,depthRun,_,depthValid,yi,yo⟩:=native_publish_errata_depth_handles.1 (cap p.root.σ)
      p.root.frame p.root.g xs.length im.tableBank p.preorder rawHold rawDepthStage correctedStage
      im.bucketsOf im.order im.trace A B w (ready.depth u im v w rootValid posted (fun j lo p=>heapW _ lo p.1 p.2.1 p.2.2))
    obtain ⟨f63,gAddr,nAddr,bAddr,area,bankFit,nFit,logAt⟩:=ready.beforeSuffix u im y depthValid
    obtain ⟨z,setupSuffix,zCursor,_,zi,zo,heapZ⟩:=native_init_errata_depth_bucket_pass.1 (cap p.root.σ)
      p.root.frame p.root.g xs.length im.tableBank im.bucketsOf im.trace y
      floor (by omega) (by omega) area bankFit nFit f63 gAddr nAddr bAddr (by simpa using im.visits) logAt
    obtain ⟨g,b,gb,suffixRun,_,suffixValid,bi,bo⟩:=native_publish_errata_all_depth_suffixes.1 back edit
      (suffixFor p xs.length im.tableBank) (stages p) im.bucketsOf im.order costs C z (ready.suffixStep u im y z depthValid zCursor heapZ)
    obtain ⟨qs,finishReady,applyOutput⟩:=ready.close u im b suffixValid
    obtain ⟨d,finish,final,stored,children,di,doo,heapD⟩:=native_close_errata_family.1 edit (cap p.root.σ) p.root.frame base
      budget lowerReach reach (NativeBuildTerminalCatalog.abstractEntries back xs) qs pending b finishReady
    refine ⟨40+(20+(e+((14*xs.length+17)+(f+(7+(g+NativeErrataCloseFamily.work qs)))))),u,d,im,qs,?_,
      .seq setup (.seq init (.seq rootRun (.seq emit (.seq depthRun (.seq setupSuffix (.seq suffixRun finish)))))),
      final,stored,children,applyOutput d final.2.2 heapD,di.trans (bi.trans (zi.trans (yi.trans (wi.trans (vi.trans (ri.trans ti)))))),
      doo.trans (bo.trans (zo.trans (yo.trans (wo.trans (vo.trans (ro.trans to_))))))⟩
    omega
  · intro back edit p cmp room
    exact ⟨native_initialize_errata_family_staging_queues.2,native_prepare_errata_layer_root_header.2,
      native_prepare_errata_family_depth_root.2 back p.root cmp room,native_publish_errata_suffix_catalog.2,
      native_publish_errata_depth_handles.2 rawHold rawDepthStage correctedStage,native_init_errata_depth_bucket_pass.2,
      native_publish_errata_all_depth_suffixes.2 back edit p.suffix (stages p),native_close_errata_family.2⟩
