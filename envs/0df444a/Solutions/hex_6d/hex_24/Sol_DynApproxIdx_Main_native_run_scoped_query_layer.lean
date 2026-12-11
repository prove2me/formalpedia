-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_scoped_query_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T07:49:34.741452+00:00
-- url     : https://prove2.me/submissions/90819690-39ae-4d2f-bbe9-5a1f4cef1775

import Definitions.hex_52.hex_28.Def_DynApproxIdx_Main_NativeRunScopedQueryLayer
import Theorems.hex_08.hex_94.Thm_DynApproxIdx_Main_native_run_parse_pass_with_source_provenance
import Theorems.hex_78.hex_55.Thm_DynApproxIdx_Main_native_materialize_query_layer_sides
import Theorems.hex_49.hex_83.Thm_DynApproxIdx_Main_native_preserve_exact_measured_query_build_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRunFramedQueryLayer
open DynApproxIdx.Main.NativeNumericFormation (items)
open DynApproxIdx.Main.NativeReplacementTree (namedRows bitPlane)
open DynApproxIdx.Main.NativeInternedParsePass (After)
open DynApproxIdx.Main.NumericParsePass (pack)
open DynApproxIdx.Main.OrderedNameTable (Table)
open DynApproxIdx.Main.SignatureArena (observe)
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem registerIds (t : Table) (rs : List NumericParsePass.Item) :
    (namedRows t rs).map Prod.snd=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]

private theorem rowLength (t : Table) (rs : List NumericParsePass.Item) : (namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>simp only [namedRows,List.length_cons,ih]

theorem solution : NativeRunScopedQueryLayer.Spec := by
  constructor
  · intro σ w top src last f N base cursor low high journal mode a width side L ss S xs t old p perm temp c P η pc
      ready entry installed rs ids trace nextSide tree
    unfold code at installed
    have atPass:=leftAt installed
    have later:=afterAt installed
    rw [blen] at later
    change At P (sampleAt mode pc) _ at later
    have atSample:=leftAt later
    have atTree:=afterAt later
    rw [native_materialize_query_layer_sides.2] at atTree
    obtain ⟨model,spelled,widths⟩:=ready.names
    obtain ⟨t₁,used,L',ticks,usedMax,pc₁,first,more,model',spell',len',spans',origin,io₁,out₁,heap₁,early₁,peak₁⟩:=
      native_run_parse_pass_with_source_provenance.2 σ w a.B top src last width side mode xs t L ss S P η pc c ready.widths.1
        entry atPass ready.before model spelled widths ready.partition
    let u:=run P η c t₁
    have initialCoins : u.coinPos=c.coinPos := (peak₁ t₁ le_rfl).1
    have interner (j : ℕ) (keep : InternKept top used (u.mem 61).toNat last j) : u.mem j=c.mem j :=
      heap₁ j keep.1 keep.2.1 keep.2.2.1 keep.2.2.2
    obtain ⟨t₂,g,t₂Bound,gImage,pc₂,coin₂,f₂,q₂,e₂,bits₂,bHeap,io₂,out₂,early₂,peak₂⟩:=
      native_materialize_query_layer_sides.1 σ w f N base (u.mem 61).toNat cursor low high journal (sampleAt mode pc)
        (sample mode) ids p perm temp η P u (ready.prepare u used first usedMax initialCoins interner) pc₁ atSample
    let v:=run P η u t₂
    have outEnd : (v.mem 59).toNat=last := by
      have rawEnd := first.2.2.1
      change (u.mem 61).toNat+6*rs.length=last at rawEnd
      have total : ids.length=rs.length := by
        change (pack t rs).1.length=rs.length
        have Eq := registerIds t rs
        rw [←Eq,List.length_map,rowLength]
      exact e₂.trans (by rw [total];exact rawEnd)
    have bitData : bitPlane high nextSide (observe v).mem (namedRows t rs) := by
      intro r hr
      have idMember : r.2∈ids := by
        change r.2∈(pack t rs).1
        rw [←registerIds t rs]
        exact List.mem_map_of_mem hr
      have b := bits₂ r.2 idMember
      rw [initialCoins] at b
      exact b
    have bridgeFrame (j : ℕ) (keep : BridgeKept high ids j) : v.mem j=g.mem j :=
      bHeap _ keep.1 keep.2.1 keep.2.2
    have localBits : bitPlane high
        (NativeMaterializeLayerSide.side (sample mode) perm
          (NativeMaterializeLayerSide.updates (sample mode) p perm temp η ids u.coinPos)) (observe v).mem (namedRows t rs) := by
      rw [initialCoins];exact bitData
    have build:=ready.construct u g v used L' first usedMax initialCoins interner more len' model' spell' spans' origin gImage f₂ q₂ outEnd localBits bridgeFrame
    rw [initialCoins] at build
    obtain ⟨t₃,nodes,done,t₃Bound,spaceBound,oldSubset,pc₃,measured,frame₃,dict₃,heap₃,io₃,out₃,early₃,peak₃⟩:=
      native_preserve_exact_measured_query_build_frame σ w (top+used) (u.mem 61).toNat last f high (turn mode) a width nextSide
        (namedRows t rs) (pack t rs).2 old v build ready.widths.2 P η (treeAt mode pc) pc₂ atTree
    let d:=run P η v t₃
    have endRun : run P η c (t₁+(t₂+t₃))=d := by unfold d v u;rw [consecutive,consecutive]
    have rate : t₁+(t₂+t₃)≤budget mode a width side nextSide xs t := by
      unfold budget
      rw [Nat.add_assoc]
      exact Nat.add_le_add ticks (Nat.add_le_add t₂Bound t₃Bound)
    rw [initialCoins] at coin₂
    refine ⟨t₁+(t₂+t₃),used,nodes,u,g,v,done,L',rate,usedMax,spaceBound,oldSubset,more,len',model',spell',spans',
      endRun ▸ pc₃,endRun ▸ measured,endRun ▸ frame₃,endRun ▸ dict₃,?_,first,initialCoins,origin,gImage,bitData,
      interner,bridgeFrame,endRun ▸ heap₃,?_,?_,?_,?_⟩
    · rw [endRun];exact (peak₃ t₃ le_rfl).1.trans coin₂
    · rw [endRun];exact io₃.trans (io₂.trans io₁)
    · rw [endRun];exact out₃.trans (out₂.trans out₁)
    · intro j lt
      by_cases earlier : j<t₁
      · exact (early₁ _ earlier).2.2
      · by_cases mid : j<t₁+t₂
        · rw [show j=t₁+(j-t₁) by omega,consecutive];exact early₂ _ (by omega)
        · rw [show j=t₁+(t₂+(j-(t₁+t₂))) by omega,consecutive,consecutive];exact early₃ _ (by omega)
    · intro j le
      by_cases earlier : j≤t₁
      · exact (peak₁ j earlier).2.trans (add_le_add_right (ENat.natCast_le_natCast.mpr le) _)
      · by_cases mid : j≤t₁+t₂
        · rw [show j=t₁+(j-t₁) by omega,consecutive]
          calc
            _ ≤ usedCells u+↑t₂ := peak₂ _ (by omega)
            _ ≤ (usedCells c+↑t₁)+↑t₂ := add_le_add (peak₁ t₁ le_rfl).2 le_rfl
            _ ≤ _ := by simp only [Nat.cast_add,←add_assoc];exact le_self_add
        · rw [show j=t₁+(t₂+(j-(t₁+t₂))) by omega,consecutive,consecutive]
          calc
            _ ≤ usedCells v+↑t₃ := (peak₃ _ (by omega)).2
            _ ≤ (usedCells u+↑t₂)+↑t₃ := add_le_add (peak₂ t₂ le_rfl) le_rfl
            _ ≤ ((usedCells c+↑t₁)+↑t₂)+↑t₃ := add_le_add (add_le_add (peak₁ t₁ le_rfl).2 le_rfl) le_rfl
            _ = _ := by simp only [Nat.cast_add,add_assoc]
  · intro mode pc
    unfold code endAt treeAt sampleAt
    simp only [List.length_append,blen]
    have h := native_materialize_query_layer_sides.2 (sample mode) (sampleAt mode pc)
    unfold sampleAt at h
    omega
