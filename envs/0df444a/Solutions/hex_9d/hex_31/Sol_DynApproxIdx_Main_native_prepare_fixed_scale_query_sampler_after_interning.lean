-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_fixed_scale_query_sampler_after_interning
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:35:13.99075+00:00
-- url     : https://prove2.me/submissions/b271254a-1e2e-470b-b17c-ee3cddcfa817

import Definitions.hex_ba.hex_bb.Def_DynApproxIdx_Main_NativePrepareFixedScaleQuerySampler
import Theorems.hex_83.hex_c9.Thm_DynApproxIdx_Main_native_ready_fixed_scale_query_sampler
import Theorems.hex_b2.hex_70.Thm_DynApproxIdx_Main_native_ready_separated_query_side_transfer
import Theorems.hex_2a.hex_95.Thm_DynApproxIdx_Main_native_prepare_substring_pass_input
import Theorems.hex_15.hex_33.Thm_DynApproxIdx_Main_native_bind_separated_query_side_planes
import Theorems.hex_72.hex_69.Thm_DynApproxIdx_Main_fixed_scale_query_arena_geometry

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativePrepareFixedScaleQuerySampler
open DynApproxIdx.Main.NativeRunFramedQueryLayer (sample InternKept)
open DynApproxIdx.Main.NativeBindBridgedQueryLayout (high buffers rawEnd)
open DynApproxIdx.Main.NativeNumericFormation (items Pass)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NumericParsePass (pack)
open DynApproxIdx.Main.NativeLazyParseSide (cached cell)
open DynApproxIdx.Main.FixedScaleQueryArena (frame top limit directory planes journal packets work sourceA sourceB)
open DynApproxIdx.Main.SignatureArena (observe placed encode)
set_option maxHeartbeats 3200000

private theorem cachedSame {w N side flags : ℕ} {m n : ℕ→BitVec w} {known : NativeLazyParseSide.Cache}
    (prior : cached m side flags N known) (sameS : ∀i < N,n (side+i)=m (side+i))
    (sameF : ∀i < N,n (flags+i)=m (flags+i)) : cached n side flags N known := by
  intro i hi
  have as := sameS i hi
  have af := sameF i hi
  have value := prior i hi
  unfold cell at value ⊢
  cases h : known i <;> rw [as,af] <;> simpa [h] using value

private theorem lengths (t : OrderedNameTable.Table) (rs : List NumericParsePass.Item) :
    (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons a rest ih => simp [pack, ih]

private theorem regsAbove (i : ℕ) (hi : 128 ≤ i ∨ i=63) : i∉NativeInternedParsePass.registers := by
  simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,SignatureArena.internRegs,
    SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega

theorem solution : NativePrepareFixedScaleQuerySampler.Spec := by
  intro σ w B U H N j lo logPtr mode width side xs t perm temp η c initial f last p ids u used after usedCap preserved
  let R:=cap σ
  let V:=limit U H
  let q:=(u.mem 61).toNat
  let low:=work U N j
  let cur:=packets U N H
  let hi:=high U H N j
  let base:=journal U H
  let n:=ids.length
  obtain ⟨uLarge,nCap,jCap,fFit⟩:=initial.size
  obtain ⟨loFloor,space⟩:=initial.source
  obtain ⟨lenCap,lenNames,nameFit⟩:=initial.measured
  change 6*n ≤ U at lenCap
  change n ≤ N at lenNames
  obtain ⟨logFloor,logSpace⟩:=initial.journalAt
  obtain ⟨samplerWidth,bridgeWidth⟩:=initial.word
  obtain ⟨frameAt,highAt,lowAt,logAt,words⟩:=initial.controls
  obtain ⟨cacheP,cacheT⟩:=initial.caches
  obtain ⟨touchedTop,lastAt,widthSpan,dictionary,descriptor⟩:=after
  have lastEq : q+6*n=last := by
    have lengthEq : n=(items mode side xs).length := lengths t _
    change q+6*(items mode side xs).length=last at widthSpan
    rw [lengthEq]
    exact widthSpan
  have VU : U ≤ V := by unfold V limit;omega
  have nFit : N ≤ U := by
    have mul := Nat.mul_le_mul_right N (by omega : 1≤16*(H+1))
    simp at mul;omega
  have baseFloor : 128 ≤ base := by unfold base journal NativePermanentEditLayout.inverse;omega
  have fFloor : 128 ≤ f := by unfold f frame;omega
  have topEnd : lo+used≤V := by change lo+wordCharge (OrderedNameTable.count t+xs.length)*xs.length≤V at space;omega
  have topLo : top U H ≤ V := by unfold top V limit;omega
  have fEq : f=80*V := rfl
  have firstQ : buffers U H mode≤ q := by
    change q+6*n=buffers U H mode+U at lastEq
    omega
  have qHigh : 76*V ≤ q := by cases mode <;> simp only [buffers,sourceA,sourceB] at firstQ <;> omega
  have finalBound : last≤ f := by
    unfold last rawEnd buffers sourceA sourceB
    cases mode <;> dsimp <;> omega
  have lastFit : last<R := by omega
  have capOne : 1 < R := by unfold R cap;have := Nat.le_self_pow (by decide : 8≠0) (σ+3);omega
  have geom := fixed_scale_query_arena_geometry R 0 U H N 0 j (j/2) uLarge nCap jCap (by omega) fFit
    (by omega) capOne
  obtain ⟨layout,lowFloor,lowCap,curCap,logCap,⟨permEnd,permFlagEnd,tempEnd,tempFlagEnd⟩,_,_⟩:=geom
  change TemporarySideJournal.Layout R N base p at layout
  change p.persistentSide+N≤top U H at permEnd
  change p.persistentFlag+N≤top U H at permFlagEnd
  change p.querySide+N≤top U H at tempEnd
  change p.queryFlag+N≤top U H at tempFlagEnd
  change cur+3*N≤p.persistentSide at curCap
  change low+N≤cur at lowCap
  have boundHigh := native_bind_separated_query_side_planes.2.2 U H N j uLarge nCap jCap
  change FixedScaleQueryArena.jobs U H+V≤ hi ∧ hi+N≤directory U H ∧ cur+3*N≤ hi at boundHigh
  have memPast (i : ℕ) (lo' : 128 ≤ i) (past : i< lo) : u.mem i=c.mem i :=
    preserved i ⟨.inr lo',regsAbove _ (.inl lo'),.inl past,.inl (by omega)⟩
  have memFrame (i : ℕ) (past : f≤ i) : u.mem i=c.mem i :=
    preserved i ⟨.inr (by omega),regsAbove _ (.inl (by omega)),.inr (by omega),.inr (by omega)⟩
  have r63 : (u.mem 63).toNat=f := by
    have eq := preserved 63 ⟨.inl (by decide),regsAbove _ (.inr rfl),.inl (by omega),.inl (by omega)⟩
    exact (congrArg BitVec.toNat eq).trans frameAt
  have dictFit : (u.mem 50).toNat<R := by
    cases h : (pack t (items mode side xs)).2 with
    | none =>
      rw [h] at dictionary
      change (u.mem 50).toNat=0 at dictionary
      omega
    | some tree =>
      rw [h] at dictionary
      change placed B R (lo+used) (observe u).mem (u.mem 50).toNat (encode tree) at dictionary
      unfold placed at dictionary
      have ptr := dictionary.2.1
      omega
  have pLow : 128 ≤ p.persistentSide ∧ 128 ≤ p.persistentFlag ∧ 128 ≤ p.querySide ∧ 128 ≤ p.queryFlag := by
    obtain ⟨floor,next,third,last,_,_⟩:=layout
    omega
  have permSafe : cached u.mem p.persistentSide p.persistentFlag N perm :=
    cachedSame cacheP (fun i hi=>memPast _ (by have := pLow.1;omega) (by omega))
      (fun i hi=>memPast _ (by have := pLow.2.1;omega) (by omega))
  have tempSafe : cached u.mem p.querySide p.queryFlag N temp :=
    cachedSame cacheT (fun i hi=>memPast _ (by have := pLow.2.2.1;omega) (by omega))
      (fun i hi=>memPast _ (by have := pLow.2.2.2;omega) (by omega))
  have handle := native_prepare_substring_pass_input.2.2.2 width t (items mode side xs) (observe u).mem q descriptor
  have boundReady : NativeReadyBridgedSide.Layout R f N q cur low hi logPtr p ids := by
    refine ⟨⟨lowFloor,by unfold FixedScaleQueryArena.jobs at boundHigh;omega,by omega,fFloor,by omega⟩,
      ⟨by omega,by unfold directory at boundHigh;omega,by rw [lastEq];exact finalBound⟩,
      ⟨by omega,by unfold FixedScaleQueryArena.jobs at boundHigh;omega,
       by unfold FixedScaleQueryArena.jobs at boundHigh;omega,by unfold FixedScaleQueryArena.jobs at boundHigh;omega⟩,nameFit⟩
  refine native_ready_separated_query_side_transfer.2 σ w f N base q cur low hi logPtr (sample mode) ids p perm temp η u
    boundReady r63 ?_ ?_ ?_ rfl ?_ handle permSafe tempSafe ?_ bridgeWidth
  · exact (congrArg BitVec.toNat (memFrame f le_rfl)).trans highAt
  · exact (congrArg BitVec.toNat (memFrame (f+15) (by omega))).trans lowAt
  · exact (congrArg BitVec.toNat (memFrame (f+16) (by omega))).trans logAt
  · exact lastAt.trans lastEq.symm
  · intro _
    apply native_ready_fixed_scale_query_sampler σ w U H N j q logPtr mode ids perm temp u
    exact ⟨initial.size,⟨firstQ,lastEq⟩,⟨lenNames,nameFit⟩,initial.journalAt,samplerWidth,
      ⟨r63,rfl,lastAt,(by change (u.mem 6).toNat=lo+used at touchedTop;omega),dictFit⟩,fun i h=>
        (congrArg BitVec.toNat (memFrame _ (by omega))).trans (words i h),handle,permSafe,tempSafe⟩
