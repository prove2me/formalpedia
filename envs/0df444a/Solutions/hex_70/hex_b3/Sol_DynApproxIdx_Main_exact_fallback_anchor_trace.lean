-- Prove2me | solution 1 for DynApproxIdx.Main.exact_fallback_anchor_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:34:15.829623+00:00
-- url     : https://prove2.me/submissions/bd848baf-722a-4a7e-bbcd-e305743c57ec

import Definitions.hex_d9.hex_05.Def_DynApproxIdx_Main_ExactFallbackTrace
import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
open DynBrooks DynApproxIdx.Main ExactFallbackTrace

private theorem occurBound (k : ℕ) (P T : List ℕ) (κ : QKind) (i : ℕ) : i∈queryPositions k P T κ → i  ≤  T.length := by
  cases κ
  · intro h;have hi : i+P.length ≤ T.length := h.1;omega
  · intro h;have hi : i+P.length ≤ T.length := h.1;omega
  · exact fun h=>h.1
  · exact fun h=>h.1

private theorem recordAt (n : ℕ) (A : Finset ℕ) (r : SplitRecord) (h : r∈(trace n A).records) :
    ∃ i∈A,r=(0,0,i) := by
  obtain ⟨i,hi,e⟩:=Finset.mem_image.mp h
  exact ⟨i,hi,e.symm⟩

private theorem whole (m : ℕ) (A : Finset ℕ) : (trace m A).seeds=A := by
  ext i
  constructor
  · intro hi
    obtain ⟨r,rr,hit⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨a,ma,rfl⟩:=recordAt m A r rr
    have e : i=a := Finset.mem_singleton.mp hit
    rwa [e]
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨(0,0,i),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_singleton_self _⟩

private theorem geometry (k m : ℕ) (A : Finset ℕ) : AnchorGeometry k A (trace m A) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r hr;obtain ⟨i,_,rfl⟩:=recordAt m A r hr;change 0 < 1;decide
  · intro r hr;obtain ⟨i,_,rfl⟩:=recordAt m A r hr;change 0 < 1;decide
  · intro r hr;obtain ⟨i,hi,rfl⟩:=recordAt m A r hr;exact hi
  · intro r _;change r.2.2+0 ≤ r.2.2+k;omega
  · intro r _;change r.2.2 ≤ r.2.2+0+k;omega
  · intro r _;change ({r.2.2}:Finset ℕ).card ≤ 4*k+1;simp

private theorem recovery (t m : ℕ) (A : Finset ℕ) (mp : 0 < m) (end_ : ∀a∈A,a ≤ t) :
    RecoveryGeometry t m A (trace m A).seeds (trace m A).raw := by
  rw [whole]
  refine ⟨mp,end_,fun _ h=>h,fun _ h=>.inl h,?_,?_,?_⟩
  · intro i j h;exact (Finset.mem_filter.mp h).1
  · intro i j h
    have eq : j/m=i := (Finset.mem_filter.mp h).2
    omega
  · intro i h;exact Finset.mem_filter.mpr ⟨h,rfl⟩

private theorem transcript (k : ℕ) (P T : List ℕ) (κ : QKind) (mp : 0 < P.length) :
    ∃ (A : Finset ℕ) (τ : AnchorTrace),(A : Set ℕ)=queryPositions k P T κ ∧ AnchorGeometry k A τ ∧
      RecoveryGeometry T.length P.length A τ.seeds τ.raw ∧ ∀out,AnswerOK k P T out κ → TraceOutput T.length P.length κ τ out := by
  classical
  let A := (Finset.range (T.length+1)).filter (fun a=>a∈queryPositions k P T κ)
  let τ := trace P.length A
  have same (i : ℕ) : i∈A ↔ i∈queryPositions k P T κ := by
    simp only [A,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h=>⟨by have a:=occurBound k P T κ i h;omega,h⟩⟩
  have bounded : ∀i∈A,i  ≤  T.length := fun i hi=>occurBound k P T κ i ((same i).mp hi)
  have geom := recovery T.length P.length A mp bounded
  obtain ⟨unique,complete,_,_⟩:=sparse_block_recovery T.length P.length A τ.seeds τ.raw geom
  refine ⟨A,τ,Set.ext same,geometry _ _ _,geom,?_⟩
  intro out ans
  have all (uniqueOut : out.Nodup) (valid : ∀i,i∈out ↔ i∈queryPositions k P T κ) : out.Perm (recoveryOutput T.length P.length τ.seeds τ.raw) :=
    (List.perm_ext_iff_of_nodup uniqueOut unique).mpr (fun i=>(valid i).trans ((same i).symm.trans (complete i).symm))
  have one (pick : (out=[] ∧ queryPositions k P T κ=∅) ∨ ∃i∈queryPositions k P T κ,out=[i]) :
      (out=[] ∧ τ.seeds=∅) ∨ ∃i∈τ.seeds,out=[i] := by
    change (out=[] ∧ (trace P.length A).seeds=∅) ∨ ∃i∈(trace P.length A).seeds,out=[i]
    rw [whole]
    rcases pick with ⟨eq,empty⟩|⟨i,hi,eq⟩
    · refine .inl ⟨eq,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j hj
      have x := (same j).mp hj
      rw [empty] at x
      exact x
    · exact .inr ⟨i,(same i).mpr hi,eq⟩
  cases κ
  · exact one ans
  · exact all ans.1 ans.2
  · exact one ans
  · exact all ans.1 ans.2

theorem solution : ExactFallbackTrace.Spec := by
  refine ⟨transcript,?_⟩
  intro R w ω k s σ i κ P success K F Lpow S pos bad output
  obtain ⟨A,τ,sa,geom,bound,answer⟩:=transcript k P (textAt σ i) κ pos
  exact ⟨A,τ,sa,geom,bound,fun out h=>answer out (output out h),fun good=>False.elim (bad good)⟩
