-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_frontier_under_partition_agreement
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:00:56.772768+00:00
-- url     : https://prove2.me/submissions/8686e09a-07fd-45ca-9d24-ff93d385185f

import Definitions.hex_33.hex_62.Def_DynApproxIdx_Main_NativeFringePartitionAgreement
open DynApproxIdx.Main RangeTree.RAM NativeContextRead NativeFragmentEndpoint NativeSubstringLayerSplit SubstringFringeView NativeParseInfo
open NativeFringePartitionAgreement MeasuredParseEndpoints IndexedFragmentKeys NativeOrderedLookup SignatureArena
set_option maxHeartbeats 2600000
private theorem appendL {S T xs ys} (h : agrees S T (xs++ys)) : agrees S T xs := fun x hx=>h x (List.mem_append_left _ hx)
private theorem appendR {S T xs ys} (h : agrees S T (xs++ys)) : agrees S T ys := fun x hx=>h x (List.mem_append_right _ hx)
private theorem sub {S T xs ys} (h : agrees S T xs) (le:ys⊆xs) : agrees S T ys := fun x hx=>h x (le hx)

private theorem half (S T : Finset ParseSymbol) (xs : List ParseSymbol) (h:agrees S T xs) : halfLevel S xs=halfLevel T xs := by
  induction xs using halfLevel.induct S with
  | case1 =>rfl
  | case2 x=>rfl
  | case3 x y xs good ih=>
    have h1:=h x List.mem_cons_self
    have h2:=h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have g : x∈T ∧ y∉T := ⟨h1.mp good.1,fun v=>good.2 (h2.mpr v)⟩
    simp only [halfLevel,if_pos good,if_pos g]
    exact congrArg (.pair x y :: ·) (ih (sub h (fun _ q=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))
  | case4 x y xs bad ih=>
    have h1:=h x List.mem_cons_self
    have h2:=h y (List.mem_cons_of_mem _ List.mem_cons_self)
    have g : ¬(x∈T ∧ y∉T) := fun v=>bad ⟨h1.mpr v.1,fun h=>v.2 (h2.mp h)⟩
    simp only [halfLevel,if_neg bad,if_neg g]
    exact congrArg (x :: ·) (ih (sub h (fun _ q=>List.mem_cons_of_mem _ q)))

private theorem clip (S T : Finset ParseSymbol) (rev : Bool) (xs : List ParseSymbol) (h:agrees S T xs) :
    clipFragmentEnd (.half S) rev xs=clipFragmentEnd (.half T) rev xs := by
  cases xs with
  | nil=>rfl
  | cons x xs=>
    have membership:=h x List.mem_cons_self
    cases rev <;> simp [clipFragmentEnd,membership]

private theorem clipSubset (S : Finset ParseSymbol) (rev : Bool) (xs : List ParseSymbol) :
    (clipFragmentEnd (.half S) rev xs).2⊆xs := by
  cases xs with
  | nil=>exact List.Subset.refl _
  | cons x xs=>cases rev <;> by_cases h:x∈S <;> simp [clipFragmentEnd,h,List.subset_cons_self]

private theorem cut (S T : Finset ParseSymbol) (xs : List ParseSymbol) (h:agrees S T xs) :
    fragmentCut (.half S) xs=fragmentCut (.half T) xs := by
  have inv : ((clipFragmentEnd (.half T) false xs).2.reverse)⊆xs :=
    fun x hx=>clipSubset T false xs (List.mem_reverse.mp hx)
  unfold fragmentCut
  rw [clip S T false xs h]
  cases eq:clipFragmentEnd (.half T) false xs with
  | mk a b=>
    change (let (r,m):=clipFragmentEnd (.half S) true b.reverse;FragmentCut.mk a m.reverse r) =
      (let (r,m):=clipFragmentEnd (.half T) true b.reverse;FragmentCut.mk a m.reverse r)
    rw [eq] at inv
    rw [clip S T true _ (sub h inv)]

private theorem firstSideEq {S T : Finset ParseSymbol} {xs : List ParseSymbol} (h:agrees S T xs)
    (x : Option ParseSymbol) (mem:∀a,x=some a→a∈xs) :
    (x.map (NativeParseInfo.flag (.half S))).getD 0=(x.map (NativeParseInfo.flag (.half T))).getD 0 := by
  cases x with
  | none=>rfl
  | some a=>simp [NativeParseInfo.flag,h a (mem a rfl)]

private theorem measured (S T : Finset ParseSymbol) (name : ParseSymbol→ℕ) (xs : List ParseSymbol) (h:agrees S T xs) :
    numeric (.half S) name xs=numeric (.half T) name xs := by
  have left := firstSideEq h xs.head? (fun x hx=>List.mem_of_mem_head? (by simp [hx]))
  have right := firstSideEq h xs.getLast? (fun x hx=>List.mem_of_mem_getLast? (by simp [hx]))
  unfold numeric NativeParseInfo.encode info
  change Summary.mk xs.length _ ((halfLevel S xs).length) _ _ _ _ _ _ =
    Summary.mk xs.length _ ((halfLevel T xs).length) _ _ _ _ _ _
  rw [half S T xs h,left,right]

private theorem tree {R C q root : ℕ} {s : NatState} (S T : Finset ParseSymbol) (name : ParseSymbol→ℕ) (decode : ℕ→ParseSymbol) (t : Bin)
    (h:agrees S T (word decode t))
    (current:treeAt R C q (fun a=>numeric (.half S) name (word decode a)) s.mem root t) :
    treeAt R C q (fun a=>numeric (.half T) name (word decode a)) s.mem root t := by
  induction t generalizing root with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=current
    have eq:=measured S T name _ h
    refine ⟨pl,ph,cl,ch,?_,?_,?_,trivial⟩
    · simpa only [←eq] using record
    · simpa only [←eq] using eqc
    · simpa only [←eq] using small
  | fork deg a b la lb =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=current
    have eq:=measured S T name _ h
    refine ⟨pl,ph,cl,ch,?_,?_,?_,la (appendL h) h1,lb (appendR h) h2⟩
    · simpa only [←eq] using record
    · simpa only [←eq] using eqc
    · simpa only [←eq] using small

theorem solution : NativeFringePartitionAgreement.Spec := by
  refine ⟨half,?_,?_,?_⟩
  · intro R C q root S T name decode t s h fr
    cases t with
    | none=>trivial
    | some a=>exact ⟨tree (s:=s) S T name decode a h fr.1,fr.2⟩
  · intro S T xs v lp rp h
    have H (rev : Bool) (ys : List ParseSymbol) (l:ys⊆xs) :
        fragmentHold (.half S) rev ys=fragmentHold (.half T) rev ys := by
      unfold fragmentHold;rw [clip _ _ _ _ (sub h l)]
    have left : lookupLeftCut (.half S) xs v.first=lookupLeftCut (.half T) xs v.first := by
      unfold lookupLeftCut
      rw [H _ _ (fun x hx=>List.mem_of_mem_drop hx)]
      exact congrArg List.length (half _ _ _ (sub h (fun x hx=>List.mem_of_mem_take hx)))
    have right : lookupRightCut (.half S) xs v.stop=lookupRightCut (.half T) xs v.stop := by
      unfold lookupRightCut
      rw [H _ _ (fun x hx=>List.mem_of_mem_take (List.mem_reverse.mp hx))]
      exact congrArg List.length (half _ _ _ (sub h (fun x hx=>List.mem_of_mem_take hx)))
    have hslice : layerSlice xs v.first v.stop ⊆ xs := by
      intro x hx
      exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    have cutEq:=cut S T (layerSlice xs v.first v.stop) (sub h hslice)
    unfold tasks
    dsimp only
    rw [cutEq,left,right]
  · intro S T a h
    exact half _ _ _ h
