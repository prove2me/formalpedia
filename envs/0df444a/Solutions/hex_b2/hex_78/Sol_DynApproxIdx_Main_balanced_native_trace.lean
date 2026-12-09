-- Prove2me | solution 1 for DynApproxIdx.Main.balanced_native_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:21:30.951855+00:00
-- url     : https://prove2.me/submissions/917fb3b0-9f1b-44e9-a6b5-0544ea3c969a

import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep

namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement
abbrev validSeg (m : ℕ) (I : Seg) := I.1 < I.2 ∧ I.2 ≤ m
abbrev cells (I : Seg) := List.range' I.1 (I.2-I.1)
abbrev cover (L : List Seg) := L.flatMap cells

theorem firstTrue_spec (p : ℕ → Bool) (lo hi n : ℕ) (hle : lo ≤ hi)
    (hlen : hi+1-lo ≤ 2^n) (hp : p hi=true)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → p a=true → p b=true) :
    let j := firstTrue p lo hi n
    lo ≤ j ∧ j ≤ hi ∧ p j=true ∧ ∀ x, lo ≤ x → x < j → p x=false := by
  induction n generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    have := (show lo=hi by omega)
    simp_all [firstTrue]
  | succ n ih =>
    simp only [firstTrue]
    split
    · rename_i h
      let mid := (lo+hi)/2
      have hmid : lo ≤ mid ∧ mid < hi := by dsimp [mid];omega
      rw [pow_succ] at hlen
      by_cases good : p mid=true
      · rw [if_pos good]
        obtain ⟨hl,hr,hit,least⟩ := ih lo mid hmid.1 (by dsimp [mid]; omega) good
          (by intro a b ha hab hb;exact mono a b ha hab (by omega))
        exact ⟨hl,hr.trans hmid.2.le,hit,least⟩
      · rw [if_neg good]
        obtain ⟨hl,hr,hit,least⟩ := ih (mid+1) hi hmid.2 (by dsimp [mid];omega) hp
          (by intro a b ha hab hb;exact mono a b (by omega) hab hb)
        refine ⟨hmid.1.trans ((Nat.le_succ mid).trans hl),hr,hit,?_⟩
        intro x hx hx'
        by_cases H : x ≤ mid
        · apply Bool.eq_false_iff.mpr
          intro hpx; exact good (mono x mid hx H hmid.2.le hpx)
        · exact least x (by omega) hx'
    · rename_i h
      have : lo=hi := by omega
      simp_all

theorem pivot_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    I.1 < pivot m f I ∧ pivot m f I ≤ I.2 ∧ f I.1 (pivot m f I) = wt f I ∧
    ∀ x, I.1 < x → x < pivot m f I → f I.1 x < wt f I := by
  have powBound : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have N := H.2.2.2.1
  obtain ⟨hl,hr,hf,least⟩ := firstTrue_spec (fun j => decide (wt f I ≤ f I.1 j)) (I.1+1) I.2
    (Nat.clog 2 m) V.1 (by omega) (by simp) (by
      intro a b ha hab hb
      simp only [decide_eq_true_eq]
      exact fun he => he.trans (N I.1 a I.1 b le_rfl (by omega) hab (hb.trans V.2)))
  change I.1+1 ≤ pivot m f I at hl
  change pivot m f I ≤ I.2 at hr
  have high : wt f I ≤ f I.1 (pivot m f I) := of_decide_eq_true hf
  refine ⟨hl,hr,le_antisymm (N _ _ _ _ le_rfl hl hr V.2) high,?_⟩
  intro x hx hx'
  exact lt_of_not_ge (of_decide_eq_false (least x hx hx'))

theorem first_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    ¬canSplit m f (I.1,pivot m f I) := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have V' : validSeg m (I.1,pivot m f I) := ⟨hl,hr.trans V.2⟩
  obtain ⟨hl',hr',hf',_⟩ := pivot_spec H (I.1,pivot m f I) V'
  rintro ⟨Hlt,_⟩
  have loo := least _ hl' Hlt
  change f I.1 (pivot m f (I.1,pivot m f I))=f I.1 (pivot m f I) at hf'
  omega

theorem cells_split (a c b : ℕ) (h1 : a ≤ c) (h2 : c ≤ b) :
    cells (a,c) ++ cells (c,b) = cells (a,b) := by
  change List.range' a (c-a) ++ List.range' c (b-c)=List.range' a (b-a)
  have he : a+1*(c-a)=c := by omega
  have hl : (c-a)+(b-c)=b-a := by omega
  simpa only [he,hl] using (List.range'_append (s:=a) (m:=c-a) (n:=b-c) (step:=1))

theorem keep_cells (a b : ℕ) : cover (keepPiece a b)=cells (a,b) := by
  by_cases h : a < b
  · simp [cover,keepPiece,cells,h]
  · simp [cover,keepPiece,cells,h,show b-a=0 by omega]

theorem smaller_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : 0 < wt f I) (hs : ¬canSplit m f I) :
    (∀ x∈smaller m f I, validSeg m x ∧ wt f x < wt f I) ∧
      (smaller m f I).length ≤ 3 ∧ cover (smaller m f I)=cells I := by
  let p := pivot m f I
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  change I.1 < p at hl; change p ≤ I.2 at hr
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change x∈keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2 at hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · unfold keepPiece at hx
        split at hx
        · rename_i h; obtain rfl := List.mem_singleton.mp hx
          exact ⟨⟨h,by omega⟩,least _ h (by omega)⟩
        · simp at hx
      · obtain rfl := List.mem_singleton.mp hx
        have h1 : p-1 < m := by omega
        have hz := H.2.2.2.2.2 (p-1) h1
        rw [show p-1+1=p by omega] at hz
        exact ⟨⟨by omega,hr.trans V.2⟩,by change f (p-1) p < wt f I; rwa [hz]⟩
    · unfold keepPiece at hx
      split at hx
      · rename_i h; obtain rfl := List.mem_singleton.mp hx
        have upper := H.2.2.2.1 p I.2 I.1 I.2 hl.le h le_rfl V.2
        have ne : f p I.2 ≠ wt f I := fun he => hs ⟨h,he⟩
        exact ⟨⟨h,V.2⟩,lt_of_le_of_ne upper ne⟩
      · simp at hx
  · simp only [smaller,List.length_append,List.length_singleton]
    unfold keepPiece; split <;> split <;> simp
  · change cover (keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2)=cells I
    simp only [cover,List.flatMap_append,List.flatMap_singleton,keep_cells]
    rw [cells_split _ _ _ (by omega) (by omega),cells_split _ _ _ hl.le hr]

theorem zero_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : wt f I=0) (hs : ¬canSplit m f I) :
    I.2=I.1+1 := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have he : pivot m f I=I.1+1 := by
    by_contra hn
    have hh := least (I.1+1) (by omega) (by omega)
    omega
  by_contra h
  have hlt : pivot m f I < I.2 := by omega
  have hsmall := H.2.2.2.1 (pivot m f I) I.2 I.1 I.2 hl.le hlt le_rfl V.2
  exact hs ⟨hlt,by change f (pivot m f I) I.2=f I.1 I.2;change f I.1 I.2=0 at hw;omega⟩

theorem desc_congr {F G : Bins} (v : ℕ) (e : ∀ j<v, F j = G j) :
    descendingBuckets F v = descendingBuckets G v := by
  induction v with
  | zero => rfl
  | succ v ih => simp only [descendingBuckets, e v (by omega), ih (fun j hj => e j (by omega))]

theorem insert_one (F : Bins) (I : Seg) (j v : ℕ) (hj : j<v) :
    (descendingBuckets (Function.update F j (I::F j)) v).Perm (I::descendingBuckets F v) := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases h : v=j
    · subst j
      rw [descendingBuckets, Function.update_self, desc_congr v (G:=F) (fun u hu => Function.update_of_ne (by omega) _ _)]
      exact .refl _
    · simp only [descendingBuckets,Function.update_of_ne h]
      exact ((ih (by omega)).append_left (F v)).trans (List.perm_middle ..)

theorem insert_spec (f : ℕ → ℕ → ℕ) (v : ℕ) (F : Bins) (ps : List Seg)
    (hF : ∀ j < v, ∀ I ∈ F j, wt f I = j) (hp : ∀ I ∈ ps, wt f I < v) :
    (descendingBuckets (insertPieces f F ps) v).Perm (ps ++ descendingBuckets F v) ∧
    ∀ j < v, ∀ I ∈ insertPieces f F ps j, wt f I = j := by
  induction ps generalizing F with
  | nil => exact ⟨.refl _, hF⟩
  | cons I ps ih =>
    let F' := Function.update F (wt f I) (I :: F (wt f I))
    have hb (j) (hj : j<v) : ∀ x∈F' j, wt f x=j := by
      by_cases h : j=wt f I
      · subst j; simp only [F',Function.update_self,List.forall_mem_cons]; exact ⟨trivial,hF _ hj⟩
      · simpa only [F',Function.update_of_ne h] using hF j hj
    obtain ⟨pm,good⟩ := ih F' hb (fun J h => hp _ (.tail _ h))
    refine ⟨pm.trans ?_,good⟩
    have one := insert_one F I (wt f I) v (hp I (by simp))
    exact (one.append_left ps).trans (List.perm_middle ..)

theorem part_perm {m : ℕ} {a b : List Seg} (pm : a.Perm b) (hb : IsIntervalPartition m b) :
    IsIntervalPartition m a := ⟨fun I h => hb.1 I (pm.mem_iff.mp h),(pm.flatMap_right cells).trans hb.2⟩

theorem part_replace {m : ℕ} {I : Seg} {rest ps : List Seg}
    (old : IsIntervalPartition m (I::rest)) (hp : ∀ x∈ps, validSeg m x)
    (hc : cover ps = cells I) : IsIntervalPartition m (ps++rest) := by
  refine ⟨?_,?_⟩
  · intro j h
    rcases List.mem_append.mp h with h|h
    · exact hp j h
    · exact old.1 j (.tail _ h)
  · change (cover (ps++rest)).Perm _
    simpa only [cover,List.flatMap_append,List.flatMap_cons,hc] using old.2

end DynApproxIdx.Main.NativeSweep

namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement

variable {k m lam : ℕ} {f : ℕ → ℕ → ℕ}

theorem move_good {a b n} (inp : IsBMRDInput k m lam f) (s : Good m lam f a.view)
    (move : Move k m f a b n) : Good m lam f b.view := by
  cases move with
  | levelBig | levelSmall | stop | finish => exact s
  | descend v B =>
    obtain ⟨le,part,_,_,weights⟩ := s
    refine ⟨by change v ≤ lam; change v+1 ≤ lam at le; omega,?_,?_,by simp [Cursor.view],?_⟩
    · simpa only [Cursor.view,View.entries,List.nil_append,List.append_nil,descendingBuckets] using part
    · simpa [Cursor.view] using weights v (by simp [Cursor.view])
    · exact fun j hj => weights j (by change j<v at hj; change j<v+1;omega)
  | hold v I T H B _ stop =>
    obtain ⟨le,part,top,stable,bins⟩ := s
    have pm : (T++I::H).Perm ((I::T)++H) := List.perm_middle
    refine ⟨le,part_perm (pm.append_right _) part,(fun J h => top J (pm.mem_iff.mp h)),?_,bins⟩
    exact List.forall_mem_cons.mpr ⟨stop,stable⟩
  | split v I T H B _ yes =>
    let p := pivot m f I
    let L : Seg := (I.1,p)
    let R : Seg := (p,I.2)
    obtain ⟨le,part,top,stable,bins⟩ := s
    have valid := part.1 I (by simp [Cursor.view,View.entries])
    have weight := top I (by simp [Cursor.view])
    change wt f I=v at weight
    obtain ⟨hl,hr,hit,_⟩ := pivot_spec inp I valid
    have ll : validSeg m L := ⟨hl,hr.trans valid.2⟩
    have rr : validSeg m R := ⟨yes.1,valid.2⟩
    have wl : wt f L = v := hit.trans weight
    have wr : wt f R = v := yes.2.trans weight
    have pm : ((R::T) ++ L::H).Perm (L::R::(T++H)) := List.perm_middle
    refine ⟨le,?_,?_,?_,bins⟩
    · apply part_perm (pm.append_right _)
      change IsIntervalPartition m ([L,R] ++ ((T++H)++descendingBuckets B v))
      apply part_replace (I:=I) part
      · simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using And.intro ll rr
      · simp only [cover,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact cells_split I.1 p I.2 hl.le hr
    · intro J h
      have := pm.mem_iff.mp h
      rcases List.mem_cons.mp this with rfl|h
      · exact wl
      rcases List.mem_cons.mp h with rfl|h
      · exact wr
      exact top J (.tail _ h)
    · exact List.forall_mem_cons.mpr ⟨first_stable inp I valid,stable⟩
  | fragment v I H B =>
    obtain ⟨le,part,top,stable,bins⟩ := s
    let ps := smaller m f I
    have valid := part.1 I (by simp [Cursor.view,View.entries])
    have weight := top I (by simp [Cursor.view])
    change wt f I = v+1 at weight
    have hs := stable I (by simp [Cursor.view])
    obtain ⟨hp,_,hc⟩ := smaller_spec inp I valid (by omega) hs
    obtain ⟨pi,bin'⟩ := insert_spec f (v+1) B ps bins (fun j hj => (hp j hj).2.trans_eq weight)
    refine ⟨le,?_,?_,?_,bin'⟩
    · have perm := (pi.append_left H).trans (List.perm_append_comm_assoc H ps (descendingBuckets B (v+1)))
      exact part_perm perm (part_replace part (fun j hj => (hp j hj).1) hc)
    · exact fun j hj => top j (.tail _ hj)
    · exact fun j hj => stable j (.tail _ hj)

def headroom (k n : ℕ) := if n=0 then 0 else k+1-n

def allowance (k : ℕ) : Cursor → ℕ
  | .level v _ => 3*k*v + k
  | .grow v T H _ => 3*k*v + headroom k (T.length + H.length)
  | .lower v H _ => 3*k*(v-1) + k + 2*H.length
  | .report .. => 0

def budget (k : ℕ) : Cursor → ℕ
  | .level v _ => (4*k+10)*(v+1)
  | .grow v _ H _ => (4*k+10)*v + k+3 + (k+1-H.length)
  | .lower v H _ => (4*k+10)*v + H.length + 1
  | .report .. => 0

theorem move_time {a b n} (h : Move k m f a b n) : 0 < n ∧ n+budget k b ≤ budget k a := by
  cases h <;> simp only [budget,List.length_cons,List.length_nil,Nat.sub_zero,Nat.mul_succ] <;> omega

theorem move_space {a b n} (inp : IsBMRDInput k m lam f) (s : Good m lam f a.view)
    (h : Move k m f a b n) : b.view.entries.length + allowance k b ≤ a.view.entries.length + allowance k a := by
  cases h with
  | fragment v I H B =>
    have vi := s.part.1 I (by simp [Cursor.view,View.entries])
    have wtI := s.top I (by simp [Cursor.view]); change wt f I = v+1 at wtI
    have stable := s.stable I (by simp [Cursor.view])
    obtain ⟨good,len,_⟩ := smaller_spec inp I vi (by omega) stable
    obtain ⟨pm,_⟩ := insert_spec f (v+1) B (smaller m f I) s.buckets (fun j hj => (good j hj).2.trans_eq wtI)
    have eq := pm.length_eq
    simp only [List.length_append] at eq
    simp only [allowance,Cursor.view,View.entries,List.length_append,List.length_cons,List.length_nil]
    omega
  | levelBig | levelSmall | stop | finish | descend | hold | split =>
    simp only [Cursor.view,View.entries,allowance,headroom,descendingBuckets,List.length_append,List.length_cons,
      List.length_nil,Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel,Nat.mul_succ]
    all_goals try simp only [List.length_cons] at *
    all_goals (repeat' split_ifs) <;> omega

end DynApproxIdx.Main.NativeSweep

namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement

variable {k m lam : ℕ} {f : ℕ → ℕ → ℕ}

def Legal (k : ℕ) : Cursor → Prop
  | .report _ T H _ => k < T.length + H.length
  | .lower v _ _ => 0 < v
  | _ => True

theorem move_legal {a b n} (e : Move k m f a b n) : Legal k b := by
  cases e <;> simp_all [Legal]

theorem zero_exhausted (inp : IsBMRDInput k m lam f) (H : List Seg) (B : Bins)
    (s : Good m lam f (Cursor.grow 0 [] H B).view) : k < H.length := by
  have p := s.part
  change IsIntervalPartition m (([]++H)++descendingBuckets B 0) at p
  simp only [List.nil_append,descendingBuckets,List.append_nil] at p
  have hlen (L : List Seg) (ones : ∀ i∈L, i.2 = i.1+1) : (cover L).length=L.length := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      have eq := ones i (by simp)
      have rest := ih (fun j hj => ones _ (.tail _ hj))
      change (cells i ++ cover L).length = L.length+1
      simp only [List.length_append,cells,List.length_range',eq,rest]; omega
  have equal := hlen H (fun I hi => zero_stable inp I (p.1 I hi) (s.top I hi) (s.stable I hi))
  have coverLen := p.2.length_eq
  change (cover H).length = (List.range m).length at coverLen
  rw [List.length_range] at coverLen
  have := inp.2.1; omega

theorem progress {a} (inp : IsBMRDInput k m lam f) (s : Good m lam f a.view) (legal : Legal k a) :
    (∃ v T H B, a = .report v T H B) ∨ ∃ b n, Move k m f a b n := by
  cases a with
  | report v T H B => exact .inl ⟨v,T,H,B,rfl⟩
  | level v B =>
    right; by_cases h : k < (B v).length
    · exact ⟨_,_,.levelBig v B h⟩
    · exact ⟨_,_,.levelSmall v B (by omega)⟩
  | grow v T H B =>
    right; by_cases h : k < T.length + H.length
    · exact ⟨_,_,.stop v T H B h⟩
    cases T with
    | nil =>
      cases v with
      | zero => have := zero_exhausted inp H B s; simp_all
      | succ v => exact ⟨_,_,.finish v H B (by simpa using h)⟩
    | cons I T =>
      by_cases good : canSplit m f I
      · exact ⟨_,_,.split v I T H B (by omega) good⟩
      · exact ⟨_,_,.hold v I T H B (by omega) good⟩
  | lower v H B =>
    right; cases v with
    | zero => simp [Legal] at legal
    | succ v =>
      cases H with
      | nil => exact ⟨_,_,.descend v B⟩
      | cons I H => exact ⟨_,_,.fragment v I H B⟩

theorem advance (inp : IsBMRDInput k m lam f) (a : Cursor) (s : Good m lam f a.view) (legal : Legal k a) :
    ∃ v T H B n, let b := Cursor.report v T H B
      Trace k m lam f a b n ∧ Good m lam f b.view ∧ Legal k b ∧ n ≤ budget k a ∧
      b.view.entries.length ≤ a.view.entries.length + allowance k a := by
  rcases progress inp s legal with ⟨v,T,H,B,rfl⟩ | ⟨b,n,e⟩
  · exact ⟨v,T,H,B,0,.refl _,s,legal,by simp [budget],by simp [allowance]⟩
  · have goodNext := move_good inp s e
    have tim := move_time e
    have size := move_space inp s e
    obtain ⟨v,T,H,B,u,path,good,done,ticks,len⟩ := advance inp b goodNext (move_legal e)
    exact ⟨v,T,H,B,n+u,.step s goodNext e path,good,done,by omega,by omega⟩
termination_by budget k a
decreasing_by omega

theorem desc_sorted (f : ℕ → ℕ → ℕ) (B : Bins) (v : ℕ)
    (wtB : ∀ j<v, ∀ I∈B j, wt f I=j) :
    (∀ I∈descendingBuckets B v, wt f I<v) ∧
    (descendingBuckets B v).Pairwise (fun i j => wt f j ≤ wt f i) := by
  induction v with
  | zero => simp [descendingBuckets]
  | succ v ih =>
    have val := wtB v v.lt_succ_self
    obtain ⟨low,ord⟩ := ih (fun j hj => wtB j (by omega))
    constructor
    · intro I h
      rcases List.mem_append.mp h with h | h
      · rw [val _ h]; omega
      · have := low _ h; omega
    · apply List.pairwise_append.mpr
      exact ⟨List.pairwise_of_forall_mem_list (fun i hi j hj => by rw [val _ hi,val _ hj]),ord,
        fun i hi j hj => by change wt f j ≤ wt f i; rw [val _ hi]; exact (low j hj).le⟩

theorem report_correct (v : ℕ) (T H : List Seg) (B : Bins)
    (s : Good m lam f (Cursor.report v T H B).view) (done : k < T.length+H.length) :
    IsBMRDOutput k m f ((H++T)++descendingBuckets B v) v := by
  let top := H++T
  let R := descendingBuckets B v
  have pm : top.Perm (T++H) := List.perm_append_comm
  have weights : ∀ i∈top, wt f i=v := fun i h => s.top i (pm.mem_iff.mp h)
  have len : k < top.length := by simp [top]; omega
  obtain ⟨low,ord⟩ := desc_sorted f B v s.buckets
  refine ⟨part_perm (pm.append_right R) s.part,by simp [List.length_append];omega,?_,?_⟩
  · intro j hj
    have h : j < top.length := by omega
    change wt f ((top ++ R).getD j (0,0)) = v
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left h,List.getElem?_eq_getElem h,Option.getD_some] using
      (weights top[j] (List.getElem_mem ..))
  · apply List.Pairwise.isChain
    apply List.pairwise_append.mpr
    exact ⟨List.pairwise_of_forall_mem_list (fun i hi j hj => by change wt f j ≤ wt f i; rw [weights _ hi,weights _ hj]),
      ord, fun i hi j hj => by change wt f j ≤ wt f i; rw [weights _ hi]; exact (low j hj).le⟩

theorem initial_entries (m : ℕ) (f : ℕ → ℕ → ℕ) : (initial m f).view.entries = [(0,m)] := by
  let F : Bins := fun j => if j = f 0 m then [(0,m)] else []
  have empty (v : ℕ) : descendingBuckets (fun _ => []) v = [] := by induction v <;> simp_all [descendingBuckets]
  have tails : descendingBuckets F (f 0 m) = [] :=
    (desc_congr _ (G:=fun _ => []) (fun j hj => if_neg (by omega))).trans (empty _)
  change (F (f 0 m) ++ []) ++ descendingBuckets F (f 0 m) = _
  simp [tails,F]

theorem initial_good (inp : IsBMRDInput k m lam f) : Good m lam f (initial m f).view := by
  have mpos := lt_trans inp.1 inp.2.1
  refine ⟨inp.2.2.2.2.1 _ _ mpos le_rfl,?_,?_,by simp [initial,Cursor.view],?_⟩
  · rw [initial_entries]
    exact ⟨by simpa using mpos,by simp [cells,List.range_eq_range']⟩
  · simp [initial,Cursor.view,wt]
  · intro j hj
    change j < f 0 m at hj
    simp [initial,Cursor.view,show j ≠ f 0 m by omega]

end DynApproxIdx.Main.NativeSweep

open DynApproxIdx.Main DynApproxIdx.Main.NativeSweep

theorem solution {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (inp : IsBMRDInput k m lam f) :
    ∃ v T H B n, let b := Cursor.report v T H B
      Trace k m lam f (initial m f) b n ∧ Good m lam f b.view ∧
      IsBMRDOutput k m f ((H++T)++descendingBuckets B v) v ∧
      ((H++T)++descendingBuckets B v).length ≤ 5*k*lam ∧ n ≤ (4*k+10)*(lam+1) := by
  obtain ⟨v,T,H,B,n,p,good,done,ticks,size⟩ := advance inp _ (initial_good inp) (by trivial)
  refine ⟨v,T,H,B,n,p,good,report_correct v T H B good done,?_,?_⟩
  · rw [initial_entries] at size
    change (T++H++descendingBuckets B v).length ≤ 1 + (3*k*(f 0 m)+k) at size
    have hi := inp.2.2.2.2.1 0 m (lt_trans inp.1 inp.2.1) le_rfl
    have bound := Nat.mul_le_mul_left (3*k) hi
    have kpos := inp.1
    have kl := Nat.le_mul_of_pos_right k inp.2.2.1
    simp only [List.length_append] at size ⊢
    simp only [Nat.mul_assoc] at size bound ⊢
    omega
  · exact ticks.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (initial_good inp).bound))

