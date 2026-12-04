-- Prove2me | solution 1 for VHC.dodgson_ccdc_construction_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T05:20:32.01567+00:00
-- url     : https://prove2.me/submissions/38b99c7a-3d71-4658-8676-95bf35b093d9

import Definitions.hex_82.hex_8c.Def_VHC_DodControl
import Mathlib.Data.List.GetD
import Definitions.hex_52.hex_31.Def_VHC_VCMA
import Definitions.hex_c4.hex_3d.Def_VHC_KemCCAC
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible
import Mathlib.Data.Nat.Pairing
import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
import Mathlib.Data.List.Perm.Subperm
import Definitions.hex_9a.hex_38.Def_BudgetCoreExchange_QSAT2
import Mathlib.Data.List.FinRange


namespace VHC.VCMAWord
open BudgetCoreExchange
abbrev RawLit := ℕ × ℕ × ℕ
abbrev Term := List RawLit
abbrev Terms := List Term
abbrev Formula := ℕ × ℕ × Terms
abbrev Graph := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ
/-- Raw fields are the variable kind, the variable index, and the sign. -/
def literal {n m : ℕ} (l : Lit n m) : RawLit := match l.1 with
  | .inl i => (0,i.val,l.2.toNat)
  | .inr j => (1,j.val,l.2.toNat)
def forget (φ : DNF) : Formula := (φ.n,φ.m,φ.terms.map (List.map literal))
def varCodes (n m : ℕ) := (List.range n).map (Nat.pair 0) ++ (List.range m).map (Nat.pair 1)
def lit (v b : ℕ) := Nat.pair 0 (Nat.pair v b)
def prime (v b : ℕ) := Nat.pair 4 (Nat.pair v b)
def opposite (l : RawLit) := lit (Nat.pair l.1 l.2.1) (if l.2.2=0 then 1 else 0)
def gverts (l : Term) (a : ℕ) := VCMA.dV a :: (List.range l.length).map (VCMA.cV a)
def ledges (a : ℕ) (l : Term) (u : ℕ) :=
  (VCMA.cV a u,VCMA.dV a) :: (VCMA.cV a u,opposite (l.getD u (0,0,0))) ::
    ((List.range l.length).filter (fun j => u<j)).map (fun j => (VCMA.cV a u,VCMA.cV a j))
def gedges (l : Term) (a : ℕ) :=
  (VCMA.dV a,VCMA.hatV) :: (List.range l.length).flatMap (ledges a l)
def main (n m : ℕ) (ts : Terms) :=
  (varCodes n m).flatMap (fun v => [lit v 1, lit v 0]) ++ [VCMA.hatV] ++
    (List.range ts.length).flatMap (fun a => gverts (ts.getD a []) a)
def added (n : ℕ) := (List.range n).flatMap (fun i => [prime i 1, prime i 0])
def edgeList (n m : ℕ) (ts : Terms) :=
  (varCodes n m).map (fun v => (lit v 1,lit v 0)) ++
    (List.range n).flatMap (fun i => [(prime i 1,lit (Nat.pair 0 i) 1),(prime i 0,lit (Nat.pair 0 i) 0)]) ++
    (List.range ts.length).flatMap (fun a => gedges (ts.getD a []) a)
def graph (x : Formula) : Graph := (main x.1 x.2.1 x.2.2,added x.1,edgeList x.1 x.2.1 x.2.2,x.1,VCMA.hatV)

private theorem vars (φ : DNF) : (VCMA.vars φ).map VCMA.varCode=varCodes φ.n φ.m := by
  unfold VCMA.vars varCodes
  rw [←List.map_coe_finRange_eq_range (n := φ.n),←List.map_coe_finRange_eq_range (n := φ.m)]
  simp only [List.map_append,List.map_map]
  rfl

private theorem opp {n m : ℕ} (l : Lit n m) : opposite (literal l)=VCMA.litV l.1 (!l.2) := by
  rcases l with ⟨v,b⟩; cases v <;> cases b <;> rfl

private theorem blockE (φ : DNF) (a : Fin φ.terms.length) :
    gedges ((VCMA.term φ a).map literal) a=VCMA.gadgetE φ a := by
  let t := VCMA.term φ a
  change gedges (t.map literal) a=_
  unfold gedges VCMA.gadgetE
  simp only [List.length_map]
  congr 1
  rw [← List.map_coe_finRange_eq_range (n := t.length),List.flatMap_map]
  apply congrArg (fun f => (List.finRange t.length).flatMap f)
  funext i
  change ledges a (t.map literal) i=_
  have atI : (t.map literal).getD i (0,0,0)=literal t[i] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  simp only [ledges,atI,opp,List.length_map]
  congr 1; congr 1
  rw [← List.map_coe_finRange_eq_range (n := t.length),List.filter_map,List.map_map]
  rfl

theorem agrees (φ : DNF) : graph (forget φ)=VCMA.inst φ := by
  have idx (i : Fin φ.terms.length) :
      (φ.terms.map (List.map literal)).getD i []=(VCMA.term φ i).map literal := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]; rfl
  have vertices : main φ.n φ.m (φ.terms.map (List.map literal))=VCMA.mainV φ := by
    unfold main VCMA.mainV
    rw [←vars,List.flatMap_map,List.length_map,←List.map_coe_finRange_eq_range (n := φ.terms.length),List.flatMap_map]
    simp only [Function.comp_apply,idx,gverts,VCMA.gadgetV,List.length_map]
    rfl
  have primes : added φ.n=VCMA.primes φ := by
    unfold added VCMA.primes; rw [←List.map_coe_finRange_eq_range,List.flatMap_map]; rfl
  have es : edgeList φ.n φ.m (φ.terms.map (List.map literal))=VCMA.edges φ := by
    unfold edgeList VCMA.edges
    rw [←vars,List.map_map,←List.map_coe_finRange_eq_range (n := φ.n),List.flatMap_map,List.length_map,
      ←List.map_coe_finRange_eq_range (n := φ.terms.length),List.flatMap_map]
    simp only [Function.comp_apply,idx,blockE]
    rfl
  exact Prod.ext vertices (Prod.ext primes (Prod.ext es rfl))
end VHC.VCMAWord


namespace VHC.DodgsonConstruction
open VCMAWord
abbrev I := ℕ × ℕ
def name (tag i j : ℕ) := Nat.pair tag (Nat.pair i j)
def p := name 0 0 0
def q := name 1 0 0
def blocker (v b : ℕ) := name 2 v b
def gate (v j : ℕ) := name 3 v j
def clause (i : ℕ) := name 4 i 0
def token (o : I) := name 5 o.1 o.2
def marker (v : ℕ) := name 6 v 0
def pFill (i : ℕ) := name 7 i 0
def qFill (i : ℕ) := name 8 i 0
def referee (i : ℕ) := name 9 i 0
def guard (bank i : ℕ) := name 10 bank i

def occs (x : Formula) : List I :=
  (List.range x.2.2.length).flatMap (fun i => (List.range (x.2.2.getD i []).length).map (fun j => (i,j)))
def raw (x : Formula) (o : I) : RawLit := (x.2.2.getD o.1 []).getD o.2 (0,0,0)
def yOcc (x : Formula) := (occs x).filter (fun o => decide ((raw x o).1=1))
def copies (x : Formula) := 3*x.1+1
def blockers (x : Formula) := (List.range x.1).flatMap (fun i => [blocker i 0,blocker i 1])
def gates (x : Formula) := (List.range x.1).flatMap (fun i => (List.range (copies x)).map (gate i))
def refs (x : Formula) := (List.range (x.1+1)).map referee
def coreQ (x : Formula) := (List.range x.2.2.length).map clause ++ (yOcc x).map token ++ (List.range x.2.1).map marker
def fillsP (x : Formula) := (List.range ((coreQ x).length+(refs x).length+2)).map pFill
def fillsQ (x : Formula) := (List.range ((gates x).length+1)).map qFill
def targetsP (x : Formula) := gates x ++ fillsP x
def targetsQ (x : Formula) := coreQ x ++ fillsQ x
/-- The preferred candidate must also pass the rival once. The rival must pass the preferred candidate and each referee once. -/
def bound (x : Formula) := (targetsP x).length+1
def bank (x : Formula) (j : ℕ) := (List.range (bound x+x.1+4)).map (guard j)
def ordinary (x : Formula) := blockers x ++ targetsP x ++ targetsQ x ++ ((List.range 4).flatMap (bank x))
def base (x : Formula) := bank x 0 ++ [p] ++ bank x 1 ++ [q] ++ bank x 2 ++
  refs x ++ blockers x ++ targetsP x ++ targetsQ x ++ bank x 3
def occurrenceMenu (x : Formula) (o : I) : List ℕ :=
  let l := raw x o
  [if l.1=0 then blocker l.2.1 l.2.2 else token o,clause o.1]
def variableMenu (x : Formula) (v b : ℕ) :=
  ((yOcc x).filter (fun o => decide (raw x o=(1,v,b)))).map token ++ [marker v]
def menusP (x : Formula) : List (List ℕ) :=
  (List.range x.1).flatMap (fun i => (List.range (copies x)).flatMap (fun j =>
    [[blocker i 0,gate i j],[blocker i 1,gate i j]])) ++ (fillsP x).map (fun c => [c])
def menusQ (x : Formula) : List (List ℕ) :=
  (occs x).map (occurrenceMenu x) ++ (List.range x.2.1).flatMap (fun v =>
    [variableMenu x v 0,variableMenu x v 1]) ++ (fillsQ x).map (fun c => [c])
def ballot (names : List ℕ) (preferred : ℕ) (upward : List ℕ) : List ℕ :=
  upward.reverse ++ [preferred] ++ names.filter (fun a => a≠preferred ∧ a∉upward)
def rows (x : Formula) : List (List ℕ) :=
  (menusP x).map (ballot (base x) p) ++ (menusQ x).map (ballot (base x) q) ++
    [ballot (base x) q [p]] ++ (refs x).map (fun d => ballot (base x) q [d])
def edges (x : Formula) : List (ℕ × ℕ) :=
  let o := ordinary x
  let ds := refs x
  ((o.filter (fun a => a∉targetsP x)).map (fun a => (p,a))) ++
  ((o.filter (fun a => a∉targetsQ x)).map (fun a => (q,a))) ++
  ds.flatMap (fun d => List.replicate (bound x-2) (p,d)) ++
  ds.flatMap (fun d => o.flatMap (fun a => List.replicate (bound x) (d,a))) ++
  (ds.product ds).filter (fun e => decide (e.1 < e.2))
def votes (x : Formula) := (rows x).flatMap (fun v => [v,v.reverse]) ++ Kem.mcVotes (base x) (edges x)
def addition (x : Formula) := ((base x).filter (fun a => a∉blockers x),blockers x,votes x,2*x.1,p)
def deletion (x : Formula) := (base x,votes x,x.1,p)
theorem score_gap (x : Formula) : (targetsQ x).length+(refs x).length+1+1=bound x := by
  simp only [bound,targetsP,targetsQ,fillsP,fillsQ,List.length_append,List.length_map,List.length_range] <;> omega
theorem referee_budget (x : Formula) : 3 ≤ bound x := by
  simp only [bound,targetsP,fillsP,List.length_append,List.length_map,List.length_range] <;> omega
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord
private abbrev Names := List ℕ
theorem name_eq {a i j b u v : ℕ} : name a i j=name b u v ↔ a=b ∧ i=u ∧ j=v := by simp [name,Nat.pair_eq_pair]
def region (c : ℕ) := if c.unpair.1=10 then 10+c.unpair.2.unpair.1 else c.unpair.1
def Tagged (r : ℕ) (l : Names) := l.Nodup ∧ ∀ c∈l, region c=r
private theorem rangeTag (t n : ℕ) (ne : t≠10) :
    Tagged t ((List.range n).map (fun i => name t i 0)) := by
  refine ⟨List.nodup_range.map (fun a b h => (name_eq.mp h).2.1),?_⟩
  rintro _ h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [region,name,ne]
private theorem fiber (I : Names) (J : ℕ → Names) (hI : I.Nodup) (hJ : ∀ i, (J i).Nodup) :
    (I.flatMap (fun i => (J i).map (fun j => (i,j)))).Nodup := by
  apply List.nodup_flatMap.mpr; constructor
  · intro i hi; exact (hJ i).map (fun x y h => congrArg Prod.snd h)
  · apply hI.imp; intro a b ne u ha hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq).symm
private theorem pairs (t : ℕ) (I : Names) (J : ℕ → Names) (ne : t≠10) (hI : I.Nodup) (hJ : ∀ i, (J i).Nodup) :
    Tagged t (I.flatMap (fun i => (J i).map (fun j => name t i j))) := by
  refine ⟨?_,?_⟩
  · have h := (fiber I J hI hJ).map (f:=fun z : ℕ × ℕ => name t z.1 z.2)
      (fun a b e => Prod.ext (name_eq.mp e).2.1 (name_eq.mp e).2.2)
    simpa only [List.map_flatMap,List.map_map,Function.comp_def] using h
  · rintro _ mem; obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem; obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [region,name,ne]
theorem taggedBlocks (x : Formula) : Tagged 2 (blockers x) := by
  exact pairs 2 (List.range x.1) (fun _ => [0,1]) (by decide) List.nodup_range (by intro; decide)
theorem taggedGates (x : Formula) : Tagged 3 (gates x) :=
  pairs 3 _ _ (by decide) List.nodup_range (fun _ => List.nodup_range)
theorem taggedTokens (x : Formula) : Tagged 5 ((yOcc x).map token) := by
  have h : (occs x).Nodup := fiber _ _ List.nodup_range (fun _ => List.nodup_range)
  refine ⟨(h.filter _).map (fun a b e => Prod.ext (name_eq.mp e).2.1 (name_eq.mp e).2.2),?_⟩
  intro c mem; obtain ⟨o,_,rfl⟩ := List.mem_map.mp mem
  simp [token,region,name]
theorem taggedBank (x : Formula) (j : ℕ) : Tagged (10+j) (bank x j) := by
  refine ⟨List.nodup_range.map (fun a b h => (name_eq.mp h).2.2),?_⟩
  rintro _ h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; simp [region,guard,name]
private theorem merge (z : List (ℕ × Names)) (n : (z.map Prod.fst).Nodup)
    (tags : ∀ a∈z, Tagged a.1 a.2) : (z.flatMap Prod.snd).Nodup := by
  induction z with
  | nil => simp
  | cons t z ih =>
    obtain ⟨abs,hz⟩ := List.nodup_cons.mp n
    have ht := tags _ (List.mem_cons_self ..)
    have ok (a) (h : a∈z) := tags a (List.mem_cons_of_mem _ h)
    apply List.nodup_append'.2
    refine ⟨ht.1,ih hz ok,?_⟩
    intro c hc mem
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp mem
    exact abs (List.mem_map.mpr ⟨v,hv,((ok v hv).2 c hm).symm.trans (ht.2 c hc)⟩)
theorem taggedRefs (x : Formula) : Tagged 9 (refs x) := rangeTag 9 _ (by decide)
theorem taggedPFill (x : Formula) : Tagged 7 (fillsP x) := rangeTag 7 _ (by decide)
theorem taggedQFill (x : Formula) : Tagged 8 (fillsQ x) := rangeTag 8 _ (by decide)
theorem base_nodup (x : Formula) : (base x).Nodup := by
  let groups : List (ℕ × Names) := [(10,bank x 0),(0,[p]),(11,bank x 1),(1,[q]),(12,bank x 2),
    (9,refs x),(2,blockers x),(3,gates x),(7,fillsP x),(4,(List.range x.2.2.length).map clause),
    (5,(yOcc x).map token),(6,(List.range x.2.1).map marker),(8,fillsQ x),(13,bank x 3)]
  have hr : (groups.map Prod.fst).Nodup := by change ([10,0,11,1,12,9,2,3,7,4,5,6,8,13] : Names).Nodup; decide
  have cert : ∀ a∈groups,Tagged a.1 a.2 := by
    intro a ha
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact rangeTag 4 x.2.2.length (by decide) | exact rangeTag 6 x.2.1 (by decide) | exact taggedBank x _ | exact taggedRefs x | exact taggedBlocks x | exact taggedGates x | exact taggedPFill x | exact taggedQFill x | exact taggedTokens x | exact rangeTag _ _ (by decide) | simp [Tagged,region,name,p,q]
  simpa only [groups,base,targetsP,targetsQ,coreQ,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append,List.cons_append,Prod.snd] using merge groups hr cert
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord
theorem names_region (t i j : ℕ) (h : t≠10) : region (name t i j)=t := by simp [region,name,h]
theorem p_reg : region p=0 := names_region 0 0 0 (by decide)
theorem q_reg : region q=1 := names_region 1 0 0 (by decide)
theorem pq : p≠q := by decide
theorem pset (x : Formula) {a : ℕ} (h : a∈targetsP x) : region a=3 ∨ region a=7 := by
  exact (List.mem_append.mp h).imp ((taggedGates x).2 a) ((taggedPFill x).2 a)
theorem qset (x : Formula) {a : ℕ} (h : a∈targetsQ x) : region a=4 ∨ region a=5 ∨ region a=6 ∨ region a=8 := by
  have ct : Tagged 4 ((List.range x.2.2.length).map clause) := by
    refine ⟨List.nodup_range.map (fun _ _ e => (name_eq.mp e).2.1),?_⟩
    intro c h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact names_region _ _ _ (by decide)
  have mt : Tagged 6 ((List.range x.2.1).map marker) := by
    refine ⟨List.nodup_range.map (fun _ _ e => (name_eq.mp e).2.1),?_⟩
    intro c h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact names_region _ _ _ (by decide)
  simp only [targetsQ,coreQ,List.mem_append] at h
  rcases h with ((c|t)|m)|f
  · exact Or.inl (ct.2 _ c)
  · exact Or.inr (Or.inl ((taggedTokens x).2 _ t))
  · exact Or.inr (Or.inr (Or.inl (mt.2 _ m)))
  · exact Or.inr (Or.inr (Or.inr ((taggedQFill x).2 _ f)))
theorem ordinary_range (x : Formula) {a : ℕ} (h : a∈ordinary x) : 2 ≤ region a ∧ region a≠9 := by
  simp only [ordinary,List.mem_append,List.mem_flatMap] at h
  rcases h with ((b|p)|q)|⟨i,hi,hb⟩
  · rw [(taggedBlocks x).2 _ b]; decide
  · rcases pset x p with e|e <;> rw [e] <;> decide
  · rcases qset x q with e|e|e|e <;> rw [e] <;> decide
  · rw [(taggedBank x i).2 _ hb] <;> omega
theorem ordinary_nodup (x : Formula) : (ordinary x).Nodup := by
  have bl : List.range 4=[0,1,2,3] := rfl
  let front := bank x 0++[p]++bank x 1++[q]++bank x 2
  let mid := blockers x++targetsP x++targetsQ x
  have bas : base x=front++refs x++mid++bank x 3 := by simp only [base,front,mid,List.append_assoc]
  have sub : (mid++bank x 0++bank x 1++bank x 2++bank x 3).Perm (bank x 0++bank x 1++bank x 2++mid++bank x 3) := by
    simpa only [List.append_assoc] using (((List.perm_append_comm (l₁:=mid) (l₂:=bank x 0++bank x 1++bank x 2)).append_right (bank x 3)))
  have reduced : (bank x 0++bank x 1++bank x 2++mid++bank x 3).Sublist (base x) := by
    rw [bas]; apply List.Sublist.append_right
    apply List.Sublist.append_right
    apply List.Sublist.trans _ (List.sublist_append_left front (refs x))
    dsimp [front]
    exact (((List.sublist_append_left (bank x 0) [p]).append_right (bank x 1)).trans
      (List.sublist_append_left _ [q])).append_right (bank x 2)
  have red := sub.nodup_iff.mpr ((base_nodup x).sublist reduced)
  simpa only [ordinary,mid,bl,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using red
theorem classify (x : Formula) (c : ℕ) : c∈base x ↔ c=p ∨ c=q ∨ c∈refs x ∨ c∈ordinary x := by
  have eq : List.range 4=[0,1,2,3] := rfl
  simp only [base,ordinary,eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_singleton]
  tauto
theorem pt_sub (x : Formula) : targetsP x⊆ordinary x := by intro a h; simp [ordinary,h]
theorem qt_sub (x : Formula) : targetsQ x⊆ordinary x := by intro a h; simp [ordinary,h]
theorem block_sub (x : Formula) : blockers x⊆ordinary x := by intro a h; simp [ordinary,h]
end VHC.DodgsonConstruction


namespace VHC.EncodedPair
open CookPvsNP

private abbrev A := Option (Sym ⊕ Sym)
private def erase : A → Option Sym
  | none => none | some (.inl a) | some (.inr a) => some a
private def tag (a : Sym) : A := some (.inr a)
private def clean (w : List A) := none :: (w.filterMap erase).map tag

inductive Cell where | input | rev | out
  deriving DecidableEq
instance : Fintype Cell where
  elems := {.input,.rev,.out}
  complete := by intro j; cases j <;> simp
open Cell
private def st (w r : List A) : Cell → List A
  | .input => w | .rev => r | .out => []
private def act (h : Cell → Option A) : Cell → StackAct A
  | .input => .pop
  | .rev => match (h input).bind erase with | none => .keep | some x => .push (tag x)
  | .out => .keep
private def more (h : Cell → Option A) := (h input).isSome

private theorem loop_run (w r : List A) :
    (StackProg.loop more (.act act)).Exec (st w r) (st [] (((w.filterMap erase).map tag).reverse ++ r)) (3*w.length+1) := by
  induction w generalizing r with
  | nil => exact .loopFalse (by rfl)
  | cons a w ih =>
    let r' := match erase a with | none => r | some x => tag x::r
    have one : (StackProg.act act).Exec (st (a::w) r) (st w r') 1 := by
      convert StackProg.Exec.act _ _ using 1
      funext j; cases j <;> rcases a with _ | (x|x) <;> rfl
    have h := StackProg.Exec.loopTrue (test := more) (by rfl) one (ih r')
    rcases a with _ | (x|x) <;>
      simpa [r',List.filterMap_cons,erase,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private def machine : StackProg Cell A := .seq (.loop more (.act act))
  (.seq (transferProg rev (fun j => decide (j=out))) (pushProg out none))

private theorem clean_polytime : PolyTimeComputable clean := by
  obtain ⟨k,hk⟩ := polynomial_absorb 8 1 8
  apply stack_program_polytime machine input out clean k
  intro w
  let v := (w.filterMap erase).map tag
  let mid := st [] v.reverse
  have l := loop_run w []
  simp only [List.append_nil] at l
  have cp := stack_transfer rev (fun j => decide (j=out)) mid
  let z := transferStore rev (fun j => decide (j=out)) mid
  have push := (stack_basic_macros out z).1 (none : A)
  have run := StackProg.Exec.seq l (.seq cp push)
  have eq : st w [] = fun j => if j=input then w else [] := by funext j; cases j <;> rfl
  rw [eq] at run
  refine ⟨_,_,?_,run,?_⟩
  · have len : (mid rev).length ≤ w.length := by
      simpa [mid,st,v] using (List.length_filterMap_le (f := erase) (l := w))
    exact le_trans (by have := hk w.length; simp only [pow_one] <;> omega) (hk w.length)
  · simp [clean,z,mid,st,transferStore,v]

/-- Parallel evaluation with untagged concatenation of the resulting words. -/
theorem append {B : Type} [Fintype B] (f g : List B → List Sym) (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  let both := fun w => (f w).map (some ∘ Sum.inl) ++ none :: (g w).map (some ∘ Sum.inr)
  have hb : PolyTimeComputable both := polyTimeComputable_tagged_pair _ _ hf hg
  obtain ⟨snd,hs,decode⟩ := polyTimeComputable_pairSnd Sym Sym
  have h := polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _ hb clean_polytime) hs
  have eraseL (l : List Sym) : (l.map (some ∘ Sum.inl)).filterMap erase = l := by
    induction l with | nil => rfl | cons a l ih => simpa [erase] using congrArg (List.cons a) ih
  have eraseR (l : List Sym) : (l.map (some ∘ Sum.inr)).filterMap erase = l := by
    induction l with | nil => rfl | cons a l ih => simpa [erase] using congrArg (List.cons a) ih
  have eq : snd ∘ (clean ∘ both) = (fun w => f w ++ g w) := by
    funext w
    have he : clean (both w) = ([] : List Sym).map (some ∘ Sum.inl) ++ none :: (f w ++ g w).map (some ∘ Sum.inr) := by
      simp only [both,clean,List.filterMap_append,List.filterMap_cons,erase,eraseL,eraseR,List.map_nil,List.nil_append]
      rfl
    change snd (clean (both w)) = _
    rw [he]; exact decode [] (f w ++ g w)
  rw [← eq]; exact h

/-- A typed encoding realized by a total Cook transducer, returning the empty
word when its input is outside the domain code. -/
def Computes {α : Type} [Code α] (value : α → List Sym) :=
  ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ (∀ x, f (Code.code x) = value x) ∧
    ∀ w, (¬ ∃ x : α, w = Code.code x) → f w = []

theorem parallel {α : Type} [Code α] {F G : α → List Sym} (hF : Computes F) (hG : Computes G) :
    Computes (fun x => F x ++ G x) := by
  obtain ⟨f,hf,yes,no⟩ := hF
  obtain ⟨g,hg,yes',no'⟩ := hG
  exact ⟨_,append _ _ hf hg,fun x => by simp [yes,yes'],fun w h => by simp [no w h,no' w h]⟩

theorem chain {α β : Type} [Code α] [Code β] {F : α → β} {G : β → List Sym}
    (hF : Computes (fun x => Code.code (F x))) (hG : Computes G)
    (nonempty : ∀ x : β, Code.code x ≠ []) : Computes (fun x => G (F x)) := by
  obtain ⟨f,hf,yes,no⟩ := hF
  obtain ⟨g,hg,yes',no'⟩ := hG
  refine ⟨g ∘ f,polyTimeComputable_comp _ _ hf hg,fun x => by simp [yes,yes'],?_⟩
  intro w hw
  simp only [Function.comp_apply,no w hw]
  exact no' [] (fun ⟨x,h⟩ => nonempty x h.symm)

end VHC.EncodedPair


namespace VHC.CookSequential
open CookPvsNP

/-- A finite-state sequential transducer emitting at most one letter at each step. -/
structure Transducer (A Q : Type) where
  start : Q
  step : Q → A → Q
  emit : Q → A → Option A

variable {A Q : Type} [Fintype Q] [DecidableEq Q] (T : Transducer A Q)
def output (q : Q) : List A → List A
  | [] => []
  | a::as => (T.emit q a).toList ++ output (T.step q a) as

inductive External where | input | rev | result
  deriving DecidableEq
instance : Fintype External where
  elems := {.input,.rev,.result}
  complete := by intro j; cases j <;> simp
private abbrev K (Q : Type) := External ⊕ Q
private abbrev i : K Q := .inl .input
private abbrev buf : K Q := .inl .rev
private abbrev o : K Q := .inl .result

private def st (tag : A) (q : Q) (xs r : List A) : K Q → List A
  | .inl .input => xs | .inl .rev => r | .inl .result => []
  | .inr j => if j=q then [tag] else []

private noncomputable def current (h : K Q → Option A) : Q :=
  if e : ∃ q, (h (.inr q)).isSome then e.choose else T.start

private theorem active (tag : A) (q : Q) (xs r : List A) :
    current T (fun j => (st tag q xs r j).head?)=q := by
  let yes : ∃ j, ((st tag q xs r (.inr j)).head?).isSome := ⟨q,by simp [st]⟩
  have unique (j : Q) (h : ((st tag q xs r (.inr j)).head?).isSome) : j=q := by
    by_contra ne
    simp only [st,if_neg ne,List.head?_nil,Option.isSome_none,Bool.false_eq_true] at h
  rw [current,dif_pos yes]
  exact unique _ yes.choose_spec

private noncomputable def act (tag : A) (h : K Q → Option A) (j : K Q) : StackAct A :=
  let q := current T h
  match h i with
  | none => .keep
  | some a => match j with
    | .inl .input => .pop
    | .inl .rev => match T.emit q a with | some b => .push b | none => .keep
    | .inl .result => .keep
    | .inr z => if z=T.step q a then (if z=q then .keep else .push tag) else .pop

private noncomputable def scan (tag : A) : StackProg (K Q) A :=
  .loop (fun h => (h i).isSome) (.act (act T tag))

private def endState (q : Q) : List A → Q
  | [] => q
  | a::xs => endState (T.step q a) xs

private theorem run (tag : A) (q : Q) (xs r : List A) :
    (scan T tag).Exec (st tag q xs r)
      (st tag (endState T q xs) [] ((output T q xs).reverse++r)) (3*xs.length+1) := by
  induction xs generalizing q r with
  | nil => exact .loopFalse (by rfl)
  | cons a xs ih =>
    let next := T.step q a
    let r' := (T.emit q a).toList ++ r
    have step : (StackProg.act (act T tag)).Exec (st tag q (a::xs) r) (st tag next xs r') 1 := by
      have e : StackProg.applyAct (act T tag) (st tag q (a::xs) r)=st tag next xs r' := by
        funext j
        simp only [StackProg.applyAct,act,active]
        rcases j with j|j
        · cases j <;> cases eq : T.emit q a <;> simp [st,i,r',eq,StackAct.apply]
        · change (if j=T.step q a then (if j=q then StackAct.keep else .push tag) else .pop).apply
              (if j=q then [tag] else []) = (if j=T.step q a then [tag] else [])
          split_ifs <;> rfl
      rw [← e]; exact .act _ _
    have endRun := ih next r'
    have l := StackProg.Exec.loopTrue (test := fun h : K Q → Option A => (h i).isSome) (by rfl) step endRun
    cases eq : T.emit q a <;> simpa [scan,r',next,output,endState,eq,List.reverse_cons,List.append_assoc,
      Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using l

theorem polytime [Fintype A] [DecidableEq A] (tag : A) : PolyTimeComputable (output T T.start) := by
  let machine : StackProg (K Q) A := .seq (pushProg (.inr T.start) tag)
    (.seq (scan T tag) (transferProg buf (fun j => decide (j=o))))
  obtain ⟨e,he⟩ := polynomial_absorb 6 1 6
  apply stack_program_polytime machine i o (output T T.start) e
  intro w
  let ini := fun j : K Q => if j=i then w else []
  have pu := (stack_basic_macros (.inr T.start) ini).1 tag
  have eq : Function.update ini (.inr T.start) (tag::ini (.inr T.start))=st tag T.start w [] := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases h : j=T.start
      · subst j; simp [st,ini,i]
      · have ne : (Sum.inr j : K Q) ≠ .inr T.start := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; simp [st,ini,i,h]
  rw [eq] at pu
  let q := endState T T.start w
  have l := run T tag T.start w []
  simp only [List.append_nil] at l
  let post := st tag q [] (output T T.start w).reverse
  have tr := stack_transfer buf (fun j : K Q => decide (j=o)) post
  have short (q : Q) (xs : List A) : (output T q xs).length≤xs.length := by
    induction xs generalizing q with
    | nil => rfl
    | cons a xs ih => cases eq : T.emit q a <;> simp [output,eq]; all_goals have := ih (T.step q a) <;> omega
  refine ⟨_,_,?_,StackProg.Exec.seq pu (.seq l tr),?_⟩
  · apply le_trans _ (he w.length)
    change 1+1+(3*w.length+1+1+(3*(output T T.start w).reverse.length+1)) ≤ _
    simp only [List.length_reverse,pow_one]; have := short T.start w <;> omega
  · simp [transferStore,buf,o,post,st]

/-- Emit a one-letter yes/no answer after consuming the entire input, including
the empty word. The two output symbols can be chosen in the input alphabet. -/
theorem classify_polytime [Fintype A] [DecidableEq A] (D : DFA A Q) (yes no : A) :
    ∃ f : List A → List A, PolyTimeComputable f ∧
      ∀ w, f w = [@ite A (w∈D.accepts) (Classical.propDecidable _) yes no] := by
  classical
  let T : Transducer A Q := ⟨D.start,D.step,fun _ _ => none⟩
  let finish : (K Q → Option A) → K Q → StackAct A := fun h j =>
    if j=o then .push (if current T h∈D.accept then yes else no) else .keep
  let prog := (pushProg (.inr D.start : K Q) yes).seq ((scan T yes).seq (.act finish))
  let f := fun w : List A => [if w∈D.accepts then yes else no]
  refine ⟨f,?_,fun _ => rfl⟩
  obtain ⟨e,he⟩ := polynomial_absorb 3 1 6
  apply stack_program_polytime prog i o f e
  intro w
  let ini := fun j : K Q => if j=i then w else []
  have pu := (stack_basic_macros (.inr D.start) ini).1 yes
  have eq : Function.update ini (.inr D.start) (yes::ini (.inr D.start))=st yes D.start w [] := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases h : j=D.start
      · subst j; simp [st,ini,i]
      · have ne : (Sum.inr j : K Q) ≠ .inr D.start := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; simp [st,ini,i,h]
  rw [eq] at pu
  have l := run T yes D.start w []
  let dst := st yes (endState T D.start w) [] ((output T D.start w).reverse++[])
  have judge := StackProg.Exec.act finish dst
  have eval (q : Q) (s : List A) : endState T q s=D.evalFrom q s := by
    induction s generalizing q with
    | nil => rfl
    | cons a s ih => exact ih (D.step q a)
  refine ⟨_,_,le_trans ?_ (he w.length),StackProg.Exec.seq pu (.seq l judge),?_⟩
  · simp only [pow_one] <;> omega
  · change (if o=o then StackAct.push (if current T (fun j => (dst j).head?)∈D.accept then yes else no) else .keep).apply (dst o) = f w
    have h := active T yes (endState T D.start w) [] ((output T D.start w).reverse++[])
    change current T (fun j => (dst j).head?)=_ at h
    rw [if_pos rfl,h,eval]; rfl

end VHC.CookSequential


namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan


namespace VHC.FieldProjection
open CookPvsNP CookSequential CodeScan
variable {α : Type} [Code α] (p : Reader α)

private def splitter (firstPart : Bool) : Transducer Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some k) => p.step k a
    | _ => q
  emit q a := match q with
    | some (some _) => if firstPart then some a else none
    | some none => if firstPart then none else some a
    | none => none

private theorem dead (s : List Sym) : (dfa p).evalFrom none s=none := by
  induction s with | nil => rfl | cons a s ih => exact ih

private theorem after (b : Bool) (t : List Sym) :
    output (splitter p b) (some none) t = (if b then [] else t) := by
  induction t with
  | nil => cases b <;> rfl
  | cons a t ih =>
    cases b <;> simp [output,splitter] at ih ⊢ <;> exact ih

private theorem split_correct (b : Bool) (s t : List Sym) (q : p.Q)
    (h : (dfa p).evalFrom (some (some q)) s=some none) :
    output (splitter p b) (some (some q)) (s++t) = (if b then s else t) := by
  induction s generalizing q with
  | nil => change some (some q) = some none at h; cases h
  | cons a s ih =>
    change (dfa p).evalFrom (p.step q a) s=some none at h
    cases e : p.step q a with
    | none => rw [e,dead] at h; cases h
    | some r =>
      cases r with
      | none =>
        cases s with
        | nil =>
          change (if b then some a else none).toList ++ output (splitter p b) (p.step q a) t = _
          rw [e,after]; cases b <;> rfl
        | cons y ys =>
          rw [e] at h
          change (dfa p).evalFrom none ys=some none at h
          rw [dead] at h; cases h
      | some k =>
        rw [e] at h
        change (if b then some a else none).toList ++ output (splitter p b) (p.step q a) (s++t) = _
        rw [e,ih k h]; cases b <;> rfl

/-- Drop or retain the first typed field. Every suffix is allowed, including
an ill-formed challenge word. The transducer has a total polynomial clock. -/
theorem polytime (p : Reader α) (b : Bool) : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    ∀ (a : α) (s : List Sym), f (Code.code a ++ s) = if b then Code.code a else s := by
  classical
  refine ⟨_,CookSequential.polytime (splitter p b) Sym.one,?_⟩
  intro a s
  have h : Code.code a ∈ (dfa p).accepts := by rw [← dfa_codes]; exact ⟨a,rfl⟩
  exact split_correct p b _ _ _ h

end VHC.FieldProjection


namespace VHC.CertificateWords
open CookPvsNP CookSequential

abbrev A := Option (Sym ⊕ Sym)
inductive Phase where | instanceWord | witness | challenge | invalid
  deriving DecidableEq
open Phase
instance : Fintype Phase where
  elems := {instanceWord,witness,challenge,invalid}
  complete := by intro j; cases j <;> simp

def left (w : List Sym) : List A := w.map (some ∘ Sum.inl)
def right (w : List Sym) : List A := w.map (some ∘ Sum.inr)
def triple (w y z : List Sym) : List A := left w ++ none :: (right y ++ none :: right z)

def next : Phase → A → Phase
  | .instanceWord, some (.inl _) => .instanceWord
  | .instanceWord, none => .witness
  | .witness, some (.inr _) => .witness
  | .witness, none => .challenge
  | .challenge, some (.inr _) => .challenge
  | _, _ => .invalid

def wireDFA : DFA A Phase where
  start := instanceWord
  step := next
  accept := {challenge}

private def suffix : Phase → List A → Prop
  | .invalid,_ => False
  | .challenge,s => ∃ z, s=right z
  | .witness,s => ∃ y z, s=right y ++ none :: right z
  | .instanceWord,s => ∃ w y z, s=triple w y z

private theorem syntax_spec (p : Phase) (s : List A) :
    wireDFA.evalFrom p s=challenge ↔ suffix p s := by
  induction s generalizing p with
  | nil =>
    cases p with
    | invalid => simp [suffix,wireDFA]
    | challenge => exact ⟨fun _ => ⟨[],rfl⟩,fun _ => rfl⟩
    | witness => constructor <;> intro h
                 · contradiction
                 · obtain ⟨y,z,h⟩ := h; cases y <;> simp [right] at h
    | instanceWord => constructor <;> intro h
                      · contradiction
                      · obtain ⟨w,y,z,h⟩ := h; cases w <;> simp [triple,left] at h
  | cons a s ih =>
    rw [DFA.evalFrom_cons,ih]
    cases p with
    | invalid => rfl
    | challenge =>
      constructor
      · rcases a with _|(x|x)
        · exact False.elim
        · exact False.elim
        · rintro ⟨z,rfl⟩; exact ⟨x::z,rfl⟩
      · rintro ⟨z,h⟩; cases z with
        | nil => contradiction
        | cons x z => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨z,rfl⟩
    | witness =>
      constructor
      · rcases a with _|(x|x)
        · rintro ⟨z,rfl⟩; exact ⟨[],z,rfl⟩
        · exact False.elim
        · rintro ⟨y,z,rfl⟩; exact ⟨x::y,z,rfl⟩
      · rintro ⟨y,z,h⟩; cases y with
        | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨z,rfl⟩
        | cons x y => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨y,z,rfl⟩
    | instanceWord =>
      constructor
      · rcases a with _|(x|x)
        · rintro ⟨y,z,rfl⟩; exact ⟨[],y,z,rfl⟩
        · rintro ⟨w,y,z,rfl⟩; exact ⟨x::w,y,z,rfl⟩
        · exact False.elim
      · rintro ⟨w,y,z,h⟩; cases w with
        | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨y,z,rfl⟩
        | cons x w => obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨w,y,z,rfl⟩

theorem valid_in_P : {s | ∃ w y z, s=triple w y z} ∈ P A := by
  have e : {s | ∃ w y z, s=triple w y z} = wireDFA.accepts := by
    ext s; exact (syntax_spec instanceWord s).symm
  rw [e]; exact CookScan.dfa_in_P wireDFA

private def extract (which : Phase) : Transducer A Phase where
  start := instanceWord
  step := next
  emit q a := if q=which then match a with
    | some (.inl x) | some (.inr x) => some (some (.inr x))
    | none => none
    else none

private theorem scan_left (which : Phase) (w : List Sym) (s : List A) :
    output (extract which) instanceWord (left w ++ s) =
    (if instanceWord=which then right w else []) ++ output (extract which) instanceWord s := by
  induction w with
  | nil => by_cases e : instanceWord=which <;> simp [left,right,e]
  | cons x w ih =>
    change (if instanceWord=which then some (some (.inr x)) else none).toList ++
      output (extract which) instanceWord (left w++s) = _
    rw [ih]; by_cases e : instanceWord=which <;> simp [right,e]

private theorem scan_right (which q : Phase) (hq : q=witness ∨ q=challenge) (w : List Sym) (s : List A) :
    output (extract which) q (right w ++ s) =
    (if q=which then right w else []) ++ output (extract which) q s := by
  induction w with
  | nil => by_cases e : q=which <;> simp [right,e]
  | cons x w ih =>
    have step : (extract which).step q (some (.inr x))=q := by rcases hq with rfl|rfl <;> rfl
    change (if q=which then some (some (.inr x)) else none).toList ++
        output (extract which) ((extract which).step q (some (.inr x))) (right w++s) = _
    rw [step,ih]; by_cases e : q=which <;> simp [right,e]

private theorem on_triple (which : Phase) (w y z : List Sym) :
    output (extract which) instanceWord (triple w y z) =
    right (match which with | .instanceWord => w | .witness => y | .challenge => z | .invalid => []) := by
  rw [triple,scan_left]
  have sep (q : Phase) (s : List A) : output (extract which) q (none::s) = output (extract which) (next q none) s := by
    simp [output,extract]
  rw [sep]; change _ ++ output (extract which) witness (right y ++ none :: right z)=_
  rw [scan_right which witness (Or.inl rfl),sep]
  change _ ++ (_ ++ output (extract which) challenge (right z))=_
  rw [← List.append_nil (right z),scan_right which challenge (Or.inr rfl)]
  cases which <;> simp [output,right]

private theorem prepend_none : PolyTimeComputable (fun s : List A => none :: s) := by
  obtain ⟨e,he⟩ := polynomial_absorb 1 1 1
  apply stack_program_polytime (pushProg (K := Bool) false (none : A)) false false _ e
  intro w
  have p := (stack_basic_macros false (fun j : Bool => if j=false then w else [])).1 (none : A)
  exact ⟨_,1,(show 1≤1*(w.length+1)^1+1 by simp).trans (he w.length),p,by simp⟩

/-- Three separate polynomial Cook transducers project the raw instance,
existential witness, and universal challenge out of exactly the mission's
tagged encoding. They all halt on malformed inputs as well. -/
theorem projection (which : Phase) : ∃ f : List A → List Sym, PolyTimeComputable f ∧
    ∀ w y z, f (triple w y z)=match which with | .instanceWord => w | .witness => y | .challenge => z | .invalid => [] := by
  obtain ⟨decoder,hd,spec⟩ := polyTimeComputable_pairSnd Sym Sym
  let T := extract which
  exact ⟨_,polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _
    (CookSequential.polytime T (none : A)) prepend_none) hd,by
    intro w y z
    change decoder (none :: output (extract which) instanceWord (triple w y z))=_
    rw [on_triple]
    exact spec [] _⟩
open Classical in
theorem shapeFlag : ∃ f : List A → List Sym, PolyTimeComputable f ∧
    ∀ s, f s=[if ∃ w y z, s=triple w y z then Sym.one else .stop] := by
  classical
  obtain ⟨g,hg,sg⟩ := CookSequential.classify_polytime wireDFA (some (.inr Sym.one)) (some (.inr Sym.stop))
  obtain ⟨d,hd,sd⟩ := polyTimeComputable_pairSnd Sym Sym
  refine ⟨_,polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _ hg prepend_none) hd,?_⟩
  intro s
  change d (none :: g s)=_
  rw [sg]
  have shape : s∈wireDFA.accepts ↔ ∃ w y z, s=triple w y z := syntax_spec instanceWord s
  by_cases h : ∃ w y z, s=triple w y z
  · rw [if_pos (shape.2 h),if_pos h]; exact sd [] [Sym.one]
  · rw [if_neg (fun e => h (shape.1 e)),if_neg h]; exact sd [] [Sym.stop]

end VHC.CertificateWords


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

-- The two operand stacks begin with unary fields. All remaining data are arbitrary.
def fields (i j : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = j then t else base k

def digits (n : ℕ) (s : List Sym) := List.replicate n Sym.one ++ .stop :: s

def syncTest (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .one ∧ h j = some .one)

def sync (i j : K) : StackProg K Sym :=
  .loop (syncTest i j) (.act (fun _ k => if k = i ∨ k = j then .pop else .keep))

private theorem digits_succ (n : ℕ) (s : List Sym) : digits (n+1) s = .one :: digits n s := by
  simp [digits,List.replicate_succ]

private theorem pop_both (i j : K) (hd : i ≠ j) (base : K → List Sym) (s t : List Sym) :
    StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i ∨ k = j then .pop else .keep)
      (fields i j base (.one::s) (.one::t)) = fields i j base s t := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;>
    simp_all [fields,StackProg.applyAct,StackAct.apply]

theorem sync_exec (i j : K) (hd : i ≠ j) (base : K → List Sym)
    (n m : ℕ) (s t : List Sym) :
    StackProg.Exec (sync i j) (fields i j base (digits n s) (digits m t))
      (fields i j base (digits (n-m) s) (digits (m-n) t)) (3*min n m+1) := by
  induction n generalizing m with
  | zero =>
    simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
      (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
      (s := fields i j base (digits 0 s) (digits m t)) (by simp [syncTest,fields,digits]))
  | succ n ih =>
    cases m with
    | zero =>
      simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
        (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
        (s := fields i j base (digits (n+1) s) (digits 0 t)) (by simp [syncTest,fields,digits,Ne.symm hd]))
    | succ m =>
      have step := StackProg.Exec.act
        (fun (_ : K → Option Sym) k => if k = i ∨ k = j then StackAct.pop else .keep)
        (fields i j base (.one::digits n s) (.one::digits m t))
      rw [pop_both _ _ hd] at step
      have run := StackProg.Exec.loopTrue (test := syncTest i j)
        (by simp [syncTest,fields,Ne.symm hd]) step (ih m)
      simpa [sync,digits_succ,Nat.succ_sub_succ_eq_sub,Nat.succ_min_succ,
        Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

def atStops (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .stop ∧ h j = some .stop)

theorem test_after_sync (i j : K) (hd : i ≠ j) (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    atStops i j (fun k => (fields i j base (digits (n-m) s) (digits (m-n) t) k).head?) =
      decide (n = m) := by
  have stop (u : ℕ) (r : List Sym) : (digits u r).head? = some .stop ↔ u = 0 := by
    cases u <;> simp [digits,List.replicate_succ]
  simp [atStops,fields,Ne.symm hd,stop,Nat.sub_eq_zero_iff_le]
  rcases lt_trichotomy n m with h | rfl | h
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_lt h]
  · simp
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_gt h]

private def eat (i : K) : StackProg K Sym :=
  .act (fun _ k => if k = i then .pop else .keep)

private def skipDigits (i : K) : StackProg K Sym :=
  .loop (fun h => decide (h i = some .one)) (eat i)

def skip (i : K) : StackProg K Sym := .seq (skipDigits i) (eat i)

/-- The current fields are on separate stacks. This abstraction also allows
unrelated scratch stacks to hold arbitrary values. -/
private theorem eat_exec (i : K) (base : K → List Sym) (a : Sym) (t : List Sym) :
    (eat i).Exec (Function.update base i (a::t)) (Function.update base i t) 1 := by
  unfold eat
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (Function.update base i (a::t))
  convert h using 1
  funext k
  by_cases hk : k = i <;> simp [StackProg.applyAct,StackAct.apply,hk,Function.update]

private theorem skipDigits_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skipDigits i).Exec (Function.update base i (digits n t))
      (Function.update base i (.stop :: t)) (3*n+1) := by
  induction n with
  | zero => apply StackProg.Exec.loopFalse; simp [digits]
  | succ n ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp) (eat_exec i base .one (digits n t)) ih
    simpa [digits_succ,skipDigits,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem skip_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skip i).Exec (Function.update base i (digits n t)) (Function.update base i t) (3*n+3) :=
  StackProg.Exec.seq (skipDigits_exec i base n t) (eat_exec i base .stop t)

private def flag (k : K) (a : Sym) : StackProg K Sym :=
  .act (fun _ j => if j = k then .push a else .keep)

private theorem flag_exec (k : K) (a : Sym) (base : K → List Sym) :
    (flag k a).Exec base (Function.update base k (a::base k)) 1 := by
  unfold flag
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) j => if j = k then StackAct.push a else .keep) base
  convert h using 1
  funext j
  by_cases hj : j = k <;> simp [StackProg.applyAct,StackAct.apply,hj,Function.update]

def compareProg (i j out : K) : StackProg K Sym :=
  .seq (sync i j)
    (.seq (.branch (atStops i j) (flag out .one) (flag out .stop))
      (.seq (skip i) (skip j)))

/-- Compare two encoded numbers and consume both fields. The result is pushed
onto a third stack as a single symbol. The two input suffixes survive. -/
theorem compare_exec (i j out : K) (hij : i ≠ j) (hio : i ≠ out) (hjo : j ≠ out)
    (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    ∃ steps ≤ 3*(n+m)+12, (compareProg i j out).Exec
      (fields i j base (digits n s) (digits m t))
      (fields i j (Function.update base out ((if n = m then Sym.one else .stop)::base out)) s t) steps := by
  let initial := fields i j base (digits (n-m) s) (digits (m-n) t)
  let result := if n = m then Sym.one else .stop
  let changed := Function.update base out (result :: base out)
  let tests := StackProg.branch (atStops i j) (flag out .one) (flag out .stop)
  have htest := test_after_sync i j hij base n m s t
  have branchRun : tests.Exec initial (Function.update initial out (result::initial out)) 2 := by
    dsimp only [tests]
    by_cases h : n = m
    · rw [show result = Sym.one from if_pos h]
      exact StackProg.Exec.branchTrue (n := 1) (test := atStops i j) (q := flag out .stop) (s := initial) (htest.trans (decide_eq_true h)) (flag_exec out .one initial)
    · rw [show result = Sym.stop from if_neg h]
      exact StackProg.Exec.branchFalse (n := 1) (test := atStops i j) (p := flag out .one) (s := initial) (htest.trans (decide_eq_false h)) (flag_exec out .stop initial)
  have post : Function.update initial out (result::initial out) =
      fields i j changed (digits (n-m) s) (digits (m-n) t) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = out <;>
      simp_all [initial,fields,changed,Function.update]
  rw [post] at branchRun
  have clean₁ := skip_exec i (fields i j changed s (digits (m-n) t)) (n-m) s
  have clean₂ := skip_exec j (fields i j changed s t) (m-n) t
  have upd₁ (u v w : List Sym) : Function.update (fields i j changed v w) i u = fields i j changed u w := by
    funext k; by_cases h : k = i <;> simp [Function.update,fields,h]
  have upd₂ (u v w : List Sym) : Function.update (fields i j changed u v) j w = fields i j changed u w := by
    funext k; by_cases h : k = j <;> simp [Function.update,fields,h,Ne.symm hij]
  simp only [upd₁] at clean₁
  simp only [upd₂] at clean₂
  refine ⟨_,?_,StackProg.Exec.seq (sync_exec i j hij base n m s t)
    (StackProg.Exec.seq branchRun (StackProg.Exec.seq clean₁ clean₂))⟩
  omega

end VHC.UnaryCompare


namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

def regs (i scratch o : K) (base : K → List Sym) (s t r : List Sym) (k : K) :=
  if k = i then s else if k = scratch then t else if k = o then r else base k

def move (i scratch : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = scratch then
    match h i with | some x => .push x | none => .keep
  else .keep

def before (i : K) (d : Sym) (h : K → Option Sym) := (h i).isSome && decide (h i ≠ some d)

def cut (i scratch o : K) (d : Sym) : StackProg K Sym :=
  .seq (.loop (before i d) (.act (move i scratch)))
    (.seq (.act (move i scratch)) (transferProg scratch (fun k => decide (k = o))))

private theorem move_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (a : Sym) (s t r : List Sym) :
    (StackProg.act (move i j)).Exec (regs i j o base (a::s) t r) (regs i j o base s (a::t) r) 1 := by
  have h := StackProg.Exec.act (move i j) (regs i j o base (a::s) t r)
  convert h using 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [StackProg.applyAct,regs,move,StackAct.apply]

private theorem loop_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (s t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base (w ++ d :: s) t r) (regs i j o base (d::s) (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base (d::s) t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a (w ++ d::s) t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Detach the first delimiter-terminated field, including its delimiter, and
prefix it in forward order to the output stack. The scratch stack is cleared. -/
theorem cut_exec (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (base : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s r : List Sym) :
    (cut i j o d).Exec (regs i j o base (w ++ d::s) [] r)
      (regs i j o base s [] (w ++ d::r)) (6*w.length+8) := by
  have h := loop_exec i j o hij base d w hd s [] r
  simp only [List.append_nil] at h
  have p := move_exec i j o hij base d s w.reverse r
  let src := regs i j o base s (d::w.reverse) r
  have tr := stack_transfer j (fun k => decide (k=o)) src
  have res : transferStore j (fun k => decide (k=o)) src = regs i j o base s [] (w ++ d::r) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = o <;>
      simp_all [transferStore,regs,src,Ne.symm hij,List.append_assoc]
  rw [res] at tr
  have len : (src j).length = w.length+1 := by simp [src,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq h (StackProg.Exec.seq p tr)
  rw [show 6*w.length+8 = 3*w.length+1+1+(1+1+(3*(w.length+1)+1)) by omega]
  exact run

/-- Framed specification for composing extractions in an arbitrary store. -/
theorem cut_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s : List Sym)
    (hi : st i = w ++ d :: s) (hj : st j = []) :
    (cut i j o d).Exec st
      (Function.update (Function.update st i s) o (w ++ d :: st o)) (6*w.length+8) := by
  have h := cut_exec i j o hij hio hjo st d w hd s (st o)
  have e : regs i j o st (w ++ d :: s) [] (st o) = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs]
  rw [e] at h
  convert h using 1
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
    simp_all [regs,Function.update]

private theorem loop_missing (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base w t r) (regs i j o base [] (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base [] t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a w t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Without a delimiter the field extractor drains the whole input, with the
same linear bound. This covers malformed words in the Cook clock. -/
theorem missing_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (hd : d ∉ st i) (hj : st j = []) :
    (cut i j o d).Exec st (Function.update (Function.update st i []) o (st i ++ st o))
      (6*(st i).length+5) := by
  let w := st i
  let r := st o
  have scan := loop_missing i j o hij st d w hd [] r
  simp only [List.append_nil] at scan
  let mid := regs i j o st [] w.reverse r
  have nop : (StackProg.act (move i j)).Exec mid mid 1 := by
    convert StackProg.Exec.act (move i j) mid using 1
    funext k
    by_cases hi : k = i <;> by_cases h : k = j <;>
      simp_all [mid,regs,StackProg.applyAct,move,StackAct.apply]
  have tr := stack_transfer j (fun k => decide (k=o)) mid
  have len : (mid j).length = w.length := by simp [mid,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq scan (StackProg.Exec.seq nop tr)
  have init : regs i j o st w [] r = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs,w,r]
  have fin : transferStore j (fun k => decide (k=o)) mid =
      Function.update (Function.update st i []) o (w ++ st o) := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
      simp_all [transferStore,mid,regs,w,r,Function.update,Ne.symm hij]
  rw [init,fin] at run
  change (cut i j o d).Exec _ _ (6*w.length+5)
  rw [show 6*w.length+5 = 3*w.length+1+1+(1+1+(3*w.length+1)) by omega]
  exact run

end VHC.CutField


namespace VHC.StackFrame
open CookPvsNP
variable {L K A : Type}

/-- Run a stack program on the right register bank, preserving the left bank. -/
def right : StackProg K A → StackProg (L ⊕ K) A
  | .act f => .act fun h => Sum.elim (fun _ => .keep) (f (fun k => h (.inr k)))
  | .seq p q => .seq (right p) (right q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inr k))) (right p) (right q)
  | .loop c p => .loop (fun h => c (fun k => h (.inr k))) (right p)

theorem right_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (right p).Exec (Sum.elim bank s) (Sum.elim bank t) n := by
  induction run with
  | act f s =>
    let g := fun (h : L ⊕ K → Option A) => Sum.elim (fun _ : L => StackAct.keep) (f (fun k => h (.inr k)))
    change (StackProg.act g).Exec (Sum.elim bank s) (Sum.elim bank (StackProg.applyAct f s)) 1
    convert StackProg.Exec.act g (Sum.elim bank s) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

/-- Run a stack program on the left register bank, preserving the left bank. -/
def left : StackProg K A → StackProg (K ⊕ L) A
  | .act f => .act fun h => Sum.elim (f (fun k => h (.inl k))) (fun _ => .keep)
  | .seq p q => .seq (left p) (left q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inl k))) (left p) (left q)
  | .loop c p => .loop (fun h => c (fun k => h (.inl k))) (left p)

theorem left_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (left p).Exec (Sum.elim s bank) (Sum.elim t bank) n := by
  induction run with
  | act f s =>
    let g := fun (h : K ⊕ L → Option A) => Sum.elim (f (fun k => h (.inl k))) (fun _ : L => StackAct.keep)
    change (StackProg.act g).Exec (Sum.elim s bank) (Sum.elim (StackProg.applyAct f s) bank) 1
    convert StackProg.Exec.act g (Sum.elim s bank) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (h : p.Exec s t n) : ∀ {u m}, p.Exec s u m → t = u := by
  induction h with
  | act => intro u m hu; cases hu; rfl
  | seq _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | seq h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | branchTrue test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue _ h => exact ih h
    | branchFalse bad _ => simp_all
  | branchFalse test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue bad _ => simp_all
    | branchFalse _ h => exact ih h
  | loopFalse test =>
    intro u m hu
    cases hu with
    | loopFalse => rfl
    | loopTrue bad _ _ => simp_all
  | loopTrue test _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | loopFalse bad => simp_all
    | loopTrue _ h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂

end VHC.StackFrame


namespace VHC.StackGuard
open CookPvsNP
variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Bank (Q : Type) := Option Q
abbrev Key (Q K : Type) := Bank Q ⊕ K
private abbrev rev : Key Q K := .inl none
private abbrev mark (q : Q) : Key Q K := .inl (some q)

private def bank (q : Q) (r : List Sym) : Bank Q → List Sym
  | none => r
  | some j => if j = q then [.one] else []

private def config (i : K) (q : Q) (r s : List Sym) : Key Q K → List Sym :=
  Sum.elim (bank q r) (fun j => if j = i then s else [])

private noncomputable def advance (D : DFA Sym Q) (i : K) (h : Key Q K → Option Sym) :
    Key Q K → StackAct Sym := by
  classical
  exact fun j => match j with
    | .inr x => if x = i then .pop else .keep
    | .inl none => match h (.inr i) with | some a => .push a | none => .keep
    | .inl (some t) =>
      if ∃ q a, h (mark q) = some .one ∧ h (.inr i) = some a ∧ D.step q a = t then
        if (h (mark t)).isSome then .keep else .push .one
      else .pop

private theorem advance_exec (D : DFA Sym Q) (i : K) (q : Q) (a : Sym) (s r : List Sym) :
    (StackProg.act (advance D i)).Exec (config i q r (a::s)) (config i (D.step q a) (a::r) s) 1 := by
  classical
  convert StackProg.Exec.act (advance D i) (config i q r (a::s)) using 1
  funext j
  rcases j with (_ | t) | x
  · simp [StackProg.applyAct,advance,config,bank,StackAct.apply]
  · have transition : (∃ q' a', ((config i q r (a::s)) (mark q')).head? = some .one ∧
        ((config i q r (a::s)) (.inr i)).head? = some a' ∧ D.step q' a' = t) ↔ D.step q a = t := by
      simp [config,bank,mark,apply_ite]
    simp only [StackProg.applyAct,advance,transition]
    by_cases new : D.step q a = t
    · rw [if_pos new]
      subst t
      by_cases old : D.step q a = q <;> simp [config,bank,mark,StackAct.apply,old]
    · rw [if_neg new]
      by_cases old : t = q <;> simp only [config,bank,Sum.elim_inl,if_neg (Ne.symm new),StackAct.apply] <;> simp [old]
  · by_cases h : x = i <;> simp [StackProg.applyAct,config,advance,h,StackAct.apply]

private noncomputable def scan (D : DFA Sym Q) (i : K) : StackProg (Key Q K) Sym :=
  .loop (fun h => (h (.inr i)).isSome) (.act (advance D i))

private theorem scan_exec (D : DFA Sym Q) (i : K) (s : List Sym) (q : Q) (r : List Sym) :
    (scan D i).Exec (config i q r s) (config i (D.evalFrom q s) (s.reverse ++ r) []) (3*s.length+1) := by
  induction s generalizing q r with
  | nil =>
    simpa [scan] using (StackProg.Exec.loopFalse (p := .act (advance D i))
      (test := fun h => (h (.inr i)).isSome) (s := config i q r []) (by simp [config]))
  | cons a s ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : Key Q K → Option Sym => (h (.inr i)).isSome)
      (by simp [config]) (advance_exec D i q a s r) (ih (D.step q a) (a::r))
    simpa [scan,DFA.evalFrom_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h



private noncomputable def accepts (D : DFA Sym Q) (h : Key Q K → Option Sym) : Bool := by
  classical
  exact decide (∃ q ∈ D.accept, h (mark q) = some .one)

private noncomputable def wrapper (D : DFA Sym Q) (i : K) (p : StackProg K Sym) :
    StackProg (Key Q K) Sym :=
  .seq (pushProg (mark D.start) .one) <| .seq (scan D i) <|
    .seq (transferProg rev (fun j => decide (j = .inr i))) <|
    .branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))

private def start (i : K) (w : List Sym) (j : K) := if j = i then w else []

/-- A polynomial source clock is required only on the DFA language.
The compiled Cook machine halts on all strings and returns the empty word
outside that language. -/
theorem guarded_polytime [Fintype K] [Fintype Q] (D : DFA Sym Q) (i o : K) (hio : o ≠ i)
    (p : StackProg K Sym) (f : List Sym → List Sym) (C d : ℕ)
    (spec : ∀ w ∈ D.accepts, ∃ t n, p.Exec (start i w) t n ∧ t o = f w ∧
      n ≤ C*(w.length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ w ∈ D.accepts, g w = f w) ∧ (∀ w ∉ D.accepts, g w = []) := by
  classical
  let g := fun w => if w ∈ D.accepts then f w else []
  refine ⟨g,?_,fun w hw => if_pos hw,fun w hw => if_neg hw⟩
  obtain ⟨e,he⟩ := polynomial_absorb (C+6) (d+1) 10
  apply stack_program_polytime (wrapper D i p) (.inr i) (.inr o) g e
  intro w
  let init := fun j : Key Q K => if j = .inr i then w else []
  let q := D.evalFrom D.start w
  let bank' := bank q []
  let ready := config i q [] w
  have prep := (stack_basic_macros (mark D.start) init).1 Sym.one
  have ep : Function.update init (mark D.start) (.one :: init (mark D.start)) =
      config i D.start [] w := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · by_cases h : j = D.start <;> simp [config,bank,init,mark,Function.update,h]
    · simp [config,init,mark,Function.update]
  rw [ep] at prep
  have sc := scan_exec D i w D.start []
  simp only [List.append_nil] at sc
  let mid := config i q w.reverse []
  have tr := stack_transfer rev (fun j : Key Q K => decide (j = .inr i)) mid
  have et : transferStore rev (fun j : Key Q K => decide (j = .inr i)) mid = ready := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [mid,ready,config,bank,transferStore,rev,h]
  rw [et,show (mid rev).length = w.length by simp [mid,config,rev,bank]] at tr
  have acc : accepts D (fun j => (ready j).head?) = true ↔ w ∈ D.accepts := by
    change _ ↔ q ∈ D.accept
    simp [accepts,ready,config,bank,mark,apply_ite]
  have pow1 : w.length+1 ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ d+1)
  have powd := Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : d ≤ d+1)
  have bound (n : ℕ) (hn : n ≤ C*(w.length+1)^d+1) :
      1+1+(3*w.length+1+1+(3*w.length+1+1+(1+n))) ≤ w.length^e+e := by
    apply le_trans _ (he w.length)
    have hm := Nat.mul_le_mul_left C powd
    rw [Nat.add_mul] <;> omega
  by_cases h : w ∈ D.accepts
  · obtain ⟨t,n,run,out,hn⟩ := spec w h
    have lifted := StackFrame.right_exec bank' run
    have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready (Sum.elim bank' t) (1+n) := .branchTrue (acc.mpr h) lifted
    exact ⟨_,_,bound n (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,out]⟩
  · have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready ready 2 := .branchFalse (by
          cases e : accepts D (fun j => (ready j).head?) with
          | false => rfl
          | true => exact False.elim (h (acc.mp e))) (StackProg.Exec.act _ ready)
    exact ⟨_,_,bound 1 (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,ready,config,hio]⟩

theorem compile_codes {α : Type} [Code α] [CodeScan.HasReader α] [Fintype K]
    (i o : K) (hio : o ≠ i) (p : StackProg K Sym) (out : α → List Sym) (C d : ℕ)
    (spec : ∀ x : α, ∃ t n, p.Exec (fun j => if j = i then Code.code x else []) t n ∧
      t o = out x ∧ n ≤ C*((Code.code x).length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x, g (Code.code x) = out x) ∧ (∀ w, (¬ ∃ x : α, w = Code.code x) → g w = []) := by
  classical
  let D := CodeScan.dfa (CodeScan.HasReader.reader (α := α))
  have mem (w : List Sym) : w ∈ D.accepts ↔ ∃ x : α, Code.code x = w := by
    rw [← CodeScan.dfa_codes]; rfl
  let f := fun w => if h : ∃ x : α, Code.code x = w then out h.choose else []
  have correct (x : α) : f (Code.code x) = out x := by
    have hx : ∃ y : α, Code.code y = Code.code x := ⟨x,rfl⟩
    simp only [f,dif_pos hx]
    obtain ⟨t,n,hr,ho,_⟩ := spec hx.choose
    obtain ⟨t',n',hr',ho',_⟩ := spec x
    rw [hx.choose_spec] at hr
    rw [← ho,← ho',StackFrame.final_unique hr hr']
  obtain ⟨g,hp,yes,no⟩ := guarded_polytime D i o hio p f C d (by
    intro w hw
    obtain ⟨x,rfl⟩ := (mem w).mp hw
    rw [correct]
    obtain ⟨t,n,run,ho,ht⟩ := spec x
    refine ⟨t,n,?_,ho,ht⟩
    convert run using 1
    funext j; by_cases h : j = i <;> simp [start,h])
  refine ⟨g,hp,fun x => (yes _ ((mem _).mpr ⟨x,rfl⟩)).trans (correct x),?_⟩
  intro w hw
  apply no w
  intro hc
  obtain ⟨x,hx⟩ := (mem w).mp hc
  exact hw ⟨x,hx.symm⟩

end VHC.StackGuard


namespace VHC.CheckArithmetic
open CookPvsNP

private def delay : CookSequential.Transducer Sym (Option Sym) :=
  ⟨none,fun _ x => some x,fun q _ => q⟩

theorem dropLast_poly : PolyTimeComputable (fun w : List Sym => w.dropLast) := by
  have aux (x : Sym) (w : List Sym) : CookSequential.output delay (some x) w=(x::w).dropLast := by
    induction w generalizing x with
    | nil => rfl
    | cons y ys ih => simpa [CookSequential.output,delay,List.dropLast] using congrArg (List.cons x) (ih y)
  have eq : CookSequential.output delay delay.start=(fun w : List Sym => w.dropLast) := by
    funext w; cases w with | nil => rfl | cons x xs => exact aux x xs
  rw [← eq]; exact CookSequential.polytime delay Sym.one

theorem join_lists {α : Type} [Code α] (x y : List α) :
    (Code.code x).dropLast ++ Code.code y = Code.code (x++y) := by simp [Code.code,List.append_assoc]

theorem add_nat (x y : ℕ) : (Code.code x).dropLast ++ Code.code y=Code.code (x+y) := by
  simp only [Code.code,List.dropLast_concat,List.replicate_add,List.append_assoc]

inductive Reg where | input | first | tmp | result
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {input,first,tmp,result}
  complete := by intro j; cases j <;> simp
private def st (s a : List Sym) : Reg → List Sym
  | .input => s | .first => a | _ => []
private def answer (h : Reg → Option Sym) (j : Reg) : StackAct Sym :=
  if j=result then .push (if h first=some .stop then .one else .stop) else .keep
private def leMachine : StackProg Reg Sym := .seq (CutField.cut input tmp first .stop)
  (.seq (UnaryCompare.sync first input) (.act answer))

theorem le_poly : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ, f (Code.code x)=[if x.1≤x.2 then Sym.one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × ℕ, w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes input result (by decide) leMachine _ 25 1
  rintro ⟨a,b⟩
  let w := Code.code (a,b)
  let ini := st w []
  let ds := List.replicate a Sym.one
  have cut := CutField.cut_at input tmp first (by decide) (by decide) (by decide) ini .stop ds (by simp [ds]) (Code.code b)
    (by change (ds++[Sym.stop])++Code.code b=_; simp) rfl
  let mid := st (Code.code b) (Code.code a)
  have e : Function.update (Function.update ini input (Code.code b)) first (ds ++ .stop :: ini first)=mid := by funext j; cases j <;> rfl
  rw [e] at cut
  have ei : ini=fun j => if j=input then Code.code (a,b) else [] := by funext j; cases j <;> rfl
  rw [ei] at cut
  let base := st [] []
  have sy := UnaryCompare.sync_exec first input (by decide) base a b [] []
  have es : UnaryCompare.fields first input base (UnaryCompare.digits a []) (UnaryCompare.digits b [])=mid := by
    funext j; cases j <;> rfl
  rw [es] at sy
  let dst := UnaryCompare.fields first input base (UnaryCompare.digits (a-b) []) (UnaryCompare.digits (b-a) [])
  have f := StackProg.Exec.act answer dst
  refine ⟨_,_,StackProg.Exec.seq cut (.seq sy f),?_,?_⟩
  · change [if (UnaryCompare.digits (a-b) []).head?=some Sym.stop then Sym.one else .stop] =
        [if a≤b then .one else .stop]
    by_cases h : a≤b
    · simp [h,Nat.sub_eq_zero_of_le h,UnaryCompare.digits]
    · obtain ⟨u,eq⟩ : ∃ u, a-b=u+1 := ⟨a-b-1,by omega⟩
      simp [eq,UnaryCompare.digits,List.replicate_succ,h]
  · have sm := min_le_left a b
    change 6*ds.length+8+1+(3*min a b+1+1+1) ≤ 25*((Code.code a++Code.code b).length+1)^1
    simp [ds,Code.code] <;> omega
end VHC.CheckArithmetic


namespace VHC.CheckCircuit
open CookPvsNP
variable {B δ : Type} [Fintype B] {enc : δ → List B}

/-- A polynomial-time word computation specified on a family of inputs.
Unspecified words still have a polynomial running time. -/
def Word (enc : δ → List B) (value : δ → List Sym) :=
  ∃ f : List B → List Sym, PolyTimeComputable f ∧ ∀ x, f (enc x)=value x
abbrev Typed {α : Type} [Code α] (enc : δ → List B) (value : δ → α) := Word enc (fun x => Code.code (value x))
def bit (x : Bool) : List Sym := [if x then .one else .stop]
abbrev Flag (enc : δ → List B) (value : δ → Bool) := Word enc (fun x => bit (value x))

theorem map {f : δ → List Sym} (h : Word enc f) (g : List Sym → List Sym) (hg : PolyTimeComputable g) :
    Word enc (fun x => g (f x)) := by
  obtain ⟨u,hu,spec⟩ := h
  exact ⟨g ∘ u,polyTimeComputable_comp _ _ hu hg,fun x => by simp [spec]⟩

theorem append {f g : δ → List Sym} (a : Word enc f) (b : Word enc g) : Word enc (fun x => f x++g x) := by
  obtain ⟨u,hu,su⟩ := a; obtain ⟨v,hv,sv⟩ := b
  exact ⟨_,EncodedPair.append u v hu hv,fun x => by simp [su,sv]⟩

theorem pair {α γ : Type} [Code α] [Code γ] {f : δ → α} {g : δ → γ}
    (a : Typed enc f) (b : Typed enc g) : Typed enc (fun x => (f x,g x)) := append a b

theorem applyCode {α : Type} [Code α] {f : δ → α} (a : Typed enc f) {out : α → List Sym}
    (h : ∃ g : List Sym → List Sym, PolyTimeComputable g ∧ ∀ y, g (Code.code y)=out y) :
    Word enc (fun x => out (f x)) := by
  obtain ⟨g,hg,sy⟩ := h
  simpa only [sy] using map a g hg

theorem fst {α γ : Type} [Code α] [Code γ] [CodeScan.HasReader α] {f : δ → α × γ}
    (a : Typed enc f) : Typed enc (fun x => (f x).1) := by
  obtain ⟨g,hg,sy⟩ := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) true
  apply applyCode (out := fun x => Code.code x.1) a; exact ⟨g,hg,fun ⟨x,y⟩ => sy x (Code.code y)⟩

theorem snd {α γ : Type} [Code α] [Code γ] [CodeScan.HasReader α] {f : δ → α × γ}
    (a : Typed enc f) : Typed enc (fun x => (f x).2) := by
  obtain ⟨g,hg,sy⟩ := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) false
  apply applyCode (out := fun x => Code.code x.2) a; exact ⟨g,hg,fun ⟨x,y⟩ => sy x (Code.code y)⟩

theorem le {f g : δ → ℕ} (a : Typed enc f) (b : Typed enc g) : Flag enc (fun x => decide (f x≤g x)) := by
  obtain ⟨u,hu,sy,_⟩ := CheckArithmetic.le_poly
  apply applyCode (out := fun x => bit (decide (x.1≤x.2))) (pair a b)
  exact ⟨u,hu,fun x => by simpa [bit] using sy x⟩

theorem join {α : Type} [Code α] {f g : δ → List α} (a : Typed enc f) (b : Typed enc g) :
    Typed enc (fun x => f x++g x) := by
  simpa only [CheckArithmetic.join_lists] using append (map a _ CheckArithmetic.dropLast_poly) b

theorem plus {f g : δ → ℕ} (a : Typed enc f) (b : Typed enc g) : Typed enc (fun x => f x+g x) := by
  simpa only [CheckArithmetic.add_nat] using append (map a _ CheckArithmetic.dropLast_poly) b

private def allOnes : DFA Sym Bool where
  start := true
  step := fun q a => q && decide (a=Sym.one)
  accept := {true}
private def flip : CookSequential.Transducer Sym Unit :=
  ⟨(),fun _ _ => (),fun _ a => some (if a=Sym.one then Sym.stop else .one)⟩

theorem neg {f : δ → Bool} (a : Flag enc f) : Flag enc (fun x => !(f x)) := by
  have h := map a _ (CookSequential.polytime flip Sym.one)
  have eq (b : Bool) : CookSequential.output flip () (bit b)=bit (!b) := by cases b <;> rfl
  simpa only [show flip.start=() from rfl,eq] using h

theorem both {f g : δ → Bool} (a : Flag enc f) (b : Flag enc g) : Flag enc (fun x => f x && g x) := by
  obtain ⟨u,hu,sy⟩ := CookSequential.classify_polytime allOnes Sym.one Sym.stop
  have h := map (append a b) u hu
  have eq (x y : Bool) : u (bit x++bit y)=bit (x && y) := by
    rw [sy]; cases x <;> cases y <;> simp [bit,allOnes,DFA.mem_accepts,DFA.eval,DFA.evalFrom]
  simpa only [eq] using h

theorem any {f g : δ → Bool} (a : Flag enc f) (b : Flag enc g) : Flag enc (fun x => f x || g x) := by
  simpa only [Bool.not_and,Bool.not_not] using neg (both (neg a) (neg b))

open Classical in
theorem valid {α : Type} [Code α] [CodeScan.HasReader α] {f : δ → List Sym} (a : Word enc f) :
    Flag enc (fun x => decide (∃ y : α, f x=Code.code y)) := by
  classical
  let r := CodeScan.HasReader.reader (α := α)
  obtain ⟨u,hu,sy⟩ := CookSequential.classify_polytime (CodeScan.dfa r) Sym.one Sym.stop
  have h := map a u hu
  have eq (s : List Sym) : u s=bit (decide (∃ y : α, s=Code.code y)) := by
    rw [sy,← CodeScan.dfa_codes]
    change [if ∃ y : α, Code.code y=s then Sym.one else .stop]=_
    by_cases e : ∃ y : α, s=Code.code y <;> simp [bit,e,show (∃ y : α, Code.code y=s) ↔ (∃ y : α, s=Code.code y) by simp only [eq_comm]]
  simpa only [eq] using h

end VHC.CheckCircuit



namespace VHC.YoungControl.RotatedInterval
open CookPvsNP

inductive Cell where | count | high | tmp | output
  deriving DecidableEq
open Cell

instance : Fintype Cell where
  elems := {count,high,tmp,output}
  complete := by intro j; cases j <;> simp

def store (n hi : ℕ) (acc : List Sym) : Cell → List Sym
  | .count => Code.code n | .high => Code.code hi | .tmp => [] | .output => acc

def payload (xs : List ℕ) := xs.flatMap (fun a => Sym.cons :: Code.code a)
def interval (b n : ℕ) := (List.range n).map (b + ·)

private def decBoth (_ : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=count ∨ j=high then .pop else .keep

private def body : StackProg Cell Sym :=
  .seq (.act decBoth) (.seq (copyProg high output tmp) (pushProg output .cons))

private def test (h : Cell → Option Sym) := decide (h count = some .one)
def emit : StackProg Cell Sym := .loop test body

private theorem body_exec (n h : ℕ) (acc : List Sym) :
    body.Exec (store (n+1) (h+1) acc) (store n h (.cons :: (Code.code h ++ acc))) (6*h+13) := by
  have dec : (StackProg.act decBoth).Exec (store (n+1) (h+1) acc) (store n h acc) 1 := by
    convert StackProg.Exec.act decBoth (store (n+1) (h+1) acc) using 1
    funext j; cases j <;> simp [StackProg.applyAct,decBoth,StackAct.apply,store,Code.code,List.replicate_succ]
  have cp := stack_copy high output tmp (by decide) (by decide) (by decide) (store n h acc) rfl
  have e : Function.update (store n h acc) output (store n h acc high ++ store n h acc output) =
      store n h (Code.code h ++ acc) := by funext j; cases j <;> rfl
  rw [e] at cp
  have push := (stack_basic_macros output (store n h (Code.code h ++ acc))).1 Sym.cons
  have ep : Function.update (store n h (Code.code h ++ acc)) output (.cons :: (Code.code h ++ acc)) =
      store n h (.cons :: (Code.code h ++ acc)) := by funext j; cases j <;> rfl
  change (pushProg output Sym.cons).Exec _ (Function.update _ output (.cons :: (Code.code h ++ acc))) 1 at push
  rw [ep] at push
  have len : (store n h acc high).length = h+1 := by simp [store,Code.code]
  rw [len] at cp
  rw [show 6*h+13 = 1+1+(6*(h+1)+3+1+1) by omega]
  exact .seq dec (.seq cp push)

theorem emit_exec (b n : ℕ) (acc : List Sym) :
    ∃ t ≤ (6*(b+n)+15)*n+1, emit.Exec (store n (b+n) acc)
        (store 0 b (payload (interval b n) ++ acc)) t := by
  induction n generalizing acc with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    let next := Sym.cons :: (Code.code (b+n) ++ acc)
    obtain ⟨t,ht,run⟩ := ih next
    have r := StackProg.Exec.loopTrue (test := test)
      (show test (fun j => (store (n+1) (b+n+1) acc j).head?) = true by
        simp [test,store,Code.code,List.replicate_succ])
      (body_exec n (b+n) acc) run
    refine ⟨1+(6*(b+n)+13)+1+t,?_,?_⟩
    · have h := Nat.mul_le_mul_right n (show 6*(b+n)+15 ≤ 6*(b+(n+1))+15 by omega)
      rw [Nat.mul_succ] <;> omega
    · simpa [emit,next,interval,payload,List.range_succ,List.append_assoc,Nat.add_assoc] using r

theorem rotated (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) :
    cloneBlock N s c = interval (2+(c-2)*N+s) (N-s) ++ interval (2+(c-2)*N) s := by
  let b := 2+(c-2)*N
  have split : List.range N = List.range s ++ (List.range (N-s)).map (s + ·) := by
    simpa [Nat.add_sub_of_le hs] using (List.range_add (n := s) (m := N-s))
  rw [cloneBlock,if_neg (by omega),List.rotate_eq_drop_append_take (by simpa using hs),split]
  simp [interval,Function.comp_def,Nat.add_assoc]

private abbrev Reg := Bool ⊕ Cell

private def swap : Reg → Reg
  | .inl false => .inr count | .inl true => .inr high
  | .inr .count => .inl false | .inr .high => .inl true
  | .inr j => .inr j

private theorem swap_swap (j : Reg) : swap (swap j) = j := by
  rcases j with j | j <;> cases j <;> rfl

private def switched : StackProg Reg Sym → StackProg Reg Sym
  | .act f => .act (fun h j => f (h ∘ swap) (swap j))
  | .seq p q => .seq (switched p) (switched q)
  | .branch c p q => .branch (fun h => c (h ∘ swap)) (switched p) (switched q)
  | .loop c p => .loop (fun h => c (h ∘ swap)) (switched p)

private theorem switched_exec {p : StackProg Reg Sym} {s t : Reg → List Sym} {n : ℕ}
    (run : p.Exec s t n) : (switched p).Exec (s ∘ swap) (t ∘ swap) n := by
  induction run with
  | act f s =>
    unfold switched
    convert StackProg.Exec.act (fun h j => f (h ∘ swap) (swap j)) (s ∘ swap) using 1
    funext j
    simp [StackProg.applyAct,Function.comp_def,swap_swap]
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue (by simpa [Function.comp_def,swap_swap] using h) ih
  | branchFalse h _ ih => exact .branchFalse (by simpa [Function.comp_def,swap_swap] using h) ih
  | loopFalse h => exact .loopFalse (by simpa [Function.comp_def,swap_swap] using h)
  | loopTrue h _ _ ih jh => exact .loopTrue (by simpa [Function.comp_def,swap_swap] using h) ih jh

private def bank (n h : ℕ) (j : Bool) := if j then Code.code h else Code.code n

def blockMachine : StackProg (Bool ⊕ Cell) Sym :=
  .seq (StackFrame.right emit) (switched (StackFrame.right emit))

/-- With its two unary interval descriptors loaded, the same finite program emits
every cyclic block, leaving the supplied output suffix intact. -/
theorem block_exec (N s c : ℕ) (hs : s ≤ N) (hc : 2 ≤ c) (acc : List Sym) :
    let b := 2+(c-2)*N
    ∃ t ≤ (6*(b+N)+15)*N+3, ∃ dst,
      blockMachine.Exec (Sum.elim (bank (N-s) (b+N)) (store s (b+s) acc)) dst t ∧
      dst (.inr output) = payload (cloneBlock N s c) ++ acc := by
  intro b
  let lo := payload (interval b s) ++ acc
  obtain ⟨t,ht,r⟩ := emit_exec b s acc
  obtain ⟨u,hu,q⟩ := emit_exec (b+s) (N-s) lo
  have L := StackFrame.right_exec (bank (N-s) (b+N)) r
  have R := switched_exec (StackFrame.right_exec (bank 0 b) q)
  have he : (Sum.elim (bank 0 b) (store (N-s) (b+s+(N-s)) lo) ∘ swap) =
      Sum.elim (bank (N-s) (b+N)) (store 0 b lo) := by
    have eq : b+s+(N-s) = b+N := by omega
    rw [eq]; funext j; rcases j with j | j <;> cases j <;> rfl
  rw [he] at R
  have run := StackProg.Exec.seq L R
  refine ⟨t+1+u,?_,_,run,?_⟩
  · have h := Nat.mul_le_mul_right s (show 6*(b+s)+15 ≤ 6*(b+N)+15 by omega)
    rw [show b+s+(N-s) = b+N by omega] at hu
    have eq : (6*(b+N)+15)*s + (6*(b+N)+15)*(N-s) = (6*(b+N)+15)*N := by
      rw [← Nat.mul_add,show s+(N-s)=N by omega]
    omega
  · rw [rotated N s c hs hc]
    simp [Function.comp_def,swap,store,payload,lo,b,List.append_assoc]

end VHC.YoungControl.RotatedInterval


namespace VHC.YoungControl.SupportCode
open CookPvsNP
open RotatedInterval (Cell store payload interval emit)
open RotatedInterval.Cell

/-- Prefix a fixed word to a register in its original order. -/
def pushWord {K A : Type} [DecidableEq K] (r : K) : List A → StackProg K A
  | [] => .act (fun _ _ => .keep)
  | x::xs => .seq (pushWord r xs) (pushProg r x)

theorem prefix_exec {K A : Type} [DecidableEq K] (r : K) (w : List A) (s : K → List A) :
    (pushWord r w).Exec s (Function.update s r (w ++ s r)) (2*w.length+1) := by
  induction w with
  | nil =>
    simp only [List.nil_append,Function.update_eq_self,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact StackProg.Exec.act (fun (_ : K → Option A) (_ : K) => StackAct.keep) s
  | cons x xs ih =>
    have p := (stack_basic_macros r (Function.update s r (xs ++ s r))).1 x
    simpa [pushWord,Function.update_idem,Nat.mul_succ,Nat.add_assoc] using StackProg.Exec.seq ih p

private def front (special : Bool) : List ℕ := if special then [3,4,0,1] else [3,4]
private def back (special : Bool) : List ℕ := if special then [2] else [0,1,2]
private def five := List.replicate 5 Sym.one

private def machine (special : Bool) : StackProg Cell Sym :=
  .seq (copyProg count high tmp) <| .seq (pushWord high five) <|
  .seq (pushWord output (Code.code (back special))) <| .seq emit (pushWord output (payload (front special)))

theorem polytime (special : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ m : ℕ, f (Code.code m) = Code.code (supportBallot m special)) ∧
      ∀ w, (¬ ∃ m : ℕ, w = Code.code m) → f w = [] := by
  apply StackGuard.compile_codes count output (by decide) (machine special) _ 120 2
  intro m
  let ini := fun j : Cell => if j=count then Code.code m else []
  let mid := store m m []
  have copy := stack_copy count high tmp (by decide) (by decide) (by decide) ini rfl
  have eq : Function.update ini high (ini count ++ ini high) = mid := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eq] at copy
  have hi := prefix_exec high five mid
  have eh : Function.update mid high (five ++ mid high) = store m (5+m) [] := by
    funext j; cases j <;> first | rfl | simp only [five,mid,store,Code.code,List.replicate_add,List.append_assoc,Function.update_self]
  rw [eh] at hi
  let tail := Code.code (back special)
  have bk := prefix_exec output tail (store m (5+m) [])
  have eb : Function.update (store m (5+m) []) output (tail ++ store m (5+m) [] output) =
      store m (5+m) tail := by funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [eb] at bk
  obtain ⟨n,hn,run⟩ := RotatedInterval.emit_exec 5 m tail
  have fr := prefix_exec output (payload (front special)) (store 0 5 (payload (interval 5 m) ++ tail))
  have all := StackProg.Exec.seq copy (.seq hi (.seq bk (.seq run fr)))
  refine ⟨_,_,all,?_,?_⟩
  · change Function.update _ output _ output = _
    rw [Function.update_self]
    cases special <;> simp [store,front,back,tail,interval,supportBallot,payload,Code.code,List.append_assoc]
  · have len : (ini count).length=m+1 := by simp [ini,Code.code]
    have len' : (Code.code m).length=m+1 := by simp [Code.code]
    have lf : (payload (front special)).length ≤ 16 := by cases special <;> decide
    have lb : tail.length ≤ 10 := by cases special <;> decide
    rw [len,len']
    change 6*(m+1)+3+1+(2*5+1+1+(2*tail.length+1+1+(n+1+(2*(payload (front special)).length+1)))) ≤ 120*(m+1+1)^2
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at hn ⊢
    omega

end VHC.YoungControl.SupportCode


namespace VHC.EncodedPair
open CookPvsNP
open Cell

def selectWord (z w : List Sym) := match w with
  | .one::xs => xs | .stop::_ => z | _ => []

private def headIs (s : Sym) (h : Cell → Option Sym) := decide (h input = some s)
private def keepTail : StackProg Cell Sym := .seq (popProg input) (copyProg input out rev)
private def selectProg (z : List Sym) : StackProg Cell Sym :=
  .branch (headIs .one) keepTail (.branch (headIs .stop) (YoungControl.SupportCode.pushWord out z) (.act (fun _ _ => .keep)))
private def ini (w : List Sym) (j : Cell) := if j=input then w else []

theorem select_polytime (z : List Sym) : PolyTimeComputable (selectWord z) := by
  obtain ⟨d,hd⟩ := polynomial_absorb 8 1 (2*z.length+8)
  apply stack_program_polytime (selectProg z) input out _ d
  intro w
  have inactive (w : List Sym) (hn : (headIs .one fun j => (ini w j).head?) = false)
      (hs : (headIs .stop fun j => (ini w j).head?) = false) :
      (selectProg z).Exec (ini w) (ini w) 3 := by
    apply StackProg.Exec.branchFalse (n := 2) hn
    apply StackProg.Exec.branchFalse (n := 1) hs
    exact StackProg.Exec.act (fun (_ : Cell → Option Sym) (_ : Cell) => StackAct.keep) _
  have small (w : List Sym) : 3 ≤ w.length^d+d := by
    refine le_trans ?_ (hd w.length); simp only [pow_one] <;> omega
  cases w with
  | nil => exact ⟨_,_,small [],inactive [] rfl rfl,rfl⟩
  | cons a xs =>
    cases a with
    | nil => exact ⟨_,_,small _,inactive (.nil::xs) rfl rfl,rfl⟩
    | cons => exact ⟨_,_,small _,inactive (.cons::xs) rfl rfl,rfl⟩
    | stop =>
      have push := YoungControl.SupportCode.prefix_exec out z (ini (.stop::xs))
      refine ⟨_,1+(1+(2*z.length+1)),le_trans ?_ (hd (xs.length+1)),.branchFalse (by rfl) (.branchTrue (by rfl) push),?_⟩
      · simp only [pow_one] <;> omega
      · simp [ini,selectWord]
    | one =>
      have pop : (popProg input).Exec (ini (.one::xs)) (ini xs) 1 := by
        convert (stack_basic_macros input _).2.1 using 1
        funext j; cases j <;> rfl
      have cp := stack_copy input out rev (by decide) (by decide) (by decide) (ini xs) rfl
      refine ⟨_,1+(1+1+(6*xs.length+3)),le_trans ?_ (hd (xs.length+1)),.branchTrue (by rfl) (.seq pop cp),?_⟩
      · simp only [pow_one] <;> omega
      · simp [ini,selectWord]

theorem guard {α : Type} [Code α] {test : α → Bool} {value : α → List Sym} (fallback : List Sym)
    (check : Computes (fun x => [if test x then Sym.one else .stop])) (body : Computes value) :
    Computes (fun x => if test x then value x else fallback) := by
  obtain ⟨f,hf,yes,no⟩ := parallel check body
  refine ⟨selectWord fallback ∘ f,polyTimeComputable_comp _ _ hf (select_polytime fallback),?_,?_⟩
  · intro x; simp only [Function.comp_apply,yes,List.singleton_append]; cases test x <;> rfl
  · intro w hw; simp [Function.comp_apply,no w hw,selectWord]

private def flipAct (h : Cell → Option Sym) (j : Cell) : StackAct Sym :=
  if j=out then match h input with
    | some .one => .push .stop | some .stop => .push .one | _ => .keep
  else .keep
private def flipWord (w : List Sym) := (StackProg.applyAct flipAct (ini w)) out

private theorem flip_polytime : PolyTimeComputable flipWord := by
  apply stack_program_polytime (.act flipAct) input out _ 1
  intro w; exact ⟨_,1,by omega,StackProg.Exec.act _ _,rfl⟩

theorem choose {α : Type} [Code α] {test : α → Bool} {left right : α → List Sym}
    (check : Computes (fun x => [if test x then Sym.one else .stop]))
    (yes : Computes left) (no : Computes right) :
    Computes (fun x => if test x then left x else right x) := by
  have neg : Computes (fun x => [if !(test x) then Sym.one else .stop]) := by
    obtain ⟨f,hf,fy,fn'⟩ := check
    refine ⟨flipWord ∘ f,polyTimeComputable_comp _ _ hf flip_polytime,?_,?_⟩
    · intro x; simp only [Function.comp_apply,fy]; cases test x <;> rfl
    · intro w hw; simp only [Function.comp_apply,fn' w hw]; rfl
  have h := parallel (guard [] check yes) (guard [] neg no)
  convert h using 2
  rename_i x; cases test x <;> simp

end VHC.EncodedPair


namespace VHC.Parse

/-- A prefix parser consumes one codeword and returns the unconsumed suffix. -/
structure Parser (α : Type) [Code α] where
  read : List Sym → Option (α × List Sym)
  spec : ∀ s x t, read s = some (x,t) ↔ s = Code.code x ++ t

def natRead : List Sym → Option (ℕ × List Sym)
  | .stop :: t => some (0,t)
  | .one :: s => (natRead s).map fun p => (p.1 + 1,p.2)
  | _ => none

private theorem natCodeSucc (n : ℕ) :
    Code.code (n+1) = Sym.one :: Code.code n := by
  change (List.replicate (n+1) Sym.one ++ [Sym.stop]) = _
  rw [List.replicate_succ]
  rfl

@[simp] private theorem codeZero : Code.code (0 : ℕ) = [Sym.stop] := rfl

@[simp] private theorem codeNil {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl

def natParser : Parser ℕ where
  read := natRead
  spec := by
    intro s
    induction s with
    | nil => intro n t; cases n <;> simp [natRead,natCodeSucc]
    | cons a s ih =>
      intro n t
      cases a <;> cases n <;>
        simp [natRead,natCodeSucc,Option.map_eq_some_iff,Prod.exists,ih]

def prodParser {α β : Type} [Code α] [Code β] (p : Parser α) (q : Parser β) :
    Parser (α × β) where
  read s := do
    let (a,t) ← p.read s
    let (b,u) ← q.read t
    return ((a,b),u)
  spec := by
    rintro s ⟨a,b⟩ u
    change _ ↔ s = (Code.code a ++ Code.code b) ++ u
    simp [Option.bind_eq_some_iff, Prod.exists, p.spec, q.spec,List.append_assoc]

/-- Fuel counts available list constructors, one input symbol per constructor. -/
def listRead {α : Type} [Code α] (p : Parser α) :
    ℕ → List Sym → Option (List α × List Sym)
  | 0, _ => none
  | _+1, .nil :: t => some ([],t)
  | n+1, .cons :: s => do
    let (x,t) ← p.read s
    let (xs,u) ← listRead p n t
    return (x::xs,u)
  | _+1, _ => none

private theorem listCodeCons {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]
  rfl

private theorem listSpec {α : Type} [Code α] (p : Parser α) (fuel : ℕ) :
    ∀ s : List Sym, s.length < fuel → ∀ xs t,
      listRead p fuel s = some (xs,t) ↔ s = Code.code xs ++ t := by
  induction fuel with
  | zero => simp
  | succ n ih =>
    intro s h xs t
    cases s with
    | nil => cases xs <;> simp [listRead,listCodeCons]
    | cons a s =>
      cases a <;> cases xs <;> simp [listRead,listCodeCons,Option.bind_eq_some_iff,Prod.exists,p.spec]
      rename_i x xs
      constructor
      · rintro ⟨u,rfl,hu⟩
        have hl : u.length < n := by simp at h <;> omega
        rw [(ih u hl _ _).mp hu]
      · rintro rfl
        refine ⟨_,rfl,?_⟩
        apply (ih _ (by simp at h ⊢ <;> omega) _ _).mpr
        rfl

def listParser {α : Type} [Code α] (p : Parser α) : Parser (List α) where
  read s := listRead p (s.length+1) s
  spec s := listSpec p _ s (by omega)

/-- Accept only complete codes, rejecting trailing junk. -/
def decode {α : Type} [Code α] (p : Parser α) (s : List Sym) : Option α :=
  match p.read s with
  | some (a,[]) => some a
  | _ => none

theorem decode_spec {α : Type} [Code α] (p : Parser α) (s : List Sym) (a : α) :
    decode p s = some a ↔ s = Code.code a := by
  have h := p.spec s a []
  simp only [List.append_nil] at h
  rw [← h]
  unfold decode
  cases e : p.read s with
  | none => simp
  | some v => obtain ⟨x,t⟩ := v; cases t <;> simp

/-- A total implementation of a map on encoded instances. -/
def liftCode {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) : List Sym :=
  ((decode p s).map fun x => Code.code (f x)).getD []

theorem lift_valid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β) (x : α) :
    liftCode p f (Code.code x) = Code.code (f x) := by
  simp [liftCode,(decode_spec p _ x).mpr rfl]

theorem lift_invalid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) (h : ¬ ∃ x : α, s = Code.code x) : liftCode p f s = [] := by
  cases e : decode p s with
  | none => simp [liftCode,e]
  | some x => exact (h ⟨x,(decode_spec p s x).mp e⟩).elim

theorem encoded_reduction_iff {α β : Type} [Code α] [Code β]
    (p : Parser α) (g : α → β) :
    (∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x) = Code.code (g x)) ∧
      (∀ s, (¬ ∃ x : α, s = Code.code x) → f s = [])) ↔
        CookPvsNP.PolyTimeComputable (liftCode p g) := by
  constructor
  · rintro ⟨f,hp,hv,hi⟩
    have he : f = liftCode p g := by
      funext s
      by_cases h : ∃ x : α, s = Code.code x
      · obtain ⟨x,rfl⟩ := h
        rw [hv,lift_valid]
      · rw [hi s h,lift_invalid _ _ _ h]
    exact he ▸ hp
  · intro hp
    exact ⟨_,hp,lift_valid p g,lift_invalid p g⟩

def memberAddParser : Parser (List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :=
  let ns := listParser natParser
  let edge := prodParser natParser natParser
  prodParser ns (prodParser ns (prodParser (listParser edge) edge))

end VHC.Parse


namespace VHC.CheckCircuit
open CookPvsNP
variable {B δ α : Type} [Fintype B] [Code α] [CodeScan.HasReader α] {enc : δ → List B}

def readOr (r : Parse.Parser α) (fallback : α) (s : List Sym) := (Parse.decode r s).getD fallback

open Classical in
theorem read (r : Parse.Parser α) (fallback : α) {g : δ → List Sym} (h : Word enc g) :
    Typed enc (fun x => readOr r fallback (g x)) := by
  classical
  let z := Code.code fallback
  have work := map (append (valid (α := α) h) h) (EncodedPair.selectWord z) (EncodedPair.select_polytime z)
  have eq (s : List Sym) : EncodedPair.selectWord z (bit (decide (∃ y : α, s=Code.code y))++s)=
      Code.code (readOr r fallback s) := by
    cases e : Parse.decode r s with
    | none =>
      have no : ¬∃ y : α, s=Code.code y := by
        rintro ⟨y,eq⟩; have pe := (Parse.decode_spec r s y).2 eq; rw [e] at pe; contradiction
      simp [bit,no,EncodedPair.selectWord,readOr,e,z]
    | some y =>
      have eq := (Parse.decode_spec r s y).1 e
      have yes : ∃ y : α, s=Code.code y := ⟨y,eq⟩
      simpa [bit,yes,EncodedPair.selectWord,readOr,e] using eq
  simpa only [eq] using work

def lastYes : DFA Sym Bool where
  start := false
  step := fun _ a => decide (a=Sym.one)
  accept := {true}

theorem mem_P {L : Lang B} {b : List B → Bool} (h : Flag id b) (spec : ∀ s, b s ↔ s∈L) :
    L∈P B := by
  obtain ⟨f,hf,hw⟩ := h
  apply mem_P_of_polyReducible L lastYes.accepts _ (CookScan.dfa_in_P lastYes)
  refine ⟨f,hf,?_⟩
  intro s
  rw [← spec,← show id s=s from rfl,hw]
  change b s = true ↔ bit (b s) ∈ lastYes.accepts
  cases b s <;> simp [bit,lastYes,DFA.mem_accepts,DFA.eval,DFA.evalFrom]

end VHC.CheckCircuit


namespace VHC.UnaryPair
open CookPvsNP
inductive Reg where | input | width | out | tmp
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {input,width,out,tmp}
  complete := by intro j; cases j <;> simp
private def state (n i s : ℕ) : Reg → List Sym
  | .input => Code.code n
  | .width => List.replicate i .one
  | .out => Code.code s
  | .tmp => []
private def advance (_ : Reg → Option Sym) : Reg → StackAct Sym
  | .input => .pop | .width | .out => .push .one | .tmp => .keep
private def copyWidth : StackProg Reg Sym := copyProg width out tmp
private def body : StackProg Reg Sym := .seq copyWidth (.seq copyWidth (.act advance))
private def more (h : Reg → Option Sym) := decide (h input=some .one)
private def squareLoop := StackProg.loop more body

private theorem copyWidth_run (n i s : ℕ) :
    copyWidth.Exec (state n i s) (state n i (i+s)) (6*i+3) := by
  have h := stack_copy width out tmp (by decide) (by decide) (by decide) (state n i s) rfl
  have eq : Function.update (state n i s) out (state n i s width ++ state n i s out) = state n i (i+s) := by
    funext j; cases j <;> first | rfl | change List.replicate i Sym.one ++ Code.code s = Code.code (i+s); simp only [Code.code,List.replicate_add,List.append_assoc]
  rw [eq] at h
  simpa only [copyWidth,state,List.length_replicate] using h

private theorem run (n i s : ℕ) : ∃ t k,
    squareLoop.Exec (state n i s) t k ∧ t out=Code.code (s+2*i*n+n*n) ∧
    k ≤ n*(12*(n+i)+13)+1 := by
  induction n generalizing i s with
  | zero => exact ⟨_,1,.loopFalse (by rfl),by simp [state],by simp⟩
  | succ n ih =>
    have a : (StackProg.act advance).Exec (state (n+1) i (i+(i+s))) (state n (i+1) ((i+(i+s))+1)) 1 := by
      convert StackProg.Exec.act advance (state (n+1) i (i+(i+s))) using 1
      funext j; cases j <;> simp [StackProg.applyAct,advance,state,StackAct.apply,Code.code,List.replicate_succ]
    obtain ⟨t,k,h,endEq,hk⟩ := ih (i+1) (i+(i+s)+1)
    have step := StackProg.Exec.seq (copyWidth_run (n+1) i s) (.seq (copyWidth_run (n+1) i (i+s)) a)
    have rr := StackProg.Exec.loopTrue (test := more) (p := body)
      (s := state (n+1) i s) (by simp [more,state,Code.code,List.replicate_succ]) step h
    refine ⟨_,_,rr,endEq.trans (congrArg Code.code (by ring)),?_⟩
    nlinarith

theorem square_poly : EncodedPair.Computes (fun n : ℕ => Code.code (n*n)) := by
  let prog : StackProg Reg Sym := .seq (pushProg out .stop) squareLoop
  apply StackGuard.compile_codes input out (by decide) prog _ 30 2
  intro n
  let ini := fun j : Reg => if j=input then Code.code n else []
  have p := (stack_basic_macros out ini).1 Sym.stop
  have eq : Function.update ini out (Sym.stop :: ini out)=state n 0 0 := by funext j; cases j <;> rfl
  rw [eq] at p
  obtain ⟨t,k,h,ee,hk⟩ := run n 0 0
  refine ⟨_,_,StackProg.Exec.seq p h,by simpa using ee,?_⟩
  simp only [Code.code,List.length_append,List.length_replicate,List.length_singleton] at *
  nlinarith

open CheckCircuit
variable {B δ : Type} [Fintype B] {enc : δ → List B}

theorem square {a : δ → ℕ} (ha : Typed enc a) : Typed enc (fun x => a x*a x) := by
  obtain ⟨f,hf,sy,_⟩ := square_poly
  exact applyCode (out := fun n : ℕ => Code.code (n*n)) ha ⟨f,hf,sy⟩

theorem chooseWord {c : δ → Bool} {f g : δ → List Sym} (hc : Flag enc c)
    (hf : Word enc f) (hg : Word enc g) : Word enc (fun x => if c x then f x else g x) := by
  have left := CheckCircuit.map (append hc hf) _ (EncodedPair.select_polytime [])
  have right := CheckCircuit.map (append (neg hc) hg) _ (EncodedPair.select_polytime [])
  convert append left right using 2 with x
  cases h : c x <;> simp [h,bit,EncodedPair.selectWord]

/-- Mathlib's square pairing, evaluated directly on unary vertex indices. -/
theorem pairNat {a b : δ → ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Typed enc (fun x => Nat.pair (a x) (b x)) := by
  have h := chooseWord (le hb ha) (plus (plus (square ha) ha) hb) (plus (square hb) ha)
  convert h using 2 with x
  by_cases lt : a x<b x
  · simp [Nat.pair,lt,Nat.not_le_of_lt lt]
  · simp [Nat.pair,lt,Nat.le_of_not_gt lt]

end VHC.UnaryPair


namespace VHC.StackReset
open CookPvsNP
variable {K A : Type}

theorem stack_length {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (j : K) : (t j).length ≤ (s j).length+n := by
  induction run with
  | act f s =>
    unfold StackProg.applyAct
    cases f (fun k => (s k).head?) j <;> simp [StackAct.apply] <;> omega
  | seq _ _ ih jh => omega
  | branchTrue _ _ ih => omega
  | branchFalse _ _ ih => omega
  | loopFalse _ => omega
  | loopTrue _ _ _ ih jh => omega

variable [Fintype K] [DecidableEq K]
private noncomputable def more (o : K) (h : K → Option A) : Bool := by
  classical exact decide (∃ j, j ≠ o ∧ (h j).isSome)
private def discard (o : K) (_ : K → Option A) (j : K) : StackAct A :=
  if j=o then .keep else .pop
noncomputable def reset (o : K) : StackProg K A := .loop (more o) (.act (discard o))
def saved (o : K) (acc : List A) (j : K) := if j=o then acc else []

theorem reset_exec (o : K) (m : ℕ) (s : K → List A) (h : ∀ j, j ≠ o → (s j).length ≤ m) :
    ∃ t ≤ 3*m+1, (reset o).Exec s (saved o (s o)) t := by
  classical
  induction m generalizing s with
  | zero =>
    have empty (j) (hj : j ≠ o) : s j = [] := List.length_eq_zero_iff.mp (by have := h j hj <;> omega)
    have e : s = saved o (s o) := by funext j; by_cases hj : j=o <;> simp_all [saved]
    have idle : ¬ ∃ j, j ≠ o ∧ ((s j).head?).isSome := by
      rintro ⟨j,hj,hactive⟩
      simp [empty j hj] at hactive
    exact ⟨1,by omega,by rw [← e]; exact .loopFalse (by simpa [more] using idle)⟩
  | succ m ih =>
    by_cases active : ∃ j, j ≠ o ∧ ((s j).head?).isSome
    · let next := StackProg.applyAct (discard o) s
      have keep : next o = s o := by simp [next,StackProg.applyAct,discard,StackAct.apply]
      have bound (j) (hj : j ≠ o) : (next j).length ≤ m := by
        have := h j hj
        simp [next,StackProg.applyAct,discard,hj,StackAct.apply] <;> omega
      obtain ⟨n,hn,q⟩ := ih next bound
      rw [keep] at q
      exact ⟨1+1+1+n,by omega,.loopTrue (by simpa [more] using active) (StackProg.Exec.act _ _) q⟩
    · have e : saved o (s o) = s := by
        funext j; by_cases hj : j=o
        · simp [saved,hj]
        · simp only [saved,if_neg hj]
          cases eq : s j with
          | nil => rfl
          | cons a l => exact False.elim (active ⟨j,hj,by simp [eq]⟩)
      rw [e]
      exact ⟨1,by omega,.loopFalse (by simpa [more] using active)⟩

/-- A transducer returning a suffix-extended output can be reused on the next
item with every work register empty. Cleanup time is independent of the output
stack's size. -/
theorem exec_then_reset (o : K) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (M : ℕ) (small : ∀ j, j ≠ o → (s j).length ≤ M) :
    ∃ k ≤ 4*n+3*M+2, (p.seq (reset o)).Exec s (saved o (t o)) k := by
  obtain ⟨k,hk,done⟩ := reset_exec o (M+n) t (fun j hj => (stack_length run j).trans (by have := small j hj <;> omega))
  exact ⟨n+1+k,by omega,.seq run done⟩

end VHC.StackReset


namespace VHC.CookSubroutine
open Classical
open CookPvsNP
variable {Γ : Type} [DecidableEq Γ] (M : TM Γ)
abbrev Key (M : TM Γ) := (M.Q × Option Γ) ⊕ (Bool × Option Γ)
private def bit (a b : Option Γ) : Sym := if a=b then .one else .stop
private def tape (xs : List (Option Γ)) (a : Option Γ) := xs.map (bit a)
def store (c : Cfg Γ M.Q) : Key M → List Sym
  | .inl q => if q=(c.state,c.head) then [.one] else []
  | .inr (false,a) => tape c.left a
  | .inr (true,a) => tape c.right a

private noncomputable def marker (h : Key M → Option Sym) : M.Q × Option Γ :=
  if e : ∃ q, h (.inl q)=some .one then e.choose else (M.q₀,none)
private noncomputable def top (h : Key M → Option Sym) (side : Bool) : Option Γ :=
  if e : ∃ a, h (.inr (side,a))=some .one then e.choose else none

private theorem marker_spec (c : Cfg Γ M.Q) :
    marker M (fun j => (store M c j).head?)=(c.state,c.head) := by
  have yes : ∃ q, (store M c (.inl q)).head?=some .one := ⟨(c.state,c.head),by simp [store]⟩
  rw [marker,dif_pos yes]
  have uniq (q) (hh : (store M c (.inl q)).head? = some .one) : q=(c.state,c.head) := by
    by_contra ne
    simp only [store,if_neg ne,List.head?_nil] at hh
    cases hh
  exact uniq _ yes.choose_spec

private theorem top_spec (c : Cfg Γ M.Q) (side : Bool) :
    top M (fun j => (store M c j).head?) side=(if side then c.right else c.left).headD none := by
  have same (l : List (Option Γ)) :
      (if e : ∃ a, (tape l a).head?=some .one then e.choose else none)=l.headD none := by
    cases l with
    | nil => simp [tape]
    | cons a l =>
      have yes : ∃ b, (tape (a::l) b).head?=some .one := ⟨a,by simp [tape,bit]⟩
      rw [dif_pos yes]
      have uniq (b) (hh : (tape (a::l) b).head?=some .one) : b=a := by
        by_contra ne
        simp [tape,bit,ne] at hh
      exact uniq _ yes.choose_spec
  cases side <;> exact same _

private noncomputable def go (h : Key M → Option Sym) := let q := marker M h
  decide (q.1≠M.qaccept ∧ q.1≠M.qreject)
private def updateFlag {α : Type} [DecidableEq α] (s q next : α) : StackAct Sym :=
  if s=next then (if s=q then .keep else .push .one) else .pop
private theorem update_spec {α : Type} [DecidableEq α] (s q next : α) :
    (updateFlag s q next).apply (if s=q then [Sym.one] else []) = (if s=next then [.one] else []) := by
  unfold updateFlag
  split <;> split_ifs <;> rfl

private noncomputable def act (h : Key M → Option Sym) : Key M → StackAct Sym :=
  let q := marker M h
  let (p,a,d) := M.δ q.1 q.2
  let right := decide (d=Move.right)
  let next := (p,top M h right)
  fun j => match j with
  | .inl s => updateFlag s q next
  | .inr (side,b) => if side=right then .pop else .push (bit b a)

noncomputable def simulate : StackProg (Key M) Sym := .loop (go M) (.act (act M))

private theorem step (c : Cfg Γ M.Q) (hn : ¬ M.IsHalting c) :
    (StackProg.act (act M)).Exec (store M c) (store M (M.step c)) 1 := by
  obtain ⟨p,a,d,ed⟩ : ∃ p a d, M.δ c.state c.head=(p,a,d) := by
    rcases M.δ c.state c.head with ⟨p,a,d⟩; exact ⟨_,_,_,rfl⟩
  convert StackProg.Exec.act (act M) (store M c) using 1
  funext j
  cases d <;> rcases j with q|⟨b,x⟩
  all_goals simp only [StackProg.applyAct,act,marker_spec,ed,reduceCtorEq,decide_false,decide_true,top_spec,
    Bool.false_eq_true,if_false,if_true,TM.step,if_neg hn]
  · cases e : c.left <;> simp [store,e,update_spec,List.headD]
  · cases b <;> cases e : c.left <;> simp [store,e,tape,StackAct.apply,List.headD]
  · simp [store,update_spec]
  · cases b <;> cases e : c.right <;> simp [store,e,tape,StackAct.apply,List.headD]

private theorem halt_test (c : Cfg Γ M.Q) (hc : M.IsHalting c) :
    go M (fun j => (store M c j).head?)=false := by
  rcases hc with h|h <;> simp [go,marker_spec,h]

theorem simulate_run (n : ℕ) (c : Cfg Γ M.Q) (halt : M.IsHalting (M.run n c)) :
    ∃ k≤3*n+1, (simulate M).Exec (store M c) (store M (M.run n c)) k := by
  induction n generalizing c with
  | zero =>
    exact ⟨1,by simp,.loopFalse (halt_test M c halt)⟩
  | succ n ih =>
    by_cases hc : M.IsHalting c
    · have fixed : M.run (n+1) c=c := Function.iterate_fixed (by simp [TM.step,hc]) _
      rw [fixed]
      exact ⟨1,by omega,.loopFalse (halt_test M c hc)⟩
    · have eq : M.run (n+1) c=M.run n (M.step c) := Function.iterate_succ_apply .. 
      rw [eq] at halt ⊢
      obtain ⟨k,hk,r⟩ := ih (M.step c) halt
      exact ⟨_,by omega,.loopTrue (by simpa [go,marker_spec,TM.IsHalting,not_or] using hc) (step M c hc) r⟩

abbrev Bank (M : TM Γ) := Bool ⊕ Key M
abbrev input : Bank M := .inl false
abbrev temp : Bank M := .inl true
private def loaded (xs : List Sym) (ys : List (Option Γ)) : Bank M → List Sym
  | .inl false => []
  | .inl true => xs
  | .inr (.inr (true,a)) => tape ys a
  | _ => []

private def loadAct (ι : Sym → Γ) (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inl true => .pop
  | .inr (.inr (true,a)) => .push (bit a ((h (temp M)).map ι))
  | _ => .keep
private def loadTest (h : Bank M → Option Sym) := (h (temp M)).isSome
private def load (ι : Sym → Γ) := StackProg.loop (loadTest M) (.act (loadAct M ι))

private theorem load_run (ι : Sym → Γ) (w : List Sym) (ys : List (Option Γ)) :
    (load M ι).Exec (loaded M w ys) (loaded M [] (w.reverse.map (some ∘ ι) ++ ys)) (3*w.length+1) := by
  induction w generalizing ys with
  | nil => exact .loopFalse (by rfl)
  | cons a w ih =>
    have st : (StackProg.act (loadAct M ι)).Exec (loaded M (a::w) ys) (loaded M w (some (ι a)::ys)) 1 := by
      convert StackProg.Exec.act (loadAct M ι) (loaded M (a::w) ys) using 1
      funext j; rcases j with b|(_|⟨b,x⟩) <;> first | cases b <;> rfl | rfl
    have h := StackProg.Exec.loopTrue (test := loadTest M) (by rfl) st (ih (some (ι a)::ys))
    simpa [load,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

private noncomputable def startAct (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inr (.inl q) => if q=(M.q₀,top M (fun j => h (.inr j)) true) then .push .one else .keep
  | .inr (.inr (true,_)) => .pop
  | _ => .keep
private def initWord (w : List Sym) (j : Bank M) := if j=input M then w else []

noncomputable def prepare (ι : Sym → Γ) : StackProg (Bank M) Sym :=
  .seq (transferProg (input M) (fun j => decide (j=temp M))) (.seq (load M ι) (.act (startAct M)))

theorem prepare_exec (ι : Sym → Γ) (w : List Sym) :
    (prepare M ι).Exec (initWord M w) (Sum.elim (fun _ => []) (store M (M.init (w.map ι)))) (6*w.length+5) := by
  have tr := stack_transfer (input M) (fun j => decide (j=temp M)) (initWord M w)
  have eq : transferStore (input M) (fun j => decide (j=temp M)) (initWord M w)=loaded M w.reverse [] := by
    funext j; rcases j with b|(_|⟨b,x⟩) <;> first | cases b <;> simp [transferStore,initWord,input,temp,loaded,tape] | rfl
  rw [eq] at tr
  let ys := w.map (some ∘ ι)
  have ld := load_run M ι w.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at ld
  let seed : Cfg Γ M.Q := ⟨M.q₀,[],none,ys⟩
  have same : top M (fun j => (loaded M [] ys (.inr j)).head?) true = ys.headD none := by
    have h := top_spec M seed true
    unfold top
    change (if e : ∃ a, (tape ys a).head?=some .one then e.choose else none)=_
    exact h
  have go : (StackProg.act (startAct M)).Exec (loaded M [] ys)
      (Sum.elim (fun _ => []) (store M (M.init (w.map ι)))) 1 := by
    convert StackProg.Exec.act (startAct M) (loaded M [] ys) using 1
    funext j
    rcases j with b|q|⟨b,x⟩
    · cases b <;> rfl
    · change (if q=(M.q₀,((w.map ι).map some).headD none) then [Sym.one] else []) =
        (if q=(M.q₀,top M (fun j => (loaded M [] ys (.inr j)).head?) true) then StackAct.push .one else .keep).apply []
      rw [same,List.map_map]
      change (if q=(M.q₀,ys.headD none) then _ else _) = _
      split <;> rfl
    · cases b <;> simp [store,TM.init,List.map_map,StackProg.applyAct,startAct,loaded,tape,ys,StackAct.apply]
  have result := StackProg.Exec.seq tr (.seq ld go)
  have ck : (initWord M w (input M)).length=w.length := by simp [initWord]
  rw [ck] at result
  rw [show 6*w.length+5=3*w.length+1+1+(3*w.length+1+1+1) by omega]
  exact result

private noncomputable def decode (ι : Sym ↪ Γ) (a : Option Γ) : Option Sym :=
  if h : ∃ s, some (ι s)=a then some h.choose else none

private theorem decode_some (ι : Sym ↪ Γ) (s : Sym) : decode ι (some (ι s))=some s := by
  have h : ∃ y, some (ι y)=some (ι s) := ⟨s,rfl⟩
  rw [decode,dif_pos h]
  exact congrArg some (ι.injective (Option.some.inj h.choose_spec))

private def drainStore (c : Cfg Γ M.Q) (ys : List (Option Γ)) (acc : List Sym) : Bank M → List Sym :=
  Sum.elim (fun b => if b then acc else []) (store M {c with right := ys})

private noncomputable def insertHead (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inr (.inr (true,b)) => .push (bit b (marker M (fun j => h (.inr j))).2)
  | _ => .keep

private noncomputable def drainAct (ι : Sym ↪ Γ) (h : Bank M → Option Sym) : Bank M → StackAct Sym
  | .inl true => match decode ι (top M (fun j => h (.inr j)) true) with
    | none => .keep | some a => .push a
  | .inr (.inr (true,_)) => .pop
  | _ => .keep

private def hasCell (h : Bank M → Option Sym) := (h (.inr (.inr (true,none)))).isSome
private noncomputable def drain (ι : Sym ↪ Γ) := StackProg.loop (hasCell M) (.act (drainAct M ι))

private theorem drain_run (ι : Sym ↪ Γ) (c : Cfg Γ M.Q) (ys : List (Option Γ)) (acc : List Sym) :
    (drain M ι).Exec (drainStore M c ys acc) (drainStore M c [] ((ys.filterMap (decode ι)).reverse++acc))
      (3*ys.length+1) := by
  induction ys generalizing acc with
  | nil => exact .loopFalse (by rfl)
  | cons a ys ih =>
    let acc' := ((decode ι a).toList.reverse ++ acc)
    have readTop : top M (fun j => (drainStore M c (a::ys) acc (.inr j)).head?) true=a :=
      top_spec M {c with right := a::ys} true
    have st : (StackProg.act (drainAct M ι)).Exec (drainStore M c (a::ys) acc) (drainStore M c ys acc') 1 := by
      convert StackProg.Exec.act (drainAct M ι) (drainStore M c (a::ys) acc) using 1
      funext j; rcases j with b|q|⟨b,x⟩
      · cases b
        · rfl
        · change acc'=(match decode ι (top M (fun j => (drainStore M c (a::ys) acc (.inr j)).head?) true) with
                       | none => StackAct.keep | some a => .push a).apply acc
          rw [readTop]; cases e : decode ι a <;> simp [acc',e,StackAct.apply]
      · rfl
      · cases b <;> rfl
    have run := StackProg.Exec.loopTrue (test := hasCell M) (by rfl) st (ih acc')
    cases e : decode ι a <;> simpa [drain,acc',List.filterMap_cons,e,List.reverse_cons,List.append_assoc,
      Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

noncomputable def collect (ι : Sym ↪ Γ) : StackProg (Bank M) Sym :=
  .seq (.act (insertHead M)) (.seq (drain M ι) (transferProg (temp M) (fun j => decide (j=input M))))

private theorem trim_decode (ι : Sym ↪ Γ) (ys : List (Option Γ)) :
    (ys.dropWhile Option.isNone).filterMap (decode ι)=ys.filterMap (decode ι) := by
  induction ys with
  | nil => rfl
  | cons a ys ih => cases a <;> simp [List.dropWhile,decode,List.filterMap_cons,ih]

theorem collect_exec (ι : Sym ↪ Γ) (c : Cfg Γ M.Q) (v : List Sym)
    (eq : M.output c=v.map (some ∘ ι)) : ∃ t k,
    (collect M ι).Exec (Sum.elim (fun _ => []) (store M c)) t k ∧ t (input M)=v ∧ k≤6*c.right.length+11 := by
  let ys := c.head::c.right
  have initial : (StackProg.act (insertHead M)).Exec (Sum.elim (fun _ => []) (store M c))
      (drainStore M c ys []) 1 := by
    convert StackProg.Exec.act (insertHead M) (Sum.elim (fun _ => []) (store M c)) using 1
    funext j; rcases j with b|q|⟨b,x⟩
    · cases b <;> rfl
    · rfl
    · cases b
      · rfl
      · change bit x c.head :: _ = bit x (marker M (fun j => (store M c j).head?)).2 :: _
        rw [marker_spec] <;> rfl
  have rr := drain_run M ι c ys []
  simp only [List.append_nil] at rr
  have out : ys.filterMap (decode ι)=v := by
    have h := congrArg (List.filterMap (decode ι)) eq
    simp only [TM.output,List.filterMap_reverse,trim_decode,List.reverse_reverse] at h
    have keep : ∀ w : List Sym, (w.map (some ∘ ι)).filterMap (decode ι)=w := by
      intro w; induction w with | nil => rfl | cons a w ih => simp [decode_some,ih,List.filterMap_cons]
    exact h.trans (keep v)
  rw [out] at rr
  let post := drainStore M c [] v.reverse
  have tr := stack_transfer (temp M) (fun j => decide (j=input M)) post
  refine ⟨_,_,StackProg.Exec.seq initial (.seq rr tr),?_,?_⟩
  · simp [transferStore,post,temp,input,drainStore]
  · have len := List.length_filterMap_le (f := decode ι) (l := ys)
    rw [out] at len
    change 1+1+(3*ys.length+1+1+(3*v.reverse.length+1))≤_
    simp only [List.length_reverse,ys,List.length_cons] at * <;> omega

/-- Any polynomial-time Cook word map can be called as a clocked stack
subroutine between loop iterations, with all work registers reset. -/
theorem of_polytime {f : List Sym → List Sym} (hf : PolyTimeComputable f) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (i : K) (p : StackProg K Sym) (C d : ℕ),
    ∀ w : List Sym, ∃ n≤C*(w.length+1)^d,
      p.Exec (StackReset.saved i w) (StackReset.saved i (f w)) n := by
  classical
  obtain ⟨Γ',fin,ii,io,T,k,h⟩ := hf
  let i := input T
  let stage := (prepare T ii).seq (StackFrame.right (simulate T))
  let prog := stage.seq (collect T io)
  refine ⟨Bank T,inferInstance,inferInstance,i,prog.seq (StackReset.reset i),1000*(k+1),max k 1,?_⟩
  intro w
  let n := w.length^k+k
  let c := T.run n (T.init (w.map ii))
  obtain ⟨halt,word⟩ := h w
  obtain ⟨u,hu,sim⟩ := simulate_run T n (T.init (w.map ii)) halt
  have pre := prepare_exec T ii w
  have r := StackProg.Exec.seq pre (StackFrame.right_exec (fun _ : Bool => ([] : List Sym)) sim)
  change stage.Exec (StackReset.saved i w) (Sum.elim (fun _ => []) (store T c)) (6*w.length+5+1+u) at r
  have size := StackReset.stack_length r (Sum.inr (Sum.inr (true,(none : Option Γ'))))
  change (tape c.right none).length≤0+(6*w.length+5+1+u) at size
  simp only [tape,List.length_map] at size
  obtain ⟨t,v,finRun,spec,hv⟩ := collect_exec T io c (f w) word
  have joined := StackProg.Exec.seq r finRun
  obtain ⟨m,hm,reset⟩ := StackReset.exec_then_reset i joined 0
    (fun j hj => by simp [StackReset.saved,hj])
  rw [spec] at reset
  refine ⟨m,?_,reset⟩
  let N := (w.length+1)^(max k 1)
  have a : w.length^k≤N := (Nat.pow_le_pow_left (by omega : w.length≤w.length+1) k).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have b : w.length+1≤N := by
    calc
      w.length+1 = (w.length+1)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have pos : 1≤N := by omega
  have kN := Nat.mul_le_mul_left k pos
  change u ≤ 3*(w.length^k+k)+1 at hu
  change m≤1000*(k+1)*N
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  simp only [Nat.mul_one] at kN
  omega
end VHC.CookSubroutine


namespace VHC.ListPrimitives
open CookPvsNP CheckCircuit
theorem const_poly (v : List Sym) : PolyTimeComputable (fun _ : List Sym => v) := by
  apply stack_program_polytime (YoungControl.SupportCode.pushWord true v) false true _ (2*v.length+1)
  intro w
  let start := fun j : Bool => if j=false then w else []
  have run := YoungControl.SupportCode.prefix_exec true v start
  refine ⟨_,_,by omega,run,?_⟩
  simp [start]

theorem id_poly : PolyTimeComputable (id : List Sym → List Sym) := by
  apply stack_program_polytime (.act (fun _ _ => .keep) : StackProg Bool Sym) false false _ 1
  intro w
  refine ⟨_,1,by omega,.act _ _,?_⟩
  rfl

private def withFlag (s : List Sym) (s' : List Sym) : Bool → List Sym
  | false => s | true => s'
private def countAct (_ : Bool → Option Sym) (b : Bool) : StackAct Sym := if b then .push .one else .pop
private def countLoop := StackProg.loop (fun h : Bool → Option Sym => (h false).isSome) (.act countAct)
private theorem count_run (w : List Sym) (n : ℕ) : countLoop.Exec
    (withFlag w (Code.code n)) (withFlag [] (Code.code (w.length+n))) (3*w.length+1) := by
  induction w generalizing n with
  | nil => simpa [countLoop] using (StackProg.Exec.loopFalse (p := .act countAct) (s := withFlag [] (Code.code n))
      (test := fun h : Bool → Option Sym => (h false).isSome) (by rfl))
  | cons a w ih =>
    have step : (StackProg.act countAct).Exec (withFlag (a::w) (Code.code n)) (withFlag w (Code.code (n+1))) 1 := by
      convert StackProg.Exec.act countAct (withFlag (a::w) (Code.code n)) using 1
      funext j; cases j <;> simp [withFlag,StackProg.applyAct,countAct,StackAct.apply,Code.code,List.replicate_succ]
    have run := StackProg.Exec.loopTrue (test := fun h : Bool → Option Sym => (h false).isSome) (by rfl) step (ih (n+1))
    simpa [countLoop,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

theorem size_poly : PolyTimeComputable (fun w : List Sym => Code.code w.length) := by
  obtain ⟨d,hd⟩ := polynomial_absorb 4 1 4
  apply stack_program_polytime (.seq (pushProg true .stop) countLoop) false true _ d
  intro w
  let start := fun j : Bool => if j=false then w else []
  have push := (stack_basic_macros true start).1 Sym.stop
  have eq : Function.update start true (Sym.stop :: start true)=withFlag w (Code.code 0) := by funext j; cases j <;> rfl
  rw [eq] at push
  refine ⟨_,_,le_trans ?_ (hd w.length),.seq push (count_run w 0),?_⟩
  · simp only [pow_one] <;> omega
  · simp [withFlag]

private def drop := CookSequential.Transducer.mk (A := Sym) false (fun _ _ => true) (fun seen a => if seen then some a else none)
theorem tail_poly : PolyTimeComputable (fun w : List Sym => w.tail) := by
  have keep (w : List Sym) : CookSequential.output drop true w=w := by
    induction w with | nil => rfl | cons a w ih => simpa [drop,CookSequential.output] using ih
  have eq : CookSequential.output drop drop.start = (fun w : List Sym => w.tail) := by
    funext w; cases w with | nil => rfl | cons a w => exact keep w
  rw [←eq]; exact CookSequential.polytime drop .one

private def consDFA : DFA Sym (Option Bool) where
  start := none
  step q s := some (q.getD (decide (s=Sym.cons)))
  accept := {some true}

private theorem cons_check : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    ∀ w, f w=bit (decide (w.head?=some .cons)) := by
  classical
  obtain ⟨f,hf,spec⟩ := CookSequential.classify_polytime consDFA .one .stop
  have rest (w : List Sym) (b : Bool) : consDFA.evalFrom (some b) w=some b := by
    induction w with | nil => rfl | cons a w ih => exact ih
  refine ⟨f,hf,fun w => ?_⟩
  rw [spec]; cases w with
  | nil => simp [bit,consDFA,DFA.mem_accepts,DFA.eval,DFA.evalFrom]
  | cons a w =>
    change [if consDFA.evalFrom (some (decide (a=Sym.cons))) w ∈ consDFA.accept then _ else _]=_
    rw [rest]; cases a <;> simp [consDFA,bit]


variable {B δ α : Type} [Fintype B] [Code α] {enc : δ → List B}
theorem constOn {f : δ → List Sym} (h : Word enc f) (s : List Sym) : Word enc (fun _ => s) :=
  CheckCircuit.map h _ (const_poly _)
theorem nonempty {l : δ → List α} (hl : Typed enc l) : Flag enc (fun x => !(l x).isEmpty) := by
  obtain ⟨f,hf,h⟩ := cons_check
  apply applyCode (out := fun l : List α => bit (!l.isEmpty)) hl
  refine ⟨f,hf,fun l => ?_⟩; rw [h]; cases l <;> rfl

theorem split [CodeScan.HasReader α] {l : δ → List α} (hl : Typed enc l) (fallback : α) :
    Typed enc (fun x => (l x).headD fallback) ∧ Typed enc (fun x => (l x).tail) := by
  have non := nonempty hl
  have raw := CheckCircuit.map hl _ tail_poly
  have part (b : Bool) := FieldProjection.polytime (CodeScan.HasReader.reader (α := α)) b
  obtain ⟨f,hf,first⟩ := part true
  obtain ⟨g,hg,rest⟩ := part false
  have h := UnaryPair.chooseWord non (CheckCircuit.map raw f hf) (constOn hl (Code.code fallback))
  have t := UnaryPair.chooseWord non (CheckCircuit.map raw g hg) (constOn hl (Code.code ([] : List α)))
  constructor
  · convert h using 2 with x
    dsimp only
    cases e : l x with
    | nil => rfl
    | cons a xs =>
      simpa [Code.code,List.append_assoc] using (first a (Code.code xs)).symm
  · convert t using 2 with x
    dsimp only
    cases e : l x with
    | nil => rfl
    | cons a xs =>
      simpa [Code.code,List.append_assoc] using (rest a (Code.code xs)).symm
end VHC.ListPrimitives


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

/-- Consume a unary field from the input stack and prefix its *forward*
encoding on the destination stack, preserving both suffixes. -/
def moveField (i j : K) : StackProg K Sym :=
  .seq (.act (fun _ k => if k = j then .push .stop else .keep))
    (.seq (.loop (fun h => decide (h i = some .one))
        (.act (fun _ k => if k = i then .pop else if k = j then .push Sym.one else .keep)))
      (.act (fun _ k => if k = i then .pop else .keep)))

private theorem moveDigits (i j : K) (hj : i ≠ j) (base : K → List Sym) (n : ℕ) (s t : List Sym) :
    StackProg.Exec (.loop (fun h => decide (h i = some .one))
      (.act (fun _ k => if k = i then .pop else if k = j then .push Sym.one else .keep)))
      (fields i j base (digits n s) t) (fields i j base (.stop :: s) (List.replicate n .one ++ t))
      (3*n+1) := by
  induction n generalizing t with
  | zero => exact StackProg.Exec.loopFalse (by simp [fields,digits])
  | succ n ih =>
    let act := fun (_ : K → Option Sym) k =>
      if k = i then StackAct.pop else if k = j then .push Sym.one else .keep
    have h := StackProg.Exec.act act (fields i j base (digits (n+1) s) t)
    have e : StackProg.applyAct act (fields i j base (digits (n+1) s) t) =
        fields i j base (digits n s) (.one :: t) := by
      funext k
      by_cases hi : k = i <;> by_cases hk : k = j <;>
        simp_all [StackProg.applyAct,act,fields,StackAct.apply,digits,List.replicate_succ]
    rw [e] at h
    have run := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp [fields,digits,List.replicate_succ]) h (ih (.one::t))
    rw [show 3*(n+1)+1 = 1+1+1+(3*n+1) by omega,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact run

theorem moveField_exec (i j : K) (hj : i ≠ j) (base : K → List Sym) (n : ℕ) (s t : List Sym) :
    (moveField i j).Exec (fields i j base (digits n s) t)
      (fields i j base s (digits n t)) (3*n+5) := by
  have a := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = j then StackAct.push .stop else .keep)
    (fields i j base (digits n s) t)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = j then .push .stop else .keep)
      (fields i j base (digits n s) t) = fields i j base (digits n s) (.stop::t) := by
    funext k
    by_cases hi : k = i <;> by_cases hk : k = j <;> simp_all [StackProg.applyAct,fields,StackAct.apply]
  rw [e] at a
  have b := moveDigits i j hj base n s (.stop::t)
  have c := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (fields i j base (.stop::s) (digits n t))
  have e' : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (fields i j base (.stop::s) (digits n t)) = fields i j base s (digits n t) := by
    funext k
    by_cases hi : k = i <;> simp_all [StackProg.applyAct,fields,StackAct.apply]
  rw [e'] at c
  have run := StackProg.Exec.seq a (StackProg.Exec.seq b c)
  rw [show 3*n+5 = 1+1+(3*n+1+1+1) by omega]
  exact run

end VHC.UnaryCompare


namespace VHC.BoundedIteration
open CookPvsNP
inductive Outer where | count | out | tmp
  deriving DecidableEq
instance : Fintype Outer where
  elems := {.count,.out,.tmp}
  complete := by intro j; cases j <;> simp
variable {K : Type} [DecidableEq K] (i : K) (p : StackProg K Sym)
private abbrev R (K : Type) := Outer ⊕ K
private abbrev counter : R K := .inl .count
private abbrev raw : R K := .inr i
private abbrev result : R K := .inl .out
private abbrev scratch : R K := .inl .tmp
private def bank (n : ℕ) (j : Outer) := if j=.count then Code.code n else []
private def st (n : ℕ) (s : List Sym) : R K → List Sym := Sum.elim (bank n) (StackReset.saved i s)
private def one := StackProg.seq (popProg (counter : R K)) (StackFrame.right p)
private def more (h : R K → Option Sym) := decide (h counter=some .one)
private def loop := StackProg.loop more (one p)

private theorem loop_exec {f : List Sym → List Sym} {C d : ℕ}
    (run : ∀ w : List Sym, ∃ u≤C*(w.length+1)^d, p.Exec (StackReset.saved i w) (StackReset.saved i (f w)) u)
    (n : ℕ) (s : List Sym) (B : ℕ) (bounded : ∀ j≤n, (f^[j] s).length+1≤B) :
    ∃ k≤n*(C*B^d+4)+1, (loop p).Exec (st i n s) (st i 0 (f^[n] s)) k := by
  induction n generalizing s with
  | zero => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | succ n ih =>
    have pop := (stack_basic_macros (counter : R K) (st i (n+1) s)).2.1
    have eq : Function.update (st i (n+1) s) counter ((st i (n+1) s) counter).tail=st i n s := by
      funext j; rcases j with j|j; · cases j <;> rfl
      rfl
    rw [eq] at pop
    obtain ⟨u,hu,h⟩ := run s
    have row := StackProg.Exec.seq pop (StackFrame.right_exec (bank n) h)
    have later (j) (hj : j≤n) := bounded (j+1) (Nat.succ_le_succ hj)
    obtain ⟨k,hk,rest⟩ := ih (f s) (fun j hj => later j hj)
    have done := StackProg.Exec.loopTrue (test := more) (p := one p)
      (s := st i (n+1) s) (by simp [more,st,counter,bank,Code.code,List.replicate_succ]) row rest
    refine ⟨_,?_,done⟩
    have hb := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (bounded 0 (Nat.zero_le _)) d)
    change C*(s.length+1)^d≤C*B^d at hb
    rw [Nat.succ_mul] <;> omega

/-- Iterate a fixed typed update a unary number of times. The size
hypothesis bounds each intermediate code by one polynomial in the original
input. The resulting Cook transducer rejects malformed input codes. -/
theorem polytime {α : Type} [Code α] [CodeScan.HasReader α] (F : α → α)
    (update : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x, f (Code.code x)=Code.code (F x))
    (A b : ℕ) (growth : ∀ (n : ℕ) x j, j≤n →
      (Code.code (F^[j] x)).length+1 ≤ A*((Code.code (n,x)).length+1)^b) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x : ℕ × α, g (Code.code x)=Code.code (F^[x.1] x.2)) ∧
      ∀ w, (¬ ∃ x : ℕ × α, w=Code.code x) → g w=[] := by
  classical
  obtain ⟨f,hf,fu⟩ := update
  obtain ⟨K,ft,dec,i,p,C,d,call⟩ := CookSubroutine.of_polytime hf
  have sim : Function.Semiconj Code.code F f := fun x => (fu x).symm
  let init := UnaryCompare.moveField (raw i) (counter : R K)
  let finish : StackProg (R K) Sym := copyProg (raw i) result scratch
  let prog := init.seq ((loop p).seq finish)
  apply StackGuard.compile_codes (raw i) result (by simp [raw,result]) prog _ (C*A^d+6*A+20) (b*d+b+1)
  rintro ⟨n,x⟩
  let s := Code.code x
  let N := (Code.code (n,x)).length+1
  let B := A*N^b
  have bound (j) (hj : j≤n) : (f^[j] s).length+1≤B := by
    rw [show f^[j] s=Code.code (F^[j] x) from ((sim.iterate_right j) x).symm]
    exact growth n x j hj
  obtain ⟨u,hu,run⟩ := loop_exec i p call n s B bound
  have initRun := UnaryCompare.moveField_exec (raw i) counter (by simp [raw,counter]) (fun _ => []) n s []
  have iniEq : UnaryCompare.fields (raw i) counter (fun _ => []) (UnaryCompare.digits n s) [] =
      (fun j => if j=raw i then Code.code (n,x) else []) := by
    funext j; by_cases e : j=raw i
    · subst j; simp [UnaryCompare.fields,UnaryCompare.digits,Code.code,List.append_assoc,s]
    · simp [UnaryCompare.fields,e]
  have seed : UnaryCompare.fields (raw i) counter (fun _ => []) s (UnaryCompare.digits n [])=st i n s := by
    funext j; rcases j with j|j
    · cases j <;> rfl
    · by_cases e : j=i <;> simp [UnaryCompare.fields,st,StackReset.saved,raw,counter,e]
  rw [iniEq,seed] at initRun
  let last := st i 0 (f^[n] s)
  have cp := stack_copy (raw i) result scratch (by simp [raw,result]) (by simp [raw,scratch]) (by simp [result,scratch]) last rfl
  refine ⟨_,_,StackProg.Exec.seq initRun (.seq run cp),?_,?_⟩
  · change Function.update last result (last (raw i)++last result) result = _
    simp [last,st,raw,result,StackReset.saved,bank,s,← (sim.iterate_right n).eq]
  · have bn := bound n le_rfl
    have ln : n≤N := by
      change n≤(Code.code n ++ Code.code x).length+1
      simp only [Code.code,List.length_append,List.length_replicate,List.length_singleton]
      omega
    have pos : 0<N := Nat.zero_lt_succ _
    let L := N^(b*d+b+1)
    have hl (j) (hj : j≤b*d+b+1) : N^j≤L := Nat.pow_le_pow_right pos hj
    have h1 : N≤L := by simpa using hl 1 (by omega)
    have h2 := hl b (by omega)
    have h3 := hl (1+b*d) (by omega)
    have h4 : 1≤L := by simpa using hl 0 (Nat.zero_le _)
    have mul := Nat.mul_le_mul_right (C*B^d+4) ln
    have eqlast : last (raw i)=f^[n] s := by simp [last,st,raw,StackReset.saved]
    rw [eqlast]
    change 3*n+5+1+(u+1+(6*(f^[n] s).length+3))≤(C*A^d+6*A+20)*L
    dsimp only [B] at bn mul hu
    rw [Nat.mul_pow,← Nat.pow_mul] at mul hu
    have ex : N*(C*(A^d*N^(b*d))+4)=(C*A^d)*N^(1+b*d)+4*N := by rw [Nat.pow_add,Nat.pow_one]; ring
    rw [ex] at mul
    have m1 := Nat.mul_le_mul_left (C*A^d) h3
    have m2 := Nat.mul_le_mul_left A h2
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6 A L]
    omega
end VHC.BoundedIteration


namespace VHC.FlatMap
open CookPvsNP CheckCircuit
variable {α β γ : Type} [Code α] [Code β] [Code γ]
abbrev State (α β γ : Type) := α × List β × List γ
private def step (g : α → β → List γ) : State α β γ → State α β γ
  | (a,[],acc) => (a,[],acc)
  | (a,x::xs,acc) => (a,xs,acc++g a x)

private theorem spec (g : α → β → List γ) (a : α) (xs : List β) (acc : List γ) (n : ℕ) :
    (step g)^[n] (a,xs,acc) = (a,xs.drop n,acc++(xs.take n).flatMap (g a)) := by
  induction n generalizing xs acc with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply]; cases xs <;> simp [step,ih,List.append_assoc]

private def len {σ : Type} [Code σ] (x : σ) := (Code.code x).length
private theorem cons_len (x : β) (xs : List β) : len (x::xs)=1+len x+len xs := by
  simp [len,Code.code,List.append_assoc] <;> omega
private theorem append_len (xs ys : List β) : len (xs++ys)≤len xs+len ys := by
  simp [len,Code.code,List.append_assoc] <;> omega
private theorem sub_len {xs ys : List β} (h : xs.Sublist ys) : len xs≤len ys := by
  have l := (h.flatMap (fun b => Sym.cons :: Code.code b)).length_le
  change (_ ++ [_]).length ≤ (_ ++ [_]).length
  simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using l
private theorem item_len {x : β} {xs : List β} (h : x∈xs) : len x≤len xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [cons_len]; rcases List.mem_cons.mp h with rfl|h <;> first | omega | exact (ih h).trans (by omega)
private theorem count_le (xs : List β) : xs.length≤len xs := by
  induction xs with | nil => simp | cons a xs ih => rw [cons_len,List.length_cons] <;> omega
private theorem pair_len {σ τ : Type} [Code σ] [Code τ] (x : σ) (y : τ) : len (x,y)=len x+len y :=
  List.length_append
private theorem poly_bound {f : List Sym → List Sym} (hf : PolyTimeComputable f) :
    ∃ C d, ∀ w, (f w).length≤C*(w.length+1)^d := by
  obtain ⟨K,fin,de,i,p,C,d,run⟩ := CookSubroutine.of_polytime hf
  refine ⟨C+1,max d 1,?_⟩; intro w
  obtain ⟨n,hn,h⟩ := run w
  have bound := StackReset.stack_length h i
  simp [StackReset.saved] at bound
  have a := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0<w.length+1) (le_max_left d 1))
  have b := Nat.pow_le_pow_right (by omega : 0<w.length+1) (le_max_right d 1)
  rw [pow_one] at b; rw [Nat.add_mul,Nat.one_mul] <;> omega

private theorem growth (g : α → β → List γ) (C d : ℕ)
    (hg : ∀ a x, len (g a x)≤C*(len (a,x)+1)^d) :
    ∀ (n : ℕ) (s : State α β γ) (j : ℕ), j≤n →
      len ((step g)^[j] s)+1 ≤ (C+4)*(len (n,s)+1)^(d+1) := by
  rintro n ⟨a,xs,acc⟩ j _
  let N := len (n,a,xs,acc)+1
  have size : N=len n+len a+len xs+len acc+1 := by simp only [N,pair_len] <;> omega
  have flatten (l : List β) (sub : l.Sublist xs) : len (l.flatMap (g a))≤1+l.length*(C*N^d) := by
    induction l with
    | nil => simp [len,Code.code]
    | cons y ys ih =>
      have cy := item_len (sub.subset (by simp : y∈y::ys))
      have bound := hg a y
      rw [pair_len] at bound
      have mono := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show len a+len y+1≤N by omega) d)
      have tail := ih ((List.tail_sublist _).trans sub)
      have le := append_len (g a y) (ys.flatMap (g a))
      rw [List.flatMap_cons,List.length_cons,Nat.succ_mul] <;> omega
  have sub := List.take_sublist j xs
  have flat := flatten (xs.take j) sub
  have l := (sub.length_le).trans (count_le xs)
  have m := Nat.mul_le_mul_right (C*N^d) (show (xs.take j).length≤N by omega)
  have append := append_len acc ((xs.take j).flatMap (g a))
  have rest := sub_len (List.drop_sublist j xs)
  have pos : 0<N := by omega
  have base : N≤N^(d+1) := by simpa using Nat.pow_le_pow_right pos (show 1≤d+1 by omega)
  rw [spec,pair_len,pair_len]
  change _ ≤ (C+4)*N^(d+1)
  rw [Nat.add_mul]
  have mult : N*(C*N^d)=C*N^(d+1) := by rw [pow_succ]; ac_rfl
  rw [mult] at m
  omega

variable [CodeScan.HasReader α] [CodeScan.HasReader β] [CodeScan.HasReader γ] [Inhabited β]
theorem polytime (g : α → β → List γ)
    (mapper : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x : α × β, f (Code.code x)=Code.code (g x.1 x.2)) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ x : α × List β,
      f (Code.code x)=Code.code (x.2.flatMap (g x.1)) := by
  obtain ⟨f,hf,hw⟩ := mapper
  let S := State α β γ
  let enc := (Code.code : S → List Sym)
  have idw : Typed enc (id : S → S) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let ctx := CheckCircuit.fst idw
  let rem := CheckCircuit.fst (CheckCircuit.snd idw)
  let acc := CheckCircuit.snd (CheckCircuit.snd idw)
  obtain ⟨hd,tl⟩ := ListPrimitives.split rem default
  have row := applyCode (out := fun x : α × β => Code.code (g x.1 x.2)) (pair ctx hd) ⟨f,hf,hw⟩
  have next := pair ctx (pair tl (join acc row))
  have gate := UnaryPair.chooseWord (ListPrimitives.nonempty rem) next idw
  have update : Typed enc (step g) := by
    convert gate using 2 with x
    rcases x with ⟨a,xs,b⟩
    cases xs <;> rfl
  obtain ⟨C,d,bound⟩ := poly_bound hf
  have rowBound (a : α) (x : β) : len (g a x)≤C*(len (a,x)+1)^d := by
    have h := bound (Code.code (a,x))
    rwa [hw] at h
  obtain ⟨iter,hiter,ei,_⟩ := BoundedIteration.polytime (step g) update _ _ (growth g C d rowBound)
  let input := (Code.code : α × List β → List Sym)
  have src : Typed input (id : α × List β → _) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let xs := CheckCircuit.snd src
  have ticks := CheckCircuit.map xs _ ListPrimitives.size_poly
  have init := pair (CheckCircuit.fst src) (pair xs (ListPrimitives.constOn src (Code.code ([] : List γ))))
  have value := applyCode (out := fun z : ℕ × S => Code.code ((step g)^[z.1] z.2)) (pair ticks init) ⟨iter,hiter,ei⟩
  have out := CheckCircuit.snd (CheckCircuit.snd value)
  obtain ⟨u,hu,su⟩ := out
  refine ⟨u,hu,?_⟩
  rintro ⟨a,l⟩
  rw [show Code.code (a,l)=input (a,l) from rfl,su]
  change Code.code (((step g)^[(Code.code l).length] (a,l,[])).2.2)=Code.code (l.flatMap (g a))
  have bound : l.length ≤ (Code.code l).length := count_le l
  simp [spec,List.take_of_length_le bound]
end VHC.FlatMap


namespace VHC.UnaryRange
open CookPvsNP CheckCircuit
private def tick (s : ℕ × List ℕ) := (s.1+1,s.2++[s.1])
private theorem spec (n i : ℕ) (acc : List ℕ) :
    tick^[n] (i,acc)=(i+n,acc++List.range' i n) := by
  induction n generalizing i acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change tick^[n] (i+1,acc++[i])=_
    rw [ih]; simp [List.range',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem listBound (xs : List ℕ) (M : ℕ) (hb : ∀ x∈xs, x≤M) :
    (Code.code xs).length ≤ xs.length*(M+2)+1 := by
  induction xs with
  | nil => simp [Code.code]
  | cons x xs ih =>
    have one := hb x (by simp)
    have tail := ih (fun t ht => hb t (by simp [ht]))
    have el : (Code.code (x::xs)).length=1+(Code.code x).length+(Code.code xs).length := by
      simp [Code.code,List.append_assoc] <;> omega
    rw [el]
    simp only [List.length_cons,List.length_append,Nat.succ_mul]
    have hx : (Code.code x).length=x+1 := by simp [Code.code]
    omega

private theorem growth (n : ℕ) (s : ℕ × List ℕ) (j : ℕ) (hj : j≤n) :
    (Code.code (tick^[j] s)).length+1 ≤ 8*((Code.code (n,s)).length+1)^2 := by
  rcases s with ⟨i,acc⟩; rw [spec]
  have rb := listBound (List.range' i j) (i+j) (fun x hx => (List.mem_range'_1.mp hx).2.le)
  simp only [List.length_range'] at rb
  have join : (Code.code (acc++List.range' i j)).length≤(Code.code acc).length+(Code.code (List.range' i j)).length := by
    simp [Code.code,List.append_assoc] <;> omega
  let N := (Code.code (n,i,acc)).length+1
  have size : N=n+i+(Code.code acc).length+3 := by
    change (Code.code n++(Code.code i++Code.code acc)).length+1=_
    simp only [List.length_append,show (Code.code n).length=n+1 by simp [Code.code],
      show (Code.code i).length=i+1 by simp [Code.code]] <;> omega
  have sq := Nat.mul_le_mul (show j≤N by omega) (show i+j+2≤N by omega)
  change (Code.code (i+j)++Code.code (acc++List.range' i j)).length+1≤8*N^2
  simp only [List.length_append,show (Code.code (i+j)).length=i+j+1 by simp [Code.code]]
  have hN := Nat.mul_le_mul_left N (show 1≤N by omega)
  simp only [Nat.mul_one,←pow_two] at hN sq
  omega

theorem singleton {B δ α : Type} [Fintype B] [Code α] {enc : δ → List B} {a : δ → α}
    (h : Typed enc a) : Typed enc (fun s => [a s]) := by
  have t := append (ListPrimitives.constOn h [Sym.cons]) (append h (ListPrimitives.constOn h [Sym.nil]))
  convert t using 2 with x
  simp [Code.code]

theorem range {B δ : Type} [Fintype B] {enc : δ → List B} {i n : δ → ℕ} (start : Typed enc i) (count : Typed enc n) :
    Typed enc (fun s => List.range' (i s) (n s)) := by
  let raw := (Code.code : ℕ × List ℕ → List Sym)
  have src : Typed raw (id : ℕ × List ℕ → _) := ⟨id,ListPrimitives.id_poly,fun _ => rfl⟩
  let idx := CheckCircuit.fst src
  have one : Typed raw (fun _ => 1) := ListPrimitives.constOn src (Code.code (1 : ℕ))
  have step := pair (plus idx one) (join (CheckCircuit.snd src) (singleton idx))
  obtain ⟨f,hf,spec',_⟩ := BoundedIteration.polytime tick step 8 2 growth
  have seed := pair count (pair start (ListPrimitives.constOn start (Code.code ([] : List ℕ))))
  have body := applyCode (out := fun t : ℕ × ℕ × List ℕ => Code.code (tick^[t.1] t.2)) seed ⟨f,hf,spec'⟩
  have val := CheckCircuit.snd body
  convert val using 2 with x
  simp [spec]
end VHC.UnaryRange


namespace VHC.GraphProduct
open CookPvsNP CheckCircuit ListPrimitives
variable {B δ : Type} [Fintype B] {enc : δ → List B}
abbrev Arrow (α β : Type) [Code α] [Code β] (f : α → β) := Typed (Code.code : α → List Sym) f
theorem source (α : Type) [Code α] : Arrow α α id := ⟨id,id_poly,fun _ => rfl⟩
theorem flat {α β γ : Type} [Code α] [Code β] [Code γ] [CodeScan.HasReader α] [CodeScan.HasReader β]
    [CodeScan.HasReader γ] [Inhabited β] (g : α → β → List γ) (h : Arrow (α × β) (List γ) (fun x => g x.1 x.2))
    {ctx : δ → α} {xs : δ → List β} (c : Typed enc ctx) (data : Typed enc xs) :
    Typed enc (fun s => (xs s).flatMap (g (ctx s))) :=
  applyCode (out := fun x : α × List β => Code.code (x.2.flatMap (g x.1))) (pair c data) (FlatMap.polytime g h)

private theorem fixed (a : ℕ) (l : List ℕ) :
    l.flatMap (fun b => [(a,b)]) = l.map (fun b => (a,b)) := by
  induction l with | nil => rfl | cons b l ih => simp [ih]

theorem product {v w : δ → List ℕ} (vv : Typed enc v) (ww : Typed enc w) :
    Typed enc (fun s => (v s).product (w s)) := by
  have row : Arrow (List ℕ × ℕ) (List (ℕ × ℕ)) (fun x => x.1.map (fun b => (x.2,b))) := by
    let src := source (List ℕ × ℕ)
    have l := flat (fun (a b : ℕ) => [(a,b)]) (UnaryRange.singleton (source (ℕ × ℕ))) (CheckCircuit.snd src) (CheckCircuit.fst src)
    change Typed (Code.code : List ℕ × ℕ → List Sym) _
    simpa only [fixed,id_eq] using l
  have h := flat (fun (v : List ℕ) (a : ℕ) => v.map (fun b => (a,b))) row ww vv
  exact h

theorem eql {a b : δ → ℕ} (ha : Typed enc a) (hb : Typed enc b) :
    Flag enc (fun s => decide (a s=b s)) := by
  have h := both (le ha hb) (le hb ha)
  convert h using 2 with x
  by_cases ab : a x≤b x <;> by_cases ba : b x≤a x <;> simp [bit,ab,ba,Nat.le_antisymm_iff] at *

private theorem eqEdge {e d : δ → ℕ × ℕ} (a : Typed enc e) (b : Typed enc d) :
    Flag enc (fun s => decide (e s=d s)) := by
  have h := both (eql (CheckCircuit.fst a) (CheckCircuit.fst b)) (eql (CheckCircuit.snd a) (CheckCircuit.snd b))
  convert h using 2 with x
  by_cases h : (e x).1=(d x).1 <;> by_cases k : (e x).2=(d x).2 <;> simp [bit,Prod.ext_iff,h,k]

theorem member {e : δ → ℕ × ℕ} {E : δ → List (ℕ × ℕ)}
    (ee : Typed enc e) (es : Typed enc E) : Flag enc (fun s => decide (e s∈E s)) := by
  let block := fun (a b : ℕ × ℕ) => if a=b then [(0 : ℕ)] else []
  have worker : Arrow ((ℕ × ℕ) × (ℕ × ℕ)) (List ℕ) (fun z => block z.1 z.2) := by
    let src := source ((ℕ × ℕ) × (ℕ × ℕ))
    have h := UnaryPair.chooseWord (eqEdge (CheckCircuit.fst src) (CheckCircuit.snd src))
      (constOn src (Code.code [(0 : ℕ)])) (constOn src (Code.code ([] : List ℕ)))
    convert h using 2 with z
    dsimp [block]; split <;> simp_all
  have flag := nonempty (flat block worker ee es)
  have spec (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : (!(l.flatMap (block a)).isEmpty)=decide (a∈l) := by
    induction l with
    | nil => rfl
    | cons b l ih => by_cases h : a=b <;> simp [block,h,List.mem_cons,ih] at *
  simpa only [spec] using flag

theorem complement {E : δ → List (ℕ × ℕ)} {V : δ → List ℕ} (vs : Typed enc V) (es : Typed enc E) :
    Typed enc (fun s => ((V s).product (V s)).filter (fun (a,b) => a≠b ∧ (a,b)∉E s ∧ (b,a)∉E s)) := by
  let keep := fun (L : List (ℕ × ℕ)) (e : ℕ × ℕ) => decide (e.1≠e.2 ∧ e∉L ∧ (e.2,e.1)∉L)
  let block := fun L e => if keep L e then [e] else []
  have worker : Arrow (List (ℕ × ℕ) × (ℕ × ℕ)) (List (ℕ × ℕ)) (fun z => block z.1 z.2) := by
    let src := source (List (ℕ × ℕ) × (ℕ × ℕ))
    let L := CheckCircuit.fst src
    let e := CheckCircuit.snd src
    let a := CheckCircuit.fst e
    let b := CheckCircuit.snd e
    have yes := both (neg (eql a b)) (both (neg (member e L)) (neg (member (pair b a) L)))
    have h := UnaryPair.chooseWord yes (UnaryRange.singleton e) (constOn src (Code.code ([] : List (ℕ × ℕ))))
    convert h using 2 with z
    rcases z with ⟨L,a,b⟩
    by_cases eq : a=b <;> by_cases e : (a,b)∈L <;> by_cases t : (b,a)∈L <;> simp [block,keep,eq,e,t] at *
  have h := flat block worker es (product vs vs)
  have unroll (L : List (ℕ × ℕ)) (l : List (ℕ × ℕ)) : l.flatMap (block L)=l.filter (keep L) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : keep L a <;> simp [block,List.filter_cons,e,ih]
  simpa only [unroll,keep] using h
end VHC.GraphProduct


namespace VHC.ListTransforms
open CookPvsNP CheckCircuit ListPrimitives GraphProduct
variable {α β γ B δ : Type} [Code α] [Code β] [Code γ] [Fintype B] {enc : δ → List B}
variable [CodeScan.HasReader α] [CodeScan.HasReader β] [CodeScan.HasReader γ] [Inhabited β]

theorem choose {t : δ → Bool} {x y : δ → α} (c : Flag enc t) (a : Typed enc x) (b : Typed enc y) :
    Typed enc (fun s => if t s then x s else y s) := by
  convert UnaryPair.chooseWord c a b using 2 with s
  dsimp only; cases t s <;> rfl

theorem mapWith (g : α → β → γ) (h : Arrow (α × β) γ (fun t => g t.1 t.2))
    {x : δ → α} {l : δ → List β} (xx : Typed enc x) (ll : Typed enc l) :
    Typed enc (fun s => (l s).map (g (x s))) := by
  have r := flat (fun a b => [g a b]) (UnaryRange.singleton h) xx ll
  have eq (a : α) (bs : List β) : bs.flatMap (fun b => [g a b])=bs.map (g a) := by
    induction bs with | nil => rfl | cons b bs ih => simp [ih]
  simpa only [eq] using r

theorem mapList (g : β → γ) (h : Arrow β γ g) {l : δ → List β} (ll : Typed enc l) :
    Typed enc (fun s => (l s).map g) := by
  let src := source (ℕ × β)
  have row := applyCode (out := fun b => Code.code (g b)) (CheckCircuit.snd src) h
  exact mapWith (fun (_ : ℕ) b => g b) row (show Typed enc (fun _ => (0 : ℕ)) from constOn ll _) ll

theorem filterWith (b : α → β → Bool) (h : Flag (Code.code : α × β → List Sym) (fun z => b z.1 z.2))
    {x : δ → α} {l : δ → List β} (xx : Typed enc x) (ll : Typed enc l) :
    Typed enc (fun s => (l s).filter (b (x s))) := by
  let src := source (α × β)
  have cond := UnaryPair.chooseWord h (UnaryRange.singleton (CheckCircuit.snd src)) (constOn src (Code.code ([] : List β)))
  have worker : Arrow (α × β) (List β) (fun z => if b z.1 z.2 then [z.2] else []) := by
    convert cond using 2 with z
    dsimp only; cases b z.1 z.2 <;> rfl
  have r := flat (fun a x => if b a x then [x] else []) worker xx ll
  have eq (a : α) (xs : List β) : xs.flatMap (fun x => if b a x then [x] else [])=xs.filter (b a) := by
    induction xs with | nil => rfl | cons x xs ih => cases e : b a x <;> simp [e,ih]
  simpa only [eq] using r

private def advance (front : Bool) (keep : β → List β → Bool) : List β × List β → List β × List β
  | ([],ys) => ([],ys)
  | (x::xs,ys) => (xs,if keep x xs then (if front then x::ys else ys++[x]) else ys)

private def mass (a : List β × List β) := (Code.code a.1).length+(Code.code a.2).length
private theorem stable (front : Bool) (keep : β → List β → Bool) (a : List β × List β) :
    mass (advance front keep a) ≤ mass a := by
  rcases a with ⟨xs,ys⟩; cases xs with
  | nil => rfl
  | cons x xs =>
    cases front <;> cases h : keep x xs <;> simp [mass,advance,h,Code.code,List.append_assoc] <;> omega

private theorem scan (front : Bool) (test : β → List β → Bool)
    (testCode : Flag (Code.code : β × List β → List Sym) (fun x => test x.1 x.2))
    {l : δ → List β} (ll : Typed enc l) : Typed enc
      (fun s => ((advance front test)^[(Code.code (l s)).length] (l s,[])).2) := by
  let src := source (List β × List β)
  let rem := CheckCircuit.fst src
  let acc := CheckCircuit.snd src
  obtain ⟨head,tail⟩ := split rem default
  have selected := applyCode (out := fun x : β × List β => bit (test x.1 x.2)) (pair head tail) testCode
  let sing := UnaryRange.singleton head
  have insert : Typed (Code.code : List β × List β → List Sym)
      (fun s => if front then s.1.headD default::s.2 else s.2++[s.1.headD default]) := by
    cases front
    · exact join acc sing
    · exact join sing acc
  have body := pair tail (choose selected insert acc)
  have next := UnaryPair.chooseWord (nonempty rem) body src
  have step : Arrow (List β × List β) (List β × List β) (advance front test) := by
    convert next using 2 with x
    rcases x with ⟨xs,ys⟩; cases xs with
    | nil => rfl
    | cons x xs => cases h : test x xs <;> cases front <;> simp [advance,h]
  have growth (n) (a : List β × List β) (j : ℕ) (_ : j≤n) :
      (Code.code ((advance front test)^[j] a)).length+1 ≤ 1*((Code.code (n,a)).length+1)^1 := by
    have mon (k : ℕ) (a : List β × List β) : mass ((advance front test)^[k] a) ≤ mass a := by
      induction k generalizing a with | zero => rfl | succ k ih => exact (ih _).trans (stable front test a)
    have size (x : List β × List β) : (Code.code x).length=mass x := List.length_append
    change _≤1*((Code.code n++Code.code a).length+1)^1
    rw [List.length_append,size,size]; have := mon j a; simp only [Nat.one_mul,pow_one] <;> omega
  obtain ⟨f,hf,ef,_⟩ := BoundedIteration.polytime (advance front test) step 1 1 growth
  have ticks := CheckCircuit.map ll _ size_poly
  have seed := pair ticks (pair ll (constOn ll (Code.code ([] : List β))))
  have work := applyCode (out := fun p : ℕ × List β × List β => Code.code ((advance front test)^[p.1] p.2)) seed ⟨f,hf,ef⟩
  exact CheckCircuit.snd work

private theorem enough (l : List β) : l.length≤(Code.code l).length := by
  induction l with | nil => simp | cons a l ih => simp [Code.code,List.append_assoc] at * <;> omega

theorem reverse {l : δ → List β} (ll : Typed enc l) : Typed enc (fun s => (l s).reverse) := by
  let test := fun (_ : β) (_ : List β) => true
  have r := scan true test (constOn (source (β × List β)) (bit true)) ll
  have spec (xs ys : List β) (k : ℕ) (h : xs.length≤k) : ((advance true test)^[k] (xs,ys)).2=xs.reverse++ys := by
    induction k generalizing xs ys with
    | zero => have nil : xs=[] := List.length_eq_zero_iff.mp (by omega); simp [nil]
    | succ k ih => rw [Function.iterate_succ_apply]; cases xs <;> simp [advance,test,ih,List.reverse_cons,List.append_assoc] at *
                   all_goals first | exact ih [] _ (by simp) | simpa [List.append_assoc] using ih _ _ (by omega)
  have eq (xs : List β) := spec xs [] _ (enough xs)
  simpa only [eq,List.append_nil] using r

theorem dedup [DecidableEq β] {l : δ → List β} (ll : Typed enc l)
    (memberCode : Flag (Code.code : β × List β → List Sym) (fun z => decide (z.1∈z.2))) :
    Typed enc (fun s => (l s).dedup) := by
  let keep := fun (x : β) (xs : List β) => !(decide (x∈xs))
  have r := scan false keep (neg memberCode) ll
  have spec (xs ys : List β) (k : ℕ) (h : xs.length≤k) : ((advance false keep)^[k] (xs,ys)).2=ys++xs.dedup := by
    induction k generalizing xs ys with
    | zero => have nil : xs=[] := List.length_eq_zero_iff.mp (by omega); simp [nil]
    | succ k ih =>
      rw [Function.iterate_succ_apply]; cases xs with
      | nil => simpa [advance] using ih [] ys (by simp)
      | cons x xs =>
        have hk : xs.length≤k := by simpa using h
        by_cases mem : x∈xs
        · simpa [advance,keep,mem,List.dedup_cons_of_mem mem] using ih xs ys hk
        · simpa [advance,keep,mem,List.dedup_cons_of_notMem mem,List.append_assoc] using ih xs (ys++[x]) hk
  have eq (xs : List β) := spec xs [] _ (enough xs)
  simpa only [eq,List.nil_append] using r
end VHC.ListTransforms


namespace VHC.YoungControl.GateStack
open CookPvsNP
variable {K : Type} [DecidableEq K]
def store (i o : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = o then t else base k

def tallyAct (i o : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = o ∧ h i = some .one then .push .one else .keep

def tallyLoop (i o : K) : StackProg K Sym :=
  .loop (fun h => (h i).isSome && decide (h i ≠ some .nil)) (.act (tallyAct i o))

def tallyList (i o : K) : StackProg K Sym :=
  .seq (tallyLoop i o) (.act (fun _ k => if k = i then .pop else .keep))

private theorem tallyBody (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (a : Sym) (s t : List Sym) :
    StackProg.applyAct (tallyAct i o) (store i o base (a::s) t) =
      store i o base s (if a = .one then .one::t else t) := by
  funext k
  by_cases hi : k = i
  · subst k; simp [StackProg.applyAct,tallyAct,store,StackAct.apply]
  · by_cases ho : k = o <;> cases a <;>
      simp [StackProg.applyAct,tallyAct,store,StackAct.apply,hi,ho,Ne.symm hne]

private theorem tallySegment (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (end_ t : List Sym) (he : end_.head? = none ∨ end_.head? = some .nil) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ end_) t)
      (store i o base end_ (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa [store,tallyLoop] using
      (StackProg.Exec.loopFalse (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
        (p := .act (tallyAct i o)) (s := store i o base end_ t) (by rcases he with h | h <;> simp [store,h]))
  | cons a w ih =>
    have ha : a ≠ .nil := by intro h; subst a; simp at hw
    have hw' : Sym.nil ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have h1 := StackProg.Exec.act (tallyAct i o) (store i o base (a :: (w ++ end_)) t)
    rw [tallyBody i o hne] at h1
    have h2 := ih hw' (if a = .one then .one::t else t)
    have run := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
      (by simp [store,ha]) h1 h2
    cases a <;> simp_all [tallyLoop,List.count_cons,List.replicate_succ',
      List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem tallyPrefix (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (s t : List Sym) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ .nil :: s) t)
      (store i o base (.nil :: s) (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := tallySegment i o hne base w hw (.nil::s) t (Or.inr rfl)

def payload (xs : List ℕ) : List Sym :=
  xs.flatMap fun x => Sym.cons :: (List.replicate x .one ++ [.stop])

private theorem payload_no_nil (xs : List ℕ) : Sym.nil ∉ payload xs := by
  simp [payload]

theorem payload_count (xs : List ℕ) : (payload xs).count .one = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [payload,List.count_cons] using congrArg (x + ·) ih

/-- Consume one encoded vertex list, push one unary digit per unit of its sum,
and preserve the input suffix and all other stacks. -/
theorem tallyList_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (xs : List ℕ) (s t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base (Code.code xs ++ s) t)
      (store i o base s (List.replicate xs.sum .one ++ t)) (3*(payload xs).length+3) := by
  have h := tallyPrefix i o hne base (payload xs) (payload_no_nil xs) s t
  rw [payload_count] at h
  let tmp := List.replicate xs.sum Sym.one ++ t
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (.nil :: s) tmp) = store i o base s tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply]
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (.nil :: s) tmp)
  rw [e] at h2
  have result := StackProg.Exec.seq h h2
  change StackProg.Exec _ ((store i o base ((payload xs ++ [.nil]) ++ s) t)) _ _
  simpa [List.append_assoc,tmp,tallyList,Nat.add_assoc] using result

def freshProg (i o : K) : StackProg K Sym :=
  .seq (tallyList i o) (.seq (tallyList i o)
    (.act (fun _ k => if k = o then .push .one else .keep)))

/-- The reduction's fresh vertex is the unary sum over both lists plus one. -/
theorem fresh_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (V U : List ℕ) (s t : List Sym) :
    StackProg.Exec (freshProg i o)
      (store i o base (Code.code V ++ (Code.code U ++ s)) t)
      (store i o base s (List.replicate (gateVertex V U) .one ++ t))
      ((3*(payload V).length+3)+1+((3*(payload U).length+3)+1+1)) := by
  let tmp := List.replicate U.sum Sym.one ++ (List.replicate V.sum Sym.one ++ t)
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = o then StackAct.push .one else .keep)
    (store i o base s tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = o then .push .one else .keep)
      (store i o base s tmp) = store i o base s (.one :: tmp) := by
    funext k
    by_cases ho : k = o
    · subst k; simp [StackProg.applyAct,store,StackAct.apply,Ne.symm hne]
    · by_cases hi : k = i <;> simp [StackProg.applyAct,store,StackAct.apply,hi,ho,hne]
  rw [e] at h
  have r := StackProg.Exec.seq (tallyList_exec i o hne base V (Code.code U ++ s) t)
    (StackProg.Exec.seq (tallyList_exec i o hne base U s (List.replicate V.sum .one ++ t)) h)
  have hv : List.replicate (gateVertex V U) Sym.one ++ t = .one :: tmp := by
    unfold gateVertex
    rw [List.sum_append, List.replicate_succ, Nat.add_comm V.sum U.sum,
      List.replicate_add, List.cons_append, List.append_assoc]
  rw [hv]
  exact r

def fieldPrefix (w : List Sym) := w.takeWhile (· != Sym.nil)
def remaining (w : List Sym) := w.dropWhile (· != Sym.nil)
def afterField (w : List Sym) := (remaining w).tail
def weight (w : List Sym) := (fieldPrefix w).count .one

private theorem splitWord (w : List Sym) : fieldPrefix w ++ remaining w = w :=
  List.takeWhile_append_dropWhile ..

private theorem prefix_no_nil (w : List Sym) : Sym.nil ∉ fieldPrefix w := by
  induction w with
  | nil => simp [fieldPrefix]
  | cons a w ih => cases a <;> simp_all [fieldPrefix]

private theorem delimiter (w : List Sym) :
    (remaining w).head? = none ∨ (remaining w).head? = some Sym.nil := by
  induction w with
  | nil => simp [remaining]
  | cons a w ih => cases a <;> simp_all [remaining]

theorem tallyAny (i o : K) (hne : i ≠ o) (base : K → List Sym) (w t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base w t)
      (store i o base (afterField w) (List.replicate (weight w) .one ++ t))
      (3*(fieldPrefix w).length+3) := by
  have h := tallySegment i o hne base (fieldPrefix w) (prefix_no_nil w) (remaining w) t (delimiter w)
  rw [splitWord] at h
  let tmp := List.replicate (weight w) Sym.one ++ t
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (remaining w) tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (remaining w) tmp) = store i o base (afterField w) tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply,afterField]
  rw [e] at h2
  exact StackProg.Exec.seq h h2

theorem field_sizes (w : List Sym) :
    (fieldPrefix w).length + (fieldPrefix (afterField w)).length ≤ w.length := by
  have e := congrArg List.length (splitWord w)
  have f := congrArg List.length (splitWord (afterField w))
  simp only [List.length_append] at e f
  have h : (afterField w).length ≤ (remaining w).length := by simp [afterField]
  omega

end VHC.YoungControl.GateStack


namespace VHC.YoungControl.GateStack
open CookPvsNP

private def pushOut (a : Sym) : StackProg Bool Sym :=
  .act (fun _ k => if k = true then .push a else .keep)

private theorem push_exec (a : Sym) (s t : List Sym) :
    (pushOut a).Exec (store false true (fun _ => []) s t)
      (store false true (fun _ => []) s (a::t)) 1 := by
  have h := StackProg.Exec.act (fun (_ : Bool → Option Sym) k => if k = true then StackAct.push a else .keep)
    (store false true (fun _ => []) s t)
  unfold pushOut
  convert h using 1
  funext k; cases k <;> rfl

private def extractProg : StackProg Bool Sym :=
  .seq (pushOut .stop) (.seq (pushOut .one) (.seq (tallyList false true) (tallyList false true)))

def extracted (w : List Sym) : List Sym :=
  List.replicate (weight (afterField w)) .one ++
    (List.replicate (weight w) .one ++ [.one,.stop])

theorem extracted_polytime : PolyTimeComputable extracted := by
  obtain ⟨k,hk⟩ := polynomial_absorb 3 1 12
  apply stack_program_polytime extractProg false true _ k
  intro w
  have h := StackProg.Exec.seq (push_exec .stop w [])
    (StackProg.Exec.seq (push_exec .one w [.stop])
      (StackProg.Exec.seq (tallyAny false true (by decide) (fun _ => []) w [.one,.stop])
        (tallyAny false true (by decide) (fun _ => []) (afterField w)
          (List.replicate (weight w) .one ++ [.one,.stop]))))
  have hi : (fun j : Bool => if j = false then w else []) =
      store false true (fun _ => []) w [] := by funext j; cases j <;> rfl
  rw [hi]
  refine ⟨_,_,le_trans ?_ (hk w.length),h,rfl⟩
  have := field_sizes w
  simp only [pow_one] <;> omega

private theorem field_valid (xs : List ℕ) (t : List Sym) :
    weight (Code.code xs ++ t) = xs.sum ∧ afterField (Code.code xs ++ t) = t := by
  have hn : Sym.nil ∉ payload xs := by simp [payload]
  have hp (v : List Sym) (hv : Sym.nil ∉ v) :
      fieldPrefix (v ++ .nil :: t) = v ∧ remaining (v ++ .nil :: t) = .nil :: t := by
    induction v with
    | nil => simp [fieldPrefix,remaining]
    | cons a v ih =>
      have ⟨h₁,h₂⟩ := ih (fun h => hv (List.mem_cons_of_mem _ h))
      cases a <;> simp_all [fieldPrefix,remaining]
  obtain ⟨e₁,e₂⟩ := hp _ hn
  have ec : Code.code xs ++ t = payload xs ++ .nil :: t := by
    change (payload xs ++ [.nil]) ++ t = _
    simp
  simp only [weight,afterField,ec,e₁,e₂,List.tail_cons,and_true]
  exact payload_count xs

theorem extracted_on_code (V U : List ℕ) (tailWord : List Sym) :
    extracted (Code.code V ++ (Code.code U ++ tailWord)) = Code.code (gateVertex V U) := by
  obtain ⟨hv,ht⟩ := field_valid V (Code.code U ++ tailWord)
  have hu := (field_valid U tailWord).1
  unfold extracted
  rw [ht,hu,hv]
  change _ = List.replicate ((V ++ U).sum+1) Sym.one ++ [.stop]
  rw [List.sum_append,Nat.add_comm V.sum U.sum,List.replicate_add,
    List.replicate_add]
  simp only [List.replicate_one,List.append_assoc,List.cons_append,List.nil_append]

end VHC.YoungControl.GateStack


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
inductive Reg where | input | key | work | scratch | output
  deriving DecidableEq
instance : Fintype Reg where
  elems := {.input,.key,.work,.scratch,.output}
  complete := by intro x; cases x <;> simp
abbrev Key (X : Type) := Reg ⊕ X
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev key {X : Type} : Key X := .inl .key
private abbrev work {X : Type} : Key X := .inl .work
private abbrev tmp {X : Type} : Key X := .inl .scratch
private abbrev out {X : Type} : Key X := .inl .output

def state {X : Type} (base : X → List Sym) (s q w r : List Sym) : Key X → List Sym
  | .inl .input => s
  | .inl .key => q
  | .inl .work => w
  | .inl .scratch => []
  | .inl .output => r
  | .inr k => base k

variable {X : Type} [DecidableEq X]

def body : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (copyProg key work tmp) (compareProg inp work out))

def loop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) body

private theorem one (base : X → List Sym) (a n : ℕ) (s r : List Sym) :
    ∃ k ≤ 3*a + 9*n + 24,
      body.Exec (state base (.cons :: digits a s) (digits n []) [] r)
        (state base s (digits n []) [] ((if a = n then Sym.one else .stop)::r)) k := by
  let q := digits n []
  have pop := (stack_basic_macros inp (state base (.cons :: digits a s) q [] r)).2.1
  have h₁ : Function.update (state base (.cons :: digits a s) q [] r) inp (digits a s) =
        state base (digits a s) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a s)) 1 at pop
  rw [h₁] at pop
  have cp := stack_copy key work tmp (by simp [key,work]) (by simp [key,tmp]) (by simp [work,tmp])
    (state base (digits a s) q [] r) rfl
  have h₂ : Function.update (state base (digits a s) q [] r) work (q ++ []) =
        state base (digits a s) q q r := by
    rw [List.append_nil]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (copyProg key work tmp).Exec _ (Function.update _ work (q ++ [])) (6*q.length+3) at cp
  rw [h₂] at cp
  let base' := state base s q [] r
  obtain ⟨k,hk,hcmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work])
    (by simp [inp,out]) (by simp [work,out]) base' a n s []
  have ea : fields inp work base' (digits a s) q = state base (digits a s) q q r := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  let flag := if a = n then Sym.one else .stop
  have eb : fields inp work (Function.update base' out (flag::base' out)) s [] =
        state base s q [] (flag::r) := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  rw [ea,eb] at hcmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq cp hcmp)⟩
  simp [q,digits] at *
  omega

def bit (n a : ℕ) : Sym := if a = n then .one else .stop

/-- One flag per input vertex, in reverse order. The subprogram preserves
the comparison key and all stacks external to the scan. -/
theorem vertexTests (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s r : List Sym) :
    ∃ k ≤ (9*n+28)*xs.length + 3*xs.sum + 1,
      loop.Exec (state base (Code.code xs ++ s) (digits n []) [] r)
        (state base (.nil::s) (digits n []) [] ((xs.map (bit n)).reverse ++ r)) k := by
  induction xs generalizing r with
  | nil =>
    refine ⟨1,by simp,?_⟩
    exact StackProg.Exec.loopFalse (by rfl)
  | cons a xs ih =>
    have ec : Code.code (a::xs) ++ s = Sym.cons :: digits a (Code.code xs ++ s) := by
      change ((a::xs).flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc]
      change _ = Sym.cons :: (List.replicate a Sym.one ++ Sym.stop :: _)
      simp only [show Code.code a = List.replicate a Sym.one ++ [.stop] from rfl,show Code.code xs = xs.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,List.append_assoc,List.singleton_append,List.nil_append]
    obtain ⟨j,hj,bodyRun⟩ := one base a n (Code.code xs ++ s) r
    obtain ⟨k,hk,tailRun⟩ := ih (bit n a :: r)
    have step := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) bodyRun tailRun
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    · rw [ec]
      simpa only [loop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using step

theorem found_iff (xs : List ℕ) (n : ℕ) :
    Sym.one ∈ (xs.map (bit n)).reverse ↔ n ∈ xs := by
  simp [bit,List.mem_map]

/-- Discard failed comparisons until a successful flag or the end is reached. -/
def findMatch : StackProg (Key X) Sym :=
  .loop (fun h => decide (h out = some .stop)) (popProg out)

def membership : StackProg (Key X) Sym := .seq loop findMatch

theorem find_exec (base : X → List Sym) (s q r : List Sym) :
    ∃ t k, k ≤ 3*r.length+1 ∧
      findMatch.Exec (state base s q [] r) (state base s q [] t) k ∧
      t = r.dropWhile (· == Sym.stop) := by
  induction r with
  | nil => exact ⟨[],1,by simp,StackProg.Exec.loopFalse (by rfl),rfl⟩
  | cons a r ih =>
    by_cases h : a = .stop
    · subst a
      obtain ⟨t,k,hk,hr,ht⟩ := ih
      have hp := (stack_basic_macros out (state base s q [] (.stop::r))).2.1
      have e : Function.update (state base s q [] (.stop::r)) out r = state base s q [] r := by
        funext u; rcases u with u | u; · cases u <;> rfl
        rfl
      change (popProg out).Exec _ (Function.update _ out r) 1 at hp
      rw [e] at hp
      have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h out = some .stop))
        (by rfl) hp hr
      exact ⟨t,_,by simp only [List.length_cons] <;> omega,run,by simpa using ht⟩
    · exact ⟨a::r,1,by omega,StackProg.Exec.loopFalse (by simpa [state,out] using h),by simp [h]⟩

theorem membership_bounded (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      t.length ≤ xs.length ∧ (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨j,hj,hr⟩ := vertexTests base xs n s []
  simp only [List.append_nil] at hr
  obtain ⟨t,k,hk,hs,ht⟩ := find_exec base (.nil::s) (digits n []) ((xs.map (bit n)).reverse)
  refine ⟨t,_,?_,StackProg.Exec.seq hr hs,?_,?_⟩
  · simp only [List.length_reverse,List.length_map] at hk
    rw [show 9*n+31 = (9*n+28)+3 by omega,Nat.add_mul]
    omega
  · have sub (l : List Sym) : (l.dropWhile (· == Sym.stop)).length ≤ l.length := by
      induction l with
      | nil => simp
      | cons a l ih => cases a <;> simp_all <;> omega
    rw [ht]
    simpa using sub ((xs.map (bit n)).reverse)
  · have detect (r : List Sym) (h : ∀ a ∈ r, a = .one ∨ a = .stop) :
        (r.dropWhile (· == Sym.stop)).head? = some .one ↔ Sym.one ∈ r := by
      induction r with
      | nil => simp
      | cons a r ih =>
        have hr' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        rcases h a (by simp) with rfl | rfl <;> simp [hr']
    rw [ht,detect,found_iff]
    intro a ha
    simp only [List.mem_reverse,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    by_cases e : b = n <;> simp [bit,e]

theorem membership_exec (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨t,k,hk,he,_,ht⟩ := membership_bounded base xs n s
  exact ⟨t,k,hk,he,ht⟩

end VHC.MemberScan


namespace VHC.PrefersScan
open CookPvsNP

/-- Prepending a candidate only changes a comparison at the first occurrence
of one of its two arguments. The rule also covers repeats and missing names. -/
theorem cons_iff (x a b : ℕ) (l : List ℕ) :
    Prefers (x::l) a b ↔ if x=b then False else if x=a then b∈l else Prefers l a b := by
  by_cases hb : x=b
  · subst x; simp [Prefers]
  · by_cases ha : x=a
    · subst x
      simp [Prefers,hb,Ne.symm hb,List.idxOf_cons_ne _ hb]
    · simp [Prefers,ha,hb,Ne.symm ha,Ne.symm hb,List.idxOf_cons_ne _ ha,List.idxOf_cons_ne _ hb]

inductive Cell where | leftMask | rightMask | seen | wins
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {leftMask,rightMask,seen,wins}
  complete := by intro j; cases j <;> simp

private def flag (b : Bool) : List Sym := if b then [.one] else []
def state (p q : List Sym) (b w : Bool) : Cell → List Sym
  | .leftMask => p | .rightMask => q | .seen => flag b | .wins => flag w
@[simp] theorem wins_head (p q : List Sym) (b w : Bool) : ((state p q b w) wins).head?.isSome = w := by
  cases w <;> rfl

private def setFlag (hd : Option Sym) (value : Bool) : StackAct Sym :=
  if value then if hd.isSome then .keep else .push .one else .pop
private theorem setFlag_eq (a b : Bool) : (setFlag (flag a).head? b).apply (flag a) = flag b := by
  cases a <;> cases b <;> rfl

private def update (h : Cell → Option Sym) : Cell → StackAct Sym
  | .leftMask | .rightMask => .pop
  | .seen => setFlag (h seen) (decide (h rightMask=some .one) || (h seen).isSome)
  | .wins => setFlag (h wins)
      (if h rightMask=some .one then false else if h leftMask=some .one then (h seen).isSome else (h wins).isSome)
private def more (h : Cell → Option Sym) := (h leftMask).isSome
def scan : StackProg Cell Sym := .loop more (.act update)

private theorem transition (a b x : ℕ) (xs ys : List Sym) (suffix : List ℕ) :
    (StackProg.act update).Exec
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b))) 1 := by
  have eq : StackProg.applyAct update
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b))) =
      state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b)) := by
    funext j; cases j <;>
      by_cases hb : x=b <;> by_cases ha : x=a <;> by_cases seen : b∈suffix <;> by_cases wins : Prefers suffix a b <;>
        simp_all [StackProg.applyAct,update,setFlag,state,flag,MemberScan.bit,cons_iff,StackAct.apply] <;> omega
  rw [← eq]; exact .act _ _

/-- Simultaneous reverse equality masks compute strict first-occurrence order. -/
theorem run (a b : ℕ) (xs suffix : List ℕ) :
    scan.Exec
      (state (xs.map (MemberScan.bit a)) (xs.map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state [] [] (decide (b∈xs.reverse++suffix)) (decide (Prefers (xs.reverse++suffix) a b)))
      (3*xs.length+1) := by
  induction xs generalizing suffix with
  | nil => exact .loopFalse (by rfl)
  | cons x xs ih =>
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (state ((x::xs).map (MemberScan.bit a)) ((x::xs).map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)) j).head?) = true by rfl)
      (transition a b x _ _ suffix) (ih (x::suffix))
    simpa [scan,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

end VHC.PrefersScan


namespace VHC.PrefersCode
open CookPvsNP
abbrev Side := MemberScan.Key Unit
abbrev K := Side ⊕ (Side ⊕ PrefersScan.Cell)
abbrev input : K := .inl (.inl .input)
abbrev out : K := .inl (.inr ())
private abbrev tmp : K := .inl (.inl .scratch)
private abbrev leftKey : K := .inl (.inl .key)
private abbrev rightKey : K := .inr (.inl (.inl .key))
private abbrev rightInp : K := .inr (.inl (.inl .input))
private abbrev leftBits : K := .inl (.inl .output)
private abbrev rightBits : K := .inr (.inl (.inl .output))
private abbrev leftDest : K := .inr (.inr .leftMask)
private abbrev rightDest : K := .inr (.inr .rightMask)
private def side (w q f : List Sym) : Side → List Sym := MemberScan.state (fun _ => []) w q [] f
private def banks (l r : Side → List Sym) (p : PrefersScan.Cell → List Sym) : K → List Sym :=
  Sum.elim l (Sum.elim r p)
private def answer (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=out then .push (if (h (.inr (.inr .wins))).isSome then .one else .stop) else .keep

def machine : StackProg K Sym :=
  .seq (CutField.cut input tmp leftKey .stop) <| .seq (CutField.cut input tmp rightKey .stop) <|
  .seq (copyProg input rightInp tmp) <| .seq (StackFrame.left MemberScan.loop) <|
  .seq (StackFrame.right (StackFrame.left MemberScan.loop)) <| .seq (copyProg leftBits leftDest tmp) <|
  .seq (copyProg rightBits rightDest tmp) <| .seq (StackFrame.right (StackFrame.right PrefersScan.scan)) (.act answer)

theorem run (a b : ℕ) (xs : List ℕ) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=input then w else []) d n ∧
      d out=[if Prefers xs a b then Sym.one else .stop] ∧ n≤150*(w.length+1)^2 := by
  intro w
  let P := PrefersScan.state [] [] false false
  let blank := side [] [] []
  let init := banks (side w [] []) blank P
  let rest := Code.code b ++ Code.code xs
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  have ca := CutField.cut_at input tmp leftKey (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := banks (side rest (Code.code a) []) blank P
  have ea : Function.update (Function.update init input rest) leftKey (ad++ .stop :: init leftKey)=mid := by
    funext j; rcases j with (j|j)|j; · cases j <;> rfl
    · rfl
    · rfl
  rw [ea] at ca
  have cb := CutField.cut_at input tmp rightKey (by decide) (by decide) (by decide) mid .stop bd (by simp [bd]) (Code.code xs)
    (by change (bd++[Sym.stop])++Code.code xs=_; simp) rfl
  let l := side (Code.code xs) (Code.code a) []
  let r := side (Code.code xs) (Code.code b) []
  let before := banks l (side [] (Code.code b) []) P
  have eb : Function.update (Function.update mid input (Code.code xs)) rightKey (bd++ .stop :: mid rightKey)=before := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eb] at cb
  have cp := stack_copy input rightInp tmp (by decide) (by decide) (by decide) before rfl
  have ep : Function.update before rightInp (before input ++ before rightInp) = banks l r P := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> first | rfl | exact List.append_nil _
  rw [ep] at cp
  let mask := fun u => (xs.map (MemberScan.bit u)).reverse
  let L := side [.nil] (Code.code a) (mask a)
  let R := side [.nil] (Code.code b) (mask b)
  obtain ⟨u,hu,lr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs a [] []
  obtain ⟨v,hv,rr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs b [] []
  simp only [List.append_nil] at lr rr
  have left := StackFrame.left_exec (Sum.elim r P) lr
  have right := StackFrame.right_exec L (StackFrame.left_exec P rr)
  let s := banks L R P
  have cl := stack_copy leftBits leftDest tmp (by decide) (by decide) (by decide) s rfl
  let s' := banks L R (PrefersScan.state (mask a) [] false false)
  have el : Function.update s leftDest (s leftBits ++ s leftDest) = s' := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [el] at cl
  have cr := stack_copy rightBits rightDest tmp (by decide) (by decide) (by decide) s' rfl
  have er : Function.update s' rightDest (s' rightBits ++ s' rightDest) =
      banks L R (PrefersScan.state (mask a) (mask b) false false) := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [er] at cr
  have ord := PrefersScan.run a b xs.reverse []
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,List.not_mem_nil,
    decide_false,show decide (Prefers [] a b)=false by simp [Prefers]] at ord
  have lift := StackFrame.right_exec L (StackFrame.right_exec R ord)
  let final := banks L R (PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b)))
  have endStep := StackProg.Exec.act answer final
  have eq : init = fun j => if j=input then w else [] := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eq] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq cp (.seq left (.seq right (.seq cl (.seq cr (.seq lift endStep)))))))
  refine ⟨_,_,all,?_,?_⟩
  · change [if (final (.inr (.inr .wins))).head?.isSome then _ else _] = _
    change [if ((PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b))) .wins).head?.isSome then _ else _] = _
    simp
  · let M := w.length+1
    have size : M=a+b+(Code.code xs).length+3 := by
      change (Code.code a ++ (Code.code b ++ Code.code xs)).length+1=_; simp [Code.code] <;> omega
    have counts (l : List ℕ) : l.sum+l.length ≤ (Code.code l).length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have eq : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.sum_cons,List.length_cons,List.length_append]; have hh : (Code.code x).length=x+1 := by simp [Code.code]
        omega
    have small := counts xs
    have am := Nat.mul_le_mul (show 9*a+28≤37*M by omega) (show xs.length≤M by omega)
    have bm := Nat.mul_le_mul (show 9*b+28≤37*M by omega) (show xs.length≤M by omega)
    have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    rw [Nat.mul_assoc,← pow_two] at am bm
    have ll : (s leftBits).length=xs.length := by change (mask a).length=_; simp [mask]
    have rl : (s' rightBits).length=xs.length := by change (mask b).length=_; simp [mask]
    change 6*ad.length+8+1+(6*bd.length+8+1+(6*(Code.code xs).length+3+1+(u+1+(v+1+
      (6*(s leftBits).length+3+1+(6*(s' rightBits).length+3+1+(3*xs.length+1+1+1))))))) ≤ 150*M^2
    rw [ll,rl]; simp only [ad,bd,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List ℕ, f (Code.code x)=[if Prefers x.2.2 x.1 x.2.1 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List ℕ, w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input out (by decide) machine _ 150 2 (fun ⟨a,b,xs⟩ => run a b xs)

end VHC.PrefersCode


namespace VHC.GateOutput
open CookPvsNP YoungControl
variable {K : Type} [DecidableEq K]

inductive Part (K : Type) where
  | symbol (a : Sym)
  | field (j : K)

def word (st : K → List Sym) : Part K → List Sym
  | .symbol a => [a]
  | .field j => st j

def build (out tmp : K) : List (Part K) → StackProg K Sym
  | [] => .act fun _ _ => .keep
  | .symbol a :: xs => .seq (build out tmp xs) (pushProg out a)
  | .field j :: xs => .seq (build out tmp xs) (copyProg j out tmp)

def safe (out tmp : K) : Part K → Prop
  | .symbol _ => True
  | .field j => j ≠ out ∧ j ≠ tmp

theorem build_exec (out tmp : K) (hot : out ≠ tmp) (xs : List (Part K)) (st : K → List Sym)
    (ht : st tmp = []) (legal : ∀ x ∈ xs, safe out tmp x) :
    ∃ n ≤ 6*(xs.flatMap (word st)).length + 4*xs.length + 1,
      (build out tmp xs).Exec st
        (Function.update st out (xs.flatMap (word st) ++ st out)) n := by
  induction xs with
  | nil =>
    refine ⟨1,by simp,?_⟩
    have h : (StackProg.act fun (_ : K → Option Sym) (_ : K) => StackAct.keep).Exec st st 1 :=
      StackProg.Exec.act _ st
    simpa [build] using h
  | cons x xs ih =>
    obtain ⟨n,hn,h⟩ := ih (fun y hy => legal y (List.mem_cons_of_mem _ hy))
    let t := Function.update st out (xs.flatMap (word st) ++ st out)
    have ht' : t tmp = [] := by simp [t,Ne.symm hot,ht]
    cases x with
    | symbol a =>
      have put := (stack_basic_macros out t).1 a
      have run := StackProg.Exec.seq h put
      refine ⟨n+1+1,by simp [word,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,Function.update_idem] using run
    | field j =>
      have hj := legal (.field j) (by simp)
      obtain ⟨hjo,hjt⟩ := hj
      have cp := stack_copy j out tmp hjo hjt hot t ht'
      have run := StackProg.Exec.seq h cp
      refine ⟨n+1+(6*(t j).length+3),by simp [word,t,hjo,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,hjo,List.append_assoc,Function.update_idem] using run

open Part in
def gateRecipe (v u edges k p a : K) : List (Part K) :=
  [symbol .cons,field a,symbol .cons,symbol .one,field a,field v,field u,
   symbol .cons,field a,symbol .one,field a,symbol .cons,field a,field p,field edges,
   field k,field a]

theorem gateRecipe_word (V U : List ℕ) (E : List (ℕ × ℕ)) (k p a : ℕ)
    (v u edges budget pref fresh : K) (st : K → List Sym)
    (hv : st v = Code.code V) (hu : st u = Code.code U) (he : st edges = Code.code E)
    (hk : st budget = Code.code k) (hp : st pref = Code.code p) (ha : st fresh = Code.code a) :
    (gateRecipe v u edges budget pref fresh).flatMap (word st) =
      Code.code (a::(a+1)::V,U,(a,a+1)::(a,p)::E,k,a) := by
  have natSucc : Code.code (a+1) = Sym.one :: Code.code a := by
    change List.replicate (a+1) Sym.one ++ [.stop] = .one :: (List.replicate a .one ++ [.stop])
    simp [List.replicate_succ]
  have enc {T : Type} [Code T] (x : T) (xs : List T) :
      Code.code (x::xs) = Sym.cons :: Code.code x ++ Code.code xs := by
    change ((x::xs).flatMap (fun y => Sym.cons :: Code.code y) ++ [Sym.nil]) = _
    simp [Code.code,List.append_assoc]
  have pair {T S : Type} [Code T] [Code S] (x : T) (y : S) : Code.code (x,y) = Code.code x ++ Code.code y := rfl
  simp [gateRecipe,word,hv,hu,he,hk,hp,ha,pair,enc,natSucc,List.append_assoc]

end VHC.GateOutput


namespace VHC.MarginCount
open CookPvsNP
inductive Outer where | src | akey | bkey | ballot | tmp | count
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {src,akey,bkey,ballot,tmp,count}
  complete := by intro j; cases j <;> simp
abbrev K := Outer ⊕ PrefersCode.K
abbrev i : K := .inl src
private abbrev j : K := .inl tmp
private abbrev row : K := .inl ballot
abbrev ctr : K := .inl count
private abbrev input : K := .inr PrefersCode.input
private abbrev flag : K := .inr PrefersCode.out
private def bank (w a b r c : List Sym) : Outer → List Sym
  | .src => w | .akey => a | .bkey => b | .ballot => r | .tmp => [] | .count => c
def st (w a b r c : List Sym) : K → List Sym := Sum.elim (bank w a b r c) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field (.inl akey),.field (.inl bkey),.field row]
private def tick (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k=flag then .pop else if k=ctr ∧ h flag=some .one then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i j row .nil) <| .seq (GateOutput.build input j parts) <|
  .seq (StackFrame.right (PrefersCode.machine.seq (StackReset.reset PrefersCode.out))) <|
  .seq (.act tick) (transferProg row (fun _ => false))

theorem one (a b : ℕ) (L : List ℕ) (tail : List Sym) (c M : ℕ)
    (hw : (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ 700*M^2, step.Exec
      (st (.cons :: (Code.code L ++ tail)) (Code.code a) (Code.code b) [] (Code.code c))
      (st tail (Code.code a) (Code.code b) [] (Code.code (if Prefers L a b then c+1 else c))) n := by
  let p := L.flatMap (fun x => Sym.cons :: Code.code x)
  let w := Code.code (a,b,L)
  let S := fun s r => st s (Code.code a) (Code.code b) r (Code.code c)
  let ist := S (.cons :: (Code.code L ++ tail)) []
  have pop := (stack_basic_macros i ist).2.1
  have eq : Function.update ist i (ist i).tail = S (Code.code L ++ tail) [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eq] at pop
  have cut := CutField.cut_at i j row (by decide) (by decide) (by decide) (S (Code.code L ++ tail) []) .nil p
    (by simp [p,Code.code]) tail (by change (p++[Sym.nil])++tail=_; simp) rfl
  let mid := S tail (Code.code L)
  have ec : Function.update (Function.update (S (Code.code L ++ tail) []) i tail) row (p++ .nil :: S (Code.code L ++ tail) [] row)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨m,hm,build⟩ := GateOutput.build_exec input j (by decide) parts mid rfl (by
    intro x h; simp [parts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,input,j,row])
  have word : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code a ++ (Code.code b ++ (Code.code L ++ [])) = _; simp [w,Code.code]
  rw [word,show mid input=[] by rfl,List.append_nil] at build
  let ext := bank tail (Code.code a) (Code.code b) (Code.code L) (Code.code c)
  have initial : Function.update mid input w = Sum.elim ext (fun k => if k=PrefersCode.input then w else []) := by
    funext k; rcases k with k|k; · rfl
    by_cases h : k=PrefersCode.input
    · subst k; rfl
    · have hh : (Sum.inr k : K) ≠ input := fun e => h (Sum.inr.inj e)
      rw [Function.update_of_ne hh]; change [] = (if k=PrefersCode.input then w else []); rw [if_neg h]
  rw [initial] at build
  obtain ⟨dst,n,check,ans,hn⟩ := PrefersCode.run a b L
  obtain ⟨k,hk,r⟩ := StackReset.exec_then_reset PrefersCode.out check M (by
    intro z hz; split <;> first | omega | simp)
  rw [ans] at r
  have worker := StackFrame.right_exec ext r
  let res := if Prefers L a b then Sym.one else .stop
  let done := Sum.elim ext (StackReset.saved PrefersCode.out [res])
  let post := st tail (Code.code a) (Code.code b) (Code.code L) (Code.code (if Prefers L a b then c+1 else c))
  have ticked : (StackProg.act tick).Exec done post 1 := by
    have eqt : StackProg.applyAct tick done = post := by
      funext z; rcases z with z|z
      · cases z <;> by_cases h : Prefers L a b <;> simp [tick,done,post,ext,flag,ctr,st,bank,res,StackProg.applyAct,StackAct.apply,h,StackReset.saved,Code.code,List.replicate_succ]
      · by_cases h : z=PrefersCode.out
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,tick,if_neg hh,ctr,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved PrefersCode.out [res] z = []; exact if_neg h
    rw [← eqt]; exact StackProg.Exec.act _ _
  have clear := stack_transfer row (fun _ : K => false) post
  have eqr : transferStore row (fun _ => false) post = st tail (Code.code a) (Code.code b) []
      (Code.code (if Prefers L a b then c+1 else c)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [eqr] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq build (.seq worker (.seq ticked clear))))
  refine ⟨_,?_,all⟩
  rw [word] at hm
  change m≤6*w.length+4*3+1 at hm
  have h := hn.trans (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left hw 2))
  have ls : (Code.code L).length = p.length+1 := by change (p++[Sym.nil]).length=_; simp
  have le : (Code.code L).length≤w.length := by change _ ≤ (Code.code a ++ (Code.code b ++ Code.code L)).length; simp <;> omega
  have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
  change w.length+1≤M at hw
  change 1+1+(6*p.length+8+1+(m+1+(k+1+(1+1+(3*(Code.code L).length+1))))) ≤ 700*M^2
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step

theorem scan_run (a b : ℕ) (xs : List (List ℕ)) (c M : ℕ)
    (small : ∀ L ∈ xs, (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ (700*M^2+2)*xs.length+1, scan.Exec
      (st (Code.code xs) (Code.code a) (Code.code b) [] (Code.code c))
      (st [.nil] (Code.code a) (Code.code b) [] (Code.code (c+margin xs a b))) n := by
  induction xs generalizing c with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons L xs ih =>
    have shape : Code.code (L::xs) = Sym.cons :: (Code.code L ++ Code.code xs) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,step⟩ := one a b L (Code.code xs) c M (small L (by simp))
    obtain ⟨n,hn,rest⟩ := ih (if Prefers L a b then c+1 else c) (fun z h => small z (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons :: (Code.code L ++ Code.code xs)) (Code.code a) (Code.code b) [] (Code.code c) j).head?) = true by rfl) step rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · rw [shape]
      by_cases h : Prefers L a b <;> simpa [scan,h,margin,List.filter_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e

noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut i j (.inl akey) .stop) <| .seq (CutField.cut i j (.inl bkey) .stop) <|
  .seq (pushProg ctr .stop) scan

theorem machine_run (a b : ℕ) (xs : List (List ℕ)) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=i then w else []) d n ∧
      d ctr=Code.code (margin xs a b) ∧ n≤750*(w.length+1)^3 := by
  dsimp only
  let w := Code.code (a,b,xs)
  let M := w.length+1
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  let av := Code.code a
  let bv := Code.code b
  let ballotList := Code.code xs
  let rest := bv ++ ballotList
  let init := st w [] [] [] []
  have ca := CutField.cut_at i j (.inl akey) (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := st rest av [] [] []
  have ea : Function.update (Function.update init i rest) (.inl akey) (ad++ .stop :: init (.inl akey))=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ea] at ca
  have cb := CutField.cut_at i j (.inl bkey) (by decide) (by decide) (by decide) mid .stop bd
    (by simp [bd]) ballotList (by change (bd++[Sym.stop])++ballotList=_; simp) rfl
  let pre := st ballotList av bv [] []
  have eb : Function.update (Function.update mid i ballotList) (.inl bkey) (bd++ .stop :: mid (.inl bkey))=pre := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eb] at cb
  have push := (stack_basic_macros ctr pre).1 Sym.stop
  have ep : Function.update pre ctr (.stop :: pre ctr) = st ballotList av bv [] (Code.code (0:ℕ)) := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ep] at push
  have bounds (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length ∧
      ∀ x ∈ ls, (Code.code x).length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z h; rcases h with rfl|h
        · omega
        · have := ih.2 z h <;> omega
  have size : M=av.length+bv.length+ballotList.length+1 := by
    change (av++(bv++ballotList)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,run⟩ := scan_run a b xs 0 M (by
    intro L h; have sm := (bounds xs).2 L h; change (Code.code L).length≤ballotList.length at sm
    change (av++(bv++Code.code L)).length+1≤M; simp only [List.length_append] <;> omega)
  have ei : init = fun k => if k=i then w else [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ei] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq push run))
  refine ⟨_,_,all,?_,?_⟩
  · change Code.code (0+margin xs a b)=_; rw [Nat.zero_add]
  · have l := (bounds xs).1
    change xs.length≤ballotList.length at l
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (700*M^2+2) (show xs.length≤M by omega)) 1)
    rw [show (700*M^2+2)*M=700*M^3+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have mono : M≤M^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
    have sa : ad.length+1=av.length := by change ad.length+1=(ad++[Sym.stop]).length; simp
    have sb : bd.length+1=bv.length := by change bd.length+1=(bd++[Sym.stop]).length; simp
    change 6*ad.length+8+1+(6*bd.length+8+1+(1+1+n)) ≤ 750*M^3
    omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), f (Code.code x) = Code.code (margin x.2.2 x.1 x.2.1)) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes i ctr (by decide) machine _ 750 3
  exact fun ⟨a,b,xs⟩ => machine_run a b xs

end VHC.MarginCount


namespace VHC.KemenyScoreCode
open CookPvsNP CheckCircuit ListPrimitives GraphProduct ListTransforms
abbrev Profile := List (List ℕ)
abbrev S := Profile × List ℕ × ℕ
def row (V : Profile) (a : ℕ) (t : List ℕ) := (t.map (fun b => margin V b a)).sum
private def step : S → S
  | (V,[],score) => (V,[],score)
  | (V,a::t,s) => (V,t,s+row V a t)

private theorem row_bound (V : Profile) (a : ℕ) (t : List ℕ) :
    row V a t ≤ t.length*V.length := by
  induction t with
  | nil => simp [row]
  | cons b t ih =>
    have h : margin V b a≤V.length := List.length_filter_le ..
    change margin V b a+row V a t≤_
    rw [List.length_cons,Nat.succ_mul] <;> omega

private theorem iter_bound (V : Profile) (r : List ℕ) (s j : ℕ) :
    ∃ (r' : List ℕ) (n : ℕ), (step^[j] (V, r, s)) = (V, r', n) ∧ r'.Sublist r ∧
      n ≤ s + j * (r.length * V.length) := by
  induction j generalizing r s with
  | zero => exact ⟨_,_,rfl,List.Sublist.refl _,by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil => simpa [step] using ih [] s
    | cons a r =>
      obtain ⟨r',n,e,sub,b⟩ := ih r (s+row V a r)
      refine ⟨_,_,e,sub.trans (List.tail_sublist (a::r)),?_⟩
      have rb := row_bound V a r
      have hj := Nat.mul_le_mul_left j (Nat.mul_le_mul_right V.length (Nat.le_succ r.length))
      change n ≤ s + (j + 1) * ((r.length + 1) * V.length)
      change j*(r.length*V.length)≤j*((r.length+1)*V.length) at hj
      have mono := Nat.mul_le_mul_right V.length (Nat.le_succ r.length)
      change r.length*V.length≤(r.length+1)*V.length at mono
      rw [Nat.succ_mul] <;> omega

private theorem bound_sublen {α : Type} [Code α] {a b : List α} (h : a.Sublist b) :
    (Code.code a).length≤(Code.code b).length := by
  have u := (h.flatMap (fun x => Sym.cons::Code.code x)).length_le
  change (_++[_]).length≤(_++[_]).length
  simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using u
private theorem short {α : Type} [Code α] (l : List α) : l.length≤(Code.code l).length := by
  induction l with | nil => simp | cons a l ih => simp [Code.code,List.append_assoc] at * <;> omega

private theorem growth (k : ℕ) (x : S) (j : ℕ) (h : j≤k) :
    (Code.code (step^[j] x)).length+1≤5*((Code.code (k,x)).length+1)^3 := by
  rcases x with ⟨V,r,s⟩
  obtain ⟨r',n,eq,sub,lim⟩ := iter_bound V r s j
  let N := (Code.code (k,V,r,s)).length+1
  have size : N=k+(Code.code V).length+(Code.code r).length+s+3 := by
    change (Code.code k++(Code.code V++(Code.code r++Code.code s))).length+1=_
    simp only [List.length_append,show (Code.code k).length=k+1 by simp [Code.code],
      show (Code.code s).length=s+1 by simp [Code.code]] <;> omega
  have sh := bound_sublen sub
  have p := Nat.mul_le_mul (show r.length≤N by have := short r <;> omega) (show V.length≤N by have := short V <;> omega)
  have q := Nat.mul_le_mul (show j≤N by omega) p
  have cubic : N≤N^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<N) (by decide : 1≤3)
  rw [eq]
  change (Code.code V++(Code.code r'++Code.code n)).length+1≤5*N^3
  simp only [List.length_append,show (Code.code n).length=n+1 by simp [Code.code]]
  rw [show N*(N*N)=N^3 by ring] at q <;> omega

private theorem finalScore (V : Profile) (r : List ℕ) (s k : ℕ) (enough : r.length≤k) :
    (step^[k] (V,r,s)).2.2=s+kemenyScore V r := by
  induction k generalizing r s with
  | zero =>
    have e : r=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,kemenyScore]
  | succ k ih =>
    rw [Function.iterate_succ_apply]; cases r with
    | nil => simpa [step] using ih [] s (by simp)
    | cons a r =>
      have e := ih r (s+row V a r) (by simpa using enough)
      simpa [step,kemenyScore,row,Nat.add_assoc] using e

theorem tally {B δ : Type} [Fintype B] {enc : δ → List B} {l : δ → List ℕ} (h : Typed enc l) :
    Typed enc (fun x => (l x).sum) := by
  have a := CheckCircuit.map (append h (constOn h (Code.code ([] : List ℕ)))) _ YoungControl.GateStack.extracted_polytime
  have b := CheckCircuit.map a _ tail_poly
  convert b using 2 with x
  have eq := YoungControl.GateStack.extracted_on_code (l x) [] []
  simp only [List.append_nil,YoungControl.gateVertex] at eq
  rw [eq]
  simp [Code.code,List.replicate_succ]

private theorem tick : Arrow S S step := by
  let src := source S
  let v := CheckCircuit.fst src
  let r := CheckCircuit.fst (CheckCircuit.snd src)
  let s := CheckCircuit.snd (CheckCircuit.snd src)
  obtain ⟨a,t⟩ := split r 0
  let atom := source ((Profile × ℕ) × ℕ)
  let va := CheckCircuit.fst atom
  let y := CheckCircuit.snd atom
  obtain ⟨f,hf,hw,_⟩ := MarginCount.polytime
  have m := applyCode (out := fun x : ℕ × ℕ × Profile => Code.code (margin x.2.2 x.1 x.2.1))
    (pair y (pair (CheckCircuit.snd va) (CheckCircuit.fst va))) ⟨f,hf,hw⟩
  let weights := mapWith (fun (p : Profile × ℕ) b => margin p.1 b p.2) m (pair v a) t
  have update := pair v (pair t (plus s (tally weights)))
  have h := UnaryPair.chooseWord (nonempty r) update src
  convert h using 2 with x
  rcases x with ⟨V,r,s⟩
  cases r <;> rfl

theorem score {B δ : Type} [Fintype B] {enc : δ → List B} {V : δ → Profile} {r : δ → List ℕ}
    (v : Typed enc V) (rank : Typed enc r) : Typed enc (fun s => kemenyScore (V s) (r s)) := by
  obtain ⟨f,hf,hw,_⟩ := BoundedIteration.polytime step tick 5 3 growth
  have ticks : Typed enc (fun s => (Code.code (r s)).length) := CheckCircuit.map rank _ size_poly
  have zero : Typed enc (fun _ => (0 : ℕ)) := constOn rank (Code.code (0 : ℕ))
  let seed := pair ticks (pair v (pair rank zero))
  have z := applyCode (out := fun x : ℕ × S => Code.code (step^[x.1] x.2)) seed ⟨f,hf,hw⟩
  have out := CheckCircuit.snd (CheckCircuit.snd z)
  convert out using 2 with s
  simp [finalScore (V s) (r s) 0 _ (short (r s))]
end VHC.KemenyScoreCode


namespace VHC.TypedCertificates
open CookPvsNP CheckCircuit CertificateWords
variable {X Y Z : Type} [Code X] [Code Y] [Code Z]
variable (px : Parse.Parser X) (py : Parse.Parser Y) (pz : Parse.Parser Z)
variable (x0 : X) (y0 : Y) (z0 : Z)
variable (legal : X → Y → Bool) (beats : X → Y → Z → Bool)
private def accepts (w v u : List Sym) :=
  let x := readOr px x0 w
  let y := readOr py y0 v
  let z := readOr pz z0 u
  (((Parse.decode px w).isSome && (Parse.decode py v).isSome) && legal x y) &&
    (!(Parse.decode pz u).isSome || !(beats x y z))

private theorem some_eq {α : Type} [Code α] (p : Parse.Parser α) (w : List Sym) :
    (Parse.decode p w).isSome ↔ ∃ x : α,w=Code.code x := by
  cases e : Parse.decode p w with
  | none =>
    constructor
    · simp
    · rintro ⟨x,h⟩
      have yes := (Parse.decode_spec p w x).2 h
      rw [e] at yes; contradiction
  | some x => simp [(show ∃ a : α,w=Code.code a from ⟨x,(Parse.decode_spec ..).1 e⟩)]

variable [CodeScan.HasReader X] [CodeScan.HasReader Y] [CodeScan.HasReader Z]
def Circuit (legal : X → Y → Bool) (beats : X → Y → Z → Bool) : Prop :=
  ∀ {δ : Type} {enc : δ → List CertificateWords.A} {x : δ → X} {y : δ → Y} {z : δ → Z},
    Typed enc x → Typed enc y → Typed enc z →
    Flag enc (fun s => legal (x s) (y s)) ∧ Flag enc (fun s => beats (x s) (y s) (z s))

private theorem checker (c : Circuit legal beats) :
    BudgetCoreExchange.checkLang₂ (fun w v u => accepts px py pz x0 y0 z0 legal beats w v u=true) ∈ P CertificateWords.A := by
  classical
  obtain ⟨iw,hw,sw⟩ := CertificateWords.projection .instanceWord
  obtain ⟨ew,he,se⟩ := CertificateWords.projection .witness
  obtain ⟨uw,hu,su⟩ := CertificateWords.projection .challenge
  have a : Word (id : List CertificateWords.A → _) iw := ⟨iw,hw,fun _ => rfl⟩
  have b : Word (id : List CertificateWords.A → _) ew := ⟨ew,he,fun _ => rfl⟩
  have d : Word (id : List CertificateWords.A → _) uw := ⟨uw,hu,fun _ => rfl⟩
  have validWord {α : Type} [Code α] [CodeScan.HasReader α] (p : Parse.Parser α)
      {f : List CertificateWords.A → List Sym} (w : Word id f) : Flag id (fun s => (Parse.decode p (f s)).isSome) := by
    have h := valid (α := α) w
    convert h using 2 with s
    congr 1
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,some_eq]
  obtain ⟨ok,bad⟩ := c (read px x0 a) (read py y0 b) (read pz z0 d)
  have raw := both (both (both (validWord px a) (validWord py b)) ok) (any (neg (validWord pz d)) (neg bad))
  obtain ⟨frame,hframe,sframe⟩ := CertificateWords.shapeFlag
  let shaped := fun s : List CertificateWords.A => decide (∃ w y z, s=triple w y z)
  have shape : Flag (id : List CertificateWords.A → _) shaped := ⟨frame,hframe,fun s => by simpa [shaped,bit] using sframe s⟩
  apply CheckCircuit.mem_P (both shape raw)
  intro s
  change (shaped s && accepts px py pz x0 y0 z0 legal beats (iw s) (ew s) (uw s))=true ↔
    ∃ w y z, accepts px py pz x0 y0 z0 legal beats w y z=true ∧ s=triple w y z
  rw [Bool.and_eq_true]; constructor
  · rintro ⟨hs,h⟩; obtain ⟨w,y,z,rfl⟩ := of_decide_eq_true hs
    rw [sw,se,su] at h; exact ⟨w,y,z,h,rfl⟩
  · rintro ⟨w,y,z,h,rfl⟩
    refine ⟨by apply decide_eq_true; exact ⟨w,y,z,rfl⟩,?_⟩
    rw [sw,se,su]; exact h

include px py pz x0 y0 z0 in
theorem upper (P : X → Prop) (k : ℕ) (c : Circuit legal beats)
    (spec : ∀ x, P x ↔ ∃ y, (Code.code y).length≤(Code.code x).length^k ∧ legal x y=true ∧
      ∀ z, (Code.code z).length≤(Code.code x).length^k → beats x y z=false) :
    langOf P ∈ BudgetCoreExchange.Sigma2P Sym := by
  classical
  refine ⟨Sym,inferInstance,⟨.nil⟩,_,k,checker px py pz x0 y0 z0 legal beats c,?_⟩
  intro w
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,short,ok,all⟩ := (spec x).1 hx
    refine ⟨Code.code y,short,?_⟩
    intro u hu
    have ex := (Parse.decode_spec px _ x).2 rfl
    have ey := (Parse.decode_spec py _ y).2 rfl
    cases ez : Parse.decode pz u with
    | none => simp [accepts,readOr,ex,ey,ez,ok]
    | some z =>
      have hz := (Parse.decode_spec ..).1 ez
      have hb := all z (hz ▸ hu)
      simp [accepts,readOr,ex,ey,ez,ok,hb]
  · rintro ⟨v,hv,all⟩
    have atNil := all [] (Nat.zero_le _)
    change accepts px py pz x0 y0 z0 legal beats w v []=true at atNil
    cases ex : Parse.decode px w with
    | none => simp [accepts,ex] at atNil
    | some x =>
      cases ey : Parse.decode py v with
      | none => simp [accepts,ey] at atNil
      | some y =>
        have ew := (Parse.decode_spec ..).1 ex
        have ev := (Parse.decode_spec ..).1 ey
        refine ⟨x,(spec x).2 ⟨y,by simpa only [←ev,←ew] using hv,?_,?_⟩,ew⟩
        · unfold accepts at atNil
          simp only [Bool.and_eq_true] at atNil
          simpa [readOr,ex,ey] using atNil.1.2
        · intro z hz
          have h := all (Code.code z) (by simpa only [ew] using hz)
          have ez := (Parse.decode_spec pz _ z).2 rfl
          change accepts px py pz x0 y0 z0 legal beats w v (Code.code z)=true at h
          unfold accepts at h
          simp only [Bool.and_eq_true] at h
          simpa [readOr,ex,ey,ez] using h.2
end VHC.TypedCertificates


namespace VHC.BoundedPredicate
open CookPvsNP

/-- An explicitly clocked Boolean worker on a typed election word. -/
structure Worker (α : Type) [Code α] where
  K : Type
  [fin : Fintype K]
  [dec : DecidableEq K]
  input : K
  output : K
  distinct : output ≠ input
  prog : StackProg K Sym
  test : α → Bool
  clock : ℕ → ℕ
  mono : Monotone clock
  run : ∀ x : α, ∃ t n, prog.Exec (fun j => if j=input then Code.code x else []) t n ∧
    t output=[if test x then .one else .stop] ∧ n≤clock (Code.code x).length
attribute [instance] Worker.fin Worker.dec

structure Delimited (α : Type) [Code α] where
  stop : Sym
  data : α → List Sym
  code : ∀ x, Code.code x=data x++[stop]
  free : ∀ x, stop ∉ data x

def unary : Delimited ℕ := ⟨.stop,(List.replicate · .one),fun _ => rfl,by simp⟩
def ranking : Delimited (List ℕ) := ⟨.nil,(List.flatMap (fun n => Sym.cons::Code.code n)),
  fun _ => rfl,by simp [Code.code]⟩

variable {α β : Type} [Code α] [Code β]

theorem compile [CodeScan.HasReader α] (W : Worker α) (c d : ℕ)
    (h : ∀ n, W.clock n≤c*(n+1)^d) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x)=[if W.test x then .one else .stop]) ∧
      ∀ w, (¬∃ x : α, w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes W.input W.output W.distinct W.prog _ c d
  intro x
  obtain ⟨t,n,run,out,clock⟩ := W.run x
  exact ⟨t,n,run,out,clock.trans (h _)⟩

namespace All
inductive Outer where | stream | param | arg | tmp | bad
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,param,arg,tmp,bad}
  complete := by intro j; cases j <;> simp

variable (A : Delimited α) (B : Delimited β) (W : Worker (α × β))
abbrev K := Outer ⊕ W.K
private abbrev i : K W := .inl stream
private abbrev p : K W := .inl param
private abbrev a : K W := .inl arg
private abbrev t : K W := .inl tmp
private abbrev b : K W := .inl bad
private abbrev raw : K W := .inr W.input
private abbrev flag : K W := .inr W.output
private def bank (s par x : List Sym) (fail : Bool) : Outer → List Sym
  | .stream => s | .param => par | .arg => x | .tmp => []
  | .bad => if fail then [.stop] else []
private def st (s par x : List Sym) (fail : Bool) : K W → List Sym :=
  Sum.elim (bank s par x fail) (fun _ => [])
private def parts : List (GateOutput.Part (K W)) := [.field (a W),.field (p W)]
private def collect (h : K W → Option Sym) (j : K W) : StackAct Sym :=
  if j=flag W then .pop else if j=b W ∧ h (flag W)=some .stop ∧ h (b W)=none then .push .stop else .keep
private noncomputable def row : StackProg (K W) Sym :=
  .seq (popProg (i W)) <| .seq (CutField.cut (i W) (t W) (a W) A.stop) <|
  .seq (GateOutput.build (raw W) (t W) (parts W)) <|
  .seq (StackFrame.right (W.prog.seq (StackReset.reset W.output))) <|
  .seq (.act (collect W)) (transferProg (a W) (fun _ => false))

private def rowClock (N : ℕ) := 4*W.clock N+30*(N+1)

private theorem row_run (x : α) (y : β) (tail : List Sym) (fail : Bool) (N : ℕ)
    (fit : (Code.code (x,y)).length≤N) :
    ∃ n ≤ rowClock W N, (row A W).Exec
      (st W (.cons::(Code.code x++tail)) (Code.code y) [] fail)
      (st W tail (Code.code y) [] (fail || !(W.test (x,y)))) n := by
  let w := Code.code (x,y)
  let ctx := fun s k => st W s (Code.code y) k fail
  let src := ctx (.cons::(Code.code x++tail)) []
  have pop := (stack_basic_macros (i W) src).2.1
  have ep : Function.update src (i W) (src (i W)).tail=ctx (Code.code x++tail) [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ep] at pop
  have cut := CutField.cut_at (i W) (t W) (a W) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (ctx (Code.code x++tail) []) A.stop (A.data x) (A.free x) tail
    (by change Code.code x++tail=_; rw [A.code]; simp) rfl
  let mid := ctx tail (Code.code x)
  have ec : Function.update (Function.update (ctx (Code.code x++tail) []) (i W) tail)
      (a W) (A.data x++A.stop::ctx (Code.code x++tail) [] (a W))=mid := by
    funext j; rcases j with j|j
    · cases j <;> first | rfl | change A.data x ++ [A.stop] = Code.code x; exact (A.code x).symm
    · rfl
  rw [ec] at cut
  obtain ⟨k,hk,pack⟩ := GateOutput.build_exec (raw W) (t W) (by intro e; cases e) (parts W) mid rfl (by
    intro u hu; simp [parts] at hu; rcases hu with rfl|rfl <;> simp [GateOutput.safe,a,p,t,raw])
  have fieldEq : (parts W).flatMap (GateOutput.word mid)=w := by
    change Code.code x++(Code.code y++[])=_; simp [w,Code.code]
  rw [fieldEq,show mid (raw W)=[] by rfl,List.append_nil] at pack
  let ext := bank tail (Code.code y) (Code.code x) fail
  have eq : Function.update mid (raw W) w = Sum.elim ext (fun j => if j=W.input then w else []) := by
    funext z; rcases z with z|z
    · rfl
    · by_cases h : z=W.input
      · subst z; simp [raw]
      · have ne : Sum.inr z ≠ raw W := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; change []=(if z=_ then w else []); rw [if_neg h]
  rw [eq] at pack
  obtain ⟨dst,n,run,out,hn⟩ := W.run (x,y)
  obtain ⟨m,hm,reset⟩ := StackReset.exec_then_reset W.output run N (by
    intro j hj; change (if j=W.input then w else []).length≤N; split <;> simp [w,fit])
  rw [out] at reset
  have sub := StackFrame.right_exec ext reset
  let s := Sum.elim ext (StackReset.saved W.output [if W.test (x,y) then Sym.one else .stop])
  let post := st W tail (Code.code y) (Code.code x) (fail || !(W.test (x,y)))
  have act : (StackProg.act (collect W)).Exec s post 1 := by
    have eq : StackProg.applyAct (collect W) s=post := by
      funext j; rcases j with j|j
      · cases j <;> cases fail <;> cases h : W.test (x,y) <;> simp [s,post,st,ext,bank,collect,b,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,h]
      · by_cases h : j=W.output
        · subst j; simp [s,post,st,collect,flag,StackReset.saved,StackProg.applyAct,StackAct.apply]
        · have ne : (Sum.inr j : K W) ≠ flag W := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg ne,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved W.output _ j=[]; exact if_neg h
    rw [← eq]; exact .act _ _
  have clear := stack_transfer (a W) (fun _ : K W => false) post
  have last : transferStore (a W) (fun _ => false) post=st W tail (Code.code y) [] (fail || !(W.test (x,y))) := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [last] at clear
  refine ⟨_,?_,StackProg.Exec.seq pop (.seq cut (.seq pack (.seq sub (.seq act clear))))⟩
  rw [fieldEq] at hk
  change k≤6*w.length+4*2+1 at hk
  have len : (Code.code x).length=(A.data x).length+1 := by rw [A.code]; simp
  have sm : (Code.code x).length≤w.length := by change _ ≤ (Code.code x++Code.code y).length; simp
  have wn := hn.trans (W.mono fit)
  change w.length≤N at fit
  change 1+1+(6*(A.data x).length+8+1+(k+1+(m+1+(1+1+(3*(Code.code x).length+1)))))≤4*W.clock N+30*(N+1)
  omega

private def more (h : K W → Option Sym) := decide (h (i W)=some Sym.cons)
private noncomputable def loop : StackProg (K W) Sym := .loop (more W) (row A W)
private theorem scan (xs : List α) (y : β) (fail : Bool) (N : ℕ)
    (hw : ∀ x∈xs, (Code.code (x,y)).length≤N) :
    ∃ n ≤ (rowClock W N+2)*xs.length+1, (loop A W).Exec
      (st W (Code.code xs) (Code.code y) [] fail)
      (st W [.nil] (Code.code y) [] (fail || !(xs.all (fun x => W.test (x,y))))) n := by
  induction xs generalizing fail with
  | nil => exact ⟨1,by simp,by simpa [loop,Code.code] using (StackProg.Exec.loopFalse (test := more W)
      (p := row A W) (s := st W [.nil] (Code.code y) [] fail) (by rfl))⟩
  | cons x xs ih =>
    have shape : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,r⟩ := row_run A W x y (Code.code xs) fail N (hw x (by simp))
    obtain ⟨m,hm,rest⟩ := ih (fail || !(W.test (x,y))) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have l := StackProg.Exec.loopTrue (test := more W) (by rfl) r rest
    exact ⟨1+k+1+m,by simp only [List.length_cons,Nat.mul_succ] <;> omega,by simpa [loop,shape,Bool.or_assoc] using l⟩

private def finish (h : K W → Option Sym) (j : K W) : StackAct Sym :=
  if j=b W ∧ h (b W)=none then .push .one else .keep
private noncomputable def machine : StackProg (K W) Sym := .seq (CutField.cut (i W) (t W) (p W) B.stop)
  (.seq (loop A W) (.act (finish W)))

def clock (N : ℕ) := (rowClock W N+2)*N+8*(N+1)+8

noncomputable def worker : Worker (β × List α) where
  K := K W
  input := i W
  output := b W
  distinct := by intro e; cases e
  prog := machine A B W
  test := fun ⟨y,xs⟩ => xs.all (fun x => W.test (x,y))
  clock := clock W
  mono := by intro n m h; unfold clock rowClock; gcongr; exact W.mono h
  run := by
    rintro ⟨y,xs⟩
    let w := Code.code (y,xs)
    let N := w.length
    let ini := st W w [] [] false
    have cut := CutField.cut_at (i W) (t W) (p W) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e) ini B.stop (B.data y) (B.free y)
      (Code.code xs) (by change Code.code y++Code.code xs=_; rw [B.code]; simp) rfl
    let base := st W (Code.code xs) (Code.code y) [] false
    have eq : Function.update (Function.update ini (i W) (Code.code xs)) (p W)
        (B.data y++B.stop::ini (p W))=base := by
      funext j; rcases j with j|j
      · cases j <;> first | rfl | change B.data y ++ [B.stop] = Code.code y; exact (B.code y).symm
      · rfl
    rw [eq] at cut
    have ei : ini=fun j => if j=i W then w else [] := by
      funext j; rcases j with j|j; · cases j <;> rfl
      rfl
    rw [ei] at cut
    have lens (ls : List α) : ls.length≤(Code.code ls).length ∧ ∀ x∈ls, (Code.code x).length≤(Code.code ls).length := by
      induction ls with
      | nil => simp
      | cons x ls ih =>
        have shape : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
        rw [shape]; simp only [List.length_cons,List.length_append,List.mem_cons]
        constructor
        · omega
        · intro z hz; rcases hz with rfl|hz
          · omega
          · have := ih.2 _ hz <;> omega
    have size : N=(Code.code y).length+(Code.code xs).length := List.length_append
    obtain ⟨n,hn,r⟩ := scan A W xs y false N (by
      intro x hx; have := (lens xs).2 x hx; change (Code.code x++Code.code y).length≤N; simp only [List.length_append] <;> omega)
    simp only [Bool.false_or] at r
    let ok := xs.all (fun x => W.test (x,y))
    let fin := st W [.nil] (Code.code y) [] (!ok)
    have f := StackProg.Exec.act (finish W) fin
    refine ⟨_,_,StackProg.Exec.seq cut (.seq r f),?_,?_⟩
    · change (if b W=b W ∧ (fin (b W)).head?=none then StackAct.push Sym.one else .keep).apply (fin (b W))=[if ok then .one else .stop]
      cases e : ok <;> simp [fin,st,bank,b,e,StackAct.apply]
    · have hy := congrArg List.length (B.code y); simp only [List.length_append,List.length_singleton] at hy
      have lt := (lens xs).1
      have ub := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show xs.length≤N by omega)) 1)
      change 6*(B.data y).length+8+1+(n+1+1)≤(rowClock W N+2)*N+8*(N+1)+8 <;> omega

end All
end VHC.BoundedPredicate


namespace VHC.OccurrenceCount
open CookPvsNP
abbrev K := MemberScan.Key Unit
abbrev i : K := .inl .input
private abbrev q : K := .inl .key
private abbrev t : K := .inl .scratch
private abbrev o : K := .inl .output
private abbrev acc : K := .inr ()
private def marks : ℕ → List Sym
  | 0 => [] | 1 => [.one] | _+2 => [.stop,.one]

private def act (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o then .pop else if j=acc ∧ h o=some .one then
    match h acc with | none => .push .one | some .one => .push .stop | _ => .keep
  else .keep

private def st (s key flags : List Sym) (n : ℕ) : K → List Sym :=
  MemberScan.state (fun _ => marks n) s key [] flags

private def live (h : K → Option Sym) := (h o).isSome
private def countFlags : StackProg K Sym := .loop live (.act act)

private theorem run_flags (s key flags : List Sym) (n : ℕ) :
    countFlags.Exec (st s key flags n) (st s key [] (n+flags.count .one)) (3*flags.length+1) := by
  induction flags generalizing n with
  | nil => simpa [countFlags] using (StackProg.Exec.loopFalse (test := live) (p := .act act)
      (s := st s key [] n) (by rfl))
  | cons x xs ih =>
    let m := if x=Sym.one then n+1 else n
    have step : (StackProg.act act).Exec (st s key (x::xs) n) (st s key xs m) 1 := by
      convert StackProg.Exec.act _ _ using 1
      funext j; rcases j with j|j
      · cases j <;> rfl
      · cases n with
        | zero => cases x <;> rfl
        | succ n => cases n <;> cases x <;> rfl
    have l := StackProg.Exec.loopTrue (test := live) (by rfl) step (ih m)
    cases x <;> simpa [countFlags,List.count_cons,m,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using l

def accepts (single : Bool) (n : ℕ) : Bool := if single then decide (n=1) else decide (0<n)
private def answer (single : Bool) (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o then .push (if (if single then decide (h acc=some .one) else (h acc).isSome) then .one else .stop) else .keep

def machine (single : Bool) : StackProg K Sym := .seq (CutField.cut i t q .stop)
  (.seq MemberScan.loop (.seq countFlags (.act (answer single))))

theorem machine_run (single : Bool) (n : ℕ) (xs : List ℕ) :
    let w := Code.code (n,xs)
    ∃ dst k, (machine single).Exec (fun j => if j=i then w else []) dst k ∧
      dst o=[if accepts single (xs.count n) then .one else .stop] ∧ k≤75*(w.length+1)^2 := by
  intro w
  let M := w.length+1
  let ds := List.replicate n Sym.one
  let ini := st w [] [] 0
  have cut := CutField.cut_at i t q (by decide) (by decide) (by decide) ini .stop ds
    (by simp [ds]) (Code.code xs) (by change (ds++[Sym.stop])++Code.code xs=_; simp) rfl
  have e : Function.update (Function.update ini i (Code.code xs)) q (ds++ .stop :: ini q) =
      st (Code.code xs) (Code.code n) [] 0 := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [e] at cut
  have ei : ini=fun j => if j=i then w else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ei] at cut
  obtain ⟨k,hk,tests⟩ := MemberScan.vertexTests (fun _ : Unit => marks 0) xs n [] []
  simp only [List.append_nil] at tests
  let flags := (xs.map (MemberScan.bit n)).reverse
  have hits (ls : List ℕ) : (ls.map (MemberScan.bit n)).count .one = ls.count n := by
    induction ls with
    | nil => rfl
    | cons a as ih => by_cases h : a=n <;> simp [MemberScan.bit,List.count_cons,ih,h,Ne.symm,eq_comm] at *
  have hit : flags.count .one=xs.count n := by simpa [flags] using hits xs
  have count := run_flags [.nil] (Code.code n) flags 0
  rw [hit,Nat.zero_add] at count
  let dst := st [.nil] (Code.code n) [] (xs.count n)
  have last := StackProg.Exec.act (answer single) dst
  refine ⟨_,_,StackProg.Exec.seq cut (.seq tests (.seq count last)),?_,?_⟩
  · change StackProg.applyAct (answer single) dst o = [if accepts single (xs.count n) then Sym.one else Sym.stop]
    dsimp only [dst]
    generalize he : xs.count n = z
    cases z with
    | zero => cases single <;> simp [st,MemberScan.state,marks,answer,o,acc,StackProg.applyAct,StackAct.apply,accepts]
    | succ z => cases z <;> cases single <;> simp [st,MemberScan.state,marks,answer,o,acc,StackProg.applyAct,StackAct.apply,accepts]
  · have lens (ls : List ℕ) : ls.length+ls.sum≤(Code.code ls).length := by
      induction ls with
      | nil => simp
      | cons a as ih =>
        have eq : Code.code (a::as)=Sym.cons::(Code.code a++Code.code as) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.length_cons,List.length_append,List.sum_cons]
        have : (Code.code a).length=a+1 := by simp [Code.code]
        omega
    have size : M=n+1+(Code.code xs).length+1 := by change (Code.code n++Code.code xs).length+1=_; simp [Code.code,Nat.add_assoc] <;> omega
    have sm := lens xs
    have hb := Nat.mul_le_mul (show 9*n+28≤37*M by omega) (show xs.length≤M by omega)
    rw [Nat.mul_assoc,← pow_two] at hb
    have mono : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    change 6*ds.length+8+1+(k+1+(3*flags.length+1+1+1))≤75*M^2
    simp only [ds,List.length_replicate,flags,List.length_reverse,List.length_map] <;> omega

end VHC.OccurrenceCount


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
variable {X : Type} [DecidableEq X]
private abbrev i : Key X := .inl .input
private abbrev q : Key X := .inl .key
private abbrev z : Key X := .inl .scratch
private abbrev o : Key X := .inl .output

def record (dst : X) : StackProg (Key X) Sym :=
  .act fun h j => if j = .inr dst then
    .push (if h o = some .one then .one else .stop) else .keep

def probe (vertices query dst : X) : StackProg (Key X) Sym :=
  .seq (copyProg (.inr vertices) i z) <| .seq (copyProg (.inr query) q z) <|
  .seq membership <| .seq (record dst) <| .seq (clearProg i) <| .seq (clearProg q) (clearProg o)

theorem probe_exec (vertices query dst : X) (base : X → List Sym)
    (xs : List ℕ) (n : ℕ) (hv : base vertices = Code.code xs) (hq : base query = Code.code n) :
    let bit := if n ∈ xs then Sym.one else Sym.stop
    ∃ k ≤ (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32,
      (probe vertices query dst).Exec (state base [] [] [] [])
        (state (Function.update base dst (bit :: base dst)) [] [] [] []) k := by
  let s := state base [] [] [] []
  have a := stack_copy (.inr vertices) i z (by simp [i]) (by simp [z]) (by simp [i,z]) s (by rfl)
  have e₁ : Function.update s i (s (.inr vertices) ++ s i) = state base (Code.code xs) [] [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s,state,i,Function.update,hv]
    · rfl
  rw [e₁] at a
  let s' := state base (Code.code xs) [] [] []
  have b := stack_copy (.inr query) q z (by simp [q]) (by simp [z]) (by simp [q,z]) s' (by rfl)
  have e₂ : Function.update s' q (s' (.inr query) ++ s' q) = state base (Code.code xs) (digits n []) [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s',state,q,Function.update,hq] <;> rfl
    · rfl
  rw [e₂] at b
  obtain ⟨t,k,hk,hm,ht,hit⟩ := membership_bounded base xs n []
  simp only [List.append_nil] at hm
  let base' := Function.update base dst ((if n ∈ xs then Sym.one else .stop)::base dst)
  let mid := state base [.nil] (digits n []) [] t
  have recd : (record dst).Exec mid (state base' [.nil] (digits n []) [] t) 1 := by
    unfold record
    convert StackProg.Exec.act _ mid using 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases e : j = dst <;> simp_all [mid,base',state,o,StackProg.applyAct,StackAct.apply,Function.update]
  have ci := (stack_basic_macros i (state base' [.nil] (digits n []) [] t)).2.2
  have cq := (stack_basic_macros q (state base' [] (digits n []) [] t)).2.2
  have co := (stack_basic_macros o (state base' [] [] [] t)).2.2
  have ei : Function.update (state base' [.nil] (digits n []) [] t) i [] = state base' [] (digits n []) [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eq : Function.update (state base' [] (digits n []) [] t) q [] = state base' [] [] [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eo : Function.update (state base' [] [] [] t) o [] = state base' [] [] [] [] := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  rw [ei] at ci
  rw [eq] at cq
  rw [eo] at co
  have run := StackProg.Exec.seq a (.seq b (.seq hm (.seq recd (.seq ci (.seq cq co)))))
  refine ⟨_,?_,run⟩
  change 6*(base vertices).length+3+1+(6*(base query).length+3+1+(k+1+(1+1+(3*1+1+1+(3*(digits n []).length+1+1+(3*t.length+1)))))) ≤ _
  rw [hv,hq,show Code.code n = digits n [] from rfl]
  simp only [digits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.add_mul] at *
  omega

end VHC.MemberScan


namespace VHC.MemberScan
open CookPvsNP
variable {X : Type} [DecidableEq X]

private def flag (b : Bool) : Sym := if b then .one else .stop

-- The constant side of the short circuit replaces the second bit.
private def overwrite (s : X) (b : Bool) : StackProg (Key X) Sym :=
  .seq (popProg (.inr s)) (.seq (popProg (.inr s)) (pushProg (.inr s) (flag b)))

def combine (s : X) (b : Bool) : StackProg (Key X) Sym :=
  .branch (fun h => decide (h (.inr s) = some (flag b))) (overwrite s b) (popProg (.inr s))

private def idle (base : X → List Sym) := state base [] [] [] []

private theorem pop_flag (dst : X) (base : X → List Sym) (s : List Sym) (a : Sym) :
    (popProg (Sum.inr dst : Key X)).Exec (idle (Function.update base dst (a::s)))
      (idle (Function.update base dst s)) 1 := by
  have h := (stack_basic_macros (Sum.inr dst : Key X) (idle (Function.update base dst (a::s)))).2.1
  convert h using 1
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases e : j = dst <;> simp_all [idle,state,Function.update]

private theorem push_flag (dst : X) (base : X → List Sym) (s : List Sym) (a : Sym) :
    (pushProg (Sum.inr dst : Key X) a).Exec (idle (Function.update base dst s))
      (idle (Function.update base dst (a::s))) 1 := by
  have h := (stack_basic_macros (Sum.inr dst : Key X) (idle (Function.update base dst s))).1 a
  convert h using 1
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases e : j = dst <;> simp_all [idle,state,Function.update]

theorem combine_exec (dst : X) (b a c : Bool) (base : X → List Sym) (s : List Sym) :
    ∃ k ≤ 6, (combine dst b).Exec
      (idle (Function.update base dst (flag a :: flag c :: s)))
      (idle (Function.update base dst (flag (if a = b then b else c) :: s))) k := by
  have h := pop_flag dst base (flag c :: s) (flag a)
  by_cases e : a = b
  · subst a
    simp only [if_pos rfl]
    exact ⟨6,by decide,StackProg.Exec.branchTrue (by simp [idle,state]) (.seq h
      (.seq (pop_flag dst base s (flag c)) (push_flag dst base s (flag b))))⟩
  · have diff : flag a ≠ flag b := by cases a <;> cases b <;> simp_all [flag]
    simp only [if_neg e]
    exact ⟨2,by decide,StackProg.Exec.branchFalse (by simp [idle,state,diff]) h⟩



/-- A predicate pushes its answer onto one register, restores its work
registers, and preserves every other field. The bound is independent of the
previous answers on the destination stack. -/
def Pushes (P : StackProg (Key X) Sym) (base : X → List Sym) (dst : X) (value : Bool) (time : ℕ) :=
  ∀ s : List Sym, ∃ k ≤ time, P.Exec (idle (Function.update base dst s))
    (idle (Function.update base dst (flag value :: s))) k

def probeCost (xs : List ℕ) (n : ℕ) :=
  (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32

theorem probe_pushes (vertices query dst : X) (base : X → List Sym)
    (vs : List ℕ) (n : ℕ) (hv : base vertices = Code.code vs) (hq : base query = Code.code n)
    (hvd : vertices ≠ dst) (hqd : query ≠ dst) :
    Pushes (probe vertices query dst) base dst (decide (n ∈ vs)) (probeCost vs n) := by
  intro s
  obtain ⟨k,hk,he⟩ := probe_exec vertices query dst (Function.update base dst s) vs n
    (by simp [hvd,hv]) (by simp [hqd,hq])
  exact ⟨k,hk,by simpa [idle,flag,Function.update_idem] using he⟩

def join (dst : X) (b : Bool) (P Q : StackProg (Key X) Sym) : StackProg (Key X) Sym :=
  .seq P (.seq Q (combine dst b))

theorem join_pushes {P Q : StackProg (Key X) Sym} {base : X → List Sym} {dst : X}
    {x y : Bool} {t u : ℕ} (b : Bool) (hp : Pushes P base dst x t) (hq : Pushes Q base dst y u) :
    Pushes (join dst b P Q) base dst (if y = b then b else x) (t+u+8) := by
  intro s
  obtain ⟨i,hi,pe⟩ := hp s
  obtain ⟨j,hj,qe⟩ := hq (flag x :: s)
  obtain ⟨k,hk,ce⟩ := combine_exec dst b y x base s
  exact ⟨_,by omega,StackProg.Exec.seq pe (.seq qe ce)⟩

def allowed (v u a b dst : X) : StackProg (Key X) Sym :=
  let member := fun z => join dst true (probe v z dst) (probe u z dst)
  join dst false (member a) (member b)

theorem allowed_pushes (v u a b dst : X) (base : X → List Sym) (V U : List ℕ) (A B : ℕ)
    (hv : base v = Code.code V) (hu : base u = Code.code U)
    (ha : base a = Code.code A) (hb : base b = Code.code B)
    (vd : v ≠ dst) (ud : u ≠ dst) (ad : a ≠ dst) (bd : b ≠ dst) :
    Pushes (allowed v u a b dst) base dst (decide (A ∈ V ++ U ∧ B ∈ V ++ U))
      ((probeCost V A + probeCost U A + 8) + (probeCost V B + probeCost U B + 8) + 8) := by
  have first := join_pushes true (probe_pushes v a dst base V A hv ha vd ad)
    (probe_pushes u a dst base U A hu ha ud ad)
  have second := join_pushes true (probe_pushes v b dst base V B hv hb vd bd)
    (probe_pushes u b dst base U B hu hb ud bd)
  have both := join_pushes false first second
  have truth : decide (A ∈ V ++ U ∧ B ∈ V ++ U) =
      (if (if decide (B ∈ U) = true then true else decide (B ∈ V)) = false then false
       else if decide (A ∈ U) = true then true else decide (A ∈ V)) := by
    by_cases h₁ : A ∈ V <;> by_cases h₂ : A ∈ U <;>
      by_cases h₃ : B ∈ V <;> by_cases h₄ : B ∈ U <;> simp [h₁,h₂,h₃,h₄]

  rw [truth]
  exact both

end VHC.MemberScan


namespace VHC.Filter
open CookPvsNP
inductive Cell where
  | vertices | pool | stream | scratch | fst | snd | test | accum
  deriving DecidableEq
open Cell
private abbrev S := Cell → List Sym

def store (v u w a b ans r : List Sym) : S
  | .vertices => v | .pool => u | .stream => w | .scratch => []
  | .fst => a | .snd => b | .test => ans | .accum => r

private def readPair : StackProg Cell Sym :=
  .seq (popProg stream) (.seq (CutField.cut stream scratch fst .stop) (CutField.cut stream scratch snd .stop))

private theorem read_exec (v u s r : List Sym) (a b : ℕ) :
    let ca := Code.code a
    let cb := Code.code b
    readPair.Exec (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r)
      (store v u s ca cb [] r) (6*a+6*b+19) := by
  let ca := Code.code a
  let cb := Code.code b
  let t := store v u (ca ++ (cb ++ s)) [] [] [] r
  let t' := store v u (cb ++ s) ca [] [] r
  have pop := (stack_basic_macros stream (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r)).2.1
  have ep : Function.update (store v u (.cons :: ca ++ (cb ++ s)) [] [] [] r) stream
      (ca ++ (cb ++ s)) = t := by funext j; cases j <;> rfl
  change (popProg stream).Exec _ (Function.update _ stream (ca ++ (cb ++ s))) 1 at pop
  rw [ep] at pop
  have readA := CutField.cut_at stream scratch fst (by decide) (by decide) (by decide) t .stop
    (List.replicate a .one) (by simp) (cb ++ s) (by simp [t,store,ca,Code.code,List.append_assoc]) (by rfl)
  have readB := CutField.cut_at stream scratch snd (by decide) (by decide) (by decide) t' .stop
    (List.replicate b .one) (by simp) s (by simp [t',store,cb,Code.code,List.append_assoc]) (by rfl)
  have ea : Function.update (Function.update t stream (cb ++ s)) fst
      (List.replicate a .one ++ .stop :: t fst) = t' := by funext j; cases j <;> rfl
  have eb : Function.update (Function.update t' stream s) snd
      (List.replicate b .one ++ .stop :: t' snd) = store v u s ca cb [] r := by
    funext j; cases j <;> rfl
  rw [ea] at readA
  rw [eb] at readB
  simp only [List.length_replicate] at readA readB
  have run := StackProg.Exec.seq pop (.seq readA readB)
  rw [show 6*a+6*b+19 = 1+1+(6*a+8+1+(6*b+8)) by omega]
  exact run

private def drain (c : Cell) (keep : Bool) : StackProg Cell Sym :=
  transferProg c (fun j => keep && decide (j = accum))

private def finish (keep : Bool) : StackProg Cell Sym :=
  .seq (.act (fun _ j => if keep && decide (j = accum) then .push .cons else .keep))
    (.seq (drain fst keep) (drain snd keep))

private theorem finish_exec (v u s a b r : List Sym) (keep : Bool) :
    (finish keep).Exec (store v u s a b [] r)
      (store v u s [] [] [] (if keep then (.cons :: a ++ b).reverse ++ r else r))
      (3*a.length+3*b.length+5) := by
  let t := store v u s a b [] (if keep then Sym.cons :: r else r)
  let t' := store v u s [] b [] (if keep then a.reverse ++ .cons :: r else r)
  have mark : (StackProg.act fun (_ : Cell → Option Sym) j =>
      if keep && decide (j = accum) then .push .cons else .keep).Exec (store v u s a b [] r) t 1 := by
    convert StackProg.Exec.act _ (store v u s a b [] r) using 1
    funext j; cases j <;> cases keep <;> rfl
  have da := stack_transfer fst (fun j => keep && decide (j = accum)) t
  have db := stack_transfer snd (fun j => keep && decide (j = accum)) t'
  have ea : transferStore fst (fun j => keep && decide (j = accum)) t = t' := by
    funext j; cases j <;> cases keep <;> rfl
  have eb : transferStore snd (fun j => keep && decide (j = accum)) t' =
      store v u s [] [] [] (if keep then (.cons :: a ++ b).reverse ++ r else r) := by
    funext j; cases j <;> cases keep <;> first | rfl | simp [t',store,transferStore,List.append_assoc]
  rw [ea] at da
  rw [eb] at db
  have run := StackProg.Exec.seq mark (.seq da db)
  change (finish keep).Exec _ _ (3*a.length+3*b.length+5)
  rw [show 3*a.length+3*b.length+5 = 1+1+(3*a.length+1+1+(3*b.length+1)) by omega]
  exact run



private def full (s : S) : MemberScan.Key Cell → List Sym :=
  Sum.elim (fun _ => []) s

private theorem lift_exec {p : StackProg Cell Sym} {s t : S} {n}
    (h : p.Exec s t n) : (StackFrame.right p).Exec (full s) (full t) n :=
  StackFrame.right_exec _ h

private def decidePair := MemberScan.allowed vertices pool fst snd test

private def step : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right readPair) <| .seq decidePair <|
  .branch (fun h => decide (h (.inr test) = some .one))
    (StackFrame.right (.seq (popProg test) (finish true)))
    (StackFrame.right (.seq (popProg test) (finish false)))

def selected (V U : List ℕ) (e : ℕ × ℕ) :=
  decide (e.1 ∈ V ++ U ∧ e.2 ∈ V ++ U)

private def cost (V U : List ℕ) (e : ℕ × ℕ) :=
  MemberScan.probeCost V e.1 + MemberScan.probeCost U e.1 +
    MemberScan.probeCost V e.2 + MemberScan.probeCost U e.2 + 9*(e.1+e.2)+64

private theorem step_exec (V U : List ℕ) (a b : ℕ) (s r : List Sym) :
    let v := Code.code V
    let u := Code.code U
    let w := Sym.cons :: Code.code (a,b)
    ∃ k ≤ cost V U (a,b), step.Exec
      (full (store v u (w ++ s) [] [] [] r))
      (full (store v u s [] [] [] (if selected V U (a,b) then w.reverse ++ r else r))) k := by
  let v := Code.code V
  let u := Code.code U
  let ca := Code.code a
  let cb := Code.code b
  let base := store v u s ca cb [] r
  let ok := selected V U (a,b)
  let marked := Function.update base test [if ok then Sym.one else .stop]
  have start := lift_exec (read_exec v u s r a b)
  have hpred := MemberScan.allowed_pushes vertices pool fst snd test base V U a b
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) []
  obtain ⟨k,hk,hpred⟩ := hpred
  have h : decidePair.Exec (full base) (full marked) k := by
    unfold decidePair
    convert hpred using 1 <;> funext j <;> rcases j with j | j
    all_goals cases j <;> rfl
  have pop := (stack_basic_macros test marked).2.1
  have ep : Function.update marked test (marked test).tail = base := by funext j; cases j <;> rfl
  rw [ep] at pop
  have tailRun := lift_exec (StackProg.Exec.seq pop (finish_exec v u s ca cb r ok))
  have branchRun : (StackProg.branch (fun h : MemberScan.Key Cell → Option Sym => decide (h (.inr test) = some .one))
      (StackFrame.right (.seq (popProg test) (finish true)))
      (StackFrame.right (.seq (popProg test) (finish false)))).Exec (full marked)
        (full (store v u s [] [] [] (if ok then (.cons :: ca ++ cb).reverse ++ r else r)))
        (1+(1+1+(3*ca.length+3*cb.length+5))) := by
    cases e : ok
    · apply StackProg.Exec.branchFalse (by simp [full,marked,e])
      simpa [e] using tailRun
    · apply StackProg.Exec.branchTrue (by simp [full,marked,e])
      simpa [e] using tailRun
  have run := StackProg.Exec.seq start (.seq h branchRun)
  have caL : ca.length = a+1 := by simp [ca,Code.code]
  have cbL : cb.length = b+1 := by simp [cb,Code.code]
  refine ⟨6*a+6*b+19+1+(k+1+(1+(1+1+(3*ca.length+3*cb.length+5)))),?_,?_⟩
  · change 6*a+6*b+19+1+(k+1+(1+(1+1+(3*ca.length+3*cb.length+5)))) ≤ _
    simp only [cost]
    omega
  · simpa only [step,ca,cb,show Code.code (a,b) = Code.code a ++ Code.code b from rfl,
      List.cons_append,List.append_assoc] using run


def scan : StackProg (MemberScan.Key Cell) Sym :=
  .loop (fun h => decide (h (.inr stream) = some .cons)) step

def payload (es : List (ℕ × ℕ)) := es.flatMap (fun e => Sym.cons :: Code.code e)

def scanCost (V U : List ℕ) (es : List (ℕ × ℕ)) :=
  (es.map (fun e => cost V U e + 2)).sum + 1

/-- Stable filtering of an edge stream. The output bank stores the retained
payload in reverse order, ready for one final transfer. -/
theorem scan_exec (V U : List ℕ) (es : List (ℕ × ℕ)) (s r : List Sym) :
    ∃ k ≤ scanCost V U es, scan.Exec
      (full (store (Code.code V) (Code.code U) (Code.code es ++ s) [] [] [] r))
      (full (store (Code.code V) (Code.code U) (.nil::s) [] [] []
        ((payload (es.filter (selected V U))).reverse ++ r))) k := by
  induction es generalizing r with
  | nil => exact ⟨1,by simp [scanCost],StackProg.Exec.loopFalse (by rfl)⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    let w := Sym.cons :: Code.code (a,b)
    let acc := if selected V U (a,b) then w.reverse ++ r else r
    obtain ⟨i,hi,body⟩ := step_exec V U a b (Code.code es ++ s) r
    obtain ⟨j,hj,rest⟩ := ih acc
    have run := StackProg.Exec.loopTrue (test := fun h : MemberScan.Key Cell → Option Sym =>
        decide (h (.inr stream) = some .cons)) (by rfl) body rest
    have word : Code.code ((a,b)::es) ++ s = w ++ (Code.code es ++ s) := by
      change (payload ((a,b)::es) ++ [.nil]) ++ s = _ ++ ((payload es ++ [.nil]) ++ s)
      simp [payload,w,List.append_assoc]
    refine ⟨1+i+1+j,?_,?_⟩
    · change 1+i+1+j ≤ _
      simp only [scanCost,List.map_cons,List.sum_cons] at *
      omega
    · rw [word]
      cases h : selected V U (a,b) <;>
        simpa [scan,acc,h,payload,w,List.filter_cons,List.append_assoc] using run

private def size {α : Type} [Code α] (x : α) := (Code.code x).length
@[simp] private theorem num_size (x : ℕ) : size x = x + 1 := by
  change (List.replicate x Sym.one ++ [Sym.stop]).length = _; simp
@[simp] private theorem pair_size {α β : Type} [Code α] [Code β] (a : α) (b : β) :
    size (a,b) = size a + size b := List.length_append
@[simp] private theorem nil_size {α : Type} [Code α] : size ([] : List α) = 1 := rfl
@[simp] private theorem cons_size {α : Type} [Code α] (x : α) (xs : List α) :
    size (x::xs) = size x + size xs + 1 := by
  change (((x::xs).flatMap (fun a => Sym.cons :: Code.code a)) ++ [Sym.nil]).length =
    (Code.code x).length + ((xs.flatMap (fun a => Sym.cons :: Code.code a)) ++ [Sym.nil]).length + 1
  simp


private theorem probe_bound (xs : List ℕ) (n : ℕ) :
    MemberScan.probeCost xs n ≤ 100*(n+1)*(size xs+1) := by
  have h : xs.length ≤ size xs ∧ xs.sum ≤ size xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp <;> omega
  have mul := Nat.mul_le_mul_left (9*n+40) h.1
  change (9*n+40)*xs.length+3*xs.sum+6*size xs+9*n+32 ≤ _
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem scanCost_bound (V U : List ℕ) (es : List (ℕ × ℕ)) :
    scanCost V U es ≤ 400*(size V + size U + 1)*size es := by
  induction es with
  | nil => simp [scanCost,Nat.mul_add]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have h₁ := probe_bound V a
    have h₂ := probe_bound U a
    have h₃ := probe_bound V b
    have h₄ := probe_bound U b
    have hstep : scanCost V U ((a,b)::es) = cost V U (a,b)+2+scanCost V U es := by
      simp [scanCost,Nat.add_assoc]
    rw [hstep]
    simp only [cons_size,pair_size,num_size,cost]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    simp only [Nat.mul_comm a (size V),Nat.mul_comm a (size U),
      Nat.mul_comm b (size V),Nat.mul_comm b (size U)] at *
    omega


instance : Fintype Cell where
  elems := {vertices,pool,stream,scratch,fst,snd,test,accum}
  complete := by intro j; cases j <;> simp

private def front (xs : List ℕ) := xs.flatMap (fun x => Sym.cons :: Code.code x)

private def load (dst : Cell) := CutField.cut stream scratch dst .nil

private theorem load_exec (dst : Cell) (hv : stream ≠ dst) (hs : scratch ≠ dst) (xs : List ℕ)
    (s : List Sym) (st : S) (hin : st stream = Code.code xs ++ s) (hempty : st scratch = []) :
    (load dst).Exec st (Function.update (Function.update st stream s) dst (Code.code xs ++ st dst))
      (6*(front xs).length+8) := by
  have hd : Sym.nil ∉ front xs := by
    have hn (x : ℕ) : Sym.nil ∉ Code.code x := by change Sym.nil ∉ List.replicate x .one ++ [.stop]; simp
    simp [front,hn]
  have hx : Code.code xs = front xs ++ [.nil] := rfl
  have run := CutField.cut_at stream scratch dst (by decide) hv hs st .nil (front xs) hd s
    (by simpa [hx,List.append_assoc] using hin) hempty
  simpa [load,hx,List.append_assoc] using run

private def emit : StackProg Cell Sym :=
  .seq (pushProg scratch .nil) (transferProg accum (fun j => decide (j = scratch)))

def streamFilter : StackProg (MemberScan.Key Cell) Sym :=
  .seq (StackFrame.right (load vertices)) <| .seq (StackFrame.right (load pool)) <|
    .seq scan (StackFrame.right emit)

theorem payload_bound (es : List (ℕ × ℕ)) (g : ℕ × ℕ → Bool) :
    (payload (es.filter g)).length ≤ size es := by
  induction es with
  | nil => simp [payload]
  | cons e es ih =>
    rw [cons_size]
    have he : (Code.code e).length = size e := rfl
    cases h : g e <;> simp [payload,List.filter_cons,h] at ih ⊢ <;> omega

theorem filter_run (V U : List ℕ) (es : List (ℕ × ℕ)) (tailWord : List Sym) :
    ∃ t n, streamFilter.Exec (fun j => if j = .inr stream then
      Code.code V ++ (Code.code U ++ (Code.code es ++ tailWord)) else []) t n ∧
      t (.inr scratch) = Code.code (es.filter (selected V U)) ∧
      n ≤ 450*((Code.code (V,U,es)).length+1)^2 := by
    let v := Code.code V
    let u := Code.code U
    let w := Code.code es ++ tailWord
    let z := payload (es.filter (selected V U))
    let s₀ := store [] [] (v ++ (u ++ w)) [] [] [] []
    let s₁ := store v [] (u ++ w) [] [] [] []
    let s₂ := store v u w [] [] [] []
    let s₃ := store v u (.nil :: tailWord) [] [] [] z.reverse
    have l₁ := load_exec vertices (by decide) (by decide) V (u ++ w) s₀ rfl rfl
    have l₂ := load_exec pool (by decide) (by decide) U w s₁ rfl rfl
    have eq₁ : Function.update (Function.update s₀ stream (u ++ w)) vertices
        (Code.code V ++ s₀ vertices) = s₁ := by funext j; cases j <;> first | rfl | exact List.append_nil _
    have eq₂ : Function.update (Function.update s₁ stream w) pool (Code.code U ++ s₁ pool) = s₂ := by
      funext j; cases j <;> first | rfl | exact List.append_nil _
    rw [eq₁] at l₁
    rw [eq₂] at l₂
    obtain ⟨n,hbound,hr⟩ := scan_exec V U es tailWord []
    simp only [List.append_nil] at hr
    have p := (stack_basic_macros scratch s₃).1 Sym.nil
    let s₄ := Function.update s₃ scratch [.nil]
    have tr := stack_transfer accum (fun j => decide (j = scratch)) s₄
    have run := StackProg.Exec.seq (lift_exec l₁) (.seq (lift_exec l₂) (.seq hr (lift_exec (.seq p tr))))
    have init : (fun j : MemberScan.Key Cell => if j = .inr stream then Code.code V ++ (Code.code U ++ (Code.code es ++ tailWord)) else []) = full s₀ := by
      funext j; rcases j with j | j; · cases j <;> rfl
      cases j <;> rfl
    rw [init]
    refine ⟨_,_,run,?_,?_⟩
    · change (transferStore accum (fun j => decide (j = scratch)) s₄) scratch = _
      simp [s₄,s₃,store,transferStore,z,show Code.code (es.filter (selected V U)) =
        payload (es.filter (selected V U)) ++ [.nil] from rfl]
    · have he := scanCost_bound V U es
      have hz := payload_bound es (selected V U)
      have la : (front V).length+1 = size V := by change _ = (front V ++ [Sym.nil]).length; simp
      have lb : (front U).length+1 = size U := by change _ = (front U ++ [Sym.nil]).length; simp
      have lr : (s₄ accum).length = z.length := by simp [s₄,s₃,store]
      rw [lr]
      change _ ≤ 450*(size (V,U,es)+1)^2
      simp only [pair_size,pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
      change z.length ≤ size es at hz
      omega

theorem filter_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ (V U : List ℕ) (es : List (ℕ × ℕ)), f (Code.code (V,U,es)) =
        Code.code (es.filter (selected V U))) ∧
      ∀ w, (¬ ∃ x : List ℕ × List ℕ × List (ℕ × ℕ), w = Code.code x) → f w = [] := by
  let out := fun (x : List ℕ × List ℕ × List (ℕ × ℕ)) =>
    Code.code (x.2.2.filter (selected x.1 x.2.1))
  obtain ⟨g,hp,hy,hn⟩ := StackGuard.compile_codes (Sum.inr stream : MemberScan.Key Cell)
    (.inr scratch) (by decide) streamFilter out 450 2 (by
    rintro ⟨V,U,es⟩
    simpa [out,Code.code] using filter_run V U es [])
  exact ⟨g,hp,fun V U es => hy (V,U,es),hn⟩

end VHC.Filter


namespace VHC.EdgeScan
open CookPvsNP UnaryCompare MemberScan
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev work {X : Type} : Key X := .inl .work
private abbrev out {X : Type} : Key X := .inl .output
variable {X : Type} [DecidableEq X]

def testEdge : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (moveField inp work) (compareProg inp work out))

def edgeLoop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) testEdge

def edgeBit (e : ℕ × ℕ) : Sym := if e.1 = e.2 then .one else .stop

private theorem single (base : X → List Sym) (a b : ℕ) (s q r : List Sym) :
    ∃ k ≤ 6*a+3*b+20,
      testEdge.Exec (state base (.cons :: digits a (digits b s)) q [] r)
        (state base s q [] (edgeBit (a,b)::r)) k := by
  have pop := (stack_basic_macros inp (state base (.cons :: digits a (digits b s)) q [] r)).2.1
  have e : Function.update (state base (.cons :: digits a (digits b s)) q [] r) inp
      (digits a (digits b s)) = state base (digits a (digits b s)) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a (digits b s))) 1 at pop
  rw [e] at pop
  let u := state base s q [] r
  have eqs (l v : List Sym) : fields inp work u l v = state base l q v r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  have mv := moveField_exec (K := Key X) inp work (by simp [inp,work]) u a (digits b s) []
  simp only [eqs] at mv
  obtain ⟨k,hk,cmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work]) (by simp [inp,out])
    (by simp [work,out]) u b a s []
  have eqf : fields inp work (Function.update u out ((if b=a then Sym.one else .stop)::u out)) s [] =
      state base s q [] (edgeBit (a,b)::r) := by
    simp only [edgeBit,show (b = a) = (a = b) from propext eq_comm]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  rw [eqs,eqf] at cmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq mv cmp)⟩
  omega

def valSum (es : List (ℕ × ℕ)) := (es.map fun e => e.1 + e.2).sum

theorem edgeTests (base : X → List Sym) (es : List (ℕ × ℕ)) (s q r : List Sym) :
    ∃ k ≤ 23*es.length + 6*valSum es + 1,
      edgeLoop.Exec (state base (Code.code es ++ s) q [] r)
        (state base (.nil::s) q [] ((es.map edgeBit).reverse ++ r)) k := by
  induction es generalizing r with
  | nil => exact ⟨1,by simp [valSum],StackProg.Exec.loopFalse (by rfl)⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have pairCode : Code.code (a,b) = Code.code a ++ Code.code b := rfl
    have nc (n : ℕ) : Code.code n = List.replicate n Sym.one ++ [.stop] := rfl
    have ec : Code.code ((a,b)::es) ++ s = Sym.cons :: digits a (digits b (Code.code es ++ s)) := by
      change (((a,b)::es).flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc,pairCode,nc,digits,
        show Code.code es = es.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,
        List.singleton_append,List.nil_append]
    obtain ⟨j,hj,hb⟩ := single base a b (Code.code es ++ s) q r
    obtain ⟨k,hk,he⟩ := ih (edgeBit (a,b)::r)
    have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) hb he
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [valSum,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at *
      omega
    · rw [ec]
      simpa only [edgeLoop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using run

theorem loopless_iff (es : List (ℕ × ℕ)) : Loopless es ↔ Sym.one ∉ (es.map edgeBit).reverse := by
  simp [Loopless,edgeBit,List.mem_map]
  exact ⟨fun h x hx => h x x hx rfl,fun h a _ hab e => h a (e.symm ▸ hab)⟩

end VHC.EdgeScan


namespace VHC.GraphWitnessGates
open CookPvsNP CheckCircuit BoundedPredicate

private def occurrence (one : Bool) : Worker (ℕ × List ℕ) where
  K := OccurrenceCount.K
  input := OccurrenceCount.i
  output := .inl .output
  distinct := by decide
  prog := OccurrenceCount.machine one
  test := fun ⟨n,L⟩ => OccurrenceCount.accepts one (L.count n)
  clock := fun N => 75*(N+1)^2
  mono := by intro _ _ h; exact Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  run := fun ⟨n,L⟩ => OccurrenceCount.machine_run one n L

private noncomputable def invert {X : Type} [Code X] (W : Worker X) : Worker X where
  K := Unit ⊕ W.K
  input := .inr W.input
  output := .inl ()
  distinct := by intro e; cases e
  prog := (StackFrame.right W.prog).seq (.act (fun h j => match j with
    | .inl _ => .push (if h (.inr W.output)=some .one then .stop else .one)
    | .inr _ => .keep))
  test := fun x => !(W.test x)
  clock := fun n => W.clock n+2
  mono := fun _ _ h => Nat.add_le_add_right (W.mono h) 2
  run := by
    intro x
    obtain ⟨s,n,hr,ho,ht⟩ := W.run x
    let z := fun _ : Unit => ([] : List Sym)
    have l := StackFrame.right_exec z hr
    have eq : Sum.elim z (fun j => if j=W.input then Code.code x else []) =
        fun j : Unit ⊕ W.K => if j=.inr W.input then Code.code x else [] := by
      funext j; rcases j with j|j
      · rfl
      · by_cases h : j=W.input <;> simp [h]
    rw [eq] at l
    refine ⟨_,_,StackProg.Exec.seq l (.act _ _),?_,by omega⟩
    change [if (s W.output).head?=some .one then Sym.stop else .one] = [if !(W.test x) then .one else .stop]
    rw [ho]; cases W.test x <;> rfl

private noncomputable def scan (one no : Bool) :=
  All.worker unary ranking (if no then invert (occurrence one) else occurrence one)

private theorem scan_code (one no : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ ∀ v : List ℕ × List ℕ,
      f (Code.code v)=bit (v.2.all (fun x => if no then !(OccurrenceCount.accepts one (v.1.count x))
        else OccurrenceCount.accepts one (v.1.count x))) := by
  have bound (n : ℕ) : (scan one no).clock n ≤ 370*(n+1)^3 := by
    let M := n+1
    have m1 : M≤M^2 := Nat.le_self_pow (by decide) _
    have m2 : M≤M^3 := Nat.le_self_pow (by decide) _
    have coef : 4*(75*M^2+2)+30*M+2≤342*M^2 := by dsimp [M] at * <;> omega
    have up := Nat.mul_le_mul coef (Nat.le_succ n)
    change (4*(75*M^2+2)+30*M+2)*n ≤ 342*M^2*M at up
    rw [Nat.mul_assoc,← Nat.pow_succ] at up
    change (4*(75*M^2+2)+30*M+2)*n ≤ 342*M^3 at up
    cases no
    · change (4*(75*M^2)+30*M+2)*n+8*M+8≤370*M^3
      have h := Nat.mul_le_mul_right n (show 4*(75*M^2)+30*M+2≤4*(75*M^2+2)+30*M+2 by omega)
      dsimp only [M] at * <;> omega
    · change (4*(75*M^2+2)+30*M+2)*n+8*M+8≤370*M^3
      dsimp only [M] at * <;> omega
  obtain ⟨f,hf,yes,_⟩ := compile (scan one no) 370 3 bound
  exact ⟨f,hf,fun ⟨v,w⟩ => by cases no <;> exact yes (v,w)⟩

private def lengthStep : CookSequential.Transducer Sym Unit :=
  ⟨(),fun _ _ => (),fun _ a => match a with | .cons => some .one | .nil => some .stop | _ => none⟩

private theorem length_spec (vs : List ℕ) :
    CookSequential.output lengthStep () (Code.code vs)=Code.code vs.length := by
  have digits (n : ℕ) (tail) : CookSequential.output lengthStep () (Code.code n++tail)=CookSequential.output lengthStep () tail := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : Code.code (n+1)=Sym.one::Code.code n := by simp [Code.code,List.replicate_succ]
      rw [eq]; exact ih
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : Code.code (v::vs)=Sym.cons::(Code.code v++Code.code vs) := by simp [Code.code,List.append_assoc]
    rw [eq]; change Sym.one :: CookSequential.output lengthStep () (Code.code v++Code.code vs)=_
    rw [digits,ih]; simp [Code.code,List.replicate_succ]

variable {B δ : Type} [Fintype B] {enc : δ → List B}
theorem length {V : δ → List ℕ} (v : Typed enc V) : Typed enc (fun s => (V s).length) :=
  applyCode (out := fun vs : List ℕ => Code.code vs.length) v
    ⟨_,CookSequential.polytime lengthStep Sym.one,length_spec⟩

def subsetB (a b : List ℕ) := a.all (fun x => decide (x∈b))
def apartB (a b : List ℕ) := a.all (fun x => decide (x∉b))
def uniqueB (a : List ℕ) := a.all (fun x => decide (a.count x=1))

theorem subset {A V : δ → List ℕ} (a : Typed enc A) (v : Typed enc V) : Flag enc (fun s => subsetB (A s) (V s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code false false
  apply applyCode (out := fun x : List ℕ × List ℕ => bit (subsetB x.2 x.1)) (pair v a)
  exact ⟨f,hf,fun x => by simpa [subsetB,OccurrenceCount.accepts,List.count_pos_iff] using yes x⟩

theorem apart {A V : δ → List ℕ} (a : Typed enc A) (v : Typed enc V) : Flag enc (fun s => apartB (A s) (V s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code false true
  apply applyCode (out := fun x : List ℕ × List ℕ => bit (apartB x.2 x.1)) (pair v a)
  exact ⟨f,hf,fun x => by simpa [apartB,OccurrenceCount.accepts,List.count_pos_iff] using yes x⟩

theorem nodup {A : δ → List ℕ} (a : Typed enc A) : Flag enc (fun s => uniqueB (A s)) := by
  obtain ⟨f,hf,yes⟩ := scan_code true false
  exact applyCode (out := fun x : List ℕ × List ℕ => bit (x.2.all (fun d => decide (x.1.count d=1)))) (pair a a)
    ⟨f,hf,fun x => by simpa [OccurrenceCount.accepts] using yes x⟩

def edgeFree (I : List ℕ) (E : List (ℕ × ℕ)) := (E.filter (Filter.selected I I)).isEmpty
private def startsNil (w : List Sym) := bit (decide (w.head?=some .nil))
private theorem starts_poly : PolyTimeComputable startsNil := by
  let act : (Bool → Option Sym) → Bool → StackAct Sym := fun (h : Bool → Option Sym) (j : Bool) => if j then StackAct.push (if h false=some .nil then .one else .stop) else .keep
  apply stack_program_polytime (.act act) false true startsNil 1
  intro w; refine ⟨_,1,by omega,.act _ _,?_⟩
  by_cases h : w.head?=some Sym.nil <;> simp [StackProg.applyAct,act,startsNil,bit,StackAct.apply,h]

theorem edges {I : δ → List ℕ} {E : δ → List (ℕ × ℕ)} (ii : Typed enc I) (es : Typed enc E) :
    Flag enc (fun s => edgeFree (I s) (E s)) := by
  obtain ⟨f,hf,yes,_⟩ := Filter.filter_polytime
  have raw := applyCode (out := fun x : List ℕ × List ℕ × List (ℕ × ℕ) => Code.code (x.2.2.filter (Filter.selected x.1 x.2.1)))
    (pair ii (pair ii es)) ⟨f,hf,fun ⟨v,u,e⟩ => yes v u e⟩
  have eq (es : List (ℕ × ℕ)) : startsNil (Code.code es)=bit es.isEmpty := by cases es <;> rfl
  simpa only [eq,edgeFree] using map raw startsNil starts_poly

end VHC.GraphWitnessGates


namespace VHC.WeakContest
open CookPvsNP

private instance : DecidableEq MarginCount.K := inferInstance
private instance : Fintype MarginCount.K := inferInstance

abbrev K := Unit ⊕ (MarginCount.K ⊕ MarginCount.K)
abbrev result : K := .inl ()
abbrev first : K := .inr (.inl MarginCount.i)
abbrev second : K := .inr (.inr MarginCount.i)
private abbrev leftCount : K := .inr (.inl MarginCount.ctr)
private abbrev rightCount : K := .inr (.inr MarginCount.ctr)
private def banks (l r : MarginCount.K → List Sym) : K → List Sym :=
  Sum.elim (fun _ => []) (Sum.elim l r)
def initial (l r : List Sym) := banks (fun j => if j=MarginCount.i then l else [])
  (fun j => if j=MarginCount.i then r else [])

private def decideAct (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=result then .push (if h leftCount=some .stop then .one else .stop) else .keep
private noncomputable def work : StackProg K Sym :=
  .seq (StackFrame.right (StackFrame.left MarginCount.machine)) <|
  .seq (StackFrame.right (StackFrame.right MarginCount.machine)) <|
  .seq (UnaryCompare.sync leftCount rightCount) (.act decideAct)
noncomputable def machine := work.seq (StackReset.reset result)

/-- Run both margin counts, cancel pairs of unary marks, and keep exactly the
one-symbol answer. This worker can be reused for the next rival. -/
theorem run (a b : ℕ) (xs : List (List ℕ)) :
    let l := Code.code (a,b,xs)
    let r := Code.code (b,a,xs)
    ∃ k ≤ 6200*(l.length+1)^3, machine.Exec (initial l r)
      (StackReset.saved result [if margin xs a b ≤ margin xs b a then .one else .stop]) k := by
  intro l r
  let M := l.length+1
  have size : r.length=l.length := by
    change (Code.code b ++ (Code.code a ++ Code.code xs)).length = (Code.code a ++ (Code.code b ++ Code.code xs)).length
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  obtain ⟨pl,n,rl,ol,hl⟩ := MarginCount.machine_run a b xs
  obtain ⟨pr,m,rr,or',hr⟩ := MarginCount.machine_run b a xs
  let rs := fun j => if j=MarginCount.i then r else []
  have L := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.left_exec rs rl)
  have R := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.right_exec pl rr)
  let z := banks pl pr
  let x := margin xs a b
  let y := margin xs b a
  have q := UnaryCompare.sync_exec leftCount rightCount (by decide) z x y [] []
  have eq : UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits x []) (UnaryCompare.digits y []) = z := by
    funext k
    by_cases h : k=leftCount
    · subst k; simp only [UnaryCompare.fields,if_true,ite_true]; exact ol.symm
    · by_cases h' : k=rightCount
      · subst k; simp only [UnaryCompare.fields,if_neg h,ite_true]; exact or'.symm
      · simp [UnaryCompare.fields,h,h']
  rw [eq] at q
  let fin := UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits (x-y) []) (UnaryCompare.digits (y-x) [])
  have judge := StackProg.Exec.act decideAct fin
  have all := StackProg.Exec.seq L (.seq R (.seq q judge))
  have answer : StackProg.applyAct decideAct fin result = [if x≤y then .one else .stop] := by
    change [if (UnaryCompare.digits (x-y) []).head?=some Sym.stop then Sym.one else Sym.stop] = _
    by_cases h : x≤y
    · simp [Nat.sub_eq_zero_of_le h,h,UnaryCompare.digits]
    · have e : ∃ d, x-y=d+1 := ⟨x-y-1,by omega⟩
      obtain ⟨d,hd⟩ := e
      simp [hd,h,UnaryCompare.digits,List.replicate_succ]
  obtain ⟨k,hk,done⟩ := StackReset.exec_then_reset result all M (by
    intro j hj
    rcases j with j|(j|j)
    · exact Nat.zero_le _
    · change (if j=MarginCount.i then l else []).length ≤ M
      split <;> simp [M]
    · change (if j=MarginCount.i then r else []).length ≤ M
      split <;> simp [size,M])
  rw [answer] at done
  have sl : x ≤ xs.length := List.length_filter_le ..
  have ns (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      have f : Code.code (c::cs)=Sym.cons::(Code.code c++Code.code cs) := by simp [Code.code,List.append_assoc]
      rw [f]; simp only [List.length_cons,List.length_append] <;> omega
  have lens : (Code.code xs).length ≤ l.length := by
    change _ ≤ (Code.code a++(Code.code b++Code.code xs)).length; simp <;> omega
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<M from Nat.zero_lt_succ _) (by decide : 1≤3)
  change m≤750*(r.length+1)^3 at hr
  rw [size] at hr
  change n≤750*M^3 at hl
  change m≤750*M^3 at hr
  have lo : min x y≤l.length := (min_le_left _ _).trans (sl.trans ((ns xs).trans lens))
  change k ≤ 4*(n+1+(m+1+(3*min x y+1+1+1)))+3*M+2 at hk
  exact ⟨k,by change k≤6200*M^3; dsimp only [M] at * <;> omega,done⟩

end VHC.WeakContest


namespace VHC.WeakOpponents
open CookPvsNP
inductive Outer where | stream | pref | profile | key | tmp | failed
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,pref,profile,key,tmp,failed}
  complete := by intro j; cases j <;> simp
private instance : DecidableEq WeakContest.K := inferInstance
private instance : Fintype WeakContest.K := inferInstance
abbrev K := Outer ⊕ WeakContest.K
private abbrev i : K := .inl stream
private abbrev t : K := .inl tmp
private abbrev u : K := .inl key
private abbrev flag : K := .inr WeakContest.result
private abbrev l : K := .inr WeakContest.first
private abbrev r : K := .inr WeakContest.second
def bank (w p v k : List Sym) (bad : Bool) : Outer → List Sym
  | .stream => w | .pref => p | .profile => v | .key => k | .tmp => []
  | .failed => if bad then [.one] else []
def st (w p v k : List Sym) (bad : Bool) : K → List Sym := Sum.elim (bank w p v k bad) (fun _ => [])
private def leftParts : List (GateOutput.Part K) := [.field u,.field (.inl pref),.field (.inl profile)]
private def rightParts : List (GateOutput.Part K) := [.field (.inl pref),.field u,.field (.inl profile)]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=.inl failed ∧ h flag=some .stop ∧ h (.inl failed)=none then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <|
  .seq (GateOutput.build l t leftParts) <| .seq (GateOutput.build r t rightParts) <|
  .seq (StackFrame.right WeakContest.machine) <| .seq (.act collect) (transferProg u (fun _ => false))

theorem one (p d : ℕ) (xs : List (List ℕ)) (tail : List Sym) (bad : Bool) (M : ℕ)
    (hw : (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ 6300*M^3, step.Exec (st (.cons :: (Code.code d ++ tail)) (Code.code p) (Code.code xs) [] bad)
      (st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p))) n := by
  let ctx := fun w k => st w (Code.code p) (Code.code xs) k bad
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have ep : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ep] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  let A := Code.code (d,p,xs)
  let B := Code.code (p,d,xs)
  let ext := bank tail (Code.code p) (Code.code xs) (Code.code d) bad
  obtain ⟨ca,ha,first⟩ := GateOutput.build_exec l t (by decide) leftParts mid rfl (by
    intro x h; simp [leftParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,l,t,u])
  have wa : leftParts.flatMap (GateOutput.word mid)=A := by
    change Code.code d ++ (Code.code p ++ (Code.code xs ++ []))=_; simp [A,Code.code]
  rw [wa,show mid l=[] by rfl,List.append_nil] at first
  let mid' := Function.update mid l A
  obtain ⟨cb,hb,second⟩ := GateOutput.build_exec r t (by decide) rightParts mid' rfl (by
    intro x h; simp [rightParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,r,t,u])
  have wb : rightParts.flatMap (GateOutput.word mid')=B := by
    change Code.code p ++ (Code.code d ++ (Code.code xs ++ []))=_; simp [B,Code.code]
  rw [wb,show mid' r=[] by rfl,List.append_nil] at second
  have packed : Function.update mid' r B = Sum.elim ext (WeakContest.initial A B) := by
    funext z; rcases z with z|(z|(z|z))
    · rfl
    · rfl
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inl z)) : K) ≠ l := fun e => h (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))
        change mid' _ = (if z=MarginCount.i then A else [])
        rw [if_neg h]; exact Function.update_of_ne hh _ _
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inr z)) : K) ≠ r := fun e => h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
        rw [Function.update_of_ne hh]; change []=(if z=MarginCount.i then B else []); rw [if_neg h]
  rw [packed] at second
  obtain ⟨n,hn,contest⟩ := WeakContest.run d p xs
  have lift := StackFrame.right_exec ext contest
  let res := if margin xs d p ≤ margin xs p d then Sym.one else .stop
  let s := Sum.elim ext (StackReset.saved WeakContest.result [res])
  let post := st tail (Code.code p) (Code.code xs) (Code.code d) (bad || decide (margin xs p d < margin xs d p))
  have update : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s = post := by
      funext z; rcases z with z|z
      · cases z <;> cases bad <;> by_cases h : margin xs d p ≤ margin xs p d <;>
          simp [post,s,ext,bank,st,collect,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,res,h,Nat.lt_of_not_ge,Nat.not_lt.mpr]
      · by_cases h : z=WeakContest.result
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg hh,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakContest.result [res] z=[]; exact if_neg h
    rw [← eq]; exact StackProg.Exec.act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have dest : transferStore u (fun _ => false) post = st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [dest] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq first (.seq second (.seq lift (.seq update clear)))))
  refine ⟨_,?_,all⟩
  rw [wa] at ha; rw [wb] at hb
  change ca≤6*A.length+4*3+1 at ha
  change cb≤6*B.length+4*3+1 at hb
  have size : B.length=A.length := by
    change (Code.code p++(Code.code d++Code.code xs)).length=(Code.code d++(Code.code p++Code.code xs)).length
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ds : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have dsmall : (Code.code d).length≤A.length := by change _ ≤ (Code.code d++(Code.code p++Code.code xs)).length; simp
  change A.length+1≤M at hw
  have hn' := hn.trans (Nat.mul_le_mul_left 6200 (Nat.pow_le_pow_left hw 3))
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
  change 1+1+(6*dd.length+8+1+(ca+1+(cb+1+(n+1+(1+1+(3*(Code.code d).length+1)))))) ≤ 6300*M^3
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step
def defeats (p : ℕ) (xs : List (List ℕ)) (d : ℕ) := decide (margin xs p d < margin xs d p)

theorem run (p : ℕ) (xs : List (List ℕ)) (C : List ℕ) (bad : Bool) (M : ℕ)
    (hw : ∀ d ∈ C, (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ (6300*M^3+2)*C.length+1, scan.Exec (st (Code.code C) (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] (bad || C.any (defeats p xs))) n := by
  induction C generalizing bad with
  | nil => simpa [Code.code] using (show ∃ n ≤ 1, scan.Exec (st [.nil] (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] bad) n from ⟨1,by decide,.loopFalse (by rfl)⟩)
  | cons d ds ih =>
    have shape : Code.code (d::ds)=Sym.cons::(Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one p d xs (Code.code ds) bad M (hw d (by simp))
    obtain ⟨n,hn,rest⟩ := ih (bad || defeats p xs d) (fun u h => hw u (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons::(Code.code d++Code.code ds)) (Code.code p) (Code.code xs) [] bad j).head?) = true by rfl) row rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simpa [scan,shape,Bool.or_assoc] using e

end VHC.WeakOpponents


namespace VHC.WeakCondorcetCode
open CookPvsNP WeakOpponents WeakOpponents.Outer
private abbrev OuterK := WeakOpponents.K
private instance : DecidableEq OuterK := inferInstance
private instance : Fintype OuterK := inferInstance
abbrev K := MemberScan.Key OuterK
private abbrev raw : OuterK := .inl profile
private abbrev pkey : OuterK := .inl pref
private abbrev listKey : OuterK := .inl stream
private abbrev tmpKey : OuterK := .inl tmp
private abbrev mark : OuterK := .inl key
private abbrev failKey : OuterK := .inl failed
abbrev input : K := .inr raw
abbrev output : K := .inr mark

def accepts (p : ℕ) (C : List ℕ) (V : List (List ℕ)) := decide (p∈C) && !(C.any (defeats p V))

theorem accepts_iff (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    accepts p C V ↔ WeakCondorcet C.toFinset V p := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,defeats,
    decide_eq_false_iff_not,Nat.not_lt,WeakCondorcet,List.mem_toFinset]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d hd _ => h d hd⟩
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    by_cases eq : d=p
    · subst d; rfl
    · exact h d hd eq

private def setup : StackProg OuterK Sym :=
  .seq (CutField.cut raw tmpKey pkey .stop) (CutField.cut raw tmpKey listKey .nil)
private def seedFailure (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .pop else if k=failKey ∧ h mark=some .stop then .push .one else .keep
private def finish (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .push (if h failKey=none then .one else .stop) else .keep

noncomputable def machine : StackProg K Sym :=
  .seq (StackFrame.right setup) <| .seq (MemberScan.probe listKey pkey mark) <|
  StackFrame.right (.seq (.act seedFailure) (.seq scan (.act finish)))

theorem machine_run (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    let w := Code.code (p,C,V)
    ∃ dst n, machine.Exec (fun j => if j=input then w else []) dst n ∧
      dst output=[if accepts p C V then .one else .stop] ∧ n≤6500*(w.length+1)^4 := by
  intro w
  let M := w.length+1
  let px := Code.code p
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let d := List.replicate p Sym.one
  let ini := st [] [] w [] false
  let rest := cs ++ vs
  have cp := CutField.cut_at raw tmpKey pkey (by decide) (by decide) (by decide) ini .stop d (by simp [d]) rest
    (by change (d++[Sym.stop])++rest=_; simp) rfl
  let mid := st [] px rest [] false
  have e : Function.update (Function.update ini raw rest) pkey (d++ .stop :: ini pkey)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e] at cp
  have cc := CutField.cut_at raw tmpKey listKey (by decide) (by decide) (by decide) mid .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let base := st cs px vs [] false
  have e' : Function.update (Function.update mid raw vs) listKey (ds++ .nil :: mid listKey)=base := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e'] at cc
  let zero := fun _ : MemberScan.Reg => ([] : List Sym)
  have parse := StackFrame.right_exec zero (StackProg.Exec.seq cp cc)
  have eqFrame (s : OuterK → List Sym) : MemberScan.state s [] [] [] [] = Sum.elim zero s := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  have iniEq : Sum.elim zero ini = fun j => if j=input then w else [] := by
    funext j; rcases j with j|(j|j); · cases j <;> rfl
    · cases j <;> rfl
    · rfl
  rw [iniEq] at parse
  obtain ⟨k,hk,probe⟩ := MemberScan.probe_exec listKey pkey mark base C p rfl rfl
  rw [eqFrame,eqFrame] at probe
  let recd := Function.update base mark ((if p∈C then Sym.one else .stop)::base mark)
  have go : (StackProg.act seedFailure).Exec recd (st cs px vs [] (decide (p∉C))) 1 := by
    have eq : StackProg.applyAct seedFailure recd = st cs px vs [] (decide (p∉C)) := by
      funext z; rcases z with z|z
      · by_cases h : p∈C
        · have hh : decide (p∉C)=false := by simp [h]
          cases z <;> simp only [recd,if_pos h,hh] <;> rfl
        · have hh : decide (p∉C)=true := by simp [h]
          cases z <;> simp only [recd,if_neg h,hh] <;> rfl
      · rfl
    rw [← eq]; exact StackProg.Exec.act _ _
  have lens (ls : List ℕ) : ls.sum+ls.length≤(Code.code ls).length ∧ ∀ z∈ls, (Code.code z).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      have nx : (Code.code x).length=x+1 := by simp [Code.code]
      rw [eq]; simp only [List.length_cons,List.sum_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=px.length+cs.length+vs.length+1 := by change (px++(cs++vs)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,op⟩ := WeakOpponents.run p V C (decide (p∉C)) M (by
    intro x hx; have sm := (lens C).2 x hx; change (Code.code x).length≤cs.length at sm
    change (Code.code x++(px++vs)).length+1≤M; simp only [List.length_append] <;> omega)
  let bad := decide (p∉C) || C.any (defeats p V)
  let fin := st [.nil] px vs [] bad
  have last := StackProg.Exec.act finish fin
  have restRun := StackFrame.right_exec zero (StackProg.Exec.seq go (.seq op last))
  have all := StackProg.Exec.seq parse (.seq probe restRun)
  refine ⟨_,_,all,?_,?_⟩
  · change [if (fin failKey).head?=none then Sym.one else .stop]=_
    by_cases h : p∈C <;> cases he : C.any (defeats p V) <;> simp [fin,bad,accepts,failKey,st,WeakOpponents.bank,he,h]
  · have l := (lens C).1
    change C.sum+C.length≤cs.length at l
    have cslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have psize : px.length=p+1 := by simp [px,Code.code]
    have kbound := Nat.mul_le_mul (show 9*p+40≤49*M by omega) (show C.length≤M by omega)
    rw [Nat.mul_assoc,← pow_two] at kbound
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (6300*M^3+2) (show C.length≤M by omega)) 1)
    rw [show (6300*M^3+2)*M=6300*M^4+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have m1 : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
    have m2 : M^2≤M^4 := Nat.pow_le_pow_right (by omega) (by decide)
    change k ≤ (9*p+40)*C.length+3*C.sum+6*cs.length+9*p+32 at hk
    change 6*d.length+8+1+(6*ds.length+8)+1+(k+1+(1+1+(n+1+1)))≤6500*M^4
    simp only [d,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List ℕ × List (List ℕ), f (Code.code x)=[if accepts x.1 x.2.1 x.2.2 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × List ℕ × List (List ℕ), w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input output (by decide) machine _ 6500 4 (fun ⟨p,C,V⟩ => machine_run p C V)

end VHC.WeakCondorcetCode


namespace VHC.YoungControl.CheckBool
open Parse

def profileParser : Parser Profile := listParser (listParser natParser)
private def pairParser := prodParser profileParser profileParser

def complete (C : List ℕ) (P : Profile) : Bool :=
  P.all (fun v => decide (v.Nodup ∧ v.toFinset=C.toFinset))

theorem complete_spec (C : List ℕ) (P : Profile) : complete C P ↔ CompleteVotes C.toFinset P := by
  simp [complete,CompleteVotes,IsRanking]

/-- The challenger matters precisely when the decoded profile is larger,
is an eligible subsequence, and has at least one weak Condorcet winner. -/
def beats (C : List ℕ) (P W Z : Profile) : Bool :=
  decide (W.length < Z.length) && decide (Z.Sublist P) && C.any (fun d => WeakCondorcetCode.accepts d C Z)

theorem beats_spec (C : List ℕ) (P W Z : Profile) :
    beats C P W Z ↔ W.length < Z.length ∧ Z.Sublist P ∧ ∃ d∈C.toFinset, WeakCondorcet C.toFinset Z d := by
  simp [beats,WeakCondorcetCode.accepts_iff,and_assoc]

def safe (C : List ℕ) (P W : Profile) (z : List Sym) : Bool :=
  match decode profileParser z with
  | some Z => !(beats C P W Z)
  | none => true

theorem safe_spec (C : List ℕ) (P W : Profile) (z : List Sym) : safe C P W z ↔
    ∀ Z : Profile, z=Code.code Z → Z.Sublist P → ∀ d∈C.toFinset, WeakCondorcet C.toFinset Z d → Z.length ≤ W.length := by
  cases e : decode profileParser z with
  | none =>
    simp only [safe,e,Bool.true_eq, true_iff]
    intro Z h
    have someZ := (decode_spec profileParser z Z).2 h
    rw [e] at someZ
    contradiction
  | some Z =>
    have he := (decode_spec profileParser z Z).1 e
    have unique (Z' : Profile) (h : z=Code.code Z') : Z'=Z :=
      Option.some.inj (((decode_spec profileParser z Z').2 h).symm.trans e)
    simp only [safe,e,Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · intro no Z' hz hs d hd win
      obtain rfl := unique Z' hz
      by_contra! large
      exact no ((beats_spec ..).2 ⟨large,hs,d,hd,win⟩)
    · intro all bad
      obtain ⟨large,hs,d,hd,win⟩ := (beats_spec ..).1 bad
      exact (Nat.not_le_of_gt large) (all Z he hs d hd win)

structure Fields where
  candidates : List ℕ
  fixed : Profile
  pool : Profile
  preferred : ℕ
  valid : Bool
  budget : ℕ → Bool

def Fields.setting (f : Fields) : Setting :=
  ⟨f.candidates.toFinset,f.fixed,f.pool,f.preferred,f.valid,fun n => f.budget n⟩

def body (f : Fields) (A W : Profile) (z : List Sym) : Bool :=
  f.valid && decide (A.Sublist f.pool) && f.budget A.length && decide (W.Sublist (f.fixed++A)) &&
    WeakCondorcetCode.accepts f.preferred f.candidates W && safe f.candidates (f.fixed++A) W z

/-- A total decision procedure on all three raw words. The first two parses
must consume their complete inputs. The third parser implements the vacuous
challenge rule from the mission definition. -/
def evaluate {α : Type} [Code α] (r : Parser α) (fields : α → Fields) (w y z : List Sym) : Bool :=
  match decode r w, decode pairParser y with
  | some x, some (A,W) => body (fields x) A W z
  | _, _ => false

theorem evaluate_spec {α : Type} [Code α] (r : Parser α) (fields : α → Fields) (w y z : List Sym) :
    evaluate r fields w y z ↔ check (fun x => (fields x).setting) w y z := by
  constructor
  · intro yes
    unfold evaluate at yes
    cases ex : decode r w with
    | none => simp [ex] at yes
    | some x =>
      cases ey : decode pairParser y with
      | none => simp [ex,ey] at yes
      | some aw =>
        obtain ⟨A,W⟩ := aw
        refine ⟨x,A,W,(decode_spec ..).1 ex,(decode_spec ..).1 ey,?_⟩
        simpa [ex,ey,body,Fields.setting,WeakCondorcetCode.accepts_iff,safe_spec,and_assoc] using yes
  · rintro ⟨x,A,W,rfl,rfl,h⟩
    rw [evaluate,(decode_spec r _ x).2 rfl,(decode_spec pairParser _ (A,W)).2 rfl]
    simpa [body,Fields.setting,WeakCondorcetCode.accepts_iff,safe_spec,and_assoc] using h

abbrev AddInput := List ℕ × Profile × Profile × ℕ × ℕ
abbrev DelInput := List ℕ × Profile × ℕ × ℕ

def addParser : Parser AddInput :=
  prodParser (listParser natParser) (prodParser profileParser (prodParser profileParser (prodParser natParser natParser)))
def delParser : Parser DelInput :=
  prodParser (listParser natParser) (prodParser profileParser (prodParser natParser natParser))

def addFields (x : AddInput) : Fields :=
  let (C,V,U,k,p) := x
  ⟨C,V,U,p,decide (p∈C) && complete C (V++U),fun n => decide (n≤k)⟩
def delFields (x : DelInput) : Fields :=
  let (C,V,k,p) := x
  ⟨C,[],V,p,decide (p∈C) && complete C V,fun n => decide (V.length≤n+k)⟩

theorem add_spec (w y z : List Sym) : evaluate addParser addFields w y z ↔ check add w y z := by
  rw [evaluate_spec]
  have eq : (fun x => (addFields x).setting)=add := by
    funext ⟨C,V,U,k,p⟩
    simp [addFields,add,Fields.setting,complete_spec]
  rw [eq]

theorem del_spec (w y z : List Sym) : evaluate delParser delFields w y z ↔ check del w y z := by
  rw [evaluate_spec]
  have eq : (fun x => (delFields x).setting)=del := by
    funext ⟨C,V,k,p⟩
    simp [delFields,del,Fields.setting,complete_spec]
  rw [eq]
end VHC.YoungControl.CheckBool


namespace VHC.BoundedPredicate.ReversedPair
open CookPvsNP

inductive Outer where | input | first | scratch | result
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {input,first,scratch,result}
  complete := by intro j; cases j <;> simp

variable {α β : Type} [Code α] [Code β]
variable (D : Delimited α) (L : Worker (α × β)) (R : Worker (β × α))
abbrev K := Outer ⊕ (L.K ⊕ R.K)
private abbrev i : K L R := .inl input
private abbrev a : K L R := .inl first
private abbrev t : K L R := .inl scratch
private abbrev o : K L R := .inl result
private abbrev l : K L R := .inr (.inl L.input)
private abbrev r : K L R := .inr (.inr R.input)
private def partsL : List (GateOutput.Part (K L R)) := [.field (a L R),.field (i L R)]
private def partsR : List (GateOutput.Part (K L R)) := [.field (i L R),.field (a L R)]
private def ext (s x : List Sym) : Outer → List Sym
  | .input => s | .first => x | _ => []
private def banks (s x : List Sym) (lhs : L.K → List Sym) (rhs : R.K → List Sym) : K L R → List Sym :=
  Sum.elim (ext s x) (Sum.elim lhs rhs)
private def finish (h : K L R → Option Sym) (j : K L R) : StackAct Sym :=
  if j=o L R then .push (if h (.inr (.inl L.output))=some .one ∧ h (.inr (.inr R.output))=some .one then .one else .stop) else .keep
private noncomputable def machine : StackProg (K L R) Sym :=
  .seq (CutField.cut (i L R) (t L R) (a L R) D.stop) <|
  .seq (GateOutput.build (l L R) (t L R) (partsL L R)) <|
  .seq (GateOutput.build (r L R) (t L R) (partsR L R)) <|
  .seq (StackFrame.right (StackFrame.left L.prog)) <|
  .seq (StackFrame.right (StackFrame.right R.prog)) (.act (finish L R))

noncomputable def worker : Worker (α × β) where
  K := K L R
  input := i L R
  output := o L R
  distinct := by intro e; cases e
  prog := machine D L R
  test := fun ⟨x,y⟩ => L.test (x,y) && R.test (y,x)
  clock := fun N => L.clock N+R.clock N+40*(N+1)
  mono := by
    intro n m h
    exact Nat.add_le_add (Nat.add_le_add (L.mono h) (R.mono h)) (Nat.mul_le_mul_left 40 (Nat.succ_le_succ h))
  run := by
    rintro ⟨x,y⟩
    let X := Code.code x
    let Y := Code.code y
    let w := X++Y
    let w' := Y++X
    let zeroL := fun _ : L.K => ([] : List Sym)
    let zeroR := fun _ : R.K => ([] : List Sym)
    let ini := banks L R w [] zeroL zeroR
    have cut := CutField.cut_at (i L R) (t L R) (a L R) (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
      ini D.stop (D.data x) (D.free x) Y (by change Code.code x++Y=_; rw [D.code]; simp) rfl
    let mid := banks L R Y X zeroL zeroR
    have e : Function.update (Function.update ini (i L R) Y) (a L R) (D.data x++D.stop::ini (a L R))=mid := by
      funext j; rcases j with j|(j|j)
      · cases j <;> first | rfl | change D.data x++[D.stop]=Code.code x; exact (D.code _).symm
      · rfl
      · rfl
    rw [e] at cut
    have ei : ini=fun j => if j=i L R then Code.code (x,y) else [] := by
      funext j; rcases j with j|(j|j); · cases j <;> rfl
      · rfl
      · rfl
    rw [ei] at cut
    obtain ⟨k,hk,packL⟩ := GateOutput.build_exec (l L R) (t L R) (by intro e; cases e) (partsL L R) mid rfl (by
      intro f h; simp [partsL] at h; rcases h with rfl|rfl <;> simp [GateOutput.safe,a,i,l,t])
    have eqL : (partsL L R).flatMap (GateOutput.word mid)=w := by change X++(Y++[])=_; simp [w]
    rw [eqL,show mid (l L R)=[] by rfl,List.append_nil] at packL
    let ls := fun j => if j=L.input then w else []
    let rs := fun j => if j=R.input then w' else []
    let mid' := banks L R Y X ls zeroR
    have ep : Function.update mid (l L R) w=mid' := by
      funext j; rcases j with j|(j|j)
      · rfl
      · by_cases h : j=L.input
        · subst j; simp [mid',banks,ls,l]
        · have ne : Sum.inr (Sum.inl j) ≠ l L R := fun e => h (Sum.inl.inj (Sum.inr.inj e))
          rw [Function.update_of_ne ne]; change []=(if j=_ then w else []); rw [if_neg h]
      · rfl
    rw [ep] at packL
    obtain ⟨k',hk',packR⟩ := GateOutput.build_exec (r L R) (t L R) (by intro e; cases e) (partsR L R) mid' rfl (by
      intro f h; simp [partsR] at h; rcases h with rfl|rfl <;> simp [GateOutput.safe,a,i,r,t])
    have eqR : (partsR L R).flatMap (GateOutput.word mid')=w' := by change Y++(X++[])=_; simp [w']
    rw [eqR,show mid' (r L R)=[] by rfl,List.append_nil] at packR
    have ep' : Function.update mid' (r L R) w'=banks L R Y X ls rs := by
      funext j; rcases j with j|(j|j)
      · rfl
      · rfl
      · by_cases h : j=R.input
        · subst j; simp [banks,rs,r]
        · have ne : Sum.inr (Sum.inr j) ≠ r L R := fun e => h (Sum.inr.inj (Sum.inr.inj e))
          rw [Function.update_of_ne ne]; change []=(if j=_ then w' else []); rw [if_neg h]
    rw [ep'] at packR
    obtain ⟨dstL,nL,runL,outL,hnL⟩ := L.run (x,y)
    obtain ⟨dstR,nR,runR,outR,hnR⟩ := R.run (y,x)
    have leftRun := StackFrame.right_exec (ext Y X) (StackFrame.left_exec rs runL)
    have rightRun := StackFrame.right_exec (ext Y X) (StackFrame.right_exec dstL runR)
    let fin := banks L R Y X dstL dstR
    have last := StackProg.Exec.act (finish L R) fin
    refine ⟨_,_,StackProg.Exec.seq cut (.seq packL (.seq packR (.seq leftRun (.seq rightRun last)))),?_,?_⟩
    · change [if (dstL L.output).head?=some .one ∧ (dstR R.output).head?=some .one then Sym.one else .stop] = [if L.test (x,y) && R.test (y,x) then .one else .stop]
      rw [outL,outR]; cases L.test (x,y) <;> cases R.test (y,x) <;> rfl
    · rw [eqL] at hk; rw [eqR] at hk'
      change k≤6*w.length+4*2+1 at hk
      change k'≤6*w'.length+4*2+1 at hk'
      have size : w'.length=w.length := by simp [w,w',Nat.add_comm]
      change nL≤L.clock w.length at hnL
      change nR≤R.clock w'.length at hnR
      rw [size] at hk' hnR
      have dx : X.length=(D.data x).length+1 := by rw [show X=Code.code x from rfl,D.code]; simp
      have sm : X.length≤w.length := by simp [w]
      change 6*(D.data x).length+8+1+(k+1+(k'+1+(nL+1+(nR+1+1))))≤L.clock w.length+R.clock w.length+40*(w.length+1)
      omega
end VHC.BoundedPredicate.ReversedPair


namespace VHC.RankingCount

/-- In the coverage test the candidate list may repeat a name. A valid ballot
contains each candidate exactly once and contains no outside name. -/
def accepts (C v : List ℕ) : Bool :=
  C.all (fun d => OccurrenceCount.accepts true (v.count d)) &&
  v.all (fun d => OccurrenceCount.accepts false (C.count d))

theorem spec (C v : List ℕ) : accepts C v ↔ IsRanking C.toFinset v := by
  simp only [accepts,OccurrenceCount.accepts,ite_true,ite_false,Bool.true_eq,Bool.false_eq_true,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.count_pos_iff,IsRanking]
  constructor
  · rintro ⟨unique,inside⟩
    constructor
    · apply List.nodup_iff_count.mpr
      intro d
      by_cases h : d∈v
      · exact Nat.le_of_eq (unique d (inside d h))
      · simp [List.count_eq_zero_of_not_mem h]
    · ext d; simp only [List.mem_toFinset]
      exact ⟨inside d,fun hd => List.count_pos_iff.mp (by rw [unique d hd]; decide)⟩
  · rintro ⟨nd,eq⟩
    have same (d : ℕ) : d∈v ↔ d∈C := by
      simpa only [List.mem_toFinset] using (show d∈v.toFinset ↔ d∈C.toFinset by rw [eq])
    refine ⟨fun d hd => ?_,fun d => (same d).1⟩
    have pos := List.count_pos_iff.mpr ((same d).2 hd)
    have le := List.nodup_iff_count.mp nd d
    omega

theorem profile_spec (C : List ℕ) (V : List (List ℕ)) :
    V.all (accepts C) ↔ CompleteVotes C.toFinset V := by
  simp only [List.all_eq_true,spec,CompleteVotes]

end VHC.RankingCount


namespace VHC.FlagLanguage
open CookPvsNP
private def finalOne : DFA Sym Bool where
  step := fun _ x => decide (x=Sym.one)
  start := false
  accept := {true}

/-- A total Cook transducer deciding a typed predicate by a one-symbol flag
decides the corresponding raw coded language, including on malformed inputs. -/
theorem in_P {α : Type} [Code α] (pred : α → Prop) (test : α → Bool)
    (correct : ∀ x, test x ↔ pred x)
    (code : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x, f (Code.code x)=[if test x then Sym.one else .stop]) ∧
      ∀ w, (¬∃ x : α, w=Code.code x) → f w=[]) : langOf pred ∈ P Sym := by
  obtain ⟨f,hf,yes,no⟩ := code
  apply mem_P_of_polyReducible _ finalOne.accepts _ (CookScan.dfa_in_P finalOne)
  refine ⟨f,hf,?_⟩
  intro w
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [yes,if_pos ((correct x).2 h)]
    exact rfl
  · intro h
    by_cases valid : ∃ x : α, w=Code.code x
    · obtain ⟨x,rfl⟩ := valid
      refine ⟨x,(correct x).1 ?_,rfl⟩
      rw [yes] at h
      cases e : test x
      · rw [e] at h; exact False.elim (Bool.noConfusion (show false=true from h))
      · rfl
    · rw [no _ valid] at h
      exact False.elim (Bool.noConfusion (show false=true from h))

end VHC.FlagLanguage


namespace VHC.CompleteVotesCode
open CookPvsNP BoundedPredicate
private def occurrences (single : Bool) : Worker (ℕ × List ℕ) where
  K := OccurrenceCount.K
  input := OccurrenceCount.i
  output := .inl .output
  distinct := by decide
  prog := OccurrenceCount.machine single
  test := fun ⟨x,v⟩ => OccurrenceCount.accepts single (v.count x)
  clock := fun N => 75*(N+1)^2
  mono := by intro n m h; exact Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  run := fun ⟨x,v⟩ => OccurrenceCount.machine_run single x v

private noncomputable def coverage (single : Bool) :=
  All.worker unary ranking (occurrences single)

private noncomputable def ballot :=
  ReversedPair.worker ranking (coverage true) (coverage false)

noncomputable def profile := All.worker ranking ranking ballot

theorem correct (C : List ℕ) (V : List (List ℕ)) : profile.test (C,V) ↔ CompleteVotes C.toFinset V :=
  RankingCount.profile_spec C V

theorem clock (n : ℕ) : profile.clock n≤3100*(n+1)^4 := by
  let M := n+1
  have pos : 0<M := Nat.zero_lt_succ _
  have nM : n≤M := Nat.le_succ _
  have m2 : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have m3 : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have m4 : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
  have cover (single : Bool) : (coverage single).clock n≤348*M^3 := by
    have small : 4*(75*M^2)+30*M+2≤332*M^2 := by omega
    have h := Nat.mul_le_mul small nM
    rw [Nat.mul_assoc,← Nat.pow_succ] at h
    change (4*(75*M^2)+30*M+2)*n≤332*M^3 at h
    change (4*(75*M^2)+30*M+2)*n+8*M+8≤348*M^3
    omega
  have pair : ballot.clock n≤736*M^3 := by
    change (coverage true).clock n+(coverage false).clock n+40*M≤736*M^3
    have := cover true; have := cover false <;> omega
  have step : 4*ballot.clock n+30*M+2≤2976*M^3 := by omega
  have h := Nat.mul_le_mul step nM
  rw [Nat.mul_assoc,← Nat.pow_succ] at h
  change (4*ballot.clock n+30*M+2)*n≤2976*M^4 at h
  change (4*ballot.clock n+30*M+2)*n+8*M+8≤3100*M^4
  omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List (List ℕ), f (Code.code x)=[if profile.test x then .one else .stop]) ∧
    ∀ w, (¬∃ x : List ℕ × List (List ℕ), w=Code.code x) → f w=[] :=
  compile profile 3100 4 clock

theorem in_P : langOf (fun x : List ℕ × List (List ℕ) => CompleteVotes x.1.toFinset x.2) ∈ P Sym :=
  FlagLanguage.in_P _ profile.test (fun ⟨C,V⟩ => correct C V) polytime

end VHC.CompleteVotesCode


namespace VHC.WeakWinnerExists
open CookPvsNP

inductive Outer where | stream | candidates | profile | key | tmp | found
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,candidates,profile,key,tmp,found}
  complete := by intro j; cases j <;> simp
private abbrev W := WeakCondorcetCode.K
private instance : DecidableEq W := inferInstance
private instance : Fintype W := inferInstance
abbrev K := Outer ⊕ W
private abbrev i : K := .inl stream
private abbrev c : K := .inl candidates
private abbrev v : K := .inl profile
private abbrev u : K := .inl key
private abbrev t : K := .inl tmp
private abbrev o : K := .inl found
private abbrev arg : K := .inr WeakCondorcetCode.input
private abbrev flag : K := .inr WeakCondorcetCode.output
private def bank (xs C V d : List Sym) (yes : Bool) : Outer → List Sym
  | .stream => xs | .candidates => C | .profile => V | .key => d | .tmp => []
  | .found => if yes then [.one] else []
private def st (xs C V d : List Sym) (yes : Bool) : K → List Sym := Sum.elim (bank xs C V d yes) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field u,.field c,.field v]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=o ∧ h flag=some .one ∧ h o=none then .push .one else .keep
private noncomputable def work : StackProg W Sym :=
  .seq WeakCondorcetCode.machine (StackReset.reset WeakCondorcetCode.output)
private noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <| .seq (GateOutput.build arg t parts) <|
  .seq (StackFrame.right work) <| .seq (.act collect) (transferProg u (fun _ => false))

private theorem one (d : ℕ) (C : List ℕ) (V : List (List ℕ)) (tail : List Sym) (yes : Bool) :
    let w := Code.code (d,C,V)
    ∃ n ≤ 26100*(w.length+1)^4, step.Exec
      (st (.cons :: (Code.code d ++ tail)) (Code.code C) (Code.code V) [] yes)
      (st tail (Code.code C) (Code.code V) [] (yes || WeakCondorcetCode.accepts d C V)) n := by
  intro w
  let M := w.length+1
  let ctx := fun a k => st a (Code.code C) (Code.code V) k yes
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have e : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [e] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨k,hk,push⟩ := GateOutput.build_exec arg t (by decide) parts mid rfl (by
    intro x hx; simp [parts] at hx; rcases hx with rfl|rfl|rfl <;> simp [GateOutput.safe,arg,t,u,c,v])
  have pack : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code d ++ (Code.code C ++ (Code.code V ++ []))=_; simp [w,Code.code]
  rw [pack,show mid arg=[] by rfl,List.append_nil] at push
  let inner := fun z : W => if z=WeakCondorcetCode.input then w else []
  let outer := bank tail (Code.code C) (Code.code V) (Code.code d) yes
  have ep : Function.update mid arg w = Sum.elim outer inner := by
    funext j; rcases j with j|j
    · rfl
    · by_cases h : j=WeakCondorcetCode.input
      · subst j; simp [arg,inner]
      · have ne : Sum.inr j ≠ arg := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; change []=(if j=_ then w else []); rw [if_neg h]
  rw [ep] at push
  obtain ⟨dst,n,run,out,hn⟩ := WeakCondorcetCode.machine_run d C V
  obtain ⟨r,hr,reset⟩ := StackReset.exec_then_reset WeakCondorcetCode.output run M (by
    intro j _; change (if j=WeakCondorcetCode.input then w else []).length≤M; split <;> simp [M])
  rw [out] at reset
  have sub := StackFrame.right_exec outer reset
  let ok := WeakCondorcetCode.accepts d C V
  let s := Sum.elim outer (StackReset.saved WeakCondorcetCode.output [if ok then Sym.one else .stop])
  let post := st tail (Code.code C) (Code.code V) (Code.code d) (yes || ok)
  have act : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s=post := by
      funext j; rcases j with j|j
      · cases j <;> cases yes <;> cases h : ok <;> simp [s,post,st,outer,bank,ok,collect,o,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,← h]
      · by_cases h : j=WeakCondorcetCode.output
        · subst j; rfl
        · have ne : (Sum.inr j : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg ne,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakCondorcetCode.output _ j=[]; exact if_neg h
    rw [← eq]; exact .act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have e' : transferStore u (fun _ => false) post = st tail (Code.code C) (Code.code V) [] (yes || ok) := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [e'] at clear
  refine ⟨_,?_,StackProg.Exec.seq pop (.seq cut (.seq push (.seq sub (.seq act clear))))⟩
  rw [pack] at hk
  change k≤6*w.length+4*3+1 at hk
  have dl : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have sm : (Code.code d).length≤w.length := by change _≤(Code.code d++(Code.code C++Code.code V)).length; simp
  have mono : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
  change n≤6500*M^4 at hn
  change 1+1+(6*dd.length+8+1+(k+1+(r+1+(1+1+(3*(Code.code d).length+1)))))≤26100*M^4
  dsimp only [M] at * <;> omega

private def live (h : K → Option Sym) := decide (h i=some Sym.cons)
private noncomputable def loop : StackProg K Sym := .loop live step
private def accepts (C : List ℕ) (V : List (List ℕ)) (d : ℕ) := WeakCondorcetCode.accepts d C V

private theorem run (C : List ℕ) (V : List (List ℕ)) (xs : List ℕ) (yes : Bool) (M : ℕ)
    (hw : ∀ d∈xs, (Code.code (d,C,V)).length+1≤M) :
    ∃ n ≤ (26100*M^4+2)*xs.length+1, loop.Exec
      (st (Code.code xs) (Code.code C) (Code.code V) [] yes)
      (st [.nil] (Code.code C) (Code.code V) [] (yes || xs.any (accepts C V))) n := by
  induction xs generalizing yes with
  | nil => exact ⟨1,by simp,by simpa [loop,Code.code] using (StackProg.Exec.loopFalse (test := live)
      (p := step) (s := st [.nil] (Code.code C) (Code.code V) [] yes) (by rfl))⟩
  | cons d ds ih =>
    have eq : Code.code (d::ds)=Sym.cons :: (Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one d C V (Code.code ds) yes
    obtain ⟨n,hn,rest⟩ := ih (yes || accepts C V d) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have l := StackProg.Exec.loopTrue (test := live) (by rfl) row rest
    have bound := hk.trans (Nat.mul_le_mul_left 26100 (Nat.pow_le_pow_left (hw d (by simp)) 4))
    exact ⟨1+k+1+n,by simp only [List.length_cons,Nat.mul_succ] <;> omega,by simpa [loop,eq,Bool.or_assoc,accepts] using l⟩

private def finish (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o ∧ h o=none then .push .stop else .keep
private noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut v t c .nil) <| .seq (copyProg c i t) <| .seq loop (.act finish)

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List (List ℕ), f (Code.code x)=[if x.1.any (accepts x.1 x.2) then .one else .stop]) ∧
    ∀ w, (¬∃ x : List ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes v o (by decide) machine _ 830000 5
  rintro ⟨C,V⟩
  let w := Code.code (C,V)
  let M := w.length+1
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let ini := st [] [] w [] false
  have cut := CutField.cut_at v t c (by decide) (by decide) (by decide) ini .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let mid := st [] cs vs [] false
  have eq : Function.update (Function.update ini v vs) c (ds++ .nil :: ini c)=mid := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [eq] at cut
  have ei : ini = fun j => if j=v then w else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ei] at cut
  have cp := stack_copy c i t (by decide) (by decide) (by decide) mid rfl
  let base := st cs cs vs [] false
  have e' : Function.update mid i (mid c++mid i)=base := by
    funext j; rcases j with j|j; · cases j <;> simp [mid,base,st,bank,c,i]
    rfl
  rw [e'] at cp
  have len (ls : List ℕ) : ls.length≤(Code.code ls).length ∧ ∀ d∈ls, (Code.code d).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have eq : Code.code (a::as)=Sym.cons::(Code.code a++Code.code as) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=cs.length+vs.length+1 := by change (cs++vs).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,rows⟩ := run C V C false (2*M) (by
    intro d hd; have sm := (len C).2 d hd; change _≤cs.length at sm
    change (Code.code d++(cs++vs)).length+1≤2*M; simp only [List.length_append] <;> omega)
  let yes := C.any (accepts C V)
  let fin := st [.nil] cs vs [] yes
  have last := StackProg.Exec.act finish fin
  simp only [Bool.false_or] at rows
  refine ⟨_,_,StackProg.Exec.seq cut (.seq cp (.seq rows last)),?_,?_⟩
  · change (if o=o ∧ (fin o).head?=none then StackAct.push Sym.stop else .keep).apply (fin o) = _
    change _ = [if yes then Sym.one else .stop]
    cases e : yes <;> simp [fin,st,bank,o,e,StackAct.apply]
  · have dslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have bound := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show C.length≤M by have := (len C).1; change _≤cs.length at this <;> omega)) 1)
    rw [show (26100*(2*M)^4+2)*M=417600*M^5+2*M by rw [Nat.mul_pow,Nat.add_mul,← Nat.mul_assoc,Nat.mul_assoc 417600,← Nat.pow_succ]] at bound
    have mono : M≤M^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤5)
    change 6*ds.length+8+1+(6*cs.length+3+1+(n+1+1))≤830000*M^5
    omega

theorem in_P : langOf (fun x : List ℕ × List (List ℕ) =>
    ∃ d∈x.1, WeakCondorcet x.1.toFinset x.2 d) ∈ P Sym := by
  apply FlagLanguage.in_P _ (fun x => x.1.any (accepts x.1 x.2)) _ polytime
  intro x
  simp only [List.any_eq_true,accepts,WeakCondorcetCode.accepts_iff]
end VHC.WeakWinnerExists


namespace VHC.YoungControl.ProfileCount
open CookPvsNP
private def st (w : List Sym) (k : ℕ) (j : Bool) := if j then Code.code k else w
private def live (h : Bool → Option Sym) := decide (h false ≠ some Sym.nil)
private def row (h : Bool → Option Sym) := decide (h false = some Sym.cons)
private def bump (count : Bool) (_ : Bool → Option Sym) (j : Bool) : StackAct Sym :=
  if j then if count then .push .one else .keep else .pop
private def body (b : Bool) : StackProg Bool Sym :=
  .seq (popProg false) (.seq (.loop live (popProg false)) (.act (bump b)))
private def block (b : Bool) : StackProg Bool Sym := .seq (.loop row (body b)) (popProg false)

private theorem skip (pre tail : List Sym) (k : ℕ) (h : Sym.nil ∉ pre) :
    (StackProg.loop live (popProg false)).Exec (st (pre ++ .nil::tail) k) (st (.nil::tail) k) (3*pre.length+1) := by
  induction pre with
  | nil => exact .loopFalse (by rfl)
  | cons x xs ih =>
    have hx : x ≠ .nil := by intro he; subst x; simp at h
    have q := (stack_basic_macros false (st ((x::xs) ++ .nil::tail) k)).2.1
    have eq : Function.update (st ((x::xs) ++ .nil::tail) k) false (xs ++ .nil::tail) = st (xs ++ .nil::tail) k := by
      funext j; cases j <;> rfl
    change (popProg false).Exec _ (Function.update _ false (xs ++ .nil::tail)) 1 at q
    rw [eq] at q
    have e := StackProg.Exec.loopTrue (test := live) (by simpa [st,live] using hx) q (ih (fun e => h (List.mem_cons_of_mem _ e)))
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

private theorem run (b : Bool) (ls : List (List ℕ)) (tail : List Sym) (k : ℕ) :
    ∃ n ≤ 10*(Code.code ls).length+3, (block b).Exec (st (Code.code ls ++ tail) k)
      (st tail (if b then k+ls.length else k)) n := by
  have lp (xs : List (List ℕ)) (m : ℕ) :
      ∃ n ≤ 10*(Code.code xs).length, (StackProg.loop row (body b)).Exec (st (Code.code xs ++ tail) m)
        (st (.nil::tail) (if b then m+xs.length else m)) n := by
    induction xs generalizing m with
    | nil => cases b <;> exact ⟨1,by decide,.loopFalse (by rfl)⟩
    | cons x xs ih =>
      let pre := x.flatMap (fun a => Sym.cons :: Code.code a)
      let rest := Code.code xs ++ tail
      have free : Sym.nil ∉ pre := by simp [pre,Code.code]
      have shape : Code.code (x::xs) = .cons :: (pre ++ .nil :: Code.code xs) := by simp [pre,Code.code,List.append_assoc]
      let src := st (.cons :: (pre ++ .nil::rest)) m
      have pop := (stack_basic_macros false src).2.1
      have ep : Function.update src false (src false).tail = st (pre ++ .nil::rest) m := by funext j; cases j <;> rfl
      rw [ep] at pop
      let m' := if b then m+1 else m
      have act : (StackProg.act (bump b)).Exec (st (.nil::rest) m) (st rest m') 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases b <;> rfl
      obtain ⟨n,hn,more⟩ := ih m'
      have e := StackProg.Exec.loopTrue (test := row) (show row (fun j => (src j).head?) = true by rfl)
        (StackProg.Exec.seq pop (.seq (skip _ _ _ free) act)) more
      refine ⟨1+(1+1+(3*pre.length+1+1+1))+1+n,?_,?_⟩
      · rw [shape]; simp [Nat.mul_add] at * <;> omega
      · cases b <;> simpa [body,m',shape,src,rest,List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using e
  obtain ⟨n,hn,l⟩ := lp ls k
  let m := if b then k+ls.length else k
  have p : (popProg false).Exec (st (.nil::tail) m) (st tail m) 1 := by
    convert (stack_basic_macros false _).2.1 using 1
    funext j; cases j <;> rfl
  exact ⟨n+1+1,by omega,.seq l p⟩

/-- Select either or both lists of rankings to count their voters. -/
theorem polytime (a b : Bool) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : List (List ℕ) × List (List ℕ), f (Code.code x) =
        Code.code ((if a then x.1.length else 0)+(if b then x.2.length else 0))) ∧
      ∀ w, (¬ ∃ x : List (List ℕ) × List (List ℕ), w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes false true (by decide) (.seq (pushProg true .stop) (.seq (block a) (block b))) _ 18 1
  rintro ⟨ls,rs⟩
  let w := Code.code (ls,rs)
  let ini := fun j : Bool => if j=false then w else []
  have pu := (stack_basic_macros true ini).1 Sym.stop
  have ie : Function.update ini true (.stop :: ini true) = st w 0 := by funext j; cases j <;> rfl
  rw [ie] at pu
  obtain ⟨n,hn,r⟩ := run a ls (Code.code rs) 0
  obtain ⟨k,hk,z⟩ := run b rs [] (if a then 0+ls.length else 0)
  simp only [List.append_nil] at z
  have all := StackProg.Exec.seq pu (.seq r z)
  refine ⟨_,_,all,?_,?_⟩
  · cases a <;> cases b <;> simp [st]
  · change _ ≤ 18*((Code.code ls ++ Code.code rs).length+1)^1
    simp only [pow_one,List.length_append] <;> omega

end VHC.YoungControl.ProfileCount


namespace VHC.BallotMatch
open CookPvsNP

inductive Reg where | pool | demand | backup | mismatch
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {pool,demand,backup,mismatch}
  complete := by intro j; cases j <;> simp

def st (p d b : List Sym) (bad : Bool) : Reg → List Sym
  | .pool => p | .demand => d | .backup => b
  | .mismatch => if bad then [.one] else []

private def live (h : Reg → Option Sym) := decide (h pool ≠ some Sym.nil ∨ h demand ≠ some Sym.nil)

private def advance (h : Reg → Option Sym) : Reg → StackAct Sym
  | .pool => if h pool = some .nil then .keep else .pop
  | .demand => if h demand = some .nil then .keep else .pop
  | .backup => match h demand with | some .nil | none => .keep | some x => .push x
  | .mismatch => if h mismatch=none ∧ h pool ≠ h demand then .push .one else .keep

def scan : StackProg Reg Sym := .loop live (.act advance)

private theorem scan_run (a b : List Sym) (ha : Sym.nil ∉ a) (hb : Sym.nil ∉ b)
    (p d save : List Sym) (bad : Bool) :
    ∃ n ≤ 3*(a.length+b.length)+1, scan.Exec
      (st (a ++ .nil::p) (b ++ .nil::d) save bad)
      (st (.nil::p) (.nil::d) (b.reverse++save) (bad || decide (a≠b))) n := by
  induction a generalizing b save bad with
  | nil =>
    induction b generalizing save bad with
    | nil => exact ⟨1,by decide,by simpa [scan] using (StackProg.Exec.loopFalse (test := live)
        (p := .act advance) (s := st (.nil::p) (.nil::d) save bad) (by rfl))⟩
    | cons y ys ih =>
      have hy : y ≠ .nil := by intro e; subst y; simp at hb
      obtain ⟨n,hn,rest⟩ := ih (fun e => hb (List.mem_cons_of_mem _ e)) (y::save) true
      let s := st (.nil::p) (y::(ys ++ .nil::d)) save bad
      have step : (StackProg.act advance).Exec s (st (.nil::p) (ys ++ .nil::d) (y::save) true) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases bad <;> cases y <;> simp_all [s,st,advance,StackProg.applyAct,StackAct.apply]
      have l := StackProg.Exec.loopTrue (test := live) (by simpa [s,st,live] using hy) step rest
      exact ⟨1+1+1+n,by simp at hn ⊢ <;> omega,by simpa [scan,s,List.reverse_cons,List.append_assoc] using l⟩
  | cons x xs ih =>
    have hx : x ≠ .nil := by intro e; subst x; simp at ha
    have ht : Sym.nil ∉ xs := fun e => ha (List.mem_cons_of_mem _ e)
    cases b with
    | nil =>
      obtain ⟨n,hn,rest⟩ := ih [] ht (by simp) save true
      let s := st (x::(xs ++ .nil::p)) (.nil::d) save bad
      have step : (StackProg.act advance).Exec s (st (xs ++ .nil::p) (.nil::d) save true) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j <;> cases bad <;> simp_all [s,st,advance,StackProg.applyAct,StackAct.apply]
      have l := StackProg.Exec.loopTrue (test := live) (by simp [s,st,live,hx]) step rest
      exact ⟨1+1+1+n,by simp at hn ⊢ <;> omega,by simpa [scan,s] using l⟩
    | cons y ys =>
      have hy : y ≠ .nil := by intro e; subst y; simp at hb
      let flag := bad || decide (x≠y)
      obtain ⟨n,hn,rest⟩ := ih ys ht (fun e => hb (List.mem_cons_of_mem _ e)) (y::save) flag
      let s := st (x::(xs ++ .nil::p)) (y::(ys ++ .nil::d)) save bad
      have step : (StackProg.act advance).Exec s (st (xs ++ .nil::p) (ys ++ .nil::d) (y::save) flag) 1 := by
        convert StackProg.Exec.act _ _ using 1
        funext j; cases j with
        | pool => simp [s,st,advance,StackProg.applyAct,hx,StackAct.apply]
        | demand => simp [s,st,advance,StackProg.applyAct,hy,StackAct.apply]
        | backup => cases y <;> simp_all only [ne_eq,not_true_eq_false] <;> rfl
        | mismatch => cases bad <;> by_cases e : x=y <;> simp [s,st,advance,flag,StackProg.applyAct,StackAct.apply,e]
      have l := StackProg.Exec.loopTrue (test := live) (by simp [s,st,live,hx]) step rest
      refine ⟨1+1+1+n,by simp at hn ⊢ <;> omega,?_⟩
      by_cases e : x=y <;> simp [scan,s,flag,List.reverse_cons,List.append_assoc,e] at l ⊢ <;> exact l

private def finish (_ : Reg → Option Sym) : Reg → StackAct Sym
  | .pool | .demand => .pop | .backup => .push .nil | .mismatch => .keep

private def rewind : StackProg Reg Sym := .branch (fun h => (h mismatch).isSome)
  (transferProg backup (fun j => decide (j=demand))) (transferProg backup (fun _ => false))

def row : StackProg Reg Sym := .seq scan (.seq (.act finish) (.seq rewind (popProg mismatch)))

/-- Consume the next available ballot. A matching requested ballot is consumed;
a mismatch restores its complete code, so later pool entries can still match it. -/
theorem row_run (a b : List Sym) (ha : Sym.nil ∉ a) (hb : Sym.nil ∉ b) (p d : List Sym) :
    ∃ n ≤ 7*(a.length+b.length)+15, row.Exec (st (a ++ .nil::p) (b ++ .nil::d) [] false)
      (st p (if a=b then d else b ++ .nil::d) [] false) n := by
  obtain ⟨n,hn,r⟩ := scan_run a b ha hb p d [] false
  simp only [List.append_nil,Bool.false_or] at r
  let flag := decide (a≠b)
  let s := st (.nil::p) (.nil::d) b.reverse flag
  let t := st p d (.nil :: b.reverse) flag
  have f : (StackProg.act finish).Exec s t 1 := by
    convert StackProg.Exec.act _ _ using 1
    funext j; cases j <;> rfl
  let u := st p (if a=b then d else b ++ .nil::d) [] flag
  have re : rewind.Exec t u (1+(3*(b.length+1)+1)) := by
    by_cases h : a=b
    · have tr := stack_transfer backup (fun _ : Reg => false) t
      have eq : transferStore backup (fun _ => false) t=u := by
        funext j; cases j <;> simp [transferStore,t,u,st,flag,h]
      rw [eq] at tr
      apply StackProg.Exec.branchFalse (by simp [t,st,flag,h])
      simpa [t,st] using tr
    · have tr := stack_transfer backup (fun j : Reg => decide (j=demand)) t
      have eq : transferStore backup (fun j => decide (j=demand)) t=u := by
        funext j; cases j <;> simp [transferStore,t,u,st,flag,h,List.reverse_cons,List.append_assoc]
      rw [eq] at tr
      apply StackProg.Exec.branchTrue (by simp [t,st,flag,h])
      simpa [t,st] using tr
  have pop := (stack_basic_macros mismatch u).2.1
  have e : Function.update u mismatch (u mismatch).tail = st p (if a=b then d else b ++ .nil::d) [] false := by
    funext j; cases j <;> simp [u,st,flag] <;> split <;> rfl
  rw [e] at pop
  exact ⟨_,by omega,StackProg.Exec.seq r (.seq f (.seq re pop))⟩

end VHC.BallotMatch


namespace VHC.ProfileSublist
open CookPvsNP BallotMatch BallotMatch.Reg

private def rowPrefix (v : List ℕ) := Sym.cons :: v.flatMap (fun x => Sym.cons :: Code.code x)
private theorem free (v : List ℕ) : Sym.nil ∉ rowPrefix v := by simp [rowPrefix,Code.code]
private theorem shape (v : List ℕ) (vs : List (List ℕ)) :
    Code.code (v::vs) = rowPrefix v ++ .nil :: Code.code vs := by simp [rowPrefix,Code.code,List.append_assoc]

private theorem inject (a b : List ℕ) : rowPrefix a=rowPrefix b ↔ a=b := by
  constructor
  · intro h
    have e : Code.code a=Code.code b := by
      change a.flatMap _ ++ [Sym.nil] = b.flatMap _ ++ [Sym.nil]
      rw [List.cons.inj h |>.2]
    let r := Parse.listParser Parse.natParser
    have l := (Parse.decode_spec r (Code.code a) a).2 rfl
    have k := (Parse.decode_spec r (Code.code a) b).2 e
    exact Option.some.inj (l.symm.trans k)
  · exact congrArg rowPrefix

private def loadAct (h : Reg → Option Sym) : Reg → StackAct Sym
  | .pool => .pop
  | .backup => match h pool with | some x => .push x | none => .keep
  | _ => .keep

private theorem load_one (x : Sym) (p b : List Sym) :
    (StackProg.act loadAct).Exec (st (x::p) [] b false) (st p [] (x::b) false) 1 := by
  convert StackProg.Exec.act _ _ using 1
  funext j; cases j <;> rfl

private def before (h : Reg → Option Sym) := decide (h pool ≠ some Sym.nil)
private def available (h : Reg → Option Sym) := decide (h pool=some Sym.cons)
private def loadRow : StackProg Reg Sym := .seq (.loop before (.act loadAct)) (.act loadAct)

private theorem load_row (a p b : List Sym) (h : Sym.nil ∉ a) :
    loadRow.Exec (st (a ++ .nil::p) [] b false) (st p [] (.nil :: (a.reverse ++ b)) false) (3*a.length+3) := by
  have aux (a : List Sym) (h : Sym.nil ∉ a) (b : List Sym) :
      (StackProg.loop before (.act loadAct)).Exec (st (a ++ .nil::p) [] b false)
        (st (.nil::p) [] (a.reverse++b) false) (3*a.length+1) := by
    induction a generalizing b with
    | nil => exact .loopFalse (by rfl)
    | cons x xs ih =>
      have hx : x≠.nil := by intro e; subst x; simp at h
      have l := StackProg.Exec.loopTrue (test := before) (by simp [before,st,hx])
        (load_one x (xs ++ .nil::p) b) (ih (fun e => h (List.mem_cons_of_mem _ e)) (x::b))
      simpa [List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using l
  exact StackProg.Exec.seq (aux a h b) (load_one .nil p (a.reverse++b))

private def load : StackProg Reg Sym :=
  .seq (.loop available loadRow) (.seq (.act loadAct) (transferProg backup (fun j => decide (j=demand))))

private theorem load_profile (A : List (List ℕ)) (p : List Sym) :
    ∃ n ≤ 10*(Code.code A).length+10, load.Exec (st (Code.code A ++ p) [] [] false)
      (st p (Code.code A) [] false) n := by
  let payload := fun xs : List (List ℕ) => xs.flatMap (fun a => rowPrefix a ++ [.nil])
  have enc (xs) : Code.code xs = payload xs ++ [.nil] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [shape,ih]; simp [payload,List.append_assoc]
  have aux (xs) (b : List Sym) : ∃ n ≤ 5*(payload xs).length+1, (StackProg.loop available loadRow).Exec
      (st (Code.code xs ++ p) [] b false) (st (.nil::p) [] ((payload xs).reverse++b) false) n := by
    induction xs generalizing b with
    | nil => exact ⟨1,by decide,.loopFalse (by rfl)⟩
    | cons a xs ih =>
      let q := rowPrefix a
      have r := load_row q (Code.code xs ++ p) b (free a)
      obtain ⟨n,hn,rest⟩ := ih (.nil::(q.reverse++b))
      have l := StackProg.Exec.loopTrue (test := available) (by rfl) r rest
      refine ⟨1+(3*q.length+3)+1+n,?_,?_⟩
      · change _ ≤ 5*((rowPrefix a++[Sym.nil])++payload xs).length+1
        simp only [List.length_append,List.length_singleton]; dsimp [q] <;> omega
      · rw [shape]; simpa [payload,q,List.reverse_append,List.append_assoc] using l
  obtain ⟨n,hn,r⟩ := aux A []
  simp only [List.append_nil] at r
  have l := load_one .nil p (payload A).reverse
  let s := st p [] (.nil::(payload A).reverse) false
  have tr := stack_transfer backup (fun j : Reg => decide (j=demand)) s
  have e : transferStore backup (fun j => decide (j=demand)) s = st p (Code.code A) [] false := by
    funext j; cases j <;> simp [transferStore,s,st,enc,List.reverse_cons]
  rw [e] at tr
  refine ⟨_,?_,StackProg.Exec.seq r (.seq l tr)⟩
  rw [enc]; simp [s,st] <;> omega

private def both (h : Reg → Option Sym) := decide (h pool=some Sym.cons ∧ h demand=some Sym.cons)
private def mark (h : Reg → Option Sym) : Reg → StackAct Sym
  | .mismatch => .push (if h demand=some .nil then .one else .stop)
  | _ => .keep

private theorem scan (P A : List (List ℕ)) (M : ℕ) (hm : (Code.code A).length≤M) :
    ∃ dest n, (StackProg.loop both row).Exec (st (Code.code P) (Code.code A) [] false) dest n ∧
      ((dest demand).head?=some .nil ↔ A.Sublist P) ∧ dest mismatch=[] ∧
      n≤(7*M+17)*P.length+7*(Code.code P).length+1 := by
  induction P generalizing A with
  | nil =>
    refine ⟨_,1,.loopFalse (by rfl),?_,rfl,by simp⟩
    cases A <;> simp [st,Code.code]
  | cons v vs ih =>
    cases A with
    | nil => exact ⟨_,1,.loopFalse (by rfl),by simp [st,Code.code],rfl,by omega⟩
    | cons a as =>
      have sl₁ := shape v vs
      have sl₂ := shape a as
      obtain ⟨k,hk,r⟩ := row_run (rowPrefix v) (rowPrefix a) (free _) (free _) (Code.code vs) (Code.code as)
      rw [← sl₁, ← sl₂] at r
      have lens := congrArg List.length sl₂
      simp only [List.length_append,List.length_cons] at lens
      have lp := congrArg List.length sl₁
      simp only [List.length_append,List.length_cons] at lp
      by_cases eq : v=a
      · subst v
        simp only [if_pos rfl] at r
        obtain ⟨t,n,rest,ans,fl,hn⟩ := ih as (by omega)
        have all := StackProg.Exec.loopTrue (test := both) (by rfl) r rest
        exact ⟨t,_,all,ans.trans List.cons_sublist_cons.symm,fl,by simp only [List.length_cons,Nat.mul_succ] <;> omega⟩
      · rw [if_neg (fun h => eq ((inject v a).1 h))] at r
        obtain ⟨t,n,rest,ans,fl,hn⟩ := ih (a::as) hm
        have all := StackProg.Exec.loopTrue (test := both) (by rfl) r rest
        refine ⟨t,_,all,ans.trans ?_,fl,by simp only [List.length_cons,Nat.mul_succ] <;> omega⟩
        rw [List.sublist_cons_iff]; simp [Ne.symm eq]

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List (List ℕ) × List (List ℕ), f (Code.code x)=[if x.1.Sublist x.2 then .one else .stop]) ∧
    ∀ w, (¬∃ x : List (List ℕ) × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes pool mismatch (by decide) (.seq load (.seq (.loop both row) (.act mark))) _ 45 2
  rintro ⟨A,P⟩
  let w := Code.code (A,P)
  let M := w.length+1
  have size : M=(Code.code A).length+(Code.code P).length+1 := by
    change (Code.code A ++ Code.code P).length+1=_; simp
  obtain ⟨k,hk,r⟩ := load_profile A (Code.code P)
  have ini : st (Code.code A ++ Code.code P) [] [] false = fun j => if j=pool then w else [] := by
    funext j; cases j <;> rfl
  rw [ini] at r
  obtain ⟨t,n,rest,ans,fl,hn⟩ := scan P A M (by omega)
  have f := StackProg.Exec.act mark t
  refine ⟨_,_,StackProg.Exec.seq r (.seq rest f),?_,?_⟩
  · simp [StackProg.applyAct,mark,StackAct.apply,fl,ans]
  · have len (xs : List (List ℕ)) : xs.length≤(Code.code xs).length := by
      induction xs with
      | nil => simp
      | cons a xs ih => rw [shape]; simp only [List.length_append,List.length_cons] <;> omega
    have bound := Nat.mul_le_mul_left (7*M+17) (show P.length≤M by have := len P <;> omega)
    rw [show (7*M+17)*M = 7*M^2+17*M by rw [Nat.add_mul,Nat.mul_assoc,← pow_two]] at bound
    have pos : M≤M^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    change k+1+(n+1+1)≤45*M^2
    omega

theorem in_P : langOf (fun x : List (List ℕ) × List (List ℕ) => x.1.Sublist x.2) ∈ P Sym :=
  FlagLanguage.in_P _ (fun x => decide (x.1.Sublist x.2)) (by simp) (by simpa using polytime)

end VHC.ProfileSublist


namespace VHC.YoungControl.Verifier
open CookPvsNP CheckCircuit CheckBool
variable {B δ : Type} [Fintype B] {enc : δ → List B}

theorem count {V : δ → Profile} (v : Typed enc V) : Typed enc (fun s => (V s).length) := by
  obtain ⟨f,hf,yes,_⟩ := ProfileCount.polytime true false
  apply applyCode (out := fun x : Profile × Profile => Code.code x.1.length) (pair v v)
  exact ⟨f,hf,fun x => by simpa using yes x⟩

theorem member {p : δ → ℕ} {C : δ → List ℕ} (pp : Typed enc p) (cc : Typed enc C) : Flag enc (fun s => decide (p s∈C s)) := by
  have h : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × List ℕ, f (Code.code x)=[if OccurrenceCount.accepts false (x.2.count x.1) then .one else .stop]) ∧
      ∀ w, (¬∃ x : ℕ × List ℕ, w=Code.code x) → f w=[] :=
    StackGuard.compile_codes OccurrenceCount.i (.inl .output) (by decide) (OccurrenceCount.machine false)
      _ 75 2 (fun ⟨d,L⟩ => OccurrenceCount.machine_run false d L)
  obtain ⟨f,hf,yes,_⟩ := h
  apply applyCode (out := fun x : ℕ × List ℕ => bit (decide (x.1∈x.2))) (pair pp cc)
  exact ⟨f,hf,fun x => by simpa [OccurrenceCount.accepts,List.count_pos_iff,bit] using yes x⟩

theorem completeVotes {C : δ → List ℕ} {V : δ → Profile} (c : Typed enc C) (v : Typed enc V) :
    Flag enc (fun s => complete (C s) (V s)) := by
  obtain ⟨f,hf,yes,_⟩ := CompleteVotesCode.polytime
  apply applyCode (out := fun x : List ℕ × Profile => bit (complete x.1 x.2)) (pair c v)
  refine ⟨f,hf,fun ⟨C,V⟩ => ?_⟩
  have eq : CompleteVotesCode.profile.test (C,V)=complete C V := Bool.eq_iff_iff.mpr
    ((CompleteVotesCode.correct C V).trans (complete_spec C V).symm)
  simpa only [bit,eq] using yes (C,V)

theorem sublist {V P : δ → Profile} (v : Typed enc V) (p : Typed enc P) : Flag enc (fun s => decide ((V s).Sublist (P s))) := by
  obtain ⟨f,hf,yes,_⟩ := ProfileSublist.polytime
  apply applyCode (out := fun x : Profile × Profile => bit (decide (x.1.Sublist x.2))) (pair v p)
  exact ⟨f,hf,fun x => by simpa [bit] using yes x⟩

theorem weak {p : δ → ℕ} {C : δ → List ℕ} {V : δ → Profile} (pp : Typed enc p) (cc : Typed enc C) (vv : Typed enc V) :
    Flag enc (fun s => WeakCondorcetCode.accepts (p s) (C s) (V s)) := by
  obtain ⟨f,hf,yes,_⟩ := WeakCondorcetCode.polytime
  exact applyCode (out := fun x : ℕ × List ℕ × Profile => bit (WeakCondorcetCode.accepts x.1 x.2.1 x.2.2))
    (pair pp (pair cc vv)) ⟨f,hf,yes⟩

theorem someWeak {C : δ → List ℕ} {V : δ → Profile} (c : Typed enc C) (v : Typed enc V) :
    Flag enc (fun s => (C s).any (fun d => WeakCondorcetCode.accepts d (C s) (V s))) := by
  obtain ⟨f,hf,yes,_⟩ := WeakWinnerExists.polytime
  exact applyCode (out := fun x : List ℕ × Profile => bit (x.1.any (fun d => WeakCondorcetCode.accepts d x.1 x.2)))
    (pair c v) ⟨f,hf,yes⟩

def legal (f : Fields) (A W : Profile) : Bool :=
  f.valid && decide (A.Sublist f.pool) && f.budget A.length && decide (W.Sublist (f.fixed++A)) &&
    WeakCondorcetCode.accepts f.preferred f.candidates W

structure Circuit {X : Type} [Code X] (fields : X → Fields) : Prop where
  build : ∀ {δ : Type} {enc : δ → List CertificateWords.A} {x : δ → X} {A W Z : δ → Profile},
    Typed enc x → Typed enc A → Typed enc W → Typed enc Z →
    Flag enc (fun s => legal (fields (x s)) (A s) (W s)) ∧
    Flag enc (fun s => let f := fields (x s); beats f.candidates (f.fixed++A s) (W s) (Z s))

private theorem core {X : Type} {fields : X → Fields} {x : δ → X} {A W Z : δ → Profile}
    (a : Typed enc A) (w : Typed enc W) (z : Typed enc Z)
    (c : Typed enc (fun s => (fields (x s)).candidates)) (p : Typed enc (fun s => (fields (x s)).preferred))
    (pool : Typed enc (fun s => (fields (x s)).pool)) (post : Typed enc (fun s => (fields (x s)).fixed++A s))
    (ok : Flag enc (fun s => (fields (x s)).valid)) (budget : Flag enc (fun s => (fields (x s)).budget (A s).length)) :
    Flag enc (fun s => legal (fields (x s)) (A s) (W s)) ∧
    Flag enc (fun s => let f := fields (x s); beats f.candidates (f.fixed++A s) (W s) (Z s)) := by
  constructor
  · exact both (both (both (both ok (sublist a pool)) budget) (sublist w post)) (weak p c w)
  · have larger := neg (CheckCircuit.le (count z) (count w))
    have eq (l k : ℕ) : (!(decide (l≤k)))=decide (k<l) := by by_cases h : l≤k <;> simp [h,Nat.not_lt.mpr,Nat.lt_of_not_ge]
    simp only [eq] at larger
    exact both (both larger (sublist z post)) (someWeak c z)

theorem addCircuit : Circuit addFields where
  build := by
    intro δ enc x A W Z xx a w z
    let cs := CheckCircuit.fst xx
    let vv := CheckCircuit.fst (CheckCircuit.snd xx)
    let uu := CheckCircuit.fst (CheckCircuit.snd (CheckCircuit.snd xx))
    let kp := CheckCircuit.snd (CheckCircuit.snd (CheckCircuit.snd xx))
    let k := CheckCircuit.fst kp
    let p := CheckCircuit.snd kp
    exact core (fields := addFields) (x := x) a w z cs p uu (join vv a)
      (both (member p cs) (completeVotes cs (join vv uu))) (CheckCircuit.le (count a) k)

theorem delCircuit : Circuit delFields where
  build := by
    intro δ enc x A W Z xx a w z
    let cs := CheckCircuit.fst xx
    let vv := CheckCircuit.fst (CheckCircuit.snd xx)
    let kp := CheckCircuit.snd (CheckCircuit.snd xx)
    let k := CheckCircuit.fst kp
    let p := CheckCircuit.snd kp
    exact core (fields := delFields) (x := x) a w z cs p vv a
      (both (member p cs) (completeVotes cs vv)) (CheckCircuit.le (count vv) (plus (count a) k))

end VHC.YoungControl.Verifier


namespace VHC.KemenyMembership
open CookPvsNP CheckCircuit GraphWitnessGates GraphProduct ListPrimitives
abbrev Names := List ℕ
abbrev Votes := List Names

def rank (C r : Names) := uniqueB r && subsetB r C && subsetB C r
theorem rank_spec (C r : Names) : rank C r ↔ IsRanking C.toFinset r := by
  have inc (s t : Names) : subsetB s t ↔ s.toFinset⊆t.toFinset := by
    change subsetB s t ↔ ∀ ⦃a⦄, a∈s.toFinset → a∈t.toFinset
    simp only [subsetB,List.all_eq_true,decide_eq_true_eq,List.mem_toFinset]
  have unique : uniqueB r ↔ r.Nodup := by simp [uniqueB,List.nodup_iff_count_eq_one]
  simp only [rank,Bool.and_eq_true,inc,unique,IsRanking]
  constructor
  · rintro ⟨⟨h,ab⟩,ba⟩; exact ⟨h,Finset.Subset.antisymm ab ba⟩
  · rintro ⟨h,e⟩; exact ⟨⟨h,e.le⟩,e.ge⟩

def first (r : Names) (p : ℕ) := !r.isEmpty && decide (r.headD 0=p)
theorem first_spec (r : Names) (p : ℕ) : first r p ↔ r.head?=some p := by cases r <;> simp [first]

theorem rank_length (C r : Names) (h : IsRanking C.toFinset r) : (Code.code r).length≤(Code.code C).length := by
  have sub : r⊆C := by intro a ha; have e : a∈r.toFinset := List.mem_toFinset.mpr ha; rw [h.2] at e; simpa using e
  obtain ⟨l,pr,sl⟩ := List.subperm_of_subset h.1 sub
  let payload := fun (a : ℕ) => Sym.cons :: Code.code a
  have eq := (pr.flatMap (f := payload) (g := payload) (fun _ _ => List.Perm.refl _)).length_eq
  have le := (sl.flatMap payload).length_le
  change (r.flatMap payload++[_]).length ≤ (C.flatMap payload++[_]).length
  simp only [List.length_append,List.length_singleton]
  omega

variable {X A : Type} [Code X] [Code A] [CodeScan.HasReader X] [CodeScan.HasReader A]
structure Machine (ok : X → A → Bool) (cands : X → A → Names) (votes : X → A → Votes) (p : X → ℕ) : Prop where
  build : ∀ {δ : Type} {enc : δ → List CertificateWords.A} {x : δ → X} {a : δ → A},
    Typed enc x → Typed enc a → Flag enc (fun s => ok (x s) (a s)) ∧ Typed enc (fun s => cands (x s) (a s)) ∧
      Typed enc (fun s => votes (x s) (a s)) ∧ Typed enc (fun s => p (x s))

variable (ok : X → A → Bool) (cands : X → A → Names) (votes : X → A → Votes) (p : X → ℕ)
private def legal (x : X) (y : A × Names) :=
  ok x y.1 && rank (cands x y.1) y.2 && first y.2 (p x)
private def beats (x : X) (y : A × Names) (z : Names) :=
  rank (cands x y.1) z && !(decide (kemenyScore (votes x y.1) y.2≤kemenyScore (votes x y.1) z))
private theorem circuit (m : Machine ok cands votes p) :
    TypedCertificates.Circuit (legal ok cands p) (beats cands votes) := by
  intro δ enc x y z xx yy zz
  let a := CheckCircuit.fst yy
  let r := CheckCircuit.snd yy
  obtain ⟨good,C,V,pp⟩ := m.build xx a
  have valid {f : δ → Names} (ff : Typed enc f) : Flag enc (fun s => rank (cands (x s) (y s).1) (f s)) :=
    both (both (nodup ff) (subset ff C)) (subset C ff)
  obtain ⟨hd,_⟩ := split r 0
  have top := both (nonempty r) (GraphProduct.eql hd pp)
  exact ⟨both (both good (valid r)) top, both (valid zz) (neg (le (KemenyScoreCode.score V r) (KemenyScoreCode.score V zz)))⟩

theorem upper (P : X → Prop) (px : Parse.Parser X) (pa : Parse.Parser A) (x0 : X) (a0 : A)
    (m : Machine ok cands votes p)
    (base : ∀ x : X, 2≤(Code.code x).length)
    (rankBound : ∀ x a, ok x a=true → (Code.code (cands x a)).length≤(Code.code x).length)
    (eqP : ∀ x, P x ↔ ∃ a, (Code.code a).length≤(Code.code x).length ∧ ok x a=true ∧
      KemenyWinner (cands x a).toFinset (votes x a) (p x))
    (forget : ∀ x a, ok x a=true → KemenyWinner (cands x a).toFinset (votes x a) (p x) → P x) :
    langOf P ∈ BudgetCoreExchange.Sigma2P Sym := by
  let nr := Parse.listParser Parse.natParser
  apply TypedCertificates.upper px (Parse.prodParser pa nr) nr x0 (a0,[]) [] (legal ok cands p) (beats cands votes)
    P 2 (circuit ok cands votes p m)
  intro x
  let N := (Code.code x).length
  have double : N+N≤N^2 := by
    have h := Nat.mul_le_mul_right N (base x)
    simpa [N,pow_two,two_mul] using h
  constructor
  · intro hx
    obtain ⟨a,alen,valid,r,rr,top,minimal⟩ := (eqP x).1 hx
    have rlen := (rank_length _ _ rr).trans (rankBound x a valid)
    refine ⟨(a,r),?_,?_,?_⟩
    · change (Code.code a++Code.code r).length≤_; rw [List.length_append]; exact (Nat.add_le_add alen rlen).trans double
    · simp [legal,valid,(rank_spec ..).2 rr,(first_spec ..).2 top]
    · intro z hz
      by_cases rz : rank (cands x a) z
      · simp [beats,rz,minimal z ((rank_spec ..).1 rz)]
      · simp [beats,rz]
  · rintro ⟨⟨a,r⟩,_,good,max⟩
    obtain ⟨⟨ha,hr⟩,hp⟩ := (show (ok x a=true ∧ rank (cands x a) r=true) ∧ first r (p x)=true by simpa only [legal,Bool.and_eq_true] using good)
    apply forget x a ha
    refine ⟨r,(rank_spec ..).1 hr,(first_spec ..).1 hp,?_⟩
    intro z rz
    have zs := (rank_length _ _ rz).trans (rankBound x a ha)
    have h := max z (show (Code.code z).length≤N^2 by change _≤N at zs <;> omega)
    simpa [beats,(rank_spec ..).2 rz] using h
end VHC.KemenyMembership


namespace VHC.IndexedLists
open CookPvsNP CheckCircuit ListPrimitives GraphProduct ListTransforms
variable {B δ α : Type} [Fintype B] {enc : δ → List B} [Code α] [CodeScan.HasReader α] [Inhabited α]
theorem length {l : δ → List α} (h : Typed enc l) : Typed enc (fun s => (l s).length) := by
  have m := mapList (fun (_ : α) => (0 : ℕ)) (constOn (source α) (Code.code (0 : ℕ))) h
  simpa only [List.length_map] using GraphWitnessGates.length m

theorem getD {l : δ → List α} {i : δ → ℕ} (h : Typed enc l) (idx : Typed enc i) (base : α) :
    Typed enc (fun s => (l s).getD (i s) base) := by
  have drop (n : ℕ) (l : List α) : List.tail^[n] l=l.drop n := by
    induction n generalizing l with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply,ih]; cases l <;> simp
  have small (n : ℕ) (l : List α) (j : ℕ) (_ : j≤n) :
      (Code.code (List.tail^[j] l)).length+1≤1*((Code.code (n,l)).length+1)^1 := by
    rw [drop]; have sub := (List.drop_sublist j l).flatMap (fun x => Sym.cons::Code.code x)
    have le := sub.length_le
    change (_++[_]).length+1≤1*((Code.code n++(_++[_])).length+1)^1
    simp only [List.length_append,List.length_singleton,Nat.one_mul,pow_one] <;> omega
  obtain ⟨_,tail⟩ := split (source (List α)) base
  obtain ⟨f,hf,spec,_⟩ := BoundedIteration.polytime List.tail tail 1 1 small
  have result := applyCode (out := fun z : ℕ × List α => Code.code (List.tail^[z.1] z.2)) (pair idx h) ⟨f,hf,spec⟩
  have hd := (split result base).1
  have get (l : List α) (j : ℕ) : (l.drop j).headD base=l.getD j base := by
    induction j generalizing l with
    | zero => cases l <;> rfl
    | succ j ih => cases l with | nil => rfl | cons a l => exact ih l
  simpa only [drop,get] using hd
end VHC.IndexedLists


namespace VHC.DodgsonProfiles
open CookPvsNP KemenyMembership YoungControl
theorem swap_score (v w : Names) : swapDist v w=kemenyScore [w] v := by
  have row (a : ℕ) (t : Names) :
      (t.filter (fun b => decide (Prefers w b a))).length=(t.map (fun b => margin [w] b a)).sum := by
    induction t with
    | nil => rfl
    | cons b t ih =>
      by_cases h : Prefers w b a
      · have z : margin [w] b a=1 := by simp [margin,h]
        simp [h,List.filter_cons,z,ih,Nat.add_comm]
      · have z : margin [w] b a=0 := by simp [margin,h]
        simp [h,List.filter_cons,z,ih]
  induction v with
  | nil => rfl
  | cons a t ih => rw [swapDist,kemenyScore,row,ih]
def cost (V W : Votes) :=
  ((List.range (min V.length W.length)).map (fun i => kemenyScore [W.getD i []] (V.getD i []))).sum
theorem cost_eq (V W : Votes) : cost V W=(List.zipWith swapDist V W).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hl : i < min V.length W.length := by simpa using h₁
    have hv := lt_of_lt_of_le hl (min_le_left ..)
    have hw := lt_of_lt_of_le hl (min_le_right ..)
    simp [List.getElem_zipWith, List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv,List.getElem?_eq_getElem hw,swap_score]
def reachable (C : Names) (V W : Votes) := decide (V.length=W.length) && CheckBool.complete C W
private theorem perm_of_rank {C : Finset ℕ} {a b : Names} (ha : IsRanking C a) (hb : IsRanking C b) : a.Perm b := by
  apply (List.perm_ext_iff_of_nodup ha.1 hb.1).2
  intro i
  have e := ha.2.trans hb.2.symm
  simpa using (Finset.ext_iff.mp e i)
theorem reachable_spec (C : Names) (V W : Votes) (ok : CompleteVotes C.toFinset V) :
    reachable C V W ↔ SwapsTo V W (cost V W) := by
  rw [reachable,Bool.and_eq_true,decide_eq_true_eq,CheckBool.complete_spec]
  constructor
  · rintro ⟨len,complete⟩
    exact ⟨len.symm,fun i hi hj => perm_of_rank (complete _ (List.get_mem ..)) (ok _ (List.get_mem ..)),(cost_eq ..).symm⟩
  · rintro ⟨len,perm,_⟩
    refine ⟨len.symm,?_⟩
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    have i : j.val < V.length := len ▸ j.isLt
    have p := perm j.val i j.isLt
    have r := ok _ (List.get_mem V ⟨j.val,i⟩)
    refine ⟨p.nodup_iff.mpr r.1,?_⟩
    rw [←r.2]; ext a; simpa only [List.mem_toFinset] using (p.mem_iff (a:=a))
theorem restricted_complete {C D : Finset ℕ} {V : Votes} (ok : CompleteVotes D V) (sub : C⊆D) :
    CompleteVotes C (V.map (restrict C)) := by
  rintro _ h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have ⟨nod,eq⟩ := ok v hv
  refine ⟨nod.filter _,?_⟩
  ext a
  simp only [restrict,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun ha => ⟨List.mem_toFinset.mp (eq.symm ▸ sub ha),ha⟩⟩
end VHC.DodgsonProfiles


namespace VHC.DodgsonGains
open KemenyMembership

/-- Opponents that initially precede the candidate and that he passes in the new ballot. -/
def gained (p : ℕ) (v w : Names) := v.filter (fun a => decide (Prefers v a p ∧ Prefers w p a))

theorem tail_pref {a p d : ℕ} {v : Names} (distinct : a∉v) (ne : a≠p) (hd : d∈v) :
    Prefers (a::v) d p ↔ Prefers v d p := by
  have ad : a≠d := by rintro rfl; exact distinct hd
  simp [Prefers,hd,ne.symm,List.idxOf_cons_ne _ ne,List.idxOf_cons_ne _ ad]
theorem split_gained {a p : ℕ} {v w : Names} (distinct : a∉v) (ne : a≠p) :
    gained p (a::v) w = (if p∈v ∧ Prefers w p a then [a] else []) ++ gained p v w := by
  have head : Prefers (a::v) a p ↔ p∈v := by simp [Prefers,ne.symm,List.idxOf_cons_ne _ ne]
  have tail : v.filter (fun d => decide (Prefers (a::v) d p ∧ Prefers w p d)) = gained p v w := by
    apply List.filter_congr; intro d hd; simp [tail_pref distinct ne hd]
  by_cases h : p∈v ∧ Prefers w p a <;> simp [gained,List.filter_cons,head,h] at tail ⊢ <;> exact tail

theorem gain_le_cost (p : ℕ) (v w : Names) (nod : v.Nodup) : (gained p v w).length ≤ swapDist v w := by
  induction v with
  | nil => simp [gained,swapDist]
  | cons a v ih =>
    obtain ⟨abs,nd⟩ := List.nodup_cons.mp nod
    by_cases e : a=p
    · subst a
      have none (d : ℕ) : ¬Prefers (p::v) d p := by simp [Prefers]
      simp [gained,none]
    · rw [split_gained abs e,swapDist,List.length_append]
      have tailCost := ih nd
      by_cases h : p∈v ∧ Prefers w p a
      · have non : p∈v.filter (fun b => decide (Prefers w b a)) :=
          List.mem_filter.mpr ⟨h.1,decide_eq_true h.2⟩
        have pos := List.length_pos_of_mem non
        simp only [if_pos h,List.length_singleton] <;> omega
      · simp only [if_neg h,List.length_nil,Nat.zero_add] <;> omega

/-- A ballot permutation can increase the pairwise tally only by passing this opponent. -/
theorem gain_indicator (p d : ℕ) {v w : Names} (perm : w.Perm v) (ne : p≠d) :
    (if Prefers w p d then 1 else 0) ≤ (if Prefers v p d then 1 else 0) +
      (if d∈gained p v w then 1 else 0) := by
  by_cases after : Prefers w p d
  · by_cases before : Prefers v p d
    · simp [after,before]
    · have hp := perm.mem_iff.mp after.1
      have hd := perm.mem_iff.mp after.2.1
      have lt : v.idxOf d < v.idxOf p := by
        have neq : v.idxOf p≠v.idxOf d := fun h => ne ((List.idxOf_inj hp).1 h)
        have nlt : ¬v.idxOf p < v.idxOf d := fun h => before ⟨hp,hd,h⟩
        omega
      have g : d∈gained p v w := List.mem_filter.mpr ⟨hd,decide_eq_true ⟨⟨hd,hp,lt⟩,after⟩⟩
      simp [after,before,g]
  · simp [after]
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
private theorem head_pref {a b : ℕ} {t : Names} (ne : a≠b) (hb : b∈t) :
    Prefers (a::t) a b := by simp [Prefers,hb,List.idxOf_cons_ne _ ne]
private theorem embed {a b c : ℕ} {t : Names} (abs : c∉t) (h : Prefers t a b) : Prefers (c::t) a b :=
  (tail_pref abs (fun e => abs (e.symm ▸ h.2.1)) h.1).2 h

/-- If every pair that changes order changes in favor of the designated candidate, the swaps cost exactly the number of gained opponents. -/
theorem pure_cost (p : ℕ) (v w : Names) (nd : v.Nodup)
    (only : ∀ a b, Prefers v a b → Prefers w b a → b=p) :
    swapDist v w=(gained p v w).length := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨abs,nod⟩ := List.nodup_cons.mp nd
    have recCost := ih nod (fun u b f g => only u b (embed abs f) g)
    have all (b : ℕ) (hb : b∈t) (g : Prefers w b a) : b=p :=
      only a b (head_pref (fun e => abs (e.symm ▸ hb)) hb) g
    have eq : t.filter (fun b => decide (Prefers w b a)) =
        if p∈t ∧ Prefers w p a then [p] else [] := by
      by_cases good : p∈t ∧ Prefers w p a
      · rw [if_pos good]
        let xs := t.filter (fun b => decide (Prefers w b a))
        have perm : xs.Perm [p] := by
          apply (List.perm_ext_iff_of_nodup (nod.filter _) (List.nodup_singleton p)).2
          intro b
          constructor
          · intro h; obtain ⟨hb,g⟩ := List.mem_filter.mp h
            exact List.mem_singleton.mpr (all b hb (of_decide_eq_true g))
          · rintro h; obtain rfl := List.mem_singleton.mp h
            exact List.mem_filter.mpr ⟨good.1,decide_eq_true good.2⟩
        exact List.perm_singleton.mp perm
      · rw [if_neg good]; apply List.eq_nil_iff_forall_not_mem.mpr
        intro b h
        obtain ⟨hb,g⟩ := List.mem_filter.mp h
        obtain rfl := all _ hb (of_decide_eq_true g)
        exact good ⟨hb,of_decide_eq_true g⟩
    rw [swapDist,eq,recCost]
    by_cases ap : a=p
    · subst a
      have none (b : ℕ) : ¬Prefers (p::t) b p := by simp [Prefers]
      have absent (b : ℕ) : ¬Prefers t b p := fun h => abs h.2.1
      simp [gained,abs,none,absent]
    · rw [split_gained abs ap,List.length_append]
      split <;> rfl
end VHC.DodgsonGains


/- The ranking and vertex-cover lemmas below are from the accepted public proof
   of VHC.Kem.kem_correct (theorem db008ee1-b26e-560f-8024-cd3ee2637819). -/

/-! McGarvey elections: Kemeny score = constant + 2 · (number of backward arcs). -/

namespace VHC.Kem

/-- For a duplicate-free list, `Prefers` is the pair-sublist relation. -/
lemma prefers_iff {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hab : a ≠ b) :
    Prefers l a b ↔ [a, b].Sublist l := by
  induction l with
  | nil => simp [Prefers]
  | cons c t ih =>
    rw [List.nodup_cons] at hl
    by_cases hca : c = a
    · subst hca
      have : ¬ [c, b].Sublist t := fun h => hl.1 (h.subset (by simp))
      simp only [Prefers, List.mem_cons, true_or, List.idxOf_cons_self, true_and]
      constructor
      · rintro ⟨hb, h⟩
        rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact List.cons_sublist_cons.2 (List.singleton_sublist.2 hb)
      · intro h
        refine ⟨?_, ?_⟩
        · rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
          · exact Or.inr (h.subset (by simp))
          · simp at hr; obtain ⟨-, rfl⟩ := hr; exact Or.inr (h.subset (by simp))
        · rw [List.idxOf_cons_ne t hab]; exact Nat.succ_pos _
    · by_cases hcb : c = b
      · subst hcb
        simp only [Prefers, List.idxOf_cons_self, Nat.not_lt_zero, and_false, false_iff]
        intro h
        rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
        · exact hl.1 (h.subset (by simp))
        · simp at hr; exact hab hr.1
      · simp only [Prefers, List.mem_cons, List.idxOf_cons_ne _ hca, List.idxOf_cons_ne _ hcb,
          Nat.succ_lt_succ_iff]
        rw [List.sublist_cons_iff]
        constructor
        · rintro ⟨ha, hb, h⟩
          refine Or.inl ((ih hl.2).1 ⟨ha.resolve_left (Ne.symm hca), hb.resolve_left (Ne.symm hcb), h⟩)
        · rintro (h | ⟨r, hr, h⟩)
          · obtain ⟨ha, hb, h⟩ := (ih hl.2).2 h
            exact ⟨Or.inr ha, Or.inr hb, h⟩
          · simp at hr; exact absurd hr.1 (Ne.symm hca)

/-- Sum over the ordered pairs `(a, b)` of a list with `a` before `b`. -/
def psum (φ : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | a :: t => (t.map (φ a)).sum + psum φ t

lemma psum_add (φ ψ : ℕ → ℕ → ℤ) (r : List ℕ) :
    psum (fun a b => φ a b + ψ a b) r = psum φ r + psum ψ r := by
  induction r with
  | nil => simp [psum]
  | cons a t ih => simp only [psum, List.sum_map_add, ih]; ring

lemma psum_zero (r : List ℕ) : psum (fun _ _ => 0) r = 0 := by
  induction r with
  | nil => simp [psum]
  | cons a t ih => simp [psum, ih]

lemma psum_list_sum {ι : Type} (A : List ι) (φ : ι → ℕ → ℕ → ℤ) (r : List ℕ) :
    psum (fun a b => (A.map fun e => φ e a b).sum) r = (A.map fun e => psum (φ e) r).sum := by
  induction A with
  | nil => simpa using psum_zero r
  | cons e A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [psum_add, ih]

lemma psum_congr {φ ψ : ℕ → ℕ → ℤ} {r : List ℕ} (hr : r.Nodup)
    (h : ∀ a ∈ r, ∀ b ∈ r, a ≠ b → φ a b = ψ a b) : psum φ r = psum ψ r := by
  induction r with
  | nil => rfl
  | cons c t ih =>
    rw [List.nodup_cons] at hr
    simp only [psum]
    congr 1
    · congr 1
      refine List.map_congr_left fun b hb => h c (by simp) b (by simp [hb]) ?_
      rintro rfl; exact hr.1 hb
    · exact ih hr.2 fun a ha b hb hab => h a (by simp [ha]) b (by simp [hb]) hab

/-- The indicator pair sum of a single ordered pair `(x, y)`: `1` iff `x` comes before `y`. -/
lemma psum_ind {r : List ℕ} (hr : r.Nodup) (x y : ℕ) (hxy : x ≠ y) :
    psum (fun a b => if a = x ∧ b = y then 1 else 0) r = if [x, y].Sublist r then 1 else 0 := by
  induction r with
  | nil => simp [psum]
  | cons c t ih =>
    rw [List.nodup_cons] at hr
    simp only [psum, ih hr.2]
    by_cases hcx : c = x
    · subst hcx
      have hs : (t.map fun b => if c = c ∧ b = y then (1 : ℤ) else 0).sum = if y ∈ t then 1 else 0 := by
        simp only [true_and]
        clear ih
        induction t with
        | nil => simp
        | cons d t ih2 =>
          rw [List.nodup_cons] at hr
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          rw [ih2 ⟨fun h => hr.1 (by simp [h]), hr.2.2⟩]
          by_cases hd : d = y
          · subst hd; simp [hr.2.1]
          · simp [hd, Ne.symm hd]
      have h2 : ¬ [c, y].Sublist t := fun h => hr.1 (h.subset (by simp))
      rw [hs, if_neg h2]
      simp only [List.cons_sublist_cons, List.singleton_sublist]
      split_ifs <;> simp
    · have hs : (t.map fun b => if c = x ∧ b = y then (1 : ℤ) else 0).sum = 0 := by simp [hcx]
      rw [hs, zero_add]
      congr 1
      apply propext
      rw [List.sublist_cons_iff]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨r, hr', h⟩)
        · exact h
        · simp at hr'; exact absurd hr'.1.symm hcx

lemma psum_one_eq {r r' : List ℕ} (h : r.length = r'.length) :
    psum (fun _ _ => 1) r = psum (fun _ _ => 1) r' := by
  induction r generalizing r' with
  | nil => cases r' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih => cases r' with
    | nil => simp at h
    | cons a' t' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [psum, List.map_const', List.sum_replicate, ih h, h]


/-! ### Positions in duplicate-free lists -/

lemma prefers_asymm {l : List ℕ} {a b : ℕ} (h : Prefers l a b) : ¬ Prefers l b a :=
  fun h' => lt_asymm h.2.2 h'.2.2

lemma prefers_total {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    Prefers l a b ∨ Prefers l b a := by
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h | h | h
  · exact Or.inl ⟨ha, hb, h⟩
  · exact absurd ((List.idxOf_inj ha).1 h) hab
  · exact Or.inr ⟨hb, ha, h⟩

lemma prefers_reverse {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hab : a ≠ b) :
    Prefers l.reverse a b ↔ Prefers l b a := by
  rw [prefers_iff (List.nodup_reverse.2 hl) hab, prefers_iff hl (Ne.symm hab)]
  rw [show [a, b] = [b, a].reverse from rfl, List.reverse_sublist]

lemma prefers_append_cross {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₂)
    (hb1 : b ∉ l₁) : Prefers (l₁ ++ l₂) a b := by
  refine ⟨List.mem_append_left _ ha, List.mem_append_right _ hb, ?_⟩
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb1]
  have := List.idxOf_lt_length_of_mem ha
  omega

lemma prefers_append_left {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∈ l₁) (hb : b ∈ l₁) :
    Prefers (l₁ ++ l₂) a b ↔ Prefers l₁ a b := by
  simp only [Prefers, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb,
    List.mem_append, ha, hb, true_or, true_and]

lemma prefers_append_right {l₁ l₂ : List ℕ} {a b : ℕ} (ha : a ∉ l₁) (hb : b ∉ l₁) :
    Prefers (l₁ ++ l₂) a b ↔ Prefers l₂ a b := by
  simp only [Prefers, List.idxOf_append_of_notMem ha, List.idxOf_append_of_notMem hb,
    List.mem_append, ha, hb, false_or, Nat.add_lt_add_iff_left]

/-! ### McGarvey votes -/

lemma margin_append (V₁ V₂ : List (List ℕ)) (a b : ℕ) :
    margin (V₁ ++ V₂) a b = margin V₁ a b + margin V₂ a b := by
  simp [margin, List.filter_append]

lemma margin_flatMap {ι : Type} (A : List ι) (f : ι → List (List ℕ)) (a b : ℕ) :
    margin (A.flatMap f) a b = (A.map fun e => margin (f e) a b).sum := by
  induction A with
  | nil => simp [margin]
  | cons e A ih => simp [List.flatMap_cons, margin_append, ih]

lemma margin_pair (V₁ V₂ : List ℕ) (a b : ℕ) :
    margin [V₁, V₂] a b = (if Prefers V₁ a b then 1 else 0) + (if Prefers V₂ a b then 1 else 0) := by
  simp only [margin, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

lemma mem_rest {all : List ℕ} {x y c : ℕ} : c ∈ rest all x y ↔ c ∈ all ∧ c ≠ x ∧ c ≠ y := by
  simp [rest]

/-- The single-arc identity behind McGarvey's construction. -/
lemma pair_identity {all : List ℕ} (hall : all.Nodup) {x y a b : ℕ} (hxy : x ≠ y)
    (ha : a ∈ all) (hb : b ∈ all) (hab : a ≠ b) :
    (margin (pairVotes all (x, y)) b a : ℤ) + (if a = x ∧ b = y then 1 else 0) =
      1 + (if a = y ∧ b = x then 1 else 0) := by
  have hrn : (rest all x y).Nodup := hall.filter _
  have hxr : x ∉ rest all x y := by simp [mem_rest]
  have hyr : y ∉ rest all x y := by simp [mem_rest]
  have hxr' : x ∉ (rest all x y).reverse := by simpa using hxr
  have hyr' : y ∉ (rest all x y).reverse := by simpa using hyr
  have pxy : Prefers [x, y] x y := ⟨by simp, by simp, by simp [List.idxOf_cons_ne _ hxy]⟩
  have npyx : ¬ Prefers [x, y] y x := prefers_asymm pxy
  simp only [pairVotes, margin_pair]
  have hmem : ∀ c ∈ all, c = x ∨ c = y ∨ c ∈ rest all x y := by
    intro c hc
    by_cases h1 : c = x
    · exact Or.inl h1
    · by_cases h2 : c = y
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (mem_rest.2 ⟨hc, h1, h2⟩))
  rcases hmem a ha with rfl | rfl | har <;> rcases hmem b hb with rfl | rfl | hbr
  · exact absurd rfl hab
  · -- a = x, b = y
    rw [if_neg (by rw [prefers_append_left (by simp) (by simp)]; exact npyx),
      if_neg (by rw [prefers_append_right hyr' hxr']; exact npyx)]
    simp [hxy]
  · -- a = x, b ∈ rest
    have h1 : ¬ Prefers ([a, y] ++ rest all a y) b a :=
      prefers_asymm (prefers_append_cross (by simp) hbr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2⟩))
    have h2 : Prefers ((rest all a y).reverse ++ [a, y]) b a :=
      prefers_append_cross (by simpa using hbr) (by simp) hxr'
    rw [if_neg h1, if_pos h2]
    have : b ≠ y := (mem_rest.1 hbr).2.2
    simp [this, (mem_rest.1 hbr).2.1]
  · -- a = y, b = x
    rw [if_pos (by rw [prefers_append_left (by simp) (by simp)]; exact pxy),
      if_pos (by rw [prefers_append_right hxr' hyr']; exact pxy)]
    simp [hxy]
  · exact absurd rfl hab
  · -- a = y, b ∈ rest
    have h1 : ¬ Prefers ([x, a] ++ rest all x a) b a :=
      prefers_asymm (prefers_append_cross (by simp) hbr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2⟩))
    have h2 : Prefers ((rest all x a).reverse ++ [x, a]) b a :=
      prefers_append_cross (by simpa using hbr) (by simp) hyr'
    rw [if_neg h1, if_pos h2]
    simp [(mem_rest.1 hbr).2.1, (mem_rest.1 hbr).2.2]
  · -- a ∈ rest, b = x
    have h1 : Prefers ([b, y] ++ rest all b y) b a :=
      prefers_append_cross (by simp) har (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 har).2.1, (mem_rest.1 har).2.2⟩)
    have h2 : ¬ Prefers ((rest all b y).reverse ++ [b, y]) b a :=
      prefers_asymm (prefers_append_cross (by simpa using har) (by simp) hxr')
    rw [if_pos h1, if_neg h2]
    simp [(mem_rest.1 har).2.1, (mem_rest.1 har).2.2]
  · -- a ∈ rest, b = y
    have h1 : Prefers ([x, b] ++ rest all x b) b a :=
      prefers_append_cross (by simp) har (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(mem_rest.1 har).2.1, (mem_rest.1 har).2.2⟩)
    have h2 : ¬ Prefers ((rest all x b).reverse ++ [x, b]) b a :=
      prefers_asymm (prefers_append_cross (by simpa using har) (by simp) hyr')
    rw [if_pos h1, if_neg h2]
    simp [(mem_rest.1 har).2.1, (mem_rest.1 har).2.2]
  · -- both in rest
    have hba := (mem_rest.1 hbr)
    have haa := (mem_rest.1 har)
    have e1 : Prefers ([x, y] ++ rest all x y) b a ↔ Prefers (rest all x y) b a :=
      prefers_append_right (by simp; exact ⟨hba.2.1, hba.2.2⟩) (by simp; exact ⟨haa.2.1, haa.2.2⟩)
    have e2 : Prefers ((rest all x y).reverse ++ [x, y]) b a ↔ Prefers (rest all x y) a b :=
      (prefers_append_left (by simpa using hbr) (by simpa using har)).trans
        (prefers_reverse hrn (Ne.symm hab))
    rcases prefers_total har hbr hab with h | h
    · rw [if_neg (fun h' => prefers_asymm h (e1.1 h')), if_pos (e2.2 h)]
      simp [haa.2.1, haa.2.2]
    · rw [if_pos (e1.2 h), if_neg (fun h' => prefers_asymm h (e2.1 h'))]
      simp [haa.2.1, haa.2.2]


/-! ### The score formula -/

/-- Number of arcs going forward (`fwd`) or backward (`back`) in a ranking. -/
def fwd (A : List (ℕ × ℕ)) (r : List ℕ) : ℕ := (A.filter fun e => decide (Prefers r e.1 e.2)).length
def back (A : List (ℕ × ℕ)) (r : List ℕ) : ℕ := (A.filter fun e => decide (Prefers r e.2 e.1)).length

lemma kemenyScore_cast (V : List (List ℕ)) (r : List ℕ) :
    (kemenyScore V r : ℤ) = psum (fun a b => (margin V b a : ℤ)) r := by
  induction r with
  | nil => simp [kemenyScore, psum]
  | cons a t ih =>
    simp only [kemenyScore, psum, Nat.cast_add, ih, Nat.cast_list_sum, List.map_map]
    rfl

lemma arc_identity {all : List ℕ} (hall : all.Nodup) {r : List ℕ} (hr : r.Nodup)
    (hrs : ∀ c ∈ r, c ∈ all) {x y : ℕ} (hxy : x ≠ y) :
    psum (fun a b => (margin (pairVotes all (x, y)) b a : ℤ)) r +
        (if Prefers r x y then 1 else 0) =
      psum (fun _ _ => 1) r + (if Prefers r y x then 1 else 0) := by
  have h1 : (if Prefers r x y then (1 : ℤ) else 0) =
      psum (fun a b => if a = x ∧ b = y then 1 else 0) r := by
    rw [psum_ind hr x y hxy]
    by_cases h : [x, y].Sublist r
    · rw [if_pos h, if_pos ((prefers_iff hr hxy).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((prefers_iff hr hxy).1 h'))]
  have h2 : (if Prefers r y x then (1 : ℤ) else 0) =
      psum (fun a b => if a = y ∧ b = x then 1 else 0) r := by
    rw [psum_ind hr y x (Ne.symm hxy)]
    by_cases h : [y, x].Sublist r
    · rw [if_pos h, if_pos ((prefers_iff hr (Ne.symm hxy)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((prefers_iff hr (Ne.symm hxy)).1 h'))]
  rw [h1, h2, ← psum_add, ← psum_add]
  exact psum_congr hr fun a ha b hb hab =>
    pair_identity hall hxy (hrs a ha) (hrs b hb) hab

/-- McGarvey: `score + fwd = |A| · #pairs + back`. -/
lemma score_formula {all : List ℕ} (hall : all.Nodup) (A : List (ℕ × ℕ))
    (hA : ∀ e ∈ A, e.1 ≠ e.2) {r : List ℕ} (hr : r.Nodup) (hrs : ∀ c ∈ r, c ∈ all) :
    (kemenyScore (mcVotes all A) r : ℤ) + fwd A r = A.length * psum (fun _ _ => 1) r + back A r := by
  rw [kemenyScore_cast]
  induction A with
  | nil => simp [mcVotes, margin, fwd, back, psum_zero]
  | cons e A ih =>
    have he := hA e (by simp)
    have ih' := ih (fun e' he' => hA e' (by simp [he']))
    have hm : psum (fun a b => (margin (mcVotes all (e :: A)) b a : ℤ)) r =
        psum (fun a b => (margin (pairVotes all e) b a : ℤ)) r +
          psum (fun a b => (margin (mcVotes all A) b a : ℤ)) r := by
      rw [← psum_add]
      congr 1; funext a b
      simp [mcVotes, List.flatMap_cons, margin_append]
    have ha := arc_identity hall hr hrs he
    rw [hm]
    simp only [fwd, back, List.filter_cons, List.length_cons] at ih' ⊢
    split_ifs at ha ⊢ with hf hb hb <;> simp_all <;> push_cast <;> linarith

lemma fwd_add_back {A : List (ℕ × ℕ)} (hA : ∀ e ∈ A, e.1 ≠ e.2) {r : List ℕ} :
    fwd A r + back A r = (A.filter fun e => decide (e.1 ∈ r ∧ e.2 ∈ r)).length := by
  induction A with
  | nil => simp [fwd, back]
  | cons e A ih =>
    have he := hA e (by simp)
    have ih' := ih (fun e' he' => hA e' (by simp [he']))
    simp only [fwd, back, List.filter_cons] at ih' ⊢
    by_cases hin : e.1 ∈ r ∧ e.2 ∈ r
    · rcases prefers_total hin.1 hin.2 he with h | h
      · have h' := prefers_asymm h
        simp only [h, h', hin, decide_true, decide_false, if_true, if_false,
          List.length_cons, and_self, Bool.false_eq_true]
        omega
      · have h' := prefers_asymm h
        simp only [h, h', hin, decide_true, decide_false, if_true, if_false,
          List.length_cons, and_self, Bool.false_eq_true]
        omega
    · have h1 : ¬ Prefers r e.1 e.2 := fun h => hin ⟨h.1, h.2.1⟩
      have h2 : ¬ Prefers r e.2 e.1 := fun h => hin ⟨h.2.1, h.1⟩
      simp only [h1, h2, hin, decide_false, if_false, Bool.false_eq_true]
      exact ih'

/-- Comparing two rankings of the same candidates in a McGarvey election. -/
lemma score_le_iff {all : List ℕ} (hall : all.Nodup) {A : List (ℕ × ℕ)}
    (hA : ∀ e ∈ A, e.1 ≠ e.2) {C : Finset ℕ} (hC : ∀ c ∈ C, c ∈ all) {r r' : List ℕ}
    (hr : IsRanking C r) (hr' : IsRanking C r') :
    kemenyScore (mcVotes all A) r ≤ kemenyScore (mcVotes all A) r' ↔ back A r ≤ back A r' := by
  have hmem : ∀ l : List ℕ, IsRanking C l → ∀ c ∈ l, c ∈ all := fun l hl c hc =>
    hC c (by rw [← hl.2]; exact List.mem_toFinset.2 hc)
  have f1 := score_formula hall A hA hr.1 (hmem r hr)
  have f2 := score_formula hall A hA hr'.1 (hmem r' hr')
  have hlen : r.length = r'.length := by
    rw [← List.toFinset_card_of_nodup hr.1, ← List.toFinset_card_of_nodup hr'.1, hr.2, hr'.2]
  rw [psum_one_eq hlen] at f1
  have hfb : fwd A r + back A r = fwd A r' + back A r' := by
    rw [fwd_add_back hA, fwd_add_back hA]
    congr 1
    apply List.filter_congr
    intro e _
    have : ∀ c, c ∈ r ↔ c ∈ r' := fun c => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hr.2, hr'.2]
    simp [this]
  have hfb' : ((fwd A r : ℕ) : ℤ) + back A r = fwd A r' + back A r' := by exact_mod_cast hfb
  constructor
  · intro h
    have : (kemenyScore (mcVotes all A) r : ℤ) ≤ kemenyScore (mcVotes all A) r' := by exact_mod_cast h
    have : (back A r : ℤ) ≤ back A r' := by linarith
    exact_mod_cast this
  · intro h
    have : (back A r : ℤ) ≤ back A r' := by exact_mod_cast h
    have : (kemenyScore (mcVotes all A) r : ℤ) ≤ kemenyScore (mcVotes all A) r' := by linarith
    exact_mod_cast this

end VHC.Kem


/-! Karp's vertex cover → feedback arc set graph, in ranking form
(Hemaspaandra–Spakowski–Vogel 2005, Lemma 4.8). -/

namespace VHC.Kem

@[simp] lemma vx_div (v : ℕ) : vx v / 2 = v := by unfold vx <;> omega
@[simp] lemma vp_div (v : ℕ) : vp v / 2 = v := by unfold vp <;> omega
@[simp] lemma vx_inj {a b : ℕ} : vx a = vx b ↔ a = b := by unfold vx <;> omega
@[simp] lemma vp_inj {a b : ℕ} : vp a = vp b ↔ a = b := by unfold vp <;> omega
@[simp] lemma vx_ne_vp (a b : ℕ) : vx a ≠ vp b := by unfold vx vp <;> omega
@[simp] lemma vp_ne_vx (a b : ℕ) : vp a ≠ vx b := by unfold vx vp <;> omega

/-- Current candidates: `v` for `v ∈ S`, `v'` for every `v ∈ U`. -/
def Ccur (U S : Finset ℕ) : Finset ℕ := S.image vx ∪ U.image vp

lemma mem_Ccur {U S : Finset ℕ} {c : ℕ} :
    c ∈ Ccur U S ↔ (∃ v ∈ S, c = vx v) ∨ ∃ v ∈ U, c = vp v := by
  simp [Ccur, eq_comm]

section
variable {U S : Finset ℕ} {E A : List (ℕ × ℕ)}

/-- Hypotheses on the arc list. -/
structure ArcsOK (U : Finset ℕ) (E A : List (ℕ × ℕ)) : Prop where
  nodup : A.Nodup
  shape : ∀ e ∈ A, (∃ v ∈ U, e = (vx v, vp v)) ∨
    ∃ a ∈ U, ∃ b ∈ U, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ e = (vp a, vx b)
  vv : ∀ v ∈ U, (vx v, vp v) ∈ A
  ee : ∀ e ∈ E, e.1 ∈ U → e.2 ∈ U → (vp e.1, vx e.2) ∈ A ∧ (vp e.2, vx e.1) ∈ A

lemma mem_of_ranking {C : Finset ℕ} {r : List ℕ} (hr : IsRanking C r) {c : ℕ} :
    c ∈ r ↔ c ∈ C := by rw [← hr.2, List.mem_toFinset]

/-- Extraction: every ranking yields a vertex cover no larger than its backward arcs. -/
lemma extract (hA : ArcsOK U E A) (hE : Loopless E) (hSU : S ⊆ U) {r : List ℕ}
    (hr : IsRanking (Ccur U S) r) (h : ℕ) :
    ∃ X, IsVertexCover S E X ∧ X.card ≤ back A r ∧
      (r.head? = some (vp h) → h ∈ S → h ∈ X) := by
  classical
  let X : Finset ℕ :=
    ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.filter (· ∈ S)
  have hXmem : ∀ e ∈ A, Prefers r e.2 e.1 → e.1 / 2 ∈ S → e.1 / 2 ∈ X := by
    intro e he hb hs
    simp only [X, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨⟨e, ⟨he, hb⟩, rfl⟩, hs⟩
  have hin : ∀ c, c ∈ r ↔ c ∈ Ccur U S := fun c => mem_of_ranking hr
  have hvx : ∀ v ∈ S, vx v ∈ r := fun v hv => (hin _).2 (mem_Ccur.2 (Or.inl ⟨v, hv, rfl⟩))
  have hvp : ∀ v ∈ U, vp v ∈ r := fun v hv => (hin _).2 (mem_Ccur.2 (Or.inr ⟨v, hv, rfl⟩))
  -- an arc with both endpoints present goes forward unless its source's vertex is in `X`
  have fwd_of : ∀ e ∈ A, e.1 ∈ r → e.2 ∈ r → e.1 / 2 ∈ S → e.1 / 2 ∉ X → Prefers r e.1 e.2 := by
    intro e he h1 h2 hs hX
    have hne : e.1 ≠ e.2 := by
      rcases hA.shape e he with ⟨v, -, rfl⟩ | ⟨a, -, b, -, -, rfl⟩ <;> simp
    rcases prefers_total h1 h2 hne with hp | hp
    · exact hp
    · exact absurd (hXmem e he hp hs) hX
  refine ⟨X, ⟨fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩, ?_, ?_⟩
  · intro e he h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hab : e.1 ≠ e.2 := hE e he
    have hU1 := hSU h1
    have hU2 := hSU h2
    obtain ⟨hab1, hab2⟩ := hA.ee e he hU1 hU2
    have p1 := fwd_of _ (hA.vv _ hU1) (hvx _ h1) (hvp _ hU1) (by simpa using h1) (by simpa using ha)
    have p2 := fwd_of _ hab1 (hvp _ hU1) (hvx _ h2) (by simpa using h1) (by simpa using ha)
    have p3 := fwd_of _ (hA.vv _ hU2) (hvx _ h2) (hvp _ hU2) (by simpa using h2) (by simpa using hb)
    have p4 := fwd_of _ hab2 (hvp _ hU2) (hvx _ h1) (by simpa using h2) (by simpa using hb)
    have := p1.2.2; have := p2.2.2; have := p3.2.2; have := p4.2.2
    simp only at *
    omega
  · calc X.card ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).toFinset.card :=
          Finset.card_filter_le _ _
      _ ≤ ((A.filter fun e => decide (Prefers r e.2 e.1)).map fun e => e.1 / 2).length :=
          List.toFinset_card_le _
      _ = back A r := by simp [back]
  · intro hhead hS
    have hhU := hSU hS
    obtain ⟨t, rfl⟩ : ∃ t, r = vp h :: t := by
      cases r with
      | nil => simp at hhead
      | cons c t => simp at hhead; exact ⟨t, by rw [hhead]⟩
    have hb : Prefers (vp h :: t) (vp h) (vx h) := by
      refine ⟨by simp, hvx h hS, ?_⟩
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (vp_ne_vx h h)]
      exact Nat.succ_pos _
    simpa using hXmem _ (hA.vv h hhU) hb (by simpa using hS)


lemma exists_list_head (P : Finset ℕ) (h : ℕ) :
    ∃ l : List ℕ, l.Nodup ∧ (∀ c, c ∈ l ↔ c ∈ P) ∧ (h ∈ P → l.head? = some h) := by
  classical
  by_cases hh : h ∈ P
  · refine ⟨h :: (P.erase h).toList, ?_, ?_, fun _ => rfl⟩
    · exact List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩
    · intro c
      simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, hc⟩) <;> assumption
      · intro hc; by_cases hch : c = h
        · exact Or.inl hch
        · exact Or.inr ⟨hch, hc⟩
  · exact ⟨P.toList, Finset.nodup_toList _, fun c => Finset.mem_toList, fun h' => absurd h' hh⟩

/-- Construction: a vertex cover `X` yields a ranking with at most `|X|` backward arcs, starting
with `h'` when `h ∈ X`. -/
lemma construct (hA : ArcsOK U E A) (hSU : S ⊆ U) {X : Finset ℕ} (hX : IsVertexCover S E X)
    (h : ℕ) :
    ∃ r, IsRanking (Ccur U S) r ∧ back A r ≤ X.card ∧ (h ∈ X → r.head? = some (vp h)) := by
  classical
  have hXS := hX.1
  obtain ⟨l1, hl1n, hl1m, hl1h⟩ := exists_list_head (X ∪ (U \ S)) h
  let L1 := l1.map vp
  let L2 := (S \ X).toList.map vx
  let L3 := (S \ X).toList.map vp
  let L4 := X.toList.map vx
  let r := L1 ++ (L2 ++ (L3 ++ L4))
  have m1 : ∀ c, c ∈ L1 ↔ ∃ v, (v ∈ X ∨ (v ∈ U ∧ v ∉ S)) ∧ c = vp v := by
    intro c; simp only [L1, List.mem_map, hl1m, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m2 : ∀ c, c ∈ L2 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vx v := by
    intro c; simp only [L2, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m3 : ∀ c, c ∈ L3 ↔ ∃ v, (v ∈ S ∧ v ∉ X) ∧ c = vp v := by
    intro c; simp only [L3, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have m4 : ∀ c, c ∈ L4 ↔ ∃ v, v ∈ X ∧ c = vx v := by
    intro c; simp only [L4, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have vp_inj' : Function.Injective vp := fun a b h => vp_inj.1 h
  have vx_inj' : Function.Injective vx := fun a b h => vx_inj.1 h
  have n1 : L1.Nodup := hl1n.map vp_inj'
  have n2 : L2.Nodup := (Finset.nodup_toList _).map vx_inj'
  have n3 : L3.Nodup := (Finset.nodup_toList _).map vp_inj'
  have n4 : L4.Nodup := (Finset.nodup_toList _).map vx_inj'
  -- disjointness facts
  have d34 : ∀ c ∈ L4, c ∉ L3 := by
    intro c h4 h3; obtain ⟨v, -, rfl⟩ := (m4 c).1 h4; obtain ⟨w, -, hw⟩ := (m3 _).1 h3
    exact vx_ne_vp _ _ hw
  have d2 : ∀ c ∈ L3 ++ L4, c ∉ L2 := by
    intro c hc h2; obtain ⟨v, hv, rfl⟩ := (m2 c).1 h2
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, -, hw⟩ := (m3 _).1 h3; exact vx_ne_vp _ _ hw
    · obtain ⟨w, hw, hw'⟩ := (m4 _).1 h4; rw [vx_inj] at hw'; subst hw'; exact hv.2 hw
  have d1 : ∀ c ∈ L2 ++ (L3 ++ L4), c ∉ L1 := by
    intro c hc h1; obtain ⟨v, hv, rfl⟩ := (m1 c).1 h1
    rcases List.mem_append.1 hc with h2 | hc
    · obtain ⟨w, -, hw⟩ := (m2 _).1 h2; exact vx_ne_vp _ _ hw.symm
    rcases List.mem_append.1 hc with h3 | h4
    · obtain ⟨w, hw, hw'⟩ := (m3 _).1 h3; rw [vp_inj] at hw'; subst hw'
      rcases hv with hv | hv
      · exact hw.2 hv
      · exact hv.2 hw.1
    · obtain ⟨w, -, hw⟩ := (m4 _).1 h4; exact vx_ne_vp _ _ hw.symm
  have nr : r.Nodup := by
    refine List.nodup_append.2 ⟨n1, List.nodup_append.2 ⟨n2, List.nodup_append.2 ⟨n3, n4, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab; exact d34 a hb ha
    · intro a ha b hb hab; subst hab; exact d2 a hb ha
    · intro a ha b hb hab; subst hab; exact d1 a hb ha
  have memr : ∀ c, c ∈ r ↔ c ∈ Ccur U S := by
    intro c
    simp only [r, List.mem_append, m1, m2, m3, m4, mem_Ccur]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · rcases hv with hv | hv
        · exact Or.inr ⟨v, hSU (hXS hv), rfl⟩
        · exact Or.inr ⟨v, hv.1, rfl⟩
      · exact Or.inl ⟨v, hv.1, rfl⟩
      · exact Or.inr ⟨v, hSU hv.1, rfl⟩
      · exact Or.inl ⟨v, hXS hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · by_cases hvX : v ∈ X
        · exact Or.inr (Or.inr (Or.inr ⟨v, hvX, rfl⟩))
        · exact Or.inr (Or.inl ⟨v, ⟨hv, hvX⟩, rfl⟩)
      · by_cases hvX : v ∈ X
        · exact Or.inl ⟨v, Or.inl hvX, rfl⟩
        · by_cases hvS : v ∈ S
          · exact Or.inr (Or.inr (Or.inl ⟨v, ⟨hvS, hvX⟩, rfl⟩))
          · exact Or.inl ⟨v, Or.inr ⟨hv, hvS⟩, rfl⟩
  have hrank : IsRanking (Ccur U S) r := ⟨nr, by ext c; rw [List.mem_toFinset]; exact memr c⟩
  -- forward relations between segments
  have f1 : ∀ a ∈ L1, ∀ b ∈ L2 ++ (L3 ++ L4), Prefers r a b := fun a ha b hb =>
    prefers_append_cross ha hb (d1 b hb)
  have f2 : ∀ a ∈ L2, ∀ b ∈ L3 ++ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_left _ ha)
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 (prefers_append_cross ha hb (d2 b hb))
  have f3 : ∀ a ∈ L3, ∀ b ∈ L4, Prefers r a b := fun a ha b hb => by
    have ha1 : a ∉ L1 := d1 a (List.mem_append_right _ (List.mem_append_left _ ha))
    have hb1 : b ∉ L1 := d1 b (List.mem_append_right _ (List.mem_append_right _ hb))
    have ha2 : a ∉ L2 := d2 a (List.mem_append_left _ ha)
    have hb2 : b ∉ L2 := d2 b (List.mem_append_right _ hb)
    exact (prefers_append_right ha1 hb1).2 ((prefers_append_right ha2 hb2).2
      (prefers_append_cross ha hb (d34 b hb)))
  have hback : ∀ e ∈ A, Prefers r e.2 e.1 → e ∈ X.image fun x => (vx x, vp x) := by
    intro e he hb
    have h2r := (memr _).1 hb.1
    have h1r := (memr _).1 hb.2.1
    rcases hA.shape e he with ⟨v, hvU, rfl⟩ | ⟨a, haU, b, hbU, hab, rfl⟩
    · by_cases hvX : v ∈ X
      · exact Finset.mem_image.2 ⟨v, hvX, rfl⟩
      · exfalso
        have hvS : v ∈ S := by
          rcases mem_Ccur.1 h1r with ⟨w, hw, hw'⟩ | ⟨w, -, hw'⟩
          · simp at hw'; rw [hw']; exact hw
          · exact absurd hw' (vx_ne_vp _ _)
        exact prefers_asymm (f2 _ ((m2 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩) _
          (List.mem_append_left _ ((m3 _).2 ⟨v, ⟨hvS, hvX⟩, rfl⟩))) hb
    · exfalso
      have hbS : b ∈ S := by
        rcases mem_Ccur.1 h2r with ⟨w, hw, hw'⟩ | ⟨w, -, hw'⟩
        · simp at hw'; rw [hw']; exact hw
        · exact absurd hw' (vx_ne_vp _ _)
      have hbseg : vx b ∈ L2 ++ (L3 ++ L4) := by
        by_cases hbX : b ∈ X
        · exact List.mem_append_right _ (List.mem_append_right _ ((m4 _).2 ⟨b, hbX, rfl⟩))
        · exact List.mem_append_left _ ((m2 _).2 ⟨b, ⟨hbS, hbX⟩, rfl⟩)
      by_cases haP : a ∈ X ∨ (a ∈ U ∧ a ∉ S)
      · exact prefers_asymm (f1 _ ((m1 _).2 ⟨a, haP, rfl⟩) _ hbseg) hb
      · push Not at haP
        have haS : a ∈ S := haP.2 haU
        have hbX : b ∈ X := by
          rcases hab with hab | hab
          · exact (hX.2 _ hab haS hbS).resolve_left haP.1
          · exact (hX.2 _ hab hbS haS).resolve_right haP.1
        exact prefers_asymm (f3 _ ((m3 _).2 ⟨a, ⟨haS, haP.1⟩, rfl⟩) _ ((m4 _).2 ⟨b, hbX, rfl⟩)) hb
  refine ⟨r, hrank, ?_, ?_⟩
  · have hsub : (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset ⊆
        X.image fun x => (vx x, vp x) := by
      intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      exact hback e he.1 he.2
    calc back A r = (A.filter fun e => decide (Prefers r e.2 e.1)).toFinset.card := by
          rw [back, List.toFinset_card_of_nodup (hA.nodup.filter _)]
      _ ≤ (X.image fun x => (vx x, vp x)).card := Finset.card_le_card hsub
      _ ≤ X.card := Finset.card_image_le
  · intro hhX
    have : l1.head? = some h := hl1h (Finset.mem_union_left _ hhX)
    cases l1 with
    | nil => simp at this
    | cons c t =>
      simp at this
      subst this
      rfl

/-- **HSV Lemma 4.8 in ranking form.** `ĥ` is in a minimum vertex cover of `(S, E)` iff some
ranking of the current candidates with the fewest backward arcs starts with `ĥ'`. -/
theorem minVC_iff (hA : ArcsOK U E A) (hE : Loopless E) (hSU : S ⊆ U) {h : ℕ} (hh : h ∈ S) :
    InMinVertexCover S E h ↔ ∃ r, IsRanking (Ccur U S) r ∧ r.head? = some (vp h) ∧
      ∀ r', IsRanking (Ccur U S) r' → back A r ≤ back A r' := by
  constructor
  · rintro ⟨X, hX, hhX, hmin⟩
    obtain ⟨r, hr, hb, hhead⟩ := construct hA hSU hX h
    refine ⟨r, hr, hhead hhX, fun r' hr' => ?_⟩
    obtain ⟨Y, hY, hYc, -⟩ := extract hA hE hSU hr' h
    exact hb.trans ((hmin Y hY).trans hYc)
  · rintro ⟨r, hr, hhead, hopt⟩
    obtain ⟨X, hX, hXc, hXh⟩ := extract hA hE hSU hr h
    refine ⟨X, hX, hXh hhead hh, fun Y hY => ?_⟩
    obtain ⟨r', hr', hb', -⟩ := construct hA hSU hY h
    exact hXc.trans ((hopt r' hr').trans hb')

end

end VHC.Kem


/-! Vertex-Cover-Member-Add → Kemeny-CCAC (Karp's digraph + McGarvey's election). -/

namespace VHC.Kem

section
variable {V V' : List ℕ} {E : List (ℕ × ℕ)}

lemma mem_allL {c : ℕ} : c ∈ allL V V' ↔
    (∃ v, v ∈ V ++ V' ∧ c = vx v) ∨ ∃ v, v ∈ V ++ V' ∧ c = vp v := by
  simp only [allL, List.mem_dedup, List.mem_append, Clist, Dlist, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, ⟨hv, -⟩, rfl⟩)
    · exact Or.inl ⟨v, Or.inl hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
    · exact Or.inl ⟨v, Or.inr hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · by_cases hvV : v ∈ V
      · exact Or.inl (Or.inl ⟨v, hvV, rfl⟩)
      · exact Or.inr ⟨v, ⟨hv.resolve_left hvV, hvV⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)

lemma vx_mem_allL {v : ℕ} (hv : v ∈ V ++ V') : vx v ∈ allL V V' := mem_allL.2 (Or.inl ⟨v, hv, rfl⟩)
lemma vp_mem_allL {v : ℕ} (hv : v ∈ V ++ V') : vp v ∈ allL V V' := mem_allL.2 (Or.inr ⟨v, hv, rfl⟩)

lemma arcsOK : ArcsOK (V ++ V').toFinset E (arcs V V' E) where
  nodup := List.nodup_dedup _
  shape := by
    intro e he
    simp only [arcs, List.mem_dedup, List.mem_filter, decide_eq_true_eq, arcBase, List.mem_append,
      List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨he, h1, h2⟩ := he
    rcases he with ⟨v, hv, rfl⟩ | ⟨e', he', rfl | rfl⟩
    · exact Or.inl ⟨v, List.mem_toFinset.2 (List.mem_append.2 hv), rfl⟩
    · right
      have ha : e'.1 ∈ V ++ V' := by
        rcases mem_allL.1 h1 with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
        · exact absurd hw (vp_ne_vx _ _)
        · rw [vp_inj] at hw'; rw [hw']; exact hw
      have hb : e'.2 ∈ V ++ V' := by
        rcases mem_allL.1 h2 with ⟨w, hw, hw'⟩ | ⟨w, -, hw⟩
        · rw [vx_inj] at hw'; rw [hw']; exact hw
        · exact absurd hw (vx_ne_vp _ _)
      exact ⟨e'.1, List.mem_toFinset.2 ha, e'.2, List.mem_toFinset.2 hb, Or.inl he', rfl⟩
    · right
      have ha : e'.2 ∈ V ++ V' := by
        rcases mem_allL.1 h1 with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
        · exact absurd hw (vp_ne_vx _ _)
        · rw [vp_inj] at hw'; rw [hw']; exact hw
      have hb : e'.1 ∈ V ++ V' := by
        rcases mem_allL.1 h2 with ⟨w, hw, hw'⟩ | ⟨w, -, hw⟩
        · rw [vx_inj] at hw'; rw [hw']; exact hw
        · exact absurd hw (vx_ne_vp _ _)
      exact ⟨e'.2, List.mem_toFinset.2 ha, e'.1, List.mem_toFinset.2 hb, Or.inr he', rfl⟩
  vv := by
    intro v hv
    rw [List.mem_toFinset] at hv
    simp only [arcs, List.mem_dedup, List.mem_filter, decide_eq_true_eq, arcBase, List.mem_append,
      List.mem_map]
    exact ⟨Or.inl ⟨v, List.mem_append.1 hv, rfl⟩, vx_mem_allL hv, vp_mem_allL hv⟩
  ee := by
    intro e he h1 h2
    rw [List.mem_toFinset] at h1 h2
    simp only [arcs, List.mem_dedup, List.mem_filter, decide_eq_true_eq, arcBase, List.mem_append,
      List.mem_flatMap, List.mem_cons]
    exact ⟨⟨Or.inr ⟨e, he, Or.inl rfl⟩, vp_mem_allL h1, vx_mem_allL h2⟩,
      ⟨Or.inr ⟨e, he, Or.inr (Or.inl rfl)⟩, vp_mem_allL h2, vx_mem_allL h1⟩⟩

lemma arcs_ne {e : ℕ × ℕ} (he : e ∈ arcs V V' E) : e.1 ≠ e.2 := by
  rcases (arcsOK (V := V) (V' := V') (E := E)).shape e he with ⟨v, -, rfl⟩ | ⟨a, -, b, -, -, rfl⟩
    <;> simp

lemma Ccur_sub_all {S : Finset ℕ} (hS : S ⊆ (V ++ V').toFinset) :
    ∀ c ∈ Ccur (V ++ V').toFinset S, c ∈ allL V V' := by
  intro c hc
  rcases mem_Ccur.1 hc with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact vx_mem_allL (List.mem_toFinset.1 (hS hv))
  · exact vp_mem_allL (List.mem_toFinset.1 hv)

/-- Kemeny winners of the McGarvey election are tops of rankings with fewest backward arcs. -/
lemma kemeny_iff {S : Finset ℕ} (hS : S ⊆ (V ++ V').toFinset) (c : ℕ) :
    KemenyWinner (Ccur (V ++ V').toFinset S) (mcVotes (allL V V') (arcs V V' E)) c ↔
      ∃ r, IsRanking (Ccur (V ++ V').toFinset S) r ∧ r.head? = some c ∧
        ∀ r', IsRanking (Ccur (V ++ V').toFinset S) r' → back (arcs V V' E) r ≤ back (arcs V V' E) r' := by
  unfold KemenyWinner
  constructor
  · rintro ⟨r, hr, hh, hopt⟩
    exact ⟨r, hr, hh, fun r' hr' => (score_le_iff (List.nodup_dedup _) (fun e he => arcs_ne he)
      (Ccur_sub_all hS) hr hr').1 (hopt r' hr')⟩
  · rintro ⟨r, hr, hh, hopt⟩
    exact ⟨r, hr, hh, fun r' hr' => (score_le_iff (List.nodup_dedup _) (fun e he => arcs_ne he)
      (Ccur_sub_all hS) hr hr').2 (hopt r' hr')⟩

lemma votes_complete :
    CompleteVotes ((Clist V V').toFinset ∪ (Dlist V V').toFinset)
      (mcVotes (allL V V') (arcs V V' E)) := by
  have hall : ((Clist V V').toFinset ∪ (Dlist V V').toFinset) = (allL V V').toFinset := by
    ext c; simp [allL]
  rw [hall]
  intro v hv
  simp only [mcVotes, List.mem_flatMap, pairVotes, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  obtain ⟨e, he, hv⟩ := hv
  have hne := arcs_ne he
  have h12 : e.1 ∈ allL V V' ∧ e.2 ∈ allL V V' := by
    simp only [arcs, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at he; exact he.2
  have hrn : (rest (allL V V') e.1 e.2).Nodup := (List.nodup_dedup _).filter _
  have hx : e.1 ∉ rest (allL V V') e.1 e.2 := by simp [mem_rest]
  have hy : e.2 ∉ rest (allL V V') e.1 e.2 := by simp [mem_rest]
  rcases hv with rfl | rfl
  · refine ⟨List.nodup_append.2 ⟨by simp [hne], hrn, ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hx hb
      · exact hy hb
    · ext c
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse, mem_rest]
      constructor
      · intro hc
        by_cases h1 : c = e.1
        · subst h1; exact h12.1
        · by_cases h2 : c = e.2
          · subst h2; exact h12.2
          · tauto
      · intro hc
        by_cases h1 : c = e.1 <;> by_cases h2 : c = e.2 <;> tauto
  · refine ⟨List.nodup_append.2 ⟨List.nodup_reverse.2 hrn, by simp [hne], ?_⟩, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [List.mem_reverse] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hx ha
      · exact hy ha
    · ext c
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_reverse, mem_rest]
      constructor
      · intro hc
        by_cases h1 : c = e.1
        · subst h1; exact h12.1
        · by_cases h2 : c = e.2
          · subst h2; exact h12.2
          · tauto
      · intro hc
        by_cases h1 : c = e.1 <;> by_cases h2 : c = e.2 <;> tauto

end


end VHC.Kem


namespace VHC.DodgsonGains
open KemenyMembership
theorem above (L R : Names) (p a : ℕ) (nd : (L++p::R).Nodup) :
    Prefers (L++p::R) a p ↔ a∈L := by
  have sep := nd.disjoint
  have np : p∉L := fun h => sep h (List.mem_cons_self ..)
  constructor
  · intro h; by_contra na
    have bad := (Kem.prefers_append_right na np).1 h
    simpa [Prefers] using bad
  · intro ha; exact Kem.prefers_append_cross ha (List.mem_cons_self ..) np
theorem below (L R : Names) (p a : ℕ) (nd : (L++p::R).Nodup) :
    Prefers (L++p::R) p a ↔ a∈R := by
  have sep := nd.disjoint
  have np : p∉L := fun h => sep h (List.mem_cons_self ..)
  have nr : p∉R := (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1
  constructor
  · intro h
    rcases List.mem_append.mp h.2.1 with hv|hv
    · exact (Kem.prefers_asymm h ((above L R p a nd).2 hv)).elim
    · rcases List.mem_cons.mp hv with rfl|hr
      · exact (Nat.lt_irrefl _ h.2.2).elim
      · exact hr
  · intro ha
    have ne : p≠a := fun e => nr (e.symm ▸ ha)
    have al : a∉L := fun h => sep h (List.mem_cons_of_mem _ ha)
    apply (Kem.prefers_append_right np al).2
    simp [Prefers,ha,List.idxOf_cons_ne _ ne]
theorem trim_pref (v : Names) (p a b : ℕ) (nd : v.Nodup) (ha : a≠p) (hb : b≠p) (ne : a≠b) :
    Prefers v a b ↔ Prefers (v.filter (·≠p)) a b := by
  rw [Kem.prefers_iff nd ne,Kem.prefers_iff (nd.filter _) ne]
  constructor
  · intro s; have h := s.filter (fun d => decide (d≠p)); simpa [ha,hb] using h
  · intro s; exact s.trans (List.filter_sublist ..)

theorem promote (A B C : Names) (p : ℕ) (nd : ((A++B)++p::C).Nodup) :
    swapDist ((A++B)++p::C) (A++p::(B++C))=B.length := by
  let v := (A++B)++p::C
  let w := A++p::(B++C)
  have perm : w.Perm v := by
    dsimp [w,v]; rw [List.append_assoc]
    exact (List.perm_middle (a:=p) (l₁:=B) (l₂:=C)).symm.append_left A
  have nw := perm.nodup_iff.mpr nd
  have sep := nd.disjoint
  have np : p∉A++B := fun h => sep h (List.mem_cons_self ..)
  have nC : p∉C := (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1
  have trim : v.filter (·≠p)=w.filter (·≠p) := by simp [v,w,List.filter_append,List.append_assoc]
  have only (a b : ℕ) (ab : Prefers v a b) (ba : Prefers w b a) : b=p := by
    by_contra bp
    have ne : a≠b := by rintro rfl; exact (Nat.lt_irrefl _ ab.2.2)
    by_cases ap : a=p
    · subst a
      have h := (below _ _ _ _ nd).1 ab
      have g := (above _ _ _ _ nw).1 ba
      exact sep (List.mem_append_left B g) (List.mem_cons_of_mem _ h)
    · have h := (trim_pref v p a b nd ap bp ne).1 ab
      rw [trim] at h
      exact Kem.prefers_asymm ((trim_pref w p a b nw ap bp ne).2 h) ba
  rw [pure_cost p v w nd only]
  have bp : (gained p v w).Perm B := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (List.nodup_append'.mp (List.nodup_append'.mp nd).1).2.1).2
    intro a
    constructor
    · intro h
      have f := of_decide_eq_true (List.mem_filter.mp h).2
      have src := (above _ _ _ _ nd).1 f.1
      have dst := (below _ _ _ _ nw).1 f.2
      rcases List.mem_append.mp src with aA|aB
      · exact (List.mem_append.mp dst).resolve_right (fun hC => sep (List.mem_append_left B aA) (List.mem_cons_of_mem p hC))
      · exact aB
    · intro aB
      have f := (above _ _ _ _ nd).2 (List.mem_append_right A aB)
      have g := (below _ _ _ _ nw).2 (List.mem_append_left C aB)
      exact List.mem_filter.mpr ⟨f.1,decide_eq_true ⟨f,g⟩⟩
  exact bp.length_eq
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership DodgsonProfiles
private theorem margin_cons (v : Names) (V : Votes) (p d : ℕ) :
    margin (v::V) p d=(if Prefers v p d then 1 else 0)+margin V p d := by
  by_cases h : Prefers v p d <;> simp [margin,List.filter_cons,h,Nat.add_comm]

theorem margin_pair {C : Finset ℕ} {V : Votes} {p d : ℕ}
    (complete : CompleteVotes C V) (hp : p∈C) (hd : d∈C) (ne : p≠d) :
    margin V p d + margin V d p=V.length := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    obtain ⟨_,eq⟩ := complete v (List.mem_cons_self ..)
    have pv := List.mem_toFinset.mp (eq.symm ▸ hp)
    have dv := List.mem_toFinset.mp (eq.symm ▸ hd)
    have diff : v.idxOf p≠v.idxOf d := fun h => ne ((List.idxOf_inj pv).1 h)
    have tail := ih (fun a h => complete a (List.mem_cons_of_mem _ h))
    rw [margin_cons,margin_cons,List.length_cons]
    by_cases before : v.idxOf p < v.idxOf d
    · have aft : ¬v.idxOf d < v.idxOf p := by omega
      simp [Prefers,pv,dv,before,aft] <;> omega
    · have aft : v.idxOf d < v.idxOf p := by omega
      simp [Prefers,pv,dv,before,aft] <;> omega

def allGains (p : ℕ) (V W : Votes) := (List.zipWith (gained p) V W).flatten
theorem gain_bound (p : ℕ) (V W : Votes) (ok : ∀ v∈V,v.Nodup) :
    (allGains p V W).length ≤ (List.zipWith swapDist V W).sum := by
  induction V generalizing W with
  | nil => simp [allGains]
  | cons v V ih =>
    cases W with
    | nil => simp [allGains]
    | cons w W =>
      have hv := gain_le_cost p v w (ok v (List.mem_cons_self ..))
      have ht := ih W (fun a h => ok a (List.mem_cons_of_mem _ h))
      simpa [allGains] using Nat.add_le_add hv ht

private theorem no_gain {p d : ℕ} (ne : p≠d) (V W : Votes) (len : W.length=V.length)
    (perm : ∀ i (hi : i < V.length) (hj : i < W.length), (W.get ⟨i,hj⟩).Perm (V.get ⟨i,hi⟩))
    (abs : d∉allGains p V W) : margin W p d ≤ margin V p d := by
  induction V generalizing W with
  | nil => have e := List.length_eq_zero_iff.mp len; subst W; rfl
  | cons v V ih =>
    cases W with
    | nil => simp at len
    | cons w W =>
      have no : d∉gained p v w ∧ d∉allGains p V W := by simpa [allGains] using abs
      have rel : w.Perm v := perm 0 (by simp) (by simp)
      have h := gain_indicator p d rel ne
      simp only [if_neg no.1,Nat.add_zero] at h
      have t := ih W (by simpa using len) (fun i hi hj => perm (i+1) (by simpa using hi) (by simpa using hj)) no.2
      rw [margin_cons,margin_cons] <;> omega

theorem necessary {C T : Finset ℕ} {p : ℕ} {V W : Votes} {s : ℕ}
    (full : CompleteVotes C V) (full' : CompleteVotes C W) (sw : SwapsTo V W s) (wins : Condorcet C W p)
    (hard : ∀ d∈T,d∈C ∧ p≠d ∧ margin V p d ≤ margin V d p) : T⊆(allGains p V W).toFinset := by
  intro d mem; apply List.mem_toFinset.mpr; by_contra abs
  obtain ⟨hd,ne,behind⟩ := hard d mem
  have pre := margin_pair full wins.1 hd ne
  have post := margin_pair full' wins.1 hd ne
  have improve := wins.2 d hd ne.symm
  have bad := no_gain ne V W sw.1 sw.2.1 abs
  have count := sw.1
  omega

/-- Each initially tied or leading opponent requires at least one distinct inversion. -/
theorem required_swaps {C T : Finset ℕ} {p : ℕ} {V W : Votes} {s : ℕ}
    (full : CompleteVotes C V) (full' : CompleteVotes C W) (sw : SwapsTo V W s) (wins : Condorcet C W p)
    (hard : ∀ d∈T,d∈C ∧ p≠d ∧ margin V p d ≤ margin V d p) : T.card ≤ s := by
  have sub := necessary full full' sw wins hard
  have h := gain_bound p V W (fun v hv => (full v hv).1)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le ..).trans (h.trans_eq sw.2.2))
end VHC.DodgsonGains


namespace VHC.DodgsonPadding
open KemenyMembership
abbrev Edges := List (ℕ × ℕ)
def profile (base : Names) (rows : Votes) (edges : Edges) :=
  rows.flatMap (fun v => [v,v.reverse]) ++ Kem.mcVotes base edges
private theorem neutral (base v : Names) (ok : IsRanking base.toFinset v)
    (a b : ℕ) (ha : a∈base) (hb : b∈base) (ne : a≠b) :
    margin [v,v.reverse] a b=1 := by
  have av : a∈v := List.mem_toFinset.mp (ok.2.symm ▸ List.mem_toFinset.mpr ha)
  have bv : b∈v := List.mem_toFinset.mp (ok.2.symm ▸ List.mem_toFinset.mpr hb)
  simp only [Kem.margin_pair,Kem.prefers_reverse ok.1 ne]
  rcases Kem.prefers_total av bv ne with h|h
  · simp [h,Kem.prefers_asymm h]
  · simp [h,Kem.prefers_asymm h]
private theorem neutral_all (base : Names) (V : Votes) (ok : CompleteVotes base.toFinset V)
    (a b : ℕ) (ha : a∈base) (hb : b∈base) (ne : a≠b) :
    margin (V.flatMap (fun v => [v,v.reverse])) a b=V.length := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    change margin ([v,v.reverse]++V.flatMap (fun u => [u,u.reverse])) a b=_
    rw [Kem.margin_append,neutral base v (ok v (List.mem_cons_self ..)) a b ha hb ne,
      ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)),List.length_cons] <;> omega
theorem margin_eq (base : Names) (V : Votes) (E : Edges) (nod : base.Nodup)
    (ok : CompleteVotes base.toFinset V) (loop : Loopless E) (a b : ℕ) (ha : a∈base) (hb : b∈base) (ne : a≠b) :
    margin (profile base V E) a b+E.count (b,a)=V.length+E.length+E.count (a,b) := by
  rw [profile,Kem.margin_append,neutral_all base V ok a b ha hb ne]
  suffices add : margin (Kem.mcVotes base E) a b+E.count (b,a)=E.length+E.count (a,b) by omega
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    have prev := ih (fun e he => loop e (List.mem_cons_of_mem _ he))
    have one := Kem.pair_identity nod (loop (x,y) (List.mem_cons_self ..)) hb ha ne.symm
    change margin (Kem.pairVotes base (x,y)++Kem.mcVotes base E) a b+_=_
    rw [Kem.margin_append]
    have e₁ : (b=x ∧ a=y) ↔ (x,y)=(b,a) := by simp only [Prod.mk.injEq]; exact and_congr eq_comm eq_comm
    have e₂ : (b=y ∧ a=x) ↔ (x,y)=(a,b) := by simp only [Prod.mk.injEq]; exact ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩
    simp only [e₁,e₂] at one
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    have cast_indicator (P : Prop) [Decidable P] : ((if P then 1 else 0 : ℕ) : ℤ)=(if P then 1 else 0 : ℤ) := by split <;> rfl
    have oneNat : margin (Kem.pairVotes base (x,y)) a b + (if (x,y)=(b,a) then 1 else 0) = 1 + (if (x,y)=(a,b) then 1 else 0) := by
      exact_mod_cast (show ((margin (Kem.pairVotes base (x,y)) a b + (if (x,y)=(b,a) then 1 else 0) : ℕ) : ℤ)=((1 + (if (x,y)=(a,b) then 1 else 0) : ℕ) : ℤ) by simpa only [Nat.cast_add,Nat.cast_one,cast_indicator] using one)
    omega

theorem restrict_pref (v : Names) (C : Finset ℕ) (a b : ℕ) (nod : v.Nodup)
    (ha : a∈C) (hb : b∈C) (ne : a≠b) : Prefers (restrict C v) a b ↔ Prefers v a b := by
  unfold restrict
  rw [Kem.prefers_iff (nod.filter _) ne,Kem.prefers_iff nod ne]
  constructor
  · intro h; exact h.trans (List.filter_sublist ..)
  · intro h; have result := h.filter (fun x => decide (x∈C)); simpa [restrict,ha,hb] using result
theorem restrict_margin (V : Votes) (C : Finset ℕ) (a b : ℕ)
    (nod : ∀ v∈V,v.Nodup) (ha : a∈C) (hb : b∈C) (ne : a≠b) :
    margin (V.map (restrict C)) a b=margin V a b := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    have e := restrict_pref v C a b (nod v (List.mem_cons_self ..)) ha hb ne
    have t := ih (fun w hw => nod w (List.mem_cons_of_mem _ hw))
    by_cases pr : Prefers v a b <;> simpa [margin,List.filter_cons,pr,e] using t
end VHC.DodgsonPadding


namespace VHC.DodgsonConstruction
open KemenyMembership
theorem ballot_rank {names menu : Names} {p : ℕ} (nd : names.Nodup) (ndm : menu.Nodup)
    (outside : p∉menu) (hp : p∈names) (support : menu ⊆ names) : IsRanking names.toFinset (ballot names p menu) := by
  let left := menu.reverse++[p]
  let other := names.filter (fun a => a≠p ∧ a∉menu)
  have d₁ : left.Nodup := List.nodup_append'.mpr ⟨by simpa using ndm,List.nodup_singleton p,by simpa [List.disjoint_left] using outside⟩
  have split : List.Disjoint left other := by
    intro c hl hr
    have hh := of_decide_eq_true (List.mem_filter.mp hr).2
    rcases List.mem_append.mp hl with hm|eq
    · exact hh.2 (List.mem_reverse.mp hm)
    · exact hh.1 (List.mem_singleton.mp eq)
  refine ⟨List.nodup_append'.mpr ⟨d₁,nd.filter _,split⟩,?_⟩
  ext a
  simp only [ballot,List.mem_toFinset,List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ((h|rfl)|⟨h,_⟩)
    · exact support h
    · exact hp
    · exact h
  · intro h; by_cases e : a=p
    · exact Or.inl (Or.inr e)
    · by_cases hm : a∈menu
      · exact Or.inl (Or.inl hm)
      · exact Or.inr ⟨h,e,hm⟩

theorem pair_rank (base : Names) (nd : base.Nodup) (a b : ℕ) (ne : a≠b) (ha : a∈base) (hb : b∈base) :
    CompleteVotes base.toFinset (Kem.pairVotes base (a,b)) := by
  have sh : IsRanking base.toFinset ([a,b]++Kem.rest base a b) := by
    have s := ballot_rank nd (List.nodup_singleton a) (by simpa using ne.symm) hb
      (show [a] ⊆ base from fun c h => List.mem_singleton.mp h ▸ ha)
    convert s using 1
    simp [ballot,Kem.rest,and_comm]
  intro v h
  simp only [Kem.pairVotes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact sh
  · have w : ((Kem.rest base a b).reverse++[a,b]).Perm ([a,b]++Kem.rest base a b) :=
      (List.Perm.append_right _ (List.reverse_perm _)).trans (List.perm_append_comm ..)
    refine ⟨w.nodup_iff.mpr sh.1,?_⟩
    rw [←sh.2]; ext c
    simp only [List.mem_toFinset]
    exact w.mem_iff
theorem profile_rank (base : Names) (rows : Votes) (E : List (ℕ × ℕ)) (nd : base.Nodup)
    (rank : CompleteVotes base.toFinset rows) (valid : ∀ e∈E,e.1≠e.2 ∧ e.1∈base ∧ e.2∈base) :
    CompleteVotes base.toFinset (DodgsonPadding.profile base rows E) := by
  intro v h
  rcases List.mem_append.mp h with row|edge
  · obtain ⟨u,inRows,alt⟩ := List.mem_flatMap.mp row
    have f := rank u inRows
    simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
    rcases alt with rfl|rfl
    · exact f
    · exact ⟨by simpa using f.1,by simpa using f.2⟩
  · obtain ⟨e,he,ev⟩ := List.mem_flatMap.mp edge
    have eok := valid e he
    exact pair_rank base nd e.1 e.2 eok.1 eok.2.1 eok.2.2 v ev
end VHC.DodgsonConstruction


namespace VHC.VCMAWord
open BudgetCoreExchange
def label : QSym → ℕ
  | .one => 0 | .sep => 1 | .pos => 2 | .neg => 3 | .xv => 4 | .yv => 5 | .endTerm => 6
theorem label_injective : Function.Injective label := by
  intro a b h; cases a <;> cases b <;> first | rfl | contradiction
def spelling (l : RawLit) : List ℕ :=
  (if l.2.2=0 then 3 else 2) :: (if l.1=0 then 4 else 5) :: List.replicate l.2.1 0
def render (x : Formula) : List ℕ :=
  List.replicate x.1 0 ++ [1] ++ List.replicate x.2.1 0 ++ [1] ++
    x.2.2.flatMap (fun t => t.flatMap spelling ++ [6])
def litOK (n m : ℕ) (l : RawLit) : Bool :=
  ((l.1=0 && decide (LT.lt l.2.1 n)) || (l.1=1 && decide (LT.lt l.2.1 m))) && decide (l.2.2≤1)
def formulaOK (x : Formula) : Bool := x.2.2.all (fun t => t.all (litOK x.1 x.2.1))
theorem render_forget (φ : DNF) : render (forget φ) = φ.encode.map label := by
  have one {n m : ℕ} (l : Lit n m) : spelling (literal l)=(DNF.encodeLit l).map label := by
    rcases l with ⟨v,b⟩; cases v <;> cases b <;> simp [spelling,literal,DNF.encodeLit,label]
  simp [render,forget,DNF.encode,List.flatMap_map,List.map_flatMap,Function.comp_def,one,label,List.append_assoc]
private theorem indexedLiteral {n m : ℕ} (l : Lit n m) : litOK n m (literal l)=true := by
  rcases l with ⟨v,sign⟩
  cases v with
  | inl i =>
    cases sign <;> change (((true && decide (LT.lt i.val n)) || (false && decide (LT.lt i.val m))) && true)=true <;> rw [decide_eq_true i.isLt] <;> rfl
  | inr i =>
    cases sign <;> change (decide (LT.lt i.val m) && true)=true <;> rw [decide_eq_true i.isLt] <;> rfl
theorem valid_forget (φ : DNF) : formulaOK (forget φ)=true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
  exact indexedLiteral a
private theorem liftList {A B : Type} (f : A → B) {xs : List B}
    (good : ∀ b∈xs, ∃ a, f a=b) : ∃ ys : List A, ys.map f=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    obtain ⟨a',ha⟩ := good a (by simp)
    obtain ⟨t',ht⟩ := ih (fun b hb => good b (List.mem_cons_of_mem _ hb))
    exact ⟨a'::t',by simp [ha,ht]⟩
private theorem liftLit {n m : ℕ} {l : RawLit} (h : litOK n m l) : ∃ a : Lit n m, literal a=l := by
  rcases l with ⟨kind,i,b⟩
  simp only [litOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨h,hb⟩ := h
  have signs : b=0 ∨ b=1 := by omega
  rcases h with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · rcases signs with rfl|rfl
    · exact ⟨(.inl ⟨i,hi⟩,false),rfl⟩
    · exact ⟨(.inl ⟨i,hi⟩,true),rfl⟩
  · rcases signs with rfl|rfl
    · exact ⟨(.inr ⟨i,hi⟩,false),rfl⟩
    · exact ⟨(.inr ⟨i,hi⟩,true),rfl⟩
theorem valid_lifts (x : Formula) (h : formulaOK x) : ∃ φ : DNF, forget φ=x := by
  rcases x with ⟨n,m,ts⟩
  simp only [formulaOK,List.all_eq_true] at h
  obtain ⟨terms,e⟩ := liftList (List.map (literal (n:=n) (m:=m)))
    (fun t ht => liftList literal (fun l hl => liftLit (h t ht l hl)))
  exact ⟨⟨n,m,terms⟩,by simp [forget,e]⟩
end VHC.VCMAWord


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership
private theorem block_mem {x : Formula} {v b : ℕ} (hv : v < x.1) (hb : b ≤ 1) : blocker v b∈blockers x := by
  apply List.mem_flatMap.mpr; refine ⟨v,List.mem_range.mpr hv,?_⟩
  have e : b=0 ∨ b=1 := by omega
  rcases e with rfl|rfl <;> simp
private theorem gate_mem {x : Formula} {v j : ℕ} (hv : v < x.1) (hj : j < copies x) : gate v j∈gates x :=
  List.mem_flatMap.mpr ⟨v,List.mem_range.mpr hv,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
theorem p_rows (x : Formula) {u : Names} (h : u∈menusP x) : u.Nodup ∧ u⊆ordinary x := by
  rcases List.mem_append.mp h with group|f
  · obtain ⟨i,hi,g⟩ := List.mem_flatMap.mp group
    obtain ⟨j,hj,alt⟩ := List.mem_flatMap.mp g
    have gateIn := pt_sub x (List.mem_append_left (fillsP x) (gate_mem (List.mem_range.mp hi) (List.mem_range.mp hj)))
    have row (b : ℕ) (hb : b ≤ 1) : [blocker i b,gate i j].Nodup ∧ [blocker i b,gate i j]⊆ordinary x := by
      have ne : blocker i b≠gate i j := by simp [blocker,gate,name_eq]
      have bi := block_sub x (block_mem (List.mem_range.mp hi) hb)
      simp [ne,List.cons_subset,bi,gateIn]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
    rcases alt with rfl|rfl <;> exact row _ (by decide)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp f
    have mem := pt_sub x (List.mem_append_right (gates x) ha)
    simp [List.cons_subset,mem]

theorem occ_mem (x : Formula) (o : I) : o∈occs x ↔ o.1 < x.2.2.length ∧ o.2 < (x.2.2.getD o.1 []).length := by
  obtain ⟨i,j⟩ := o; simp [occs]
private theorem lit_valid {x : Formula} (ok : formulaOK x=true) {o : I} (mem : o∈occs x) : litOK x.1 x.2.1 (raw x o)=true := by
  obtain ⟨i,j⟩ := o
  obtain ⟨hi,hj⟩ := (occ_mem x _).1 mem
  have term := List.getElem_mem (l:=x.2.2) hi
  have val := List.all_eq_true.mp (List.all_eq_true.mp ok _ term)
  simp only [List.getD_eq_getElem _ _ hi] at hj
  exact val _ (show raw x (i,j)∈x.2.2[i] by
    simp only [raw,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)

theorem q_rows (x : Formula) (ok : formulaOK x=true) {u : Names} (h : u∈menusQ x) : u.Nodup ∧ u⊆ordinary x := by
  have core {a : ℕ} (h : a∈coreQ x) := qt_sub x (List.mem_append_left (fillsQ x) h)
  have tok (o : I) (h : o∈yOcc x) : token o∈ordinary x := core (by simp [coreQ,List.mem_map.mpr ⟨o,h,rfl⟩])
  rcases List.mem_append.mp h with ab|f
  · rcases List.mem_append.mp ab with occ|vars
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp occ
      have c : clause o.1∈ordinary x := core (by
        simp [coreQ,List.mem_map.mpr ⟨o.1,List.mem_range.mpr ((occ_mem x _).1 ho).1,rfl⟩])
      have adm := lit_valid ok ho
      rcases l : raw x o with ⟨kind,i,b⟩
      rw [l] at adm
      have flags := Bool.and_eq_true_iff.mp adm
      have bounds := Bool.or_eq_true_iff.mp flags.1
      rcases bounds with xlit|ylit
      · obtain ⟨kindEq,ix⟩ := Bool.and_eq_true_iff.mp xlit
        have kk : kind=0 := of_decide_eq_true kindEq
        have bi := block_sub x (block_mem (of_decide_eq_true ix) (of_decide_eq_true flags.2))
        have diff : blocker i b≠clause o.1 := by simp [blocker,clause,name_eq]
        simp [occurrenceMenu,l,kk,diff,List.cons_subset,bi,c]
      · obtain ⟨kindEq,_⟩ := Bool.and_eq_true_iff.mp ylit
        have kk : kind=1 := of_decide_eq_true kindEq
        have ti := tok o (List.mem_filter.mpr ⟨ho,by simp [l,kk]⟩)
        have diff : token o≠clause o.1 := by simp [token,clause,name_eq]
        simp [occurrenceMenu,l,kk,diff,List.cons_subset,ti,c]
    · obtain ⟨v,hv,alt⟩ := List.mem_flatMap.mp vars
      have row (b : ℕ) : (variableMenu x v b).Nodup ∧ variableMenu x v b⊆ordinary x := by
        let l := (yOcc x).filter (fun o => decide (raw x o=(1,v,b)))
        have sub : l.map token ⊆ (yOcc x).map token := (List.filter_sublist.map _).subset
        have nd : (l.map token).Nodup := (taggedTokens x).1.sublist ((List.filter_sublist (l:=yOcc x) (p:=fun o => decide (raw x o=(1,v,b)))).map token)
        have mark := core (show marker v∈coreQ x from List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
        have ne : marker v∉l.map token := by
          intro h; obtain ⟨o,_,e⟩ := List.mem_map.mp h; simp [token,marker,name_eq] at e
        refine ⟨List.nodup_append'.2 ⟨nd,List.nodup_singleton _,by intro a ha he; exact ne ((List.mem_singleton.mp he) ▸ ha)⟩,?_⟩
        intro a ha; rcases List.mem_append.mp ha with h|h
        · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (sub h); exact tok o ho
        · exact List.mem_singleton.mp h ▸ mark
      simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
      rcases alt with rfl|rfl <;> exact row _
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp f
    have mem := qt_sub x (List.mem_append_right (coreQ x) ha)
    simp [List.cons_subset,mem]
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord
private theorem fixed (s a b : ℕ) (l : List ℕ) :
    (l.map (fun z => (s,z))).count (a,b)=(if s=a then l.count b else 0) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases h : s=a <;> by_cases k : c=b <;> simp_all [List.count_cons,beq_iff_eq,Prod.ext_iff]
private theorem copiesFrom (n s a b : ℕ) (l : List ℕ) :
    (l.flatMap (fun v => List.replicate n (s,v))).count (a,b)= (if s=a then n*l.count b else 0) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases h : s=a <;> by_cases k : c=b <;>
      simp_all [List.flatMap_cons,List.count_replicate,List.count_cons,beq_iff_eq,Prod.ext_iff,Nat.mul_add,Nat.add_comm]
private theorem productCount (n a b : ℕ) (l r : List ℕ) :
    (l.flatMap (fun d => r.flatMap (fun v => List.replicate n (d,v)))).count (a,b)=n*l.count a*r.count b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases h : c=a <;> simp [List.flatMap_cons,copiesFrom,ih,List.count_cons,beq_iff_eq,h,Nat.mul_add,Nat.add_mul,Nat.add_comm]
private theorem filtered {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (f : α → Bool) :
    (l.filter f).count x=(if f x then l.count x else 0) := by
  by_cases h : f x=true
  · simp [h,List.count_filter h]
  · have absent : x∉l.filter f := by simp [h]
    simp [h,List.count_eq_zero_of_not_mem absent]
private theorem multiplicity {α : Type} [BEq α] [LawfulBEq α] {l : List α} (nod : l.Nodup) (a : α) :
    l.count a=if a∈l then 1 else 0 := by
  by_cases h : a∈l <;> simp [h,List.count_eq_zero_of_not_mem,List.count_eq_one_of_mem,nod]

def weight (x : Formula) (a b : ℕ) :=
  (if a=p ∧ b∈ordinary x ∧ b∉targetsP x then 1 else 0) +
  (if a=q ∧ b∈ordinary x ∧ b∉targetsQ x then 1 else 0) +
  (if a=p ∧ b∈refs x then bound x-2 else 0) +
  (if a∈refs x ∧ b∈ordinary x then bound x else 0) +
  (if a∈refs x ∧ b∈refs x ∧ a < b then 1 else 0)

theorem edge_count (x : Formula) (a b : ℕ) : (edges x).count (a,b)=weight x a b := by
  let ds := refs x
  let o := ordinary x
  have hd : ds.Nodup := (taggedRefs x).1
  have ho : o.Nodup := ordinary_nodup x
  have fixedPart (u : ℕ) (ts : List ℕ) :
      ((o.filter (fun v => v∉ts)).map (fun v => (u,v))).count (a,b)=if a=u ∧ b∈o ∧ b∉ts then 1 else 0 := by
    rw [fixed,filtered,multiplicity ho]
    by_cases c : a=u <;> by_cases e : b∈o <;> by_cases f : b∈ts <;> simp only [eq_comm (a:=u) (b:=a),c,e,f,not_true_eq_false,not_false_eq_true,decide_true,decide_false,if_true,if_false,and_self,and_false,false_and,true_and,and_true] <;> rfl
  have repeatPart : (ds.flatMap (fun d => List.replicate (bound x-2) (p,d))).count (a,b)=
      if a=p ∧ b∈ds then bound x-2 else 0 := by
    rw [copiesFrom,multiplicity hd]
    by_cases c : a=p <;> by_cases e : b∈ds <;> simp [eq_comm (a:=p) (b:=a),c,e]
  have crossPart : (ds.flatMap (fun d => o.flatMap (fun v => List.replicate (bound x) (d,v)))).count (a,b)=
      if a∈ds ∧ b∈o then bound x else 0 := by
    rw [productCount,multiplicity hd,multiplicity ho]
    by_cases c : a∈ds <;> by_cases e : b∈o <;> simp [c,e]
  have tailPart : ((ds.product ds).filter (fun e => decide (e.1 < e.2))).count (a,b)=
      if a∈ds ∧ b∈ds ∧ a < b then 1 else 0 := by
    rw [filtered]
    have mult := multiplicity (hd.product hd) (a,b)
    by_cases c : a∈ds <;> by_cases e : b∈ds <;> by_cases lt : a < b <;> simp only [ds] at c e mult ⊢ <;> simp [c,e,lt,List.mem_product] at mult ⊢ <;> assumption
  unfold edges weight
  simp only [List.count_append]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·)
    (fixedPart p (targetsP x)) (fixedPart q (targetsQ x))) repeatPart) crossPart) tailPart
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership
theorem ordinary_not_p {x : Formula} {a : ℕ} (h : a∈ordinary x) : a≠p := by
  rintro rfl; have e := (ordinary_range x h).1; rw [p_reg] at e <;> omega
theorem ordinary_not_q {x : Formula} {a : ℕ} (h : a∈ordinary x) : a≠q := by
  rintro rfl; have e := (ordinary_range x h).1; rw [q_reg] at e <;> omega
theorem ref_not_p {x : Formula} {r : ℕ} (hr : r∈refs x) : r≠p := by
  rintro rfl; have e := (taggedRefs x).2 p hr; rw [p_reg] at e; contradiction
theorem ref_not_q {x : Formula} {r : ℕ} (hr : r∈refs x) : r≠q := by
  rintro rfl; have e := (taggedRefs x).2 q hr; rw [q_reg] at e; contradiction
theorem ref_not_ordinary {x : Formula} {r : ℕ} (hr : r∈refs x) : r∉ordinary x := by
  intro h; exact (ordinary_range x h).2 ((taggedRefs x).2 _ hr)
theorem p_in (x : Formula) : p∈base x := (classify ..).2 (Or.inl rfl)
theorem q_in (x : Formula) : q∈base x := (classify ..).2 (Or.inr (Or.inl rfl))
theorem ref_in {x : Formula} {r : ℕ} (h : r∈refs x) : r∈base x := (classify ..).2 (Or.inr (Or.inr (Or.inl h)))
theorem ord_in {x : Formula} {r : ℕ} (h : r∈ordinary x) : r∈base x := (classify ..).2 (Or.inr (Or.inr (Or.inr h)))
theorem rows_rank (x : Formula) (ok : formulaOK x=true) : CompleteVotes (base x).toFinset (rows x) := by
  intro w hw
  simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at hw
  rcases hw with ((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|rfl)|⟨r,hr,rfl⟩
  · obtain ⟨nd,sub⟩ := p_rows x ha
    exact ballot_rank (base_nodup x) nd (fun h => ordinary_not_p (sub h) rfl) (p_in x) (fun _ ha => ord_in (sub ha))
  · obtain ⟨nd,sub⟩ := q_rows x ok ha
    exact ballot_rank (base_nodup x) nd (fun h => ordinary_not_q (sub h) rfl) (q_in x) (fun _ ha => ord_in (sub ha))
  · exact ballot_rank (base_nodup x) (List.nodup_singleton p) (by simpa using pq.symm) (q_in x)
      (fun a ha => List.mem_singleton.mp ha ▸ p_in x)
  · exact ballot_rank (base_nodup x) (List.nodup_singleton r) (by simpa using (ref_not_q hr).symm) (q_in x)
      (fun a ha => List.mem_singleton.mp ha ▸ ref_in hr)
theorem weight_pos (x : Formula) {a b : ℕ} (h : 0 < weight x a b) : a≠b ∧ a∈base x ∧ b∈base x := by
  have cases' : (a=p ∧ b∈ordinary x) ∨ (a=q ∧ b∈ordinary x) ∨ (a=p ∧ b∈refs x) ∨
      (a∈refs x ∧ b∈ordinary x) ∨ (a∈refs x ∧ b∈refs x ∧ a < b) := by
    by_contra! all
    rcases all with ⟨c,d,e,f,g⟩
    have zero (z : ℕ) {P : Prop} [Decidable P] (no : ¬P) : (if P then z else 0)=0 := if_neg no
    have z₁ : ¬(a=p ∧ b∈ordinary x ∧ b∉targetsP x) := fun s => c s.1 s.2.1
    have z₂ : ¬(a=q ∧ b∈ordinary x ∧ b∉targetsQ x) := fun s => d s.1 s.2.1
    have z₃ : ¬(a=p ∧ b∈refs x) := fun s => e s.1 s.2
    have z₄ : ¬(a∈refs x ∧ b∈ordinary x) := fun s => f s.1 s.2
    have z₅ : ¬(a∈refs x ∧ b∈refs x ∧ a < b) := fun s => (Nat.not_lt.mpr (g s.1 s.2.1)) s.2.2
    simp [weight,z₁,z₂,z₃,z₄,z₅] at h
  rcases cases' with ⟨rfl,ord⟩|⟨rfl,ord⟩|⟨rfl,ref⟩|⟨ref,ord⟩|⟨ref,r',lt⟩
  · exact ⟨(ordinary_not_p ord).symm,p_in x,ord_in ord⟩
  · exact ⟨(ordinary_not_q ord).symm,q_in x,ord_in ord⟩
  · exact ⟨(ref_not_p ref).symm,p_in x,ref_in ref⟩
  · exact ⟨fun e => ref_not_ordinary ref (e.symm ▸ ord),ref_in ref,ord_in ord⟩
  · exact ⟨Nat.ne_of_lt lt,ref_in ref,ref_in r'⟩
theorem edge_valid (x : Formula) (e : I) (mem : e∈edges x) : e.1≠e.2 ∧ e.1∈base x ∧ e.2∈base x := by
  apply weight_pos x
  rw [←edge_count]; exact List.count_pos_iff.mpr mem
theorem full (x : Formula) (ok : formulaOK x=true) : CompleteVotes (base x).toFinset (votes x) :=
  profile_rank _ _ _ (base_nodup x) (rows_rank x ok) (edge_valid x)

theorem tally (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    {a b : ℕ} (ha : a∈S) (hb : b∈S) (ne : a≠b) :
    margin ((votes x).map (restrict S)) a b+weight x b a=(rows x).length+(edges x).length+weight x a b := by
  rw [DodgsonPadding.restrict_margin (votes x) S a b (fun v hv => (full x ok v hv).1) ha hb ne,←edge_count,←edge_count]
  exact DodgsonPadding.margin_eq _ _ _ (base_nodup x) (rows_rank x ok) (fun e he => (edge_valid x e he).1) a b
    (List.mem_toFinset.mp (sub ha)) (List.mem_toFinset.mp (sub hb)) ne
end VHC.DodgsonConstruction


namespace VHC.DodgsonGains
open KemenyMembership
private theorem tail_le (A v w : Names) : swapDist v w ≤ swapDist (A++v) w := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    rw [List.cons_append,swapDist] <;> omega

/-- Changing the order of two candidates requires at least their original rank distance, even when swaps between other candidates are allowed. -/
theorem gap (A M R w : Names) (a p : ℕ)
    (nd : (A++a::(M++p::R)).Nodup) (perm : w.Perm (A++a::(M++p::R))) (passed : Prefers w p a) :
    M.length+1 ≤ swapDist (A++a::(M++p::R)) w := by
  let t := M++p::R
  have nod : (a::t).Nodup := (List.nodup_append'.mp nd).2.1
  have ⟨aa,nt⟩ := List.nodup_cons.mp nod
  have ⟨nm,_,sep⟩ := List.nodup_append'.mp nt
  have pm : p∉M := fun hp => sep hp (List.mem_cons_self ..)
  let direct := t.filter (fun b => decide (Prefers w b a))
  let via := gained p t w
  have cover : (p::M).toFinset⊆direct.toFinset∪via.toFinset := by
    intro b hb
    rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl|hm
    · apply Finset.mem_union_left; exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_append_right _ (List.mem_cons_self ..),decide_eq_true passed⟩)
    · have ht : b∈t := List.mem_append_left _ hm
      have wb : b∈w := perm.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      have ba : b≠a := by rintro rfl; exact aa ht
      rcases Kem.prefers_total wb passed.2.1 ba with before|later
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht,decide_eq_true before⟩))
      · have trans : Prefers w p b := ⟨passed.1,wb,lt_trans passed.2.2 later.2.2⟩
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨ht,decide_eq_true ⟨(above _ _ _ _ nt).2 hm,trans⟩⟩))
  have hh := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨pm,nm⟩),List.length_cons] at hh
  have hd := List.toFinset_card_le direct
  have hv := List.toFinset_card_le via
  have gt := gain_le_cost p t w nt
  apply le_trans _ (tail_le A (a::t) w)
  change M.length+1 ≤ direct.length+swapDist t w
  change via.length≤_ at gt
  omega
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
/-- A single upward move of the distinguished candidate can realize all pairwise gains of any reordered ballot at no larger swap cost. -/
theorem normalize (v w : Names) (p : ℕ) (hp : p∈v) (nd : v.Nodup) (perm : w.Perm v) :
    ∃ A B C : Names, v=(A++B)++p::C ∧
      swapDist v (A++p::(B++C)) ≤ swapDist v w ∧
      ∀ d, Prefers w p d → Prefers (A++p::(B++C)) p d := by
  obtain ⟨L,R,eq⟩ := List.append_of_mem hp
  let k := swapDist v w
  let j := L.length-k
  let A := L.take j
  let B := L.drop j
  have ab : A++B=L := List.take_append_drop ..
  have split : v=(A++B)++p::R := by rw [ab]; exact eq
  have nd' : ((A++B)++p::R).Nodup := split ▸ nd
  have transfer : (A++p::(B++R)).Perm ((A++B)++p::R) := by
    rw [List.append_assoc]; exact (List.perm_middle (a:=p) (l₁:=B) (l₂:=R)).symm.append_left A
  have size : B.length=min L.length k := by simp [B,j] <;> omega
  refine ⟨A,B,R,split,?_,?_⟩
  · conv_lhs => rw [split,promote A B R p nd']
    exact size ▸ min_le_right _ _
  · intro d won
    apply (below _ _ _ _ (transfer.nodup_iff.mpr nd')).2
    have mem : d∈v := perm.mem_iff.mp won.2.1
    rw [split] at mem
    rcases List.mem_append.mp mem with dl|dr
    · rcases List.mem_append.mp dl with da|db
      · obtain ⟨I,J,ae⟩ := List.append_of_mem da
        have vde : v=I++d::((J++B)++p::R) := by rw [split,ae]; simp [List.append_assoc]
        have gapCost := gap I (J++B) R w d p (vde ▸ nd) (vde ▸ perm) won
        rw [←vde,List.length_append] at gapCost
        have al : A.length ≤ L.length-k := by simp [A,j]
        have pos := List.length_pos_of_mem da
        change _ ≤ k at gapCost
        omega
      · exact List.mem_append_left _ db
    · rcases List.mem_cons.mp dr with rfl|dm
      · exact (Nat.lt_irrefl _ won.2.2).elim
      · exact List.mem_append_right _ dm
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
abbrev Move := Names × Names × Names
def old (p : ℕ) (m : Move) := (m.1++m.2.1)++p::m.2.2
def new (p : ℕ) (m : Move) := m.1++p::(m.2.1++m.2.2)
def total (s : List Move) := (s.map (fun m => m.2.1.length)).sum
theorem move_perm (p : ℕ) (m : Move) : (new p m).Perm (old p m) := by
  unfold old new; rw [List.append_assoc]; exact (List.perm_middle ..).symm.append_left _
theorem move_swaps (p : ℕ) (s : List Move) (nd : ∀ m∈s, (old p m).Nodup) :
    SwapsTo (s.map (old p)) (s.map (new p)) (total s) := by
  refine ⟨by simp,?_,?_⟩
  · intro i hi hj
    simpa only [List.get_eq_getElem,List.getElem_map] using move_perm p (s[i]'(by simpa using hi))
  · induction s with
    | nil => rfl
    | cons m s ih =>
      have h := promote m.1 m.2.1 m.2.2 p (nd m (List.mem_cons_self ..))
      have t := ih (fun u hu => nd u (List.mem_cons_of_mem _ hu))
      change swapDist (old p m) (new p m)+(List.zipWith swapDist (s.map (old p)) (s.map (new p))).sum=m.2.1.length+total s
      rw [t]; exact congrArg (·+total s) h
private theorem line (v : Names) (V : Votes) (p d : ℕ) :
    margin (v::V) p d=(if Prefers v p d then 1 else 0)+margin V p d := by
  by_cases h : Prefers v p d <;> simp [margin,h,List.filter_cons,Nat.add_comm]
private theorem normalize_list (p : ℕ) (V W : Votes)
    (full : ∀ v∈V,p∈v ∧ v.Nodup)
    (len : W.length=V.length) (rel : ∀ i (hi : i < V.length) (hj : i < W.length), (W.get ⟨i,hj⟩).Perm (V.get ⟨i,hi⟩)) :
    ∃ s : List Move, s.map (old p)=V ∧ total s ≤ (List.zipWith swapDist V W).sum ∧
      ∀ d, margin W p d ≤ margin (s.map (new p)) p d := by
  induction V generalizing W with
  | nil => have e := List.length_eq_zero_iff.mp len; subst W; exact ⟨[],rfl,le_rfl,fun _ => le_rfl⟩
  | cons v V ih =>
    cases W with
    | nil => simp at len
    | cons w W =>
      obtain ⟨h,nd⟩ := full v (List.mem_cons_self ..)
      obtain ⟨a,b,c,hv,le,win⟩ := normalize v w p h nd (rel 0 (by simp) (by simp))
      obtain ⟨s,eq,lim,more⟩ := ih W (fun u hu => full u (List.mem_cons_of_mem _ hu)) (by simpa using len)
        (fun i hi hj => rel (i+1) (by simpa using hi) (by simpa using hj))
      let m : Move := (a,b,c)
      refine ⟨m::s,by change old p m::s.map (old p)=_; rw [eq]; exact congrArg (·::V) hv.symm,?_,?_⟩
      · have cost : swapDist v (new p m)=b.length := hv.symm ▸ promote a b c p (hv ▸ nd)
        change b.length+total s ≤ swapDist v w+(List.zipWith swapDist V W).sum
        exact Nat.add_le_add (cost ▸ le) lim
      · intro d
        change margin (w::W) p d ≤ margin (new p m::s.map (new p)) p d
        rw [line,line]
        by_cases yes : Prefers w p d
        · have no := win d yes
          exact Nat.add_le_add (by simp only [if_pos yes,show Prefers (new p m) p d from no,if_true]; rfl) (more d)
        · simp only [if_neg yes,Nat.zero_add]; have := more d <;> omega

theorem threshold {C : Finset ℕ} {V : Votes} {p k : ℕ} (ok : CompleteVotes C V) (hp : p∈C) :
    (∃ W t, SwapsTo V W t ∧ Condorcet C W p ∧ t ≤ k) ↔
      ∃ s : List Move, s.map (old p)=V ∧ total s ≤ k ∧ Condorcet C (s.map (new p)) p := by
  have full : ∀ v∈V,p∈v ∧ v.Nodup := by
    intro v hv; have h := ok _ hv
    exact ⟨List.mem_toFinset.mp (h.2.symm ▸ hp),h.1⟩
  have lift {W : Votes} {t : ℕ} (rel : SwapsTo V W t) : CompleteVotes C W := by
    intro w hw; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    have hi : i.val < V.length := rel.1 ▸ i.isLt
    have e := rel.2.1 i.val hi i.isLt
    have h := ok _ (List.get_mem V ⟨i.val,hi⟩)
    refine ⟨e.nodup_iff.mpr h.1,?_⟩
    rw [←h.2]; ext a; simpa only [List.mem_toFinset] using (e.mem_iff (a:=a))
  constructor
  · rintro ⟨W,t,rel,win,lim⟩
    obtain ⟨s,eq,cost,more⟩ := normalize_list p V W full rel.1 rel.2.1
    refine ⟨s,eq,cost.trans (rel.2.2 ▸ lim),hp,?_⟩
    have valid : ∀ m∈s,(old p m).Nodup := fun m hm => (ok _ (eq ▸ List.mem_map.mpr ⟨m,hm,rfl⟩)).1
    have sw : SwapsTo V (s.map (new p)) (total s) := eq ▸ move_swaps p s valid
    intro d hd ne
    have h₁ := margin_pair (lift rel) hp hd ne.symm
    have h₂ := margin_pair (lift sw) hp hd ne.symm
    have w := win.2 _ hd ne
    have good := more d
    have l₁ := rel.1; have l₂ := sw.1
    omega
  · rintro ⟨s,eq,lim,win⟩
    apply Exists.intro (s.map (new p)); refine ⟨total s,?_,win,lim⟩
    rw [←eq]; apply move_swaps
    exact fun m hm => (ok _ (eq ▸ List.mem_map.mpr ⟨m,hm,rfl⟩)).1
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
def passed (s : List Move) (d : ℕ) := (s.filter (fun m => decide (d∈m.2.1))).length
private theorem step_margin (v : Names) (V : Votes) (p d : ℕ) :
    margin (v::V) p d=(if Prefers v p d then 1 else 0)+margin V p d := by
  by_cases h : Prefers v p d <;> simp [margin,List.filter_cons,h,Nat.add_comm]
theorem shifted_margin (p d : ℕ) (s : List Move) (nod : ∀ m∈s,(old p m).Nodup) :
    margin (s.map (new p)) p d=margin (s.map (old p)) p d+passed s d := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    have nm := nod m (List.mem_cons_self ..)
    have prev := ih (fun m h => nod m (List.mem_cons_of_mem _ h))
    have after : Prefers (new p m) p d ↔ d∈m.2.1++m.2.2 := below _ _ _ _ ((move_perm p m).nodup_iff.mpr nm)
    have before : Prefers (old p m) p d ↔ d∈m.2.2 := below _ _ _ _ nm
    have sep := (List.nodup_append'.mp nm).2.2
    have dis : d∈m.2.1 → d∉m.2.2 := fun b c => sep (List.mem_append_right _ b) (List.mem_cons_of_mem _ c)
    simp only [List.map_cons,step_margin,after,before,List.mem_append,prev]
    by_cases b : d∈m.2.1 <;> by_cases c : d∈m.2.2 <;> simp [passed,b,c,List.filter_cons] at * <;> omega

theorem shifted_wins {C : Finset ℕ} (p : ℕ) (hp : p∈C) (s : List Move) (full : CompleteVotes C (s.map (old p))) :
    Condorcet C (s.map (new p)) p ↔
      ∀ d∈C,d≠p → margin (s.map (old p)) d p < margin (s.map (old p)) p d+2*passed s d := by
  have nod (m) (hm : m∈s) := (full _ (List.mem_map.mpr ⟨m,hm,rfl⟩)).1
  have ok : CompleteVotes C (s.map (new p)) := by
    intro w hw; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    have old := full _ (List.mem_map.mpr ⟨m,hm,rfl⟩)
    have rel := move_perm p m
    refine ⟨rel.nodup_iff.mpr old.1,?_⟩
    rw [←old.2]; ext a; simpa only [List.mem_toFinset] using (rel.mem_iff (a:=a))
  have eq (d : ℕ) (hd : d∈C) (ne : d≠p) :
      margin (s.map (new p)) d p < margin (s.map (new p)) p d ↔
      margin (s.map (old p)) d p < margin (s.map (old p)) p d+2*passed s d := by
    have a := margin_pair full hp hd ne.symm
    have b := margin_pair ok hp hd ne.symm
    simp only [List.length_map] at a b
    have h := shifted_margin p d s nod
    omega
  exact ⟨fun w d hd ne => (eq d hd ne).1 (w.2 d hd ne),fun h => ⟨hp,fun d hd ne => (eq d hd ne).2 (h d hd ne)⟩⟩
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
def crossed (s : List Move) := s.flatMap (fun m => m.2.1)
theorem crossed_length (s : List Move) : (crossed s).length=total s := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    change (m.2.1++crossed s).length=m.2.1.length+total s; rw [List.length_append,ih]
theorem crossed_pos (s : List Move) (d : ℕ) : 0 < passed s d ↔ d∈crossed s := by
  simp [passed,crossed,List.length_pos_iff_exists_mem]
theorem exact_cost {S T : Finset ℕ} {V : Votes} {c : ℕ} (hc : c∈S) (ok : CompleteVotes S V)
    (needed : T⊆S) (abs : c∉T) (ties : ∀ d∈T,margin V d c=margin V c d)
    (ahead : ∀ d∈S,d≠c → d∉T → margin V d c < margin V c d) :
    (∃ W t,SwapsTo V W t ∧ Condorcet S W c ∧ t ≤ T.card) ↔
      ∃ s : List Move,s.map (old c)=V ∧ (crossed s).Nodup ∧ (crossed s).toFinset=T := by
  rw [threshold ok hc]
  constructor
  · rintro ⟨s,eq,bound,win⟩
    have valid : CompleteVotes S (s.map (old c)) := eq.symm ▸ ok
    have less := (shifted_wins c hc s valid).1 win
    rw [eq] at less
    have sub : T⊆(crossed s).toFinset := by
      intro d hd
      have ne : d≠c := fun h => abs (h ▸ hd)
      have h := less d (needed hd) ne
      have tie := ties d hd
      exact List.mem_toFinset.mpr ((crossed_pos s d).1 (by omega))
    have a := Finset.card_le_card sub
    have b := List.toFinset_card_le (crossed s)
    have n := crossed_length s
    refine ⟨s,eq,?_,(Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (crossed s : Multiset ℕ))).1
    change (crossed s).toFinset.card=(crossed s).length <;> omega
  · rintro ⟨s,eq,nod,all⟩
    have size := List.toFinset_card_of_nodup nod
    rw [all,crossed_length] at size
    refine ⟨s,eq,size.ge,(shifted_wins c hc s (eq.symm ▸ ok)).2 ?_⟩
    intro d hd ne
    rw [eq]
    by_cases ht : d∈T
    · have hit := (crossed_pos s d).2 (List.mem_toFinset.mp (all.symm ▸ ht))
      have := ties d ht <;> omega
    · have := ahead d hd ne ht <;> omega
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership
def feasible (C : Finset ℕ) (V : Votes) (p k : ℕ) :=
  ∃ W s, SwapsTo (V.map (restrict C)) W s ∧ Condorcet C W p ∧ s ≤ k
theorem monotone {C : Finset ℕ} {V : Votes} {p a b : ℕ} (h : feasible C V p a) (ab : a ≤ b) : feasible C V p b := by
  obtain ⟨W,s,sw,win,k⟩ := h; exact ⟨W,s,sw,win,k.trans ab⟩
theorem winner_threshold {C : Finset ℕ} {V : Votes} {p q d b : ℕ} (qmem : q∈C) (dmem : d∈C)
    (reference : feasible C V d (b+1)) (floor : ¬feasible C V p b)
    (rest : ∀ r∈C,r≠q → ¬feasible C V r b) :
    DodgsonWinner C V p ↔ feasible C V p (b+1) ∧ ¬feasible C V q b := by
  constructor
  · rintro ⟨s,⟨W,sw,yes⟩,best⟩
    obtain ⟨U,t,other,won,bound⟩ := reference
    refine ⟨⟨W,s,sw,yes,(best d dmem U t other won).trans bound⟩,?_⟩
    rintro ⟨U,t,other,won,bound⟩
    exact floor ⟨W,s,sw,yes,(best q qmem U t other won).trans bound⟩
  · rintro ⟨⟨W,s,sw,win,flat⟩,no⟩
    refine ⟨s,⟨W,sw,win⟩,?_⟩
    intro r hr U t other won
    by_contra! h
    have low : t ≤ b := by omega
    by_cases eq : r=q
    · exact no (eq ▸ (show feasible C V r b from ⟨U,t,other,won,low⟩))
    · exact rest r hr eq ⟨U,t,other,won,low⟩
theorem loses_to_reference {C : Finset ℕ} {V : Votes} {p d b : ℕ} (dmem : d∈C)
    (witness : feasible C V d b) (expensive : ¬feasible C V p b) : ¬DodgsonWinner C V p := by
  rintro ⟨s,⟨W,sw,yes⟩,best⟩
  obtain ⟨U,t,other,won,bound⟩ := witness
  exact expensive ⟨W,s,sw,yes,(best d dmem U t other won).trans bound⟩
end VHC.DodgsonGains


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains
def pOpponents (x : Formula) := insert q (targetsP x).toFinset
def qOpponents (x : Formula) := insert p ((refs x).toFinset ∪ (targetsQ x).toFinset)
private theorem p_nonordinary (x : Formula) : p∉ordinary x := fun h => ordinary_not_p h rfl
private theorem q_nonordinary (x : Formula) : q∉ordinary x := fun h => ordinary_not_q h rfl
private theorem p_nonref (x : Formula) : p∉refs x := fun h => ref_not_p h rfl
private theorem q_nonref (x : Formula) : q∉refs x := fun h => ref_not_q h rfl
theorem into_p (x : Formula) (c : ℕ) : weight x c p=0 := by simp [weight,p_nonordinary,p_nonref]
theorem into_q (x : Formula) (c : ℕ) : weight x c q=0 := by simp [weight,q_nonordinary,q_nonref]
theorem p_self (x : Formula) : p∉pOpponents x := by
  simp only [pOpponents,Finset.mem_insert,List.mem_toFinset,not_or]
  exact ⟨pq,fun h => p_nonordinary x (pt_sub x h)⟩
theorem q_self (x : Formula) : q∉qOpponents x := by
  simp only [qOpponents,Finset.mem_insert,Finset.mem_union,List.mem_toFinset,not_or]
  exact ⟨pq.symm,q_nonref x,fun h => q_nonordinary x (qt_sub x h)⟩
theorem from_p (x : Formula) {c : ℕ} (hc : c∈base x) (diff : c≠p) :
    weight x p c=0 ↔ c∈pOpponents x := by
  have h₁ := p_nonref x
  have nb := referee_budget x
  have positive : bound x-2≠0 := by omega
  rcases (classify x c).1 hc with eq|eq|ref|ord
  · exact (diff eq).elim
  · subst c; simp [weight,pq,pOpponents,q_nonordinary,q_nonref,h₁]
  · have no := ref_not_ordinary ref
    have notT : c∉targetsP x := fun h => no (pt_sub x h)
    simp [weight,pq,pOpponents,ref,ref_not_q ref,no,notT,positive,h₁]
  · have no : c∉refs x := fun h => ref_not_ordinary h ord
    by_cases target : c∈targetsP x <;> simp [weight,pq,pOpponents,ord,no,ordinary_not_q ord,target,h₁]
theorem from_q (x : Formula) {c : ℕ} (hc : c∈base x) (diff : c≠q) :
    weight x q c=0 ↔ c∈qOpponents x := by
  have h₁ := q_nonref x
  rcases (classify x c).1 hc with eq|eq|ref|ord
  · subst c; simp [weight,pq.symm,qOpponents,p_nonordinary,p_nonref,h₁]
  · exact (diff eq).elim
  · have no := ref_not_ordinary ref
    simp [weight,pq.symm,qOpponents,ref,no,h₁]
  · have no : c∉refs x := fun h => ref_not_ordinary h ord
    by_cases target : c∈targetsQ x <;> simp [weight,pq.symm,qOpponents,ord,no,ordinary_not_p ord,target,h₁]

theorem candidate_cost (x : Formula) (ok : formulaOK x=true) (S : Finset ℕ) (sub : S⊆(base x).toFinset)
    (c : ℕ) (hc : c∈S) (T : Finset ℕ) (no : c∉T) (into : ∀ d,weight x d c=0)
    (out : ∀ d∈base x,d≠c → (weight x c d=0 ↔ d∈T)) :
    feasible S (votes x) c (S∩T).card ↔ ∃ steps : List Move,
      steps.map (old c)=(votes x).map (restrict S) ∧ (crossed steps).Nodup ∧ (crossed steps).toFinset=S∩T := by
  let V := (votes x).map (restrict S)
  have full' := DodgsonProfiles.restricted_complete (full x ok) sub
  have diff (d : ℕ) (hd : d∈S) (ne : d≠c) :
      margin V c d=margin V d c+2*weight x c d := by
    have a := tally x ok sub hc hd ne.symm
    have b := tally x ok sub hd hc ne
    rw [into d] at a b
    change margin V c d+0=_ at a
    change margin V d c+weight x c d=_ at b
    omega
  apply exact_cost hc full' Finset.inter_subset_left (fun h => no (Finset.mem_inter.mp h).2)
  · intro d hd
    obtain ⟨ds,dt⟩ := Finset.mem_inter.mp hd
    have ne : d≠c := fun h => no (h ▸ dt)
    have v := (out d (List.mem_toFinset.mp (sub ds)) ne).2 dt
    have h := diff d ds ne; dsimp only [V] at h <;> omega
  · intro d hd ne absent
    have dt : d∉T := fun h => absent (Finset.mem_inter.mpr ⟨hd,h⟩)
    have v : weight x c d≠0 := fun h => dt ((out d (List.mem_toFinset.mp (sub hd)) ne).1 h)
    have h := diff d hd ne; dsimp only [V] at h <;> omega
end VHC.DodgsonConstruction


namespace VHC.DodgsonGains
open KemenyMembership

/-- The candidates preceding a contender, nearest first. -/
def upward (c : ℕ) (v : Names) := (v.take (v.idxOf c)).reverse

theorem above_split {c : ℕ} (L R : Names) (nd : (L++c::R).Nodup) :
    upward c (L++c::R)=L.reverse := by
  have h : c∉L := fun hc => (List.nodup_append'.mp nd).2.2 hc (List.mem_cons_self ..)
  simp [upward,List.idxOf_append_of_notMem h]

/-- Concatenate the candidates crossed on all ballots, in original ballot order. -/
def Choices : List Names → Names → Prop
  | [], z => z=[]
  | u::us, z => ∃ h t w : Names, u=h++t ∧ z=h.reverse++w ∧ Choices us w

private theorem choices_of_moves (c : ℕ) (s : List Move) (ok : ∀ m∈s,(old c m).Nodup) :
    Choices ((s.map (old c)).map (upward c)) (crossed s) := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    obtain ⟨a,b,d⟩ := m
    have nd := ok (a,b,d) (List.mem_cons_self ..)
    refine ⟨b.reverse,a.reverse,crossed s,?_,by simp [crossed],ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))⟩
    rw [old,above_split _ _ nd,List.reverse_append]

private theorem moves_of_choices (c : ℕ) (vs : Votes) (z : Names)
    (ok : ∀ v∈vs,c∈v ∧ v.Nodup) (h : Choices (vs.map (upward c)) z) :
    ∃ s : List Move,s.map (old c)=vs ∧ crossed s=z := by
  induction vs generalizing z with
  | nil => exact ⟨[],rfl,h.symm⟩
  | cons v vs ih =>
    obtain ⟨u,t,w,ut,zw,rest⟩ := h
    obtain ⟨s,hs,hw⟩ := ih w (fun v hv => ok v (List.mem_cons_of_mem _ hv)) rest
    obtain ⟨mem,nd⟩ := ok v (List.mem_cons_self ..)
    obtain ⟨L,R,eq⟩ := List.append_of_mem mem
    rw [eq,above_split L R (eq ▸ nd)] at ut
    have lr := congrArg List.reverse ut
    simp only [List.reverse_reverse,List.reverse_append] at lr
    refine ⟨(t.reverse,u.reverse,R)::s,?_,?_⟩
    · change ((t.reverse++u.reverse)++c::R)::s.map (old c)=v::vs
      rw [←lr,←eq,hs]
    · change u.reverse++crossed s=z
      rw [hw,zw]

theorem choices_iff (c : ℕ) (vs : Votes) (z : Names) (ok : ∀ v∈vs,c∈v ∧ v.Nodup) :
    Choices (vs.map (upward c)) z ↔ ∃ s : List Move,s.map (old c)=vs ∧ crossed s=z := by
  refine ⟨moves_of_choices c vs z ok,?_⟩
  rintro ⟨s,rfl,rfl⟩
  exact choices_of_moves c s (fun m hm => (ok _ (List.mem_map.mpr ⟨m,hm,rfl⟩)).2)

end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership

def clip (T : Finset ℕ) : Names → Names
  | [] => []
  | a::l => if a∈T then a::clip T l else []

theorem clip_append (T : Finset ℕ) (h t : Names) (good : ∀ a∈h,a∈T) :
    clip T (h++t)=h++clip T t := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [List.cons_append,clip,if_pos (good a (List.mem_cons_self ..)),List.cons.injEq,true_and]
    exact ih (fun b hb => good b (List.mem_cons_of_mem _ hb))

theorem clip_prefix (T : Finset ℕ) (u : Names) : ∃ t, u=clip T u++t := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons a u ih =>
    by_cases ha : a∈T
    · obtain ⟨t,ht⟩ := ih
      exact ⟨t,by simpa [clip,ha] using congrArg (a::·) ht⟩
    · exact ⟨a::u,by simp [clip,ha]⟩

theorem clip_choices (T : Finset ℕ) (rows : List Names) (z : Names) (good : ∀ a∈z,a∈T) :
    Choices (rows.map (clip T)) z ↔ Choices rows z := by
  induction rows generalizing z with
  | nil => rfl
  | cons u us ih =>
    constructor
    · rintro ⟨h,t,w,ht,rfl,tail⟩
      obtain ⟨r,hr⟩ := clip_prefix T u
      refine ⟨h,t++r,w,?_,rfl,(ih w (fun a ha => good a (List.mem_append_right _ ha))).1 tail⟩
      rw [hr,ht,List.append_assoc]
    · rintro ⟨h,t,w,rfl,rfl,tail⟩
      refine ⟨h,clip T t,w,clip_append T h t ?_,rfl,(ih w (fun a ha => good a (List.mem_append_right _ ha))).2 tail⟩
      exact fun a ha => good a (List.mem_append_left _ (List.mem_reverse.mpr ha))

end VHC.DodgsonGains

namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

/-- At the exact lower bound, discard each ballot's upward menu after its first nontarget. -/
theorem prefix_cost (x : Formula) (ok : formulaOK x=true) (S : Finset ℕ) (sub : S⊆(base x).toFinset)
    (c : ℕ) (hc : c∈S) (T : Finset ℕ) (no : c∉T) (into : ∀ d,weight x d c=0)
    (out : ∀ d∈base x,d≠c → (weight x c d=0 ↔ d∈T)) :
    feasible S (votes x) c (S∩T).card ↔ ∃ z : Names, z.Nodup ∧ z.toFinset=S∩T ∧
      Choices (((votes x).map (fun v => upward c (restrict S v))).map (clip (S∩T))) z := by
  rw [candidate_cost x ok S sub c hc T no into out]
  let vs := (votes x).map (restrict S)
  have full' := DodgsonProfiles.restricted_complete (full x ok) sub
  have valid : ∀ v∈vs,c∈v ∧ v.Nodup := by
    intro v hv
    obtain ⟨nd,set⟩ := full' v hv
    exact ⟨List.mem_toFinset.mp (set.symm ▸ hc),nd⟩
  have step (z : Names) (hz : z.toFinset=S∩T) :
      Choices (((votes x).map (fun v => upward c (restrict S v))).map (clip (S∩T))) z ↔
      ∃ s : List Move,s.map (old c)=vs ∧ crossed s=z := by
    rw [clip_choices _ _ z (fun a ha => hz ▸ List.mem_toFinset.mpr ha)]
    simpa only [vs,List.map_map,Function.comp_def] using choices_iff c vs z valid
  constructor
  · rintro ⟨s,hs,nd,st⟩
    exact ⟨crossed s,nd,st,(step _ st).2 ⟨s,hs,rfl⟩⟩
  · rintro ⟨z,nd,st,hh⟩
    obtain ⟨s,hs,rfl⟩ := (step _ st).1 hh
    exact ⟨s,hs,nd,st⟩

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

def menuOn (S T : Finset ℕ) (c : ℕ) (v : Names) := clip T (upward c (restrict S v))

theorem restricted_upward (S : Finset ℕ) (c : ℕ) (L R : Names) (hc : c∈S)
    (nd : (L++c::R).Nodup) : upward c (restrict S (L++c::R))=(restrict S L).reverse := by
  have eq : restrict S (L++c::R)=restrict S L++c::restrict S R := by simp [restrict,List.filter_append,hc]
  rw [eq]; exact above_split _ _ (eq ▸ nd.filter _)

theorem reversed_upward (S : Finset ℕ) (c : ℕ) (L R : Names) (hc : c∈S)
    (nd : (L++c::R).Nodup) : upward c (restrict S (L++c::R).reverse)=restrict S R := by
  have eq : (L++c::R).reverse=R.reverse++c::L.reverse := by simp [List.reverse_append,List.append_assoc]
  rw [eq,restricted_upward S c _ _ hc (eq ▸ List.nodup_reverse.mpr nd)]
  simp [restrict,List.filter_reverse]

theorem ballot_menu (names up : Names) (S T : Finset ℕ) (c : ℕ) (hc : c∈S)
    (nd : (ballot names c up).Nodup) :
    menuOn S T c (ballot names c up)=clip T (restrict S up) := by
  let R := names.filter (fun a => a≠c ∧ a∉up)
  have eq : ballot names c up=up.reverse++c::R := by simp [ballot,R,List.append_assoc]
  rw [menuOn,eq,restricted_upward S c _ _ hc (eq ▸ nd)]
  simp [restrict,List.filter_reverse]

theorem clip_stops (T : Finset ℕ) (bank rest : Names) (used : bank≠[]) (safe : ∀ a∈bank,a∉T) :
    clip T (bank++rest)=[] := by
  cases bank with
  | nil => exact (used rfl).elim
  | cons a bank => simp [clip,safe a (List.mem_cons_self ..)]

/-- Both orientations of a ranking have empty usable prefixes when the contender is bracketed by surviving guard blocks. -/
theorem guarded_menu (S T : Finset ℕ) (c : ℕ) (L G H R : Names) (hc : c∈S)
    (nd : ((L++G)++c::(H++R)).Nodup)
    (left : restrict S G≠[]) (right : restrict S H≠[])
    (g : ∀ a∈G,a∉T) (h : ∀ a∈H,a∉T) :
    menuOn S T c ((L++G)++c::(H++R))=[] ∧ menuOn S T c ((L++G)++c::(H++R)).reverse=[] := by
  constructor
  · rw [menuOn,restricted_upward S c _ _ hc nd]
    change clip T (((L++G).filter (·∈S)).reverse)=[]
    rw [List.filter_append,List.reverse_append]
    apply clip_stops
    · simpa [restrict] using left
    · intro a ha; exact g a (List.mem_filter.mp (List.mem_reverse.mp ha)).1
  · rw [menuOn,reversed_upward S c _ _ hc nd]
    change clip T ((H++R).filter (·∈S))=[]
    rw [List.filter_append]
    exact clip_stops _ _ _ right (fun a ha => h a (List.mem_filter.mp ha).1)

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

def bankKept (x : Formula) (S : Finset ℕ) (keep : ℕ → Bool) :=
  ∀ j : ℕ,j < 4 → ∃ a∈bank x j,a∈S ∧ keep a=true

private theorem active_bank (x : Formula) (S : Finset ℕ) (keep : ℕ → Bool) (ok : bankKept x S keep)
    {j : ℕ} (hj : j < 4) : restrict S ((bank x j).filter keep)≠[] := by
  obtain ⟨a,ha,hs,hk⟩ := ok j hj
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha,hk⟩,decide_eq_true hs⟩)

theorem not_guard_p (x : Formula) (j : ℕ) {a : ℕ} (ha : a∈bank x j) : a∉pOpponents x := by
  have zone := (taggedBank x j).2 a ha
  intro ht; rcases Finset.mem_insert.mp ht with rfl|h
  · have := q_reg <;> omega
  · have := pset x (List.mem_toFinset.mp h) <;> omega

theorem not_guard_q (x : Formula) (j : ℕ) {a : ℕ} (ha : a∈bank x j) : a∉qOpponents x := by
  have zone := (taggedBank x j).2 a ha
  intro ht; rcases Finset.mem_insert.mp ht with rfl|h
  · have := p_reg <;> omega
  · rcases Finset.mem_union.mp h with r|t
    · have := (taggedRefs x).2 a (List.mem_toFinset.mp r) <;> omega
    · have := qset x (List.mem_toFinset.mp t) <;> omega

private theorem bracket_filter (S T : Finset ℕ) (c : ℕ) (keep : ℕ → Bool) (A B L G H R : Names)
    (hc : c∈S) (kc : keep c=true) (v : Names) (eq : v=A++(((L++G)++c::(H++R)).filter keep)++B)
    (nd : v.Nodup) (left : restrict S (G.filter keep)≠[]) (right : restrict S (H.filter keep)≠[])
    (g : ∀ a∈G,a∉T) (h : ∀ a∈H,a∉T) :
    menuOn S T c v=[] ∧ menuOn S T c v.reverse=[] := by
  have vv : v=((A++L.filter keep)++G.filter keep)++c::(H.filter keep++(R.filter keep++B)) := by
    rw [eq]; simp [List.filter_append,kc,List.append_assoc]
  rw [vv]
  exact guarded_menu _ _ _ _ _ _ _ hc (vv ▸ nd) left right
    (fun a ha => g a (List.mem_filter.mp ha).1) (fun a ha => h a (List.mem_filter.mp ha).1)

theorem p_shield (x : Formula) (S : Finset ℕ) (keep : ℕ → Bool) (A B : Names) (hp : p∈S)
    (kp : keep p=true) (surv : bankKept x S keep) (v : Names) (eq : v=A++(base x).filter keep++B) (nd : v.Nodup) :
    menuOn S (pOpponents x) p v=[] ∧ menuOn S (pOpponents x) p v.reverse=[] := by
  let R := [q]++bank x 2++refs x++blockers x++targetsP x++targetsQ x++bank x 3
  have shape : base x=([]++bank x 0)++p::(bank x 1++R) := by simp [base,R,List.append_assoc]
  exact bracket_filter S _ p keep A B [] (bank x 0) (bank x 1) R hp kp v (shape ▸ eq) nd
    (active_bank x S keep surv (by decide)) (active_bank x S keep surv (by decide)) (fun _ => not_guard_p x 0) (fun _ => not_guard_p x 1)

theorem q_shield (x : Formula) (S : Finset ℕ) (keep : ℕ → Bool) (A B : Names) (hq : q∈S)
    (kq : keep q=true) (surv : bankKept x S keep) (v : Names) (eq : v=A++(base x).filter keep++B) (nd : v.Nodup) :
    menuOn S (qOpponents x) q v=[] ∧ menuOn S (qOpponents x) q v.reverse=[] := by
  let R := refs x++blockers x++targetsP x++targetsQ x++bank x 3
  have shape : base x=((bank x 0++[p])++bank x 1)++q::(bank x 2++R) := by simp [base,R,List.append_assoc]
  exact bracket_filter S _ q keep A B _ (bank x 1) (bank x 2) R hq kq v (shape ▸ eq) nd
    (active_bank x S keep surv (by decide)) (active_bank x S keep surv (by decide)) (fun _ => not_guard_q x 1) (fun _ => not_guard_q x 2)

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

theorem surviving_length (l : Names) (nd : l.Nodup) (keep : ℕ → Bool) (gone : Finset ℕ)
    (limit : ∀ a∈l,keep a=false → a∈gone) : l.length ≤ (l.filter keep).length+gone.card := by
  let lost := l.filter (fun a => !(keep a))
  have eq := l.length_eq_length_filter_add keep
  have sub : lost.toFinset⊆gone := by
    intro a ha
    obtain ⟨al,ab⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
    exact limit a al (by simpa using ab)
  have sz := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (nd.filter _)] at sz
  change l.length=(l.filter keep).length+lost.length at eq
  change lost.length ≤ gone.card at sz
  omega

def stableBanks (x : Formula) (S : Finset ℕ) := ∀ j : ℕ,j < 4 → 3 ≤ (restrict S (bank x j)).length
theorem after_deletions (x : Formula) (S D : Finset ℕ) (small : D.card ≤ x.1)
    (gone : ∀ j : ℕ,j < 4 → ∀ a∈bank x j,a∉S → a∈D) :
    ∀ j : ℕ,j < 4 → bound x+4 ≤ (restrict S (bank x j)).length := by
  intro j hj
  have n := surviving_length (bank x j) (taggedBank x j).1 (fun a => decide (a∈S)) D
    (fun a ha h => gone j hj a ha (by simpa using h))
  have eq : (bank x j).length=bound x+x.1+4 := by simp [bank]
  change _ ≤ (restrict S (bank x j)).length+D.card at n
  omega

/-- After removing any two endpoints of a McGarvey pair, each large guard block still shields its adjoining candidate. -/
theorem stable_pair (x : Formula) (S : Finset ℕ) (ok : stableBanks x S) (a b : ℕ) :
    bankKept x S (fun t => decide (t≠a ∧ t≠b)) := by
  intro j hj
  let l := restrict S (bank x j)
  let D : Finset ℕ := {a,b}
  have le : D.card ≤ 2 := by
    by_cases e : a=b <;> simp [D,e]
  let keep := fun t => decide (t≠a ∧ t≠b)
  have how (v : ℕ) (_ : v∈l) (h : keep v=false) : v∈D := by
    by_cases va : v=a
    · simp [D,va]
    · have vb : v=b := by by_contra nb; simp [keep,va,nb] at h
      simp [D,vb]
  have size := surviving_length l ((taggedBank x j).1.filter _) keep D how
  have lo : 3 ≤ l.length := ok j hj
  have nonempty : 0 < (l.filter keep).length := by omega
  obtain ⟨v,vm⟩ := List.length_pos_iff_exists_mem.mp nonempty
  obtain ⟨vs,k⟩ := List.mem_filter.mp vm
  obtain ⟨bankmem,part⟩ := List.mem_filter.mp vs
  exact ⟨v,bankmem,of_decide_eq_true part,k⟩

theorem menu_stable (x : Formula) (S : Finset ℕ) (ok : stableBanks x S) (c : ℕ) (m : Names)
    (rc : region c < 10) (rm : ∀ a∈m,region a < 10) : bankKept x S (fun a => decide (a≠c ∧ a∉m)) := by
  intro j hj
  have lo := ok j hj
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (restrict S (bank x j)).length by omega)
  obtain ⟨ab,as⟩ := List.mem_filter.mp ha
  have ar := (taggedBank x j).2 a ab
  have ac : a≠c := by rintro rfl <;> omega
  have am : a∉m := by intro h; have := rm a h <;> omega
  exact ⟨a,ab,of_decide_eq_true as,decide_eq_true ⟨ac,am⟩⟩

end VHC.DodgsonConstruction


namespace VHC.DnfObstruction
open BudgetCoreExchange
/-- A transversal chooses one false literal from each DNF term. Existential
literals must agree with the fixed first assignment, and selections of the same
universal variable must prescribe the same truth value. -/
def Transversal (φ : DNF) (x : Fin φ.n → Bool) : Prop :=
  ∃ pick : Fin φ.terms.length → Lit φ.n φ.m,
    (∀ i, pick i∈φ.terms[i]) ∧
    (∀ i v, (pick i).1=Sum.inl v → x v≠(pick i).2) ∧
    ∀ i j v, (pick i).1=Sum.inr v → (pick j).1=Sum.inr v → (pick i).2=(pick j).2

theorem iff_falsified (φ : DNF) (x : Fin φ.n → Bool) :
    Transversal φ x ↔ ∃ y : Fin φ.m → Bool, ¬φ.Eval x y := by
  classical
  constructor
  · rintro ⟨pick,hmem,hx,consistent⟩
    let y := fun v : Fin φ.m => decide (∃ i, (pick i).1=Sum.inr v ∧ (pick i).2=false)
    refine ⟨y,?_⟩
    rintro ⟨t,ht,sat⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ht
    let a : Fin φ.terms.length := ⟨i,hi⟩
    have eq' : φ.terms[a]=t := eq
    have hit := eq' ▸ hmem a
    have value := sat (pick a) hit
    rcases hv : (pick a).1 with v|v
    · have same : x v=(pick a).2 := by simpa [DNF.litTrue,hv] using value
      exact hx a v hv same
    · have same : y v=(pick a).2 := by simpa [DNF.litTrue,hv] using value
      cases hp : (pick a).2
      · have e : y v=true := decide_eq_true ⟨a,hv,hp⟩
        rw [e,hp] at same; contradiction
      · have no : ¬ ∃ i, (pick i).1=Sum.inr v ∧ (pick i).2=false := by
          rintro ⟨j,hj,hb⟩
          have h := consistent a j v hv hj
          rw [hp,hb] at h; contradiction
        have e : y v=false := decide_eq_false no
        rw [e,hp] at same; contradiction
  · rintro ⟨y,no⟩
    have witness (i : Fin φ.terms.length) : ∃ l∈φ.terms[i], DNF.litTrue x y l=false := by
      by_contra! h
      apply no
      exact ⟨φ.terms[i],List.getElem_mem _,fun l hl => by simpa using h l hl⟩
    choose pick hp bad using witness
    refine ⟨pick,hp,?_,?_⟩
    · intro i v hv
      have e := bad i
      simpa [DNF.litTrue,hv] using e
    · intro i j v hi hj
      have e : y v≠(pick i).2 := by simpa [DNF.litTrue,hi] using bad i
      have f : y v≠(pick j).2 := by simpa [DNF.litTrue,hj] using bad j
      cases a : (pick i).2 <;> cases b : (pick j).2 <;> cases c : y v <;> simp_all
theorem qtrue_iff (φ : DNF) : φ.QTrue ↔ ∃ x, ¬Transversal φ x := by
  classical
  simp only [DNF.QTrue,iff_falsified,not_exists,not_not]
end VHC.DnfObstruction


namespace VHC.DodgsonMenus
open BudgetCoreExchange
abbrev Term (φ : DNF) := Fin φ.terms.length
abbrev Occ (φ : DNF) := (i : Term φ) × Fin (φ.terms[i].length)
def occs (φ : DNF) := (List.finRange φ.terms.length).flatMap (fun i =>
  (List.finRange φ.terms[i].length).map (fun j => (⟨i,j⟩ : Occ φ)))
theorem mem_occs (φ : DNF) (o : Occ φ) : o∈occs φ := by
  obtain ⟨i,j⟩ := o
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
def lit (φ : DNF) (o : Occ φ) : Lit φ.n φ.m := φ.terms[o.1][o.2]
inductive Target (φ : DNF)
  | clause : Term φ → Target φ
  | token : Occ φ → Target φ
  | variable : Fin φ.m → Target φ
  | buffer : Target φ
  deriving DecidableEq
abbrev Row (φ : DNF) := Occ φ ⊕ (Fin φ.m × Bool)
def group (φ : DNF) (v : Fin φ.m) (b : Bool) : List (Target φ) :=
  ((occs φ).filter (fun o => decide (lit φ o=(Sum.inr v,b)))).map Target.token
def menu (φ : DNF) (x : Fin φ.n → Bool) : Row φ → List (Target φ)
  | .inl o => match (lit φ o).1 with
    | .inl v => if x v=(lit φ o).2 then [.buffer,.clause o.1] else [.clause o.1]
    | .inr _ => [.token o,.clause o.1]
  | .inr (v,b) => group φ v b ++ [.variable v]
def needed (φ : DNF) : Target φ → Prop
  | .buffer => False
  | .token o => ∃ v, (lit φ o).1=.inr v
  | _ => True
def Exact (φ : DNF) (x : Fin φ.n → Bool) : Prop :=
  ∃ use : Row φ → List (Target φ), (∀ r, (use r).IsPrefix (menu φ x r)) ∧
    (∀ r a, a∈use r → needed φ a) ∧
    ∀ a, needed φ a → ∃! r, a∈use r

theorem group_token (φ : DNF) (v : Fin φ.m) (b : Bool) (o : Occ φ) :
    Target.token o∈group φ v b ↔ lit φ o=(.inr v,b) := by simp [group,mem_occs]
private theorem group_only (φ : DNF) (v : Fin φ.m) (b : Bool) {a : Target φ} (h : a∈group φ v b) :
    ∃ o, a=.token o := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp h
  exact ⟨o,rfl⟩
private theorem ends {A : Type} {k : A} {xs ys : List A} (h : ys.IsPrefix (xs++[k]))
    (hk : k∈ys) (fresh : k∉xs) : ys=xs++[k] := by
  obtain ⟨ts,e⟩ := h
  by_cases l : ys.length ≤ xs.length
  · have takeEq := congrArg (List.take ys.length) e
    simp only [List.take_left,List.take_append_of_le_length l] at takeEq
    have := List.mem_of_mem_take (takeEq ▸ hk)
    exact False.elim (fresh this)
  · have le := congrArg List.length e
    have n : ts=[] := by apply List.length_eq_zero_iff.mp; simp at le <;> omega
    simpa [n] using e

private theorem var_row (φ : DNF) (x) (v : Fin φ.m) (r : Row φ) (h : Target.variable v∈menu φ x r) :
    ∃ b, r=.inr (v,b) := by
  rcases r with o|⟨u,b⟩
  · cases e : (lit φ o).1 <;> simp [menu,e] at h
    split at h <;> simp_all
  · rcases List.mem_append.mp h with g|atEnd
    · obtain ⟨_,eq⟩ := group_only _ _ _ g; cases eq
    · have same : v=u := by simpa using atEnd
      exact ⟨b,by rw [same]⟩

private theorem clause_row (φ : DNF) (x) (i : Term φ) (r : Row φ) (h : Target.clause i∈menu φ x r) :
    ∃ o : Occ φ, r=.inl o ∧ o.1=i := by
  rcases r with o|⟨v,b⟩
  · refine ⟨o,rfl,?_⟩
    cases e : (lit φ o).1 <;> simp [menu,e] at h
    · split at h <;> simp_all
    · exact h.symm
  · rcases List.mem_append.mp h with g|atEnd
    · obtain ⟨_,eq⟩ := group_only _ _ _ g; cases eq
    · simp at atEnd

theorem sound (φ : DNF) (x) (cover : Exact φ x) : ∃ y, ¬φ.Eval x y := by
  classical
  obtain ⟨use,pre,only,all⟩ := cover
  have each (v : Fin φ.m) : ∃ b, Target.variable v∈use (.inr (v,b)) := by
    obtain ⟨r,hr,_⟩ := all (.variable v) trivial
    obtain ⟨b,rfl⟩ := var_row φ x v r ((pre r).subset hr)
    exact ⟨b,hr⟩
  choose y hy using each
  have full (v : Fin φ.m) : use (.inr (v,y v))=group φ v (y v)++[.variable v] := by
    apply ends (pre _) (hy v)
    intro h; obtain ⟨_,bad⟩ := group_only _ _ _ h; cases bad
  refine ⟨y,?_⟩
  rintro ⟨t,ht,good⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ht
  let ti : Term φ := ⟨i,hi⟩
  obtain ⟨r,hr,_⟩ := all (.clause ti) trivial
  obtain ⟨o,rfl,term⟩ := clause_row φ x ti r ((pre r).subset hr)
  have sat : DNF.litTrue x y (lit φ o)=true := by
    apply good
    have e : φ.terms[o.1]=t := (congrArg (fun j : Term φ => φ.terms[j]) term).trans eq
    rw [←e]; exact List.getElem_mem ..
  have complete (xs : List (Target φ)) (shape : menu φ x (.inl o)=xs++[.clause ti])
      (no : Target.clause ti∉xs) : use (.inl o)=xs++[.clause ti] :=
    ends (by rw [←shape]; exact pre _) hr no
  cases k : (lit φ o).1 with
  | inl v =>
    have same : x v=(lit φ o).2 := by simpa [DNF.litTrue,k] using sat
    have g := complete [.buffer] (by simp [menu,k,same,term]) (by simp)
    exact only _ .buffer (by rw [g]; simp)
  | inr v =>
    have same : y v=(lit φ o).2 := by simpa [DNF.litTrue,k] using sat
    have g := complete [.token o] (by simp [menu,k,term]) (by simp)
    have f : .token o∈use (.inr (v,y v)) := by
      rw [full]; apply List.mem_append_left; apply (group_token ..).2; exact Prod.ext k same.symm
    obtain ⟨_,_,unq⟩ := all (.token o) ⟨v,k⟩
    have a := unq (.inl o) (show Target.token o∈use (.inl o) by rw [g]; simp)
    have b := unq (.inr (v,y v)) f
    cases a.trans b.symm
end VHC.DodgsonMenus


namespace VHC.DodgsonMenus
open BudgetCoreExchange

private def crosses (φ : DNF) (y : Fin φ.m → Bool) (o : Occ φ) : Bool :=
  match (lit φ o).1 with
  | .inl _ => false
  | .inr v => decide (y v≠(lit φ o).2)
private def plan (φ : DNF) (y : Fin φ.m → Bool) (pick : (i : Term φ) → Occ φ) : Row φ → List (Target φ)
  | .inr (v,b) => if y v=b then group φ v b ++ [.variable v] else []
  | .inl o => (if crosses φ y o then [.token o] else []) ++ (if pick o.1=o then [.clause o.1] else [])
private theorem in_occ (φ : DNF) (y pick) (o : Occ φ) (t : Target φ) :
    t∈plan φ y pick (.inl o) ↔
    (crosses φ y o=true ∧ t=.token o) ∨ (pick o.1=o ∧ t=.clause o.1) := by
  by_cases h : crosses φ y o=true <;> by_cases k : pick o.1=o <;> simp [plan,h,k]
private theorem in_var (φ : DNF) (y pick) (v : Fin φ.m) (b : Bool) (t : Target φ) :
    t∈plan φ y pick (.inr (v,b)) ↔
    y v=b ∧ ((∃ o, lit φ o=(Sum.inr v,b) ∧ t=.token o) ∨ t=.variable v) := by
  by_cases h : y v=b <;> simp [plan,h,group,mem_occs,eq_comm (a:=t)]

theorem complete (φ : DNF) (x : Fin φ.n → Bool) (bad : ∃ y, ¬φ.Eval x y) : Exact φ x := by
  classical
  obtain ⟨y,hy⟩ := bad
  have witness (i : Term φ) : ∃ j : Fin φ.terms[i].length, DNF.litTrue x y (φ.terms[i][j])=false := by
    by_contra! h; apply hy; refine ⟨φ.terms[i],List.getElem_mem _,?_⟩
    intro l hl; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hl
    simpa using h ⟨j,hj⟩
  choose sel fail using witness
  let pick (i : Term φ) : Occ φ := ⟨i,sel i⟩
  have idx (i : Term φ) : (pick i).1=i := rfl
  have falseLit (o : Occ φ) (chosen : pick o.1=o) : DNF.litTrue x y (lit φ o)=false := by
    have f := fail o.1
    change DNF.litTrue x y (lit φ (pick o.1))=false at f
    rw [chosen] at f; exact f
  refine ⟨plan φ y pick,?_,?_,?_⟩
  · rintro (o|⟨v,b⟩)
    · cases h : (lit φ o).1 with
      | inl v =>
        by_cases sel : pick o.1=o
        · have ne : x v≠(lit φ o).2 := by simpa [DNF.litTrue,h] using falseLit o sel
          simp [plan,menu,crosses,h,sel,ne]
        · simp [plan,menu,crosses,h,sel]
      | inr v =>
        by_cases sel : pick o.1=o
        · have ne : y v≠(lit φ o).2 := by simpa [DNF.litTrue,h] using falseLit o sel
          simp [plan,menu,crosses,h,sel,ne]
        · by_cases ne : y v≠(lit φ o).2 <;> simp [plan,menu,crosses,h,sel,ne]
    · by_cases h : y v=b <;> simp [plan,menu,h]
  · rintro (o|⟨v,b⟩) t mem
    · rcases (in_occ ..).1 mem with ⟨cr,rfl⟩|⟨_,rfl⟩
      · cases ho : (lit φ o).1 with
        | inl _ => simp [crosses,ho] at cr
        | inr u => exact ⟨u,ho⟩
      · trivial
    · rcases ((in_var ..).1 mem).2 with ⟨o,ho,rfl⟩|rfl
      · exact ⟨v,congrArg Prod.fst ho⟩
      · trivial
  · intro t need
    cases t with
    | buffer => exact False.elim need
    | clause i =>
      refine ⟨.inl (pick i),(in_occ ..).2 (Or.inr ⟨by rw [idx],by rw [idx]⟩),?_⟩
      rintro (o|⟨v,b⟩) mem
      · rcases (in_occ ..).1 mem with ⟨_,e⟩|⟨sel,e⟩
        · cases e
        · cases e; rw [sel]
      · rcases ((in_var ..).1 mem).2 with ⟨_,_,e⟩|e <;> cases e
    | «variable» v =>
      refine ⟨.inr (v,y v),(in_var ..).2 ⟨rfl,Or.inr rfl⟩,?_⟩
      rintro (o|⟨u,b⟩) mem
      · rcases (in_occ ..).1 mem with ⟨_,e⟩|⟨_,e⟩ <;> cases e
      · rcases (in_var ..).1 mem with ⟨hb,⟨_,_,e⟩|e⟩
        · cases e
        · cases e; rw [hb]
    | token o =>
      obtain ⟨v,hv⟩ := need
      by_cases yes : y v=(lit φ o).2
      · have eq : lit φ o=(.inr v,y v) := Prod.ext hv yes.symm
        refine ⟨.inr (v,y v),(in_var ..).2 ⟨rfl,Or.inl ⟨o,eq,rfl⟩⟩,?_⟩
        rintro (w|⟨u,b⟩) mem
        · rcases (in_occ ..).1 mem with ⟨cr,e⟩|⟨_,e⟩
          · cases e; simp [crosses,hv,yes] at cr
          · cases e
        · rcases (in_var ..).1 mem with ⟨_,⟨w,litEq,e⟩|e⟩
          · cases e; rw [eq] at litEq; cases litEq; rfl
          · cases e
      · have cr : crosses φ y o=true := by simp [crosses,hv,yes]
        refine ⟨.inl o,(in_occ ..).2 (Or.inl ⟨cr,rfl⟩),?_⟩
        rintro (w|⟨u,b⟩) mem
        · rcases (in_occ ..).1 mem with ⟨_,e⟩|⟨_,e⟩ <;> cases e; rfl
        · rcases (in_var ..).1 mem with ⟨hb,⟨w,litEq,e⟩|e⟩
          · cases e
            have vu : v=u := Sum.inr.inj (hv.symm.trans (congrArg Prod.fst litEq))
            subst u
            exact (yes (hb.trans (congrArg Prod.snd litEq).symm)).elim
          · cases e

theorem quantified (φ : DNF) : φ.QTrue ↔ ∃ x, ¬Exact φ x := by
  classical
  have eq (x : Fin φ.n → Bool) := Iff.intro (sound φ x) (complete φ x)
  simp only [DNF.QTrue,eq,not_exists,not_not]
end VHC.DodgsonMenus


namespace VHC.DodgsonGains
open KemenyMembership

def front (c : ℕ) (v : Names) := (upward c v).head?
def slots (c a : ℕ) (vs : Votes) := (vs.filter (fun v => front c v=some a)).length
theorem slots_cons (c a : ℕ) (v : Names) (vs : Votes) :
    slots c a (v::vs)=(if front c v=some a then 1 else 0)+slots c a vs := by
  by_cases h : front c v=some a <;> simp [slots,h,List.filter_cons,Nat.add_comm]
private theorem select (c : ℕ) (v : Names) (hc : c∈v) (nd : v.Nodup) (u t : Names)
    (ut : upward c v=u++t) : ∃ m : Move,old c m=v ∧ m.2.1=u.reverse := by
  obtain ⟨L,R,eq⟩ := List.append_of_mem hc
  rw [eq,above_split L R (eq ▸ nd)] at ut
  have lr := congrArg List.reverse ut
  simp only [List.reverse_reverse,List.reverse_append] at lr
  exact ⟨(t.reverse,u.reverse,R),by change (t.reverse++u.reverse)++c::R=v; rw [←lr,←eq],rfl⟩
private theorem adjacent (c a : ℕ) (v : Names) (hc : c∈v) (nd : v.Nodup) (h : front c v=some a) :
    ∃ m : Move,old c m=v ∧ m.2.1=[a] := by
  cases e : upward c v with
  | nil => simp [front,e] at h
  | cons b t => have ba : b=a := by simpa [front,e] using h
                subst b; exact select c v hc nd [a] t e
theorem select_neighbors (c a b : ℕ) (ne : a≠b) (vs : Votes) (ok : ∀ v∈vs,c∈v ∧ v.Nodup)
    (A B : ℕ) (ca : A ≤ slots c a vs) (cb : B ≤ slots c b vs) :
    ∃ s : List Move,s.map (old c)=vs ∧ total s=A+B ∧ passed s a=A ∧ passed s b=B := by
  induction vs generalizing A B with
  | nil =>
    have eqA : A=0 := Nat.eq_zero_of_le_zero ca
    have eqB : B=0 := Nat.eq_zero_of_le_zero cb
    subst A; subst B; exact ⟨[],rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨hc,nd⟩ := ok v (List.mem_cons_self ..)
    have tail (u) (hu : u∈vs) := ok u (List.mem_cons_of_mem _ hu)
    rw [slots_cons] at ca cb
    by_cases useA : front c v=some a ∧ 0 < A
    · have noB : front c v≠some b := fun e => ne (Option.some.inj (useA.1.symm.trans e))
      rw [if_pos useA.1] at ca; rw [if_neg noB] at cb
      obtain ⟨m,hm,block⟩ := adjacent c a v hc nd useA.1
      obtain ⟨s,hs,cost,hA,hB⟩ := ih tail (A-1) B (by omega) (by omega)
      refine ⟨m::s,by simp [hm,hs],?_,?_,?_⟩
      · change m.2.1.length+total s=A+B; rw [block,cost]; simp <;> omega
      · have hit : a∈m.2.1 := by simp [block]
        simp [passed,hit,List.filter_cons] at hA ⊢ <;> omega
      · have miss : b∉m.2.1 := by simp [block,ne.symm]
        simpa [passed,miss,List.filter_cons] using hB
    · have ca' : A ≤ slots c a vs := by split at ca <;> simp_all <;> omega
      by_cases useB : front c v=some b ∧ 0 < B
      · rw [if_pos useB.1] at cb
        obtain ⟨m,hm,block⟩ := adjacent c b v hc nd useB.1
        obtain ⟨s,hs,cost,hA,hB⟩ := ih tail A (B-1) ca' (by omega)
        refine ⟨m::s,by simp [hm,hs],?_,?_,?_⟩
        · change m.2.1.length+total s=A+B; rw [block,cost]; simp <;> omega
        · have miss : a∉m.2.1 := by simp [block,ne]
          simpa [passed,miss,List.filter_cons] using hA
        · have hit : b∈m.2.1 := by simp [block]
          simp [passed,hit,List.filter_cons] at hB ⊢ <;> omega
      · have cb' : B ≤ slots c b vs := by split at cb <;> simp_all <;> omega
        obtain ⟨m,hm,block⟩ := select c v hc nd [] (upward c v) rfl
        obtain ⟨s,hs,cost,hA,hB⟩ := ih tail A B ca' cb'
        refine ⟨m::s,by simp [hm,hs],?_,?_,?_⟩
        · change m.2.1.length+total s=A+B; simp [block,cost]
        · simpa [passed,block,List.filter_cons] using hA
        · simpa [passed,block,List.filter_cons] using hB
end VHC.DodgsonGains


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

private theorem adjacent_restrict (S : Finset ℕ) (L R : Names) {a d : ℕ}
    (ha : a∈S) (hd : d∈S) (nd : (L++a::d::R).Nodup) :
    front d (restrict S (L++a::d::R))=some a := by
  let L' := (restrict S L)++[a]
  have eq : restrict S (L++a::d::R)=L'++d::(restrict S R) := by simp [L',restrict,List.filter_append,ha,hd]
  have nod : (L'++d::(restrict S R)).Nodup := eq ▸ nd.filter _
  rw [front,eq,above_split _ _ nod]
  simp [L']
private theorem slot_append (c a : ℕ) (V W : Votes) : slots c a (V++W)=slots c a V+slots c a W := by
  simp [slots,List.filter_append]
private theorem pair_slots (names : Names) {a d : ℕ} (ne : a≠d) (nd : names.Nodup)
    (ha : a∈names) (hd : d∈names) {S : Finset ℕ} (active : a∈S) (alive : d∈S) :
    slots d a ((Kem.pairVotes names (a,d)).map (restrict S))=2 := by
  let R := Kem.rest names a d
  have valid := pair_rank names nd a d ne ha hd
  have f := (valid (a::d::R) (by simp [Kem.pairVotes,R])).1
  have g := (valid (R.reverse++[a,d]) (by simp [Kem.pairVotes,R])).1
  have u := adjacent_restrict S [] R active alive f
  have v := adjacent_restrict S R.reverse [] active alive g
  change slots d a [restrict S (a::d::R),restrict S (R.reverse++[a,d])]=2
  rw [slots_cons,slots_cons]
  simp only [List.nil_append] at u
  simp [u,v,slots]
private theorem edge_slots (names : Names) {a d : ℕ} (ne : a≠d) (nd : names.Nodup)
    (ha : a∈names) (hd : d∈names) {S : Finset ℕ} (active : a∈S) (alive : d∈S) (E : List I) :
    2*E.count (a,d) ≤ slots d a ((Kem.mcVotes names E).map (restrict S)) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change _ ≤ slots d a (((Kem.pairVotes names e)++Kem.mcVotes names E).map _)
    rw [List.map_append,slot_append]
    by_cases eq : e=(a,d)
    · subst e
      rw [pair_slots names ne nd ha hd active alive]
      simp only [List.count_cons_self] <;> omega
    · simp [List.count_cons,beq_iff_eq,eq,Ne.symm eq] <;> omega

theorem referee_p_slots (x : Formula) {S : Finset ℕ} {d : ℕ} (ref : d∈refs x) (hp : p∈S) (hd : d∈S) :
    bound x-1 ≤ slots d p ((votes x).map (restrict S)) := by
  have lb := edge_slots (base x) (ref_not_p ref).symm (base_nodup x) (p_in x) (ref_in ref) hp hd (edges x)
  rw [edge_count] at lb
  have np : p∉refs x := fun h => ref_not_p h rfl
  simp [weight,ref,ref_not_ordinary ref,pq,np] at lb
  change _ ≤ slots d p ((((rows x).flatMap (fun v => [v,v.reverse]))++Kem.mcVotes (base x) (edges x)).map _)
  rw [List.map_append,slot_append]; have := referee_budget x <;> omega

theorem referee_q_slots (x : Formula) {S : Finset ℕ} {d : ℕ} (ref : d∈refs x) (hq : q∈S) (hd : d∈S) :
    1 ≤ slots d q ((votes x).map (restrict S)) := by
  let row := ballot (base x) q [d]
  let R := (base x).filter (fun a => a≠q ∧ a∉[d])
  have e : row.reverse=R.reverse++[q,d] := by simp [row,ballot,R,List.reverse_append,List.append_assoc]
  have ok := ballot_rank (base_nodup x) (List.nodup_singleton d)
    (show q∉[d] by simpa using (ref_not_q ref).symm) (q_in x) (show [d]⊆base x from fun a h => List.mem_singleton.mp h ▸ ref_in ref)
  have nd : (R.reverse++[q,d]).Nodup := e ▸ (List.nodup_reverse.mpr ok.1)
  have yes := adjacent_restrict S R.reverse [] hq hd nd
  have rowmem : row∈rows x := by
    unfold rows
    exact List.mem_append_right _ (List.mem_map.mpr ⟨d,ref,rfl⟩)
  have inclusion : row.reverse∈votes x := List.mem_append_left _ (List.mem_flatMap.mpr ⟨row,rowmem,by simp⟩)
  apply List.length_pos_of_mem (a:=restrict S row.reverse)
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨row.reverse,inclusion,rfl⟩,by simpa [e] using yes⟩

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

private theorem single_le (s : List Move) (d : ℕ) : passed s d ≤ total s := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    have ne (h : d∈m.2.1) := List.length_pos_of_mem h
    by_cases h : d∈m.2.1 <;> simp [passed,total,h,List.filter_cons] at * <;> omega

private theorem two_le (s : List Move) (a b : ℕ) (ne : a≠b) : passed s a+passed s b ≤ total s := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    have big (ha : a∈m.2.1) (hb : b∈m.2.1) : 2 ≤ m.2.1.length := by
      have sub : ({a,b} : Finset ℕ)⊆m.2.1.toFinset := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl|hc
        · exact List.mem_toFinset.mpr ha
        · exact (Finset.mem_singleton.mp hc).symm ▸ List.mem_toFinset.mpr hb
      simpa [ne] using (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    have pos {v : ℕ} (h : v∈m.2.1) := List.length_pos_of_mem h
    by_cases ha : a∈m.2.1 <;> by_cases hb : b∈m.2.1 <;>
      first | (have h := big ha hb; simp [passed,total,ha,hb] at ih ⊢ <;> omega) | (have h := pos ha; simp [passed,total,ha,hb] at ih ⊢ <;> omega) | (have h := pos hb; simp [passed,total,ha,hb] at ih ⊢ <;> omega) | (simp [passed,total,ha,hb] at ih ⊢ <;> omega)

private theorem pass_needed (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    {c k : ℕ} (hc : c∈S) (win : feasible S (votes x) c k) :
    ∃ s : List Move,total s ≤ k ∧ ∀ d∈S,d≠c → weight x d c < weight x c d+passed s d := by
  have valid := DodgsonProfiles.restricted_complete (full x ok) sub
  obtain ⟨s,hs,cost,win'⟩ := (threshold valid hc).1 win
  refine ⟨s,cost,?_⟩
  intro d hd ne
  have h := (shifted_wins c hc s (hs.symm ▸ valid)).1 win' d hd ne
  rw [hs] at h
  have f := tally x ok sub hd hc ne
  have g := tally x ok sub hc hd ne.symm
  omega

theorem ordinary_expensive (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    {a d : ℕ} (ha : a∈S) (hd : d∈S) (ord : a∈ordinary x) (ref : d∈refs x) :
    ¬feasible S (votes x) a (bound x) := by
  intro yes
  obtain ⟨s,h,pass⟩ := pass_needed x ok sub ha yes
  have nr : a∉refs x := fun h => ref_not_ordinary h ord
  have need := pass d hd (fun e => ref_not_ordinary ref (e.symm ▸ ord))
  simp [weight,ref_not_p ref,ref_not_q ref,ordinary_not_p ord,ordinary_not_q ord,ord,nr,ref] at need
  have le := single_le s d
  omega

theorem referee_expensive (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    {d k : ℕ} (hd : d∈S) (ref : d∈refs x) (hp : p∈S) (hq : q∈S) (win : feasible S (votes x) d k) :
    bound x ≤ k := by
  obtain ⟨s,hs,need⟩ := pass_needed x ok sub hd win
  have a := need p hp (ref_not_p ref).symm
  have b := need q hq (ref_not_q ref).symm
  have np : p∉refs x := fun h => ref_not_p h rfl
  have nq : q∉refs x := fun h => ref_not_q h rfl
  have op : p∉ordinary x := fun h => ordinary_not_p h rfl
  have oq : q∉ordinary x := fun h => ordinary_not_q h rfl
  simp [weight,np,nq,op,oq,pq,pq.symm,ref,ref_not_p ref,ref_not_q ref,ref_not_ordinary ref] at a b
  have h := two_le s p q pq
  have := referee_budget x
  omega

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

/-- The least surviving referee can beat every active candidate at cost at most the preferred candidate's reference budget. -/
theorem referee_feasible (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    (hp : p∈S) {d : ℕ} (hd : d∈S) (ref : d∈refs x) (first : ∀ r∈S,r∈refs x → d ≤ r) :
    feasible S (votes x) d (bound x) := by
  let vs := (votes x).map (restrict S)
  have full' : CompleteVotes S vs := DodgsonProfiles.restricted_complete (full x ok) sub
  have valid : ∀ v∈vs,d∈v ∧ v.Nodup := by
    intro v hv; obtain ⟨nd,h⟩ := full' v hv
    exact ⟨List.mem_toFinset.mp (h.symm ▸ hd),nd⟩
  let B := if q∈S then 1 else 0
  have qs : B ≤ slots d q vs := by
    by_cases h : q∈S
    · simpa [B,h,vs] using referee_q_slots x ref h hd
    · simp [B,h]
  obtain ⟨s,eq,cost,ps,qs⟩ := select_neighbors d p q pq vs valid (bound x-1) B (referee_p_slots x ref hp hd) qs
  apply (threshold full' hd).2
  have bnd := referee_budget x
  refine ⟨s,eq,by rw [cost]; dsimp [B]; split <;> omega,?_⟩
  apply (shifted_wins d hd s (eq.symm ▸ full')).2
  intro r hr ne
  rw [eq]
  have t := tally x ok sub hd hr ne.symm
  have u := tally x ok sub hr hd ne
  have pass : weight x r d < weight x d r+passed s r := by
    have np : p∉refs x := fun h => ref_not_p h rfl
    have nq : q∉refs x := fun h => ref_not_q h rfl
    have op : p∉ordinary x := fun h => ordinary_not_p h rfl
    have oq : q∉ordinary x := fun h => ordinary_not_q h rfl
    rcases (classify x r).1 (List.mem_toFinset.mp (sub hr)) with rfl|rfl|rr|ord
    · simp [weight,ref,ref_not_ordinary ref,ref_not_p ref,ref_not_q ref,np,pq,op,ps] <;> omega
    · simp [weight,ref,ref_not_ordinary ref,ref_not_p ref,ref_not_q ref,nq,pq.symm,oq,qs,B,hr]
    · have lt : d < r := lt_of_le_of_ne (first r hr rr) ne.symm
      simp [weight,rr,ref,ref_not_p ref,ref_not_q ref,ref_not_p rr,ref_not_q rr,
        ref_not_ordinary ref,ref_not_ordinary rr,lt,lt_asymm lt]
    · have nr : r∉refs x := fun h => ref_not_ordinary h ord
      simp [weight,ref,ref_not_p ref,ref_not_q ref,ordinary_not_p ord,ordinary_not_q ord,nr,ord]
      omega
  dsimp only [vs]
  omega

theorem surviving_referee (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    (hp : p∈S) (someRef : ∃ d∈S,d∈refs x) :
    ∃ d∈S,d∈refs x ∧ feasible S (votes x) d (bound x) := by
  let D := S∩(refs x).toFinset
  have nonempty : D.Nonempty := by
    obtain ⟨d,hd,hr⟩ := someRef; exact ⟨d,Finset.mem_inter.mpr ⟨hd,List.mem_toFinset.mpr hr⟩⟩
  let d := D.min' nonempty
  obtain ⟨hd,hr⟩ := Finset.mem_inter.mp (D.min'_mem nonempty)
  have ref := List.mem_toFinset.mp hr
  exact ⟨d,hd,ref,referee_feasible x ok sub hp hd ref (fun r hs hh => D.min'_le r (Finset.mem_inter.mpr ⟨hs,List.mem_toFinset.mpr hh⟩))⟩

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

theorem p_count (x : Formula) : (pOpponents x).card=bound x := by
  have nd := ordinary_nodup x
  unfold ordinary at nd
  have h := (List.nodup_append'.mp (List.nodup_append'.mp (List.nodup_append'.mp nd).1).1).2.1
  have nq : q∉(targetsP x).toFinset := fun h => ordinary_not_q (pt_sub x (List.mem_toFinset.mp h)) rfl
  rw [pOpponents,Finset.card_insert_of_notMem nq,List.toFinset_card_of_nodup h,bound]

theorem q_count (x : Formula) : (qOpponents x).card+1=bound x := by
  have nd := ordinary_nodup x
  unfold ordinary at nd
  have h := (List.nodup_append'.mp (List.nodup_append'.mp nd).1).2.1
  have np : p∉(refs x).toFinset∪(targetsQ x).toFinset := by
    intro h; rcases Finset.mem_union.mp h with r|t
    · exact ref_not_p (List.mem_toFinset.mp r) rfl
    · exact ordinary_not_p (qt_sub x (List.mem_toFinset.mp t)) rfl
  have dis : Disjoint (refs x).toFinset (targetsQ x).toFinset :=
    Finset.disjoint_left.mpr fun _ hr ht => ref_not_ordinary (List.mem_toFinset.mp hr) (qt_sub x (List.mem_toFinset.mp ht))
  rw [qOpponents,Finset.card_insert_of_notMem np,Finset.card_union_of_disjoint dis,
    List.toFinset_card_of_nodup (taggedRefs x).1,List.toFinset_card_of_nodup h]
  have := score_gap x <;> omega

theorem p_floor (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    (hp : p∈S) {k : ℕ} (win : feasible S (votes x) p k) : (S∩pOpponents x).card ≤ k := by
  have full' := DodgsonProfiles.restricted_complete (full x ok) sub
  obtain ⟨s,hs,le,win'⟩ := (threshold full' hp).1 win
  have includes : S∩pOpponents x⊆(crossed s).toFinset := by
    intro d h
    obtain ⟨hd,ht⟩ := Finset.mem_inter.mp h
    have ne : d≠p := fun e => p_self x (e ▸ ht)
    have need := (shifted_wins p hp s (hs.symm ▸ full')).1 win' d hd ne
    rw [hs] at need
    have a := tally x ok sub hd hp ne
    have b := tally x ok sub hp hd ne.symm
    have zero := (from_p x (List.mem_toFinset.mp (sub hd)) ne).2 ht
    rw [zero,into_p] at a b
    exact List.mem_toFinset.mpr ((crossed_pos s d).1 (by omega))
  have n := (Finset.card_le_card includes).trans (List.toFinset_card_le _)
  rw [crossed_length] at n
  exact n.trans le

def covers (x : Formula) (S : Finset ℕ) (c : ℕ) (T : Finset ℕ) :=
  ∃ z : Names,z.Nodup ∧ z.toFinset=T ∧ Choices (((votes x).map (fun v => upward c (restrict S v))).map (clip T)) z

/-- For a control action preserving the score targets, only the preferred candidate and the rival can decide who wins. -/
theorem race (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (sub : S⊆(base x).toFinset)
    (hp : p∈S) (actP : pOpponents x⊆S) (actQ : qOpponents x⊆S) :
    DodgsonWinner S (votes x) p ↔ covers x S p (pOpponents x) ∧ ¬covers x S q (qOpponents x) := by
  have hq : q∈S := actP (Finset.mem_insert_self ..)
  have ref0 : referee 0∈refs x := List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  have refsActive : ∀ r∈refs x,r∈S := fun r hr => actQ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hr)))
  obtain ⟨d,hd,hr,yes⟩ := surviving_referee x ok sub hp ⟨_,refsActive _ ref0,ref0⟩
  have n := referee_budget x
  have a : S∩pOpponents x=pOpponents x := Finset.inter_eq_right.mpr actP
  have b : S∩qOpponents x=qOpponents x := Finset.inter_eq_right.mpr actQ
  have bound' : bound x-1+1=bound x := by omega
  have floor : ¬feasible S (votes x) p (bound x-1) := by
    intro hh; have low := p_floor x ok sub hp hh; rw [a,p_count] at low <;> omega
  have others (r) (hh : r∈S) (diff : r≠q) : ¬feasible S (votes x) r (bound x-1) := by
    rcases (classify x r).1 (List.mem_toFinset.mp (sub hh)) with rfl|rfl|rr|ord
    · exact floor
    · exact (diff rfl).elim
    · intro low; have := referee_expensive x ok sub hh rr hp hq low <;> omega
    · intro low; exact ordinary_expensive x ok sub hh hd ord hr (monotone low (Nat.sub_le ..))
  have e := winner_threshold hq hd (bound'.symm ▸ yes) floor others
  have pf := prefix_cost x ok S sub p hp (pOpponents x) (p_self x) (into_p x) (fun _ => from_p x)
  have qf := prefix_cost x ok S sub q hq (qOpponents x) (q_self x) (into_q x) (fun _ => from_q x)
  have qsize := q_count x
  have qcard : (qOpponents x).card=bound x-1 := by omega
  rw [a,p_count] at pf
  rw [b,qcard] at qf
  rw [e,bound',pf,qf]
  rfl
end VHC.DodgsonConstruction


namespace VHC.DodgsonGains
open KemenyMembership

theorem choose_nil (rows : List Names) : Choices rows [] := by
  induction rows with
  | nil => rfl
  | cons u us ih => exact ⟨[],u,[],rfl,rfl,ih⟩

theorem choose_cons {u h t w : Names} {us : List Names} (eq : u=h++t) (end' : Choices us w) :
    Choices (u::us) (h.reverse++w) := ⟨h,t,w,eq,rfl,end'⟩

theorem choose_skip (u : Names) {us : List Names} {w : Names} (end' : Choices us w) :
    Choices (u::us) w := ⟨[],u,w,rfl,rfl,end'⟩

theorem choose_one {a : ℕ} {t : Names} {us : List Names} {w : Names} (end' : Choices us w) :
    Choices ((a::t)::us) (a::w) := ⟨[a],t,w,rfl,rfl,end'⟩

theorem choose_append (rows rows' : List Names) (z z' : Names)
    (f : Choices rows z) (s : Choices rows' z') : Choices (rows++rows') (z++z') := by
  induction rows generalizing z with
  | nil => change z=[] at f; subst z; exact s
  | cons u us ih =>
    obtain ⟨h,t,w,eq,rfl,tail⟩ := f
    simpa only [List.cons_append,List.append_assoc] using choose_cons eq (ih w tail)

theorem choose_sublist {rows rows' : List Names} (incl : rows.Sublist rows') (z : Names) (h : Choices rows z) :
    Choices rows' z := by
  induction incl generalizing z with
  | slnil => exact h
  | cons u _ ih => exact choose_skip u (ih z h)
  | cons_cons u _ ih =>
    obtain ⟨s,t,w,eq,rfl,hh⟩ := h
    exact choose_cons eq (ih w hh)

theorem choose_pair {a : ℕ} {u v : Names} (h : (∃ t,u=a::t) ∨ ∃ t,v=a::t) : Choices [u,v] [a] := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact choose_one (choose_nil [v])
  · exact choose_skip _ (choose_one (choose_nil []))

theorem choose_map_single {α : Type} (l : List α) (row : α → Names) (tag : α → ℕ)
    (h : ∀ x∈l,∃ t,row x=tag x::t) : Choices (l.map row) (l.map tag) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,eq⟩ := h a (List.mem_cons_self ..)
    simp only [List.map_cons,eq]
    exact choose_one (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem choose_flatMap {α : Type} (l : List α) (rows : α → List Names) (z : α → Names)
    (h : ∀ x∈l,Choices (rows x) (z x)) : Choices (l.flatMap rows) (l.flatMap z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact choose_append _ _ _ _ (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

end VHC.DodgsonGains


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

private theorem keep_rows (rows : Votes) : rows.Sublist (rows.flatMap (fun v => [v,v.reverse])) := by
  induction rows with
  | nil => exact .slnil
  | cons v rows ih => exact .cons_cons v (.cons v.reverse ih)

theorem preferred_cover (x : Formula) (ok : formulaOK x=true) {S : Finset ℕ} (hp : p∈S)
    (act : pOpponents x⊆S) (openGate : ∀ i∈List.range x.1,blocker i 0∉S ∨ blocker i 1∉S) :
    covers x S p (pOpponents x) := by
  let T := pOpponents x
  let F := ballot (base x) p
  let special := ballot (base x) q [p]
  let men := menuOn S T p
  let rawMenu := fun u => men (F u)
  have hq : q∈T := Finset.mem_insert_self ..
  have target (a : ℕ) (mem : a∈targetsP x) : a∈T := Finset.mem_insert_of_mem (List.mem_toFinset.mpr mem)
  have front (u : Names) (mem : u∈menusP x) : rawMenu u=clip T (restrict S u) := by
    apply ballot_menu _ _ _ _ _ hp
    exact (rows_rank x ok _ (by simp [rows,List.mem_map.mpr ⟨u,mem,rfl⟩,F])).1
  have pairplan (i : ℕ) (hi : i∈List.range x.1) (j : ℕ) (hj : j∈List.range (copies x)) :
      Choices ([[blocker i 0,gate i j],[blocker i 1,gate i j]].map rawMenu) [gate i j] := by
    have gt := target _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩))
    have same (b : ℕ) (hb : b=0 ∨ b=1) (off : blocker i b∉S) : rawMenu [blocker i b,gate i j]=[gate i j] := by
      have um : [blocker i b,gate i j]∈menusP x := by
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩)
        rcases hb with rfl|rfl <;> simp
      rw [front _ um]
      simp [restrict,off,act gt,clip,gt]
    apply choose_pair
    rcases openGate i hi with h|h
    · exact Or.inl ⟨[],same 0 (Or.inl rfl) h⟩
    · exact Or.inr ⟨[],same 1 (Or.inr rfl) h⟩
  have gatesPlan : Choices (((List.range x.1).flatMap (fun i => (List.range (copies x)).flatMap
      (fun j => [[blocker i 0,gate i j],[blocker i 1,gate i j]]))).map rawMenu) (gates x) := by
    simp only [gates,List.map_flatMap]
    apply choose_flatMap
    intro i hi
    have inner := choose_flatMap (List.range (copies x)) (fun j => [[blocker i 0,gate i j],[blocker i 1,gate i j]].map rawMenu)
       (fun j => [gate i j]) (pairplan i hi)
    have flatten (l : List ℕ) : l.flatMap (fun j => [gate i j])=l.map (gate i) := by
      induction l with
      | nil => rfl
      | cons j l ih => simp [List.flatMap_cons,ih]
    rw [flatten] at inner
    exact inner
  have fillsPlan : Choices (((fillsP x).map (fun a => [a])).map rawMenu) (fillsP x) := by
    simpa only [List.map_map,Function.comp_def,List.map_id_fun,List.map_id] using choose_map_single (fillsP x) (fun a => rawMenu [a]) id (by
      intro a ha
      have gt := target _ (List.mem_append_right _ ha)
      have hm : [a]∈menusP x := List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      exact ⟨[],by rw [front _ hm]; simp [clip,gt,restrict,act gt]⟩)
  have pplan : Choices ((menusP x).map rawMenu) (targetsP x) := by
    unfold menusP; rw [List.map_append]; exact choose_append _ _ _ _ gatesPlan fillsPlan
  have specmem : special∈rows x := by simp [rows,special]
  let R := (base x).filter (fun a => a≠q ∧ a∉[p])
  have spec : special=p::q::R := rfl
  have nd := (rows_rank x ok _ specmem).1
  have up := reversed_upward S p [] (q::R) hp (spec ▸ nd)
  have second : ∃ t,men special.reverse=q::t := by
    change ∃ t,clip T (upward p (restrict S special.reverse))=q::t
    rw [spec,show p::q::R=[]++p::q::R from rfl,up]
    simp [restrict,act hq,clip,hq]
  have sp : Choices [men special.reverse] [q] := by obtain ⟨t,ht⟩ := second; rw [ht]; exact choose_one (choose_nil [])
  have included : ((menusP x).map F++[special.reverse]).Sublist (votes x) := by
    let RP := (menusP x).map F
    let RQ := (menusQ x).map (ballot (base x) q)
    let RR := (refs x).map (fun d => ballot (base x) q [d])
    let dup := fun (v : Names) => [v,v.reverse]
    have vq : [special.reverse].Sublist ([special,special.reverse]++RR.flatMap dup++Kem.mcVotes (base x) (edges x)) :=
      ((List.sublist_cons_self special [special.reverse]).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have tail := vq.trans (List.sublist_append_right (RQ.flatMap dup) _)
    have both := (keep_rows RP).append tail
    simpa only [votes,DodgsonPadding.profile,rows,RP,RQ,RR,F,special,dup,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using both
  have exactPlan := choose_sublist (included.map men) _ (by
    rw [List.map_append]
    exact choose_append _ _ (targetsP x) [q] (by simpa [rawMenu,List.map_map,Function.comp_def] using pplan) sp)
  have nod := ordinary_nodup x
  unfold ordinary at nod
  have nt := (List.nodup_append'.mp (List.nodup_append'.mp (List.nodup_append'.mp nod).1).1).2.1
  refine ⟨targetsP x++[q],List.nodup_append'.mpr ⟨nt,List.nodup_singleton _,?_⟩,?_,?_⟩
  · rintro a ha hb; exact ordinary_not_q (pt_sub x ha) (List.mem_singleton.mp hb)
  · ext a; simp [pOpponents,or_comm]
  · change Choices ((votes x).map (fun v => clip (pOpponents x) (upward p (restrict S v)))) (targetsP x++[q]) at exactPlan
    simpa only [List.map_map,Function.comp_def] using exactPlan
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord
abbrev TOcc (φ : DNF) := DodgsonMenus.Occ φ
def occurrenceId {φ : DNF} (o : TOcc φ) : I := (o.1.val,o.2.val)
def targetId {φ : DNF} : DodgsonMenus.Target φ → ℕ
  | .clause i => clause i.val
  | .variable v => marker v.val
  | .token o => token (occurrenceId o)
  | .buffer => guard 0 0

theorem occurrence_inj (φ : DNF) : Function.Injective (@occurrenceId φ) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have ik : i=k := Fin.ext (congrArg Prod.fst eq)
  subst k
  have jl : j=l := Fin.ext (congrArg Prod.snd eq)
  subst l; rfl

theorem target_inj (φ : DNF) : Function.Injective (@targetId φ) := by
  rintro (i|i|i|_) (j|j|j|_) eq <;>
    simp [targetId,clause,token,marker,guard,name_eq] at eq <;>
    first | contradiction | rfl | exact congrArg _ (Fin.ext eq) |
      exact congrArg _ (occurrence_inj φ (Prod.ext eq.1 eq.2))

private theorem term_code (φ : DNF) (i : DodgsonMenus.Term φ) :
    (forget φ).2.2.getD i.val []=φ.terms[i].map literal := by
  simp [forget,List.getD_eq_getElem _ _ (by simpa using i.isLt : i.val < (φ.terms.map (List.map literal)).length)]
theorem raw_occurrence (φ : DNF) (o : TOcc φ) :
    raw (forget φ) (occurrenceId o)=literal (DodgsonMenus.lit φ o) := by
  simp only [raw,occurrenceId,term_code]
  rw [List.getD_eq_getElem _ _ (by simpa using o.2.isLt)]
  simp [DodgsonMenus.lit]

theorem occurrence_list (φ : DNF) : (DodgsonMenus.occs φ).map occurrenceId=occs (forget φ) := by
  unfold DodgsonMenus.occs occs
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  rw [show (forget φ).2.2.length=φ.terms.length by simp [forget],←List.map_coe_finRange_eq_range]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  simp only [Function.comp_apply,term_code,List.length_map]
  rw [←List.map_coe_finRange_eq_range,List.map_map]
  rfl

theorem literal_inj {n m : ℕ} : Function.Injective (@literal n m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  cases a with
  | inl i =>
    cases c with
    | inl j =>
      have h : i=j := Fin.ext (congrArg (fun t : RawLit => t.2.1) eq)
      have z : b.toNat=d.toNat := congrArg (fun t : RawLit => t.2.2) eq
      cases b <;> cases d <;> simp_all
    | inr j => simp [literal] at eq
  | inr i =>
    cases c with
    | inl j => simp [literal] at eq
    | inr j =>
      have h : i=j := Fin.ext (congrArg (fun t : RawLit => t.2.1) eq)
      have z : b.toNat=d.toNat := congrArg (fun t : RawLit => t.2.2) eq
      cases b <;> cases d <;> simp_all
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord DodgsonGains

def agreesWith (φ : DNF) (X : Fin φ.n → Bool) (S : Finset ℕ) :=
  ∀ i : Fin φ.n,∀ b : Bool,blocker i.val b.toNat∈S ↔ X i=b

theorem q_region (x : Formula) {a : ℕ} (h : a∈qOpponents x) :
    region a=0 ∨ region a=9 ∨ region a=4 ∨ region a=5 ∨ region a=6 ∨ region a=8 := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Or.inl p_reg
  · rcases Finset.mem_union.mp h with r|t
    · exact Or.inr (Or.inl ((taggedRefs x).2 a (List.mem_toFinset.mp r)))
    · exact Or.inr (Or.inr (qset x (List.mem_toFinset.mp t)))

theorem core_target (x : Formula) {a : ℕ} (h : a∈coreQ x) : a∈qOpponents x :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ h)))

theorem code_occurs (φ : DNF) (o : TOcc φ) : occurrenceId o∈occs (forget φ) := by
  rw [←occurrence_list]
  exact List.mem_map.mpr ⟨o,DodgsonMenus.mem_occs φ o,rfl⟩

theorem occurrence_row (φ : DNF) (X : Fin φ.n → Bool) (S : Finset ℕ) (o : TOcc φ)
    (active : qOpponents (forget φ)⊆S) (assignment : agreesWith φ X S) :
    clip (qOpponents (forget φ)) (restrict S (occurrenceMenu (forget φ) (occurrenceId o))) =
    clip (qOpponents (forget φ)) ((DodgsonMenus.menu φ X (.inl o)).map targetId) := by
  let T := qOpponents (forget φ)
  change clip T _=clip T _
  have clauseIn : clause o.1.val∈T := by
    apply core_target
    simp [coreQ,forget,List.mem_map.mpr ⟨o.1.val,List.mem_range.mpr o.1.isLt,rfl⟩]
  have guardOut : guard 0 0∉T := by
    intro h; have z := q_region _ h; have e : region (guard 0 0)=10 := by simp [region,guard,name]
    omega
  simp only [occurrenceMenu,raw_occurrence]
  rcases el : DodgsonMenus.lit φ o with ⟨v,b⟩
  cases v with
  | inl i =>
    have blockOut : blocker i.val b.toNat∉T := by
      intro h; have z := q_region _ h
      have e : region (blocker i.val b.toNat)=2 := names_region _ _ _ (by decide)
      omega
    by_cases same : X i=b
    · have present := (assignment i b).2 same
      simp [occurrenceMenu,raw_occurrence,el,literal,restrict,present,active clauseIn,DodgsonMenus.menu,
        same,targetId,clip,guardOut,blockOut,occurrenceId]
    · have missing := (assignment i b).not.mpr same
      simp [occurrenceMenu,raw_occurrence,el,literal,restrict,missing,active clauseIn,DodgsonMenus.menu,
        same,targetId,occurrenceId]
  | inr v =>
    have yo : occurrenceId o∈yOcc (forget φ) := List.mem_filter.mpr ⟨code_occurs φ o,by simp [raw_occurrence,el,literal]⟩
    have included : token (occurrenceId o)∈T := core_target _ (by simp [coreQ,List.mem_map.mpr ⟨occurrenceId o,yo,rfl⟩])
    have tok : token (o.1.val,o.2.val)∈S := active included
    simp [el,literal,restrict,active clauseIn,tok,DodgsonMenus.menu,targetId,occurrenceId]

theorem variable_row (φ : DNF) (X : Fin φ.n → Bool) (v : Fin φ.m) (b : Bool) :
    variableMenu (forget φ) v.val b.toNat=(DodgsonMenus.menu φ X (.inr (v,b))).map targetId := by
  let u : RawLit := (1,v.val,b.toNat)
  have protect : ∀ o : TOcc φ,(raw (forget φ) (occurrenceId o)=u) ↔ DodgsonMenus.lit φ o=(Sum.inr v,b) := by
    intro o; rw [raw_occurrence]
    change (literal (DodgsonMenus.lit φ o)=(@literal φ.n φ.m (Sum.inr v,b))) ↔ _
    exact ⟨fun h => literal_inj h,congrArg literal⟩
  unfold variableMenu yOcc
  rw [←occurrence_list,List.filter_map,List.filter_map,List.filter_filter,List.map_map]
  simp only [DodgsonMenus.menu,DodgsonMenus.group,List.map_append,List.map_cons,List.map_nil,List.map_map,targetId]
  congr 1
  apply congrArg (fun l : List (TOcc φ) => l.map (fun o => token (occurrenceId o)))
  apply List.filter_congr
  intro o _
  simp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,k⟩; first | exact (protect o).1 h | exact (protect o).1 k
  · intro h
    have eq := (protect o).2 h
    have kind : (raw (forget φ) (occurrenceId o)).1=1 := congrArg Prod.fst eq
    first | exact ⟨eq,kind⟩ | exact ⟨kind,eq⟩

end VHC.DodgsonConstruction


namespace VHC.DodgsonGains
open KemenyMembership

theorem choices_by_row {R : Type} [DecidableEq R] (rows : List R) (nd : rows.Nodup) (menu : R → Names) (z : Names) :
    Choices (rows.map menu) z ↔ ∃ use : R → Names, (∀ r∈rows,(use r).IsPrefix (menu r)) ∧ z=rows.flatMap (fun r => (use r).reverse) := by
  induction rows generalizing z with
  | nil =>
    refine ⟨fun h => ⟨fun _ => [],by simp,h⟩,?_⟩
    rintro ⟨f,_,h⟩; exact h
  | cons a rows ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    constructor
    · rintro ⟨h,t,w,eq,rfl,tail⟩
      obtain ⟨f,pref,rfl⟩ := (ih nd w).1 tail
      let F := fun r => if r=a then h else f r
      have tailEq {r} (rr : r∈rows) : F r=f r := by
        have diff : r≠a := fun e => fresh (e ▸ rr)
        simp [F,diff]
      refine ⟨F,?_,?_⟩
      · intro r mem; rcases List.mem_cons.mp mem with rfl|rr
        · exact ⟨t,by simpa [F] using eq.symm⟩
        · rw [tailEq rr]; exact pref r rr
      · rw [List.flatMap_cons,show F a=h from if_pos rfl]
        exact congrArg (h.reverse++·) (List.flatMap_congr (fun r hr => by rw [tailEq hr]))
    · rintro ⟨f,pref,rfl⟩
      obtain ⟨t,eq⟩ := pref a (List.mem_cons_self ..)
      exact choose_cons eq.symm ((ih nd _).2 ⟨f,fun r hr => pref r (List.mem_cons_of_mem _ hr),rfl⟩)

theorem flat_nodup_iff {R A : Type} (rows : List R) (nd : rows.Nodup) (f : R → List A)
    (each : ∀ r∈rows,(f r).Nodup) :
    (rows.flatMap f).Nodup ↔ (∀ r∈rows,∀ u∈rows,∀ a∈f r,a∈f u → r=u) := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have tl := ih nd (fun u hu => each u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons,List.nodup_append']
    constructor
    · rintro ⟨_,tail,dis⟩ i hi j hj a ai aj
      rcases List.mem_cons.mp hi with rfl|ir <;> rcases List.mem_cons.mp hj with rfl|jr
      · rfl
      · exact (dis ai (List.mem_flatMap.mpr ⟨j,jr,aj⟩)).elim
      · exact (dis aj (List.mem_flatMap.mpr ⟨i,ir,ai⟩)).elim
      · exact tl.1 tail i ir j jr a ai aj
    · intro un
      refine ⟨each r (List.mem_cons_self ..),tl.2 (fun i hi j hj => un i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)),?_⟩
      intro a ar mem
      obtain ⟨j,hj,aj⟩ := List.mem_flatMap.mp mem
      exact fresh ((un r (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj) a ar aj).symm ▸ hj)

theorem choice_exact_iff {R : Type} [DecidableEq R] (rows : List R) (nd : rows.Nodup) (exhaust : ∀ r,r∈rows)
    (menu : R → Names) (rowNodup : ∀ r,(menu r).Nodup) (T : Finset ℕ) :
    (∃ z, Choices (rows.map menu) z ∧ z.Nodup ∧ z.toFinset=T) ↔
    ∃ use : R → Names,(∀ r,(use r).IsPrefix (menu r)) ∧ (∀ r a,a∈use r → a∈T) ∧ ∀ a∈T,∃! r,a∈use r := by
  have unique (f : R → Names) (pref : ∀ r,(f r).IsPrefix (menu r)) :=
    flat_nodup_iff rows nd (fun r => (f r).reverse) (fun r _ => List.nodup_reverse.mpr ((rowNodup r).sublist (pref r).sublist))
  constructor
  · rintro ⟨z,choice,nod,set⟩
    obtain ⟨f,pref,rfl⟩ := (choices_by_row rows nd menu z).1 choice
    have pr r := pref r (exhaust r)
    refine ⟨f,pr,?_,?_⟩
    · intro r a mem
      rw [←set]; exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,exhaust r,List.mem_reverse.mpr mem⟩)
    · intro a ha
      obtain ⟨r,_,ar⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (set.symm ▸ ha))
      exact ⟨r,List.mem_reverse.mp ar,fun u hu => (unique f pr).1 nod u (exhaust u) r (exhaust r) a (List.mem_reverse.mpr hu) ar⟩
  · rintro ⟨f,pr,safe,un⟩
    refine ⟨_,(choices_by_row rows nd menu _).2 ⟨f,fun r _ => pr r,rfl⟩,(unique f pr).2 ?_,?_⟩
    · intro r _ u _ a ar au
      have h := un a (safe r a (List.mem_reverse.mp ar))
      exact h.unique (List.mem_reverse.mp ar) (List.mem_reverse.mp au)
    · ext a
      simp only [List.mem_toFinset,List.mem_flatMap,List.mem_reverse]
      constructor
      · rintro ⟨r,_,ar⟩; exact safe r a ar
      · intro ha; obtain ⟨r,ar,_⟩ := un a ha; exact ⟨r,exhaust r,ar⟩
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership

private theorem prefix_lift {A : Type} (f : A → ℕ) (m : List A) (u : Names)
    (p : u.IsPrefix (m.map f)) : ∃ h : List A,h.IsPrefix m ∧ h.map f=u := by
  obtain ⟨t,eq⟩ := p
  refine ⟨m.take u.length,⟨m.drop u.length,List.take_append_drop ..⟩,?_⟩
  have bound := congrArg (List.take u.length) eq
  simpa only [List.take_left,List.map_take] using bound.symm

theorem mapped_exact {R A : Type} [DecidableEq R] (rows : List R) (nd : rows.Nodup) (every : ∀ r,r∈rows)
    (menu : R → List A) (nod : ∀ r,(menu r).Nodup) (f : A → ℕ) (inj : Function.Injective f)
    (needed : A → Prop) (T : Finset ℕ) (code : ∀ a, f a∈T ↔ needed a)
    (surj : ∀ z∈T,∃ a,f a=z) :
    (∃ z,Choices (rows.map (fun r => (menu r).map f)) z ∧ z.Nodup ∧ z.toFinset=T) ↔
    ∃ use : R → List A,(∀ r,(use r).IsPrefix (menu r)) ∧ (∀ r a,a∈use r → needed a) ∧
      ∀ a,needed a → ∃! r,a∈use r := by
  rw [choice_exact_iff rows nd every _ (fun r => (nod r).map inj)]
  constructor
  · rintro ⟨u,pref,ok,once⟩
    choose h ph hh using fun r => prefix_lift f (menu r) (u r) (pref r)
    have mem (a : A) (r : R) : f a∈u r ↔ a∈h r := by
      rw [←hh r,List.mem_map]
      exact ⟨fun ⟨b,hb,e⟩ => inj e ▸ hb,fun yes => ⟨a,yes,rfl⟩⟩
    refine ⟨h,ph,fun r a ha => (code a).1 (ok r _ ((mem a r).2 ha)),?_⟩
    intro a req
    obtain ⟨r,hit,uniq⟩ := once _ ((code a).2 req)
    exact ⟨r,(mem a r).1 hit,fun s hs => uniq s ((mem a s).2 hs)⟩
  · rintro ⟨u,pref,ok,once⟩
    have mem (a : A) (r : R) : f a∈(u r).map f ↔ a∈u r := by
      rw [List.mem_map]
      exact ⟨fun ⟨b,hb,e⟩ => inj e ▸ hb,fun yes => ⟨a,yes,rfl⟩⟩
    refine ⟨fun r => (u r).map f,fun r => (pref r).map f,?_,?_⟩
    · intro r z hz; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact (code a).2 (ok r a ha)
    · intro z zT; obtain ⟨a,rfl⟩ := surj z zT
      obtain ⟨r,hit,uniq⟩ := once a ((code a).1 zT)
      exact ⟨r,(mem a r).2 hit,fun s hs => uniq s ((mem a s).1 hs)⟩
end VHC.DodgsonGains


namespace VHC.DodgsonGains
open KemenyMembership

theorem choices_append_iff (A B : Votes) (z : Names) : Choices (A++B) z ↔
    ∃ x y,z=x++y ∧ Choices A x ∧ Choices B y := by
  constructor
  · induction A generalizing z with
    | nil => intro h; exact ⟨[],z,rfl,rfl,h⟩
    | cons u A ih =>
      rintro ⟨h,t,w,e,rfl,tail⟩
      obtain ⟨x,y,rfl,b,c⟩ := ih w tail
      exact ⟨h.reverse++x,y,(List.append_assoc ..).symm,choose_cons e b,c⟩
  · rintro ⟨x,y,rfl,e,f⟩; exact choose_append A B x y e f

theorem choices_support {A : Votes} {z : Names} (h : Choices A z) {a : ℕ} (ha : a∈z) : ∃ row∈A,a∈row := by
  induction A generalizing z with
  | nil => change z=[] at h; simp [h] at ha
  | cons u A ih =>
    obtain ⟨pre,t,w,rfl,rfl,tail⟩ := h
    rcases List.mem_append.mp ha with hit|hw
    · exact ⟨_,List.mem_cons_self ..,List.mem_append_left _ (List.mem_reverse.mp hit)⟩
    · obtain ⟨row,hr,ar⟩ := ih tail hw
      exact ⟨row,List.mem_cons_of_mem _ hr,ar⟩

theorem ignore_empty (A : Votes) (z : Names) : Choices (A.filter (·≠[])) z ↔ Choices A z := by
  induction A generalizing z with
  | nil => rfl
  | cons u A ih =>
    by_cases e : u=[]
    · subst u; simp only [ne_eq,not_true_eq_false,decide_false,List.filter_cons_of_neg (by decide : ¬decide (([] : Names)≠[])=true)]
      refine ⟨fun h => choose_skip _ ((ih z).1 h),?_⟩
      rintro ⟨h,t,w,eq,rfl,tail⟩
      have no := List.append_eq_nil_iff.mp eq.symm
      simpa [no.1] using (ih w).2 tail
    · simp only [List.filter_cons,decide_eq_true e,if_true]
      constructor <;> rintro ⟨h,t,w,eq,rfl,tail⟩
      · exact choose_cons eq ((ih w).1 tail)
      · exact choose_cons eq ((ih w).2 tail)

def coverRows (rows : Votes) (T : Finset ℕ) := ∃ z : Names,Choices rows z ∧ z.Nodup ∧ z.toFinset=T

theorem remove_isolated (rows : Votes) (T : Finset ℕ) (extras : Names) (nd : extras.Nodup)
    (apart : ∀ a∈extras,a∉T) (separate : ∀ row∈rows,∀ a∈row,a∉extras) :
    coverRows (rows++extras.map (fun a => [a])) (T∪extras.toFinset) ↔ coverRows rows T := by
  constructor
  · rintro ⟨z,h,nod,st⟩
    obtain ⟨x,y,rfl,rx,ry⟩ := (choices_append_iff ..).1 h
    refine ⟨x,rx,(List.nodup_append'.mp nod).1,?_⟩
    ext a; rw [List.mem_toFinset]
    constructor
    · intro ax
      obtain ⟨r,hr,ar⟩ := choices_support rx ax
      have both : a∈T∪extras.toFinset := st ▸ List.mem_toFinset.mpr (List.mem_append_left y ax)
      exact (Finset.mem_union.mp both).resolve_right (fun h => separate r hr a ar (List.mem_toFinset.mp h))
    · intro atg
      have all : a∈(x++y).toFinset := st.symm ▸ Finset.mem_union_left _ atg
      rcases List.mem_append.mp (List.mem_toFinset.mp all) with yes|ay
      · exact yes
      · obtain ⟨r,hr,ar⟩ := choices_support ry ay
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
        exact (apart a ((List.mem_singleton.mp ar).symm ▸ hv) atg).elim
  · rintro ⟨x,rx,ndx,st⟩
    have singles : Choices (extras.map (fun a => [a])) extras := by
      simpa using choose_map_single extras (fun a => [a]) id (fun a _ => ⟨[],rfl⟩)
    exact ⟨x++extras,choose_append _ _ _ _ rx singles,List.nodup_append'.mpr ⟨ndx,nd,
      fun a ax ae => apart a ae (st ▸ List.mem_toFinset.mpr ax)⟩,by simp [st]⟩
end VHC.DodgsonGains


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord DodgsonGains
def rowIds (φ : DNF) : List (DodgsonMenus.Row φ) := (DodgsonMenus.occs φ).map Sum.inl ++
  ((List.finRange φ.m).product [false,true]).map Sum.inr
theorem typed_occs_nodup (φ : DNF) : (DodgsonMenus.occs φ).Nodup :=
  (List.nodup_finRange _).sigma (fun i => List.nodup_finRange (φ.terms[i].length))
theorem row_nodup (φ : DNF) : (rowIds φ).Nodup := by
  apply List.nodup_append'.mpr
  exact ⟨(typed_occs_nodup φ).map Sum.inl_injective,((List.nodup_finRange _).product (show [false,true].Nodup by decide)).map Sum.inr_injective,by
    intro a ha hb; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hb; cases eq⟩
theorem rows_all (φ : DNF) (r : DodgsonMenus.Row φ) : r∈rowIds φ := by
  cases r with
  | inl o => exact List.mem_append_left _ (List.mem_map.mpr ⟨o,DodgsonMenus.mem_occs _ _,rfl⟩)
  | inr t =>
    obtain ⟨i,b⟩ := t
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,b),List.mem_product.mpr ⟨List.mem_finRange _,by cases b <;> simp⟩,rfl⟩)

theorem typed_menu_nodup (φ : DNF) (X : Fin φ.n → Bool) (r : DodgsonMenus.Row φ) : (DodgsonMenus.menu φ X r).Nodup := by
  cases r with
  | inl o => cases h : (DodgsonMenus.lit φ o).1 with
             | inl v => by_cases b : X v=(DodgsonMenus.lit φ o).2 <;> simp [DodgsonMenus.menu,h,b]
             | inr v => simp [DodgsonMenus.menu,h]
  | inr t =>
    obtain ⟨v,b⟩ := t
    apply List.nodup_append'.mpr
    refine ⟨((typed_occs_nodup φ).filter _).map (fun _ _ h => DodgsonMenus.Target.token.inj h),List.nodup_singleton _,?_⟩
    intro a ha hb; obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
    cases List.mem_singleton.mp hb

theorem core_codes (φ : DNF) (y : ℕ) : y∈coreQ (forget φ) ↔ ∃ a, DodgsonMenus.needed φ a ∧ targetId a=y := by
  constructor
  · intro h; rcases List.mem_append.mp h with part|mark
    · rcases List.mem_append.mp part with cl|tok
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp cl
        exact ⟨.clause ⟨i,by simpa [forget] using List.mem_range.mp hi⟩,trivial,rfl⟩
      · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp tok
        obtain ⟨mem,k⟩ := List.mem_filter.mp ho
        rw [←occurrence_list] at mem
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
        refine ⟨.token u,?_,rfl⟩
        cases h : (DodgsonMenus.lit φ u).1 with
        | inl v => simp [raw_occurrence,literal,h] at k
        | inr v => exact ⟨v,h⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mark
      exact ⟨.variable ⟨v,List.mem_range.mp hv⟩,trivial,rfl⟩
  · rintro ⟨a,need,rfl⟩
    cases a with
    | clause i => simpa [coreQ,targetId,forget] using
        (show clause i.val∈((List.range φ.terms.length).map clause++(yOcc (forget φ)).map token++(List.range φ.m).map marker)
         from List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩)))
    | «variable» v => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_range.mpr v.isLt,rfl⟩)
    | buffer => exact False.elim need
    | token o =>
      obtain ⟨v,h⟩ := need
      have mem : occurrenceId o∈yOcc (forget φ) := List.mem_filter.mpr ⟨code_occurs φ o,by simp [raw_occurrence,literal,h]⟩
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))

theorem typed_cover (φ : DNF) (X : Fin φ.n → Bool) :
    coverRows ((rowIds φ).map (fun r => (DodgsonMenus.menu φ X r).map targetId)) (coreQ (forget φ)).toFinset ↔ DodgsonMenus.Exact φ X := by
  apply mapped_exact _ (row_nodup φ) (rows_all φ) _ (typed_menu_nodup φ X) _ (target_inj φ)
  · intro a; rw [List.mem_toFinset,core_codes]
    exact ⟨fun ⟨b,h,e⟩ => target_inj φ e ▸ h,fun h => ⟨a,h,rfl⟩⟩
  · intro y h; obtain ⟨a,_,e⟩ := (core_codes φ y).1 (List.mem_toFinset.mp h)
    exact ⟨a,e⟩
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

theorem stop_at_front (x : Formula) (S T : Finset ℕ) (keep : ℕ → Bool) (surv : bankKept x S keep)
    (safe : ∀ a∈bank x 0,a∉T) : clip T (restrict S ((base x).filter keep))=[] := by
  let rest := [p]++bank x 1++[q]++bank x 2++refs x++blockers x++targetsP x++targetsQ x++bank x 3
  have e : base x=bank x 0++rest := by simp [base,rest,List.append_assoc]
  rw [e,List.filter_append,restrict,List.filter_append]
  apply clip_stops
  · obtain ⟨a,ha,hs,hk⟩ := surv 0 (by decide)
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha,hk⟩,decide_eq_true hs⟩)
  · intro a ha; exact safe a (List.mem_filter.mp (List.mem_filter.mp ha).1).1

set_option maxHeartbeats 900000 in
theorem edge_menus (x : Formula) (S T : Finset ℕ) (c : ℕ) (hc : c∈S) (banks : stableBanks x S)
    (into : ∀ a,weight x a c=0) (safe : ∀ a∈bank x 0,a∉T)
    (shield : ∀ (f : ℕ → Bool) (L R : Names),f c=true → bankKept x S f → ∀ v : Names,
      v=L++(base x).filter f++R → v.Nodup → menuOn S T c v=[] ∧ menuOn S T c v.reverse=[])
    (e : I) (he : e∈edges x) :
    ∀ v∈Kem.pairVotes (base x) e,menuOn S T c v=[] := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ne,ha,hb⟩ := edge_valid x _ he
  have no : b≠c := by
    rintro rfl
    have pos := List.count_pos_iff.mpr he
    rw [edge_count,into] at pos <;> omega
  let keep := fun v => decide (v≠a ∧ v≠b)
  let rest := Kem.rest (base x) a b
  let one := a::b::rest
  let back := b::a::rest
  have eq₂ : rest.reverse++[a,b]=back.reverse := by simp [back,List.reverse_append,List.append_assoc]
  have ranks := pair_rank (base x) (base_nodup x) a b ne ha hb
  have first : one.Nodup := (ranks one (by simp [one,rest,Kem.pairVotes])).1
  have second : back.Nodup := by
    apply List.nodup_reverse.mp
    exact (ranks _ (show back.reverse∈[one,rest.reverse++[a,b]] from List.mem_cons_of_mem _ (List.mem_singleton.mpr eq₂.symm))).1
  have stable := stable_pair x S banks a b
  have correct : menuOn S T c one=[] ∧ menuOn S T c back.reverse=[] := by
    by_cases ca : c=a
    · subst a
      constructor
      · change clip T (upward c (restrict S ([]++c::b::rest)))=[]
        rw [restricted_upward S c [] _ hc first]; rfl
      · change clip T (upward c (restrict S ([b]++c::rest).reverse))=[]
        rw [reversed_upward S c [b] _ hc second]
        exact stop_at_front x S T keep stable safe
    · have kept : keep c=true := decide_eq_true ⟨ca,no.symm⟩
      exact ⟨(shield keep [a,b] [] kept stable one (by simp [one,keep,rest,Kem.rest]) first).1,
        (shield keep [b,a] [] kept stable back (by simp [back,keep,rest,Kem.rest]) second).2⟩
  intro v hv
  change v∈[one,rest.reverse++[a,b]] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false,eq₂] at hv
  rcases hv with rfl|rfl
  · exact correct.1
  · exact correct.2

theorem q_edge_menus (x : Formula) (S : Finset ℕ) (hq : q∈S) (stable : stableBanks x S)
    (v : Names) (hv : v∈Kem.mcVotes (base x) (edges x)) : menuOn S (qOpponents x) q v=[] := by
  obtain ⟨e,he,ve⟩ := List.mem_flatMap.mp hv
  exact edge_menus x S _ q hq stable (into_q x) (fun _ => not_guard_q x 0) (fun f L R => q_shield x S f L R hq) e he v ve

theorem p_edge_menus (x : Formula) (S : Finset ℕ) (hp : p∈S) (stable : stableBanks x S)
    (v : Names) (hv : v∈Kem.mcVotes (base x) (edges x)) : menuOn S (pOpponents x) p v=[] := by
  obtain ⟨e,he,ve⟩ := List.mem_flatMap.mp hv
  exact edge_menus x S _ p hp stable (into_p x) (fun _ => not_guard_p x 0) (fun f L R => p_shield x S f L R hp) e he v ve

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

private theorem smallName {t i j : ℕ} (h : t < 10) : region (name t i j) < 10 := by rw [names_region _ _ _ (by omega)]; exact h

theorem p_low (x : Formula) (u : Names) (h : u∈menusP x) : ∀ a∈u,region a < 10 := by
  intro a hu
  rcases List.mem_append.mp h with g|f
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp g
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hu <;>
      rcases hu with rfl|rfl <;> exact smallName (by decide)
  · obtain ⟨val,hf,rfl⟩ := List.mem_map.mp f
    have e : a=val := List.mem_singleton.mp hu
    have z := (taggedPFill x).2 val hf; rw [e,z]; decide

theorem q_low (x : Formula) (u : Names) (h : u∈menusQ x) : ∀ a∈u,region a < 10 := by
  intro a hu
  rcases List.mem_append.mp h with g|f
  · rcases List.mem_append.mp g with occ|var
    · obtain ⟨o,_,rfl⟩ := List.mem_map.mp occ
      simp only [occurrenceMenu,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with eq|rfl
      · split at eq <;> subst a <;> exact smallName (by decide)
      · exact smallName (by decide)
    · obtain ⟨v,_,alt⟩ := List.mem_flatMap.mp var
      have small (b : ℕ) (mem : a∈variableMenu x v b) : region a < 10 := by
        rcases List.mem_append.mp mem with tok|mark
        · obtain ⟨o,_,rfl⟩ := List.mem_map.mp tok; exact smallName (by decide)
        · have eq := List.mem_singleton.mp mark; subst a; exact smallName (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
      rcases alt with rfl|rfl <;> exact small _ hu
  · obtain ⟨val,hf,rfl⟩ := List.mem_map.mp f
    have e : a=val := List.mem_singleton.mp hu
    have z := (taggedQFill x).2 val hf; rw [e,z]; decide

theorem ballot_back (x : Formula) (S T : Finset ℕ) (c : ℕ) (m : Names) (hc : c∈S)
    (banks : stableBanks x S) (low : region c < 10) (small : ∀ a∈m,region a < 10) (safe : ∀ a∈bank x 0,a∉T)
    (nd : (ballot (base x) c m).Nodup) : menuOn S T c (ballot (base x) c m).reverse=[] := by
  let keep := fun a => decide (a≠c ∧ a∉m)
  let rest := (base x).filter keep
  have eq : ballot (base x) c m=m.reverse++c::rest := by simp [ballot,rest,keep,List.append_assoc]
  rw [menuOn,eq,reversed_upward S c _ _ hc (eq ▸ nd)]
  exact stop_at_front x S T keep (menu_stable x S banks c m low small) safe

theorem p_ballot_for_q (x : Formula) (S : Finset ℕ) (m : Names) (hm : m∈menusP x) (hq : q∈S)
    (banks : stableBanks x S) (ok : formulaOK x=true) :
    let v := ballot (base x) p m
    menuOn S (qOpponents x) q v=[] ∧ menuOn S (qOpponents x) q v.reverse=[] := by
  let keep := fun a => decide (a≠p ∧ a∉m)
  have missing : q∉m := fun h => ordinary_not_q ((p_rows x hm).2 h) rfl
  have nd := (rows_rank x ok _ (by simp [rows,List.mem_map.mpr ⟨m,hm,rfl⟩] : ballot (base x) p m∈rows x)).1
  exact q_shield x S keep (m.reverse++[p]) [] hq (decide_eq_true ⟨pq.symm,missing⟩)
    (menu_stable x S banks p m (by rw [p_reg]; decide) (p_low x m hm)) _ (by simp [ballot,keep]) nd

theorem q_ballot_for_p (x : Formula) (S : Finset ℕ) (m : Names) (hp : p∈S) (banks : stableBanks x S)
    (small : ∀ a∈m,region a < 10) (missing : p∉m) (nd : (ballot (base x) q m).Nodup) :
    let v := ballot (base x) q m
    menuOn S (pOpponents x) p v=[] ∧ menuOn S (pOpponents x) p v.reverse=[] := by
  let keep := fun a => decide (a≠q ∧ a∉m)
  exact p_shield x S keep (m.reverse++[q]) [] hp (decide_eq_true ⟨pq,missing⟩)
    (menu_stable x S banks q m (by rw [q_reg]; decide) small) _ (by simp [ballot,keep]) nd

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

def emit (r : Names) : Votes := if r=[] then [] else [r]
def visible (F : Names → Names) (V : Votes) := V.flatMap (fun v => emit (F v))
def both (F : Names → Names) (v : Names) := emit (F v)++emit (F v.reverse)
theorem empty_rows (V : Votes) : visible id V=V.filter (·≠[]) := by
  induction V with
  | nil => rfl
  | cons v V ih => by_cases h : v=[] <;> simp [visible,List.flatMap_cons,emit,ih,visible] at * <;> simp_all [List.filter_cons]

theorem visible_equiv (V : Votes) (F : Names → Names) (z : Names) : Choices (visible F V) z ↔ Choices (V.map F) z := by
  have eq : visible F V=visible id (V.map F) := by simp [visible,List.flatMap_map,Function.comp_def]
  rw [eq,empty_rows,ignore_empty]

theorem discard (f : ℕ → Names) (l : List ℕ) (h : ∀ a∈l,f a=[]) : l.flatMap f=[] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,h a (List.mem_cons_self ..),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem flat_empty {α β : Type} (f : α → List β) (l : List α) (h : ∀ a∈l,f a=[]) : l.flatMap f=[] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,h a (List.mem_cons_self ..),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem emitted_profile (x : Formula) (F : Names → Names)
    (edgesEmpty : ∀ v∈Kem.mcVotes (base x) (edges x),F v=[]) :
    visible F (votes x)=(rows x).flatMap (both F) := by
  have tail := flat_empty (fun v => emit (F v)) (Kem.mcVotes (base x) (edges x)) (fun v hv => by simp [edgesEmpty v hv,emit])
  change (((rows x).flatMap (fun v => [v,v.reverse])++Kem.mcVotes (base x) (edges x)).flatMap _)=_
  rw [List.flatMap_append,tail,List.append_nil,List.flatMap_assoc]
  apply List.flatMap_congr
  intro v _; simp [both,List.flatMap_cons]

theorem q_program (x : Formula) (ok : formulaOK x=true) (S : Finset ℕ) (hq : q∈S) (stable : stableBanks x S)
    (m : Names) (small : ∀ a∈m,region a < 10) (rr : ballot (base x) q m∈rows x) :
    both (menuOn S (qOpponents x) q) (ballot (base x) q m)=emit (clip (qOpponents x) (restrict S m)) := by
  have nd := (rows_rank x ok _ rr).1
  rw [both,ballot_menu _ _ _ _ q hq nd,ballot_back x S _ q m hq stable (by rw [q_reg]; decide) small (fun _ => not_guard_q x 0) nd]
  simp [emit]
theorem q_visible (x : Formula) (ok : formulaOK x=true) (S : Finset ℕ) (hq : q∈S) (stable : stableBanks x S) :
    visible (menuOn S (qOpponents x) q) (votes x)=
      (menusQ x++[[p]]++(refs x).map (fun d => [d])).flatMap (fun m => emit (clip (qOpponents x) (restrict S m))) := by
  let F := menuOn S (qOpponents x) q
  let K := fun m => emit (clip (qOpponents x) (restrict S m))
  have n := emitted_profile x F (q_edge_menus x S hq stable)
  have zeros : (menusP x).flatMap (fun m => both F (ballot (base x) p m))=[] := by
    apply flat_empty; intro m hm; obtain ⟨a,b⟩ := p_ballot_for_q x S m hm hq stable ok
    simp only [both,F,a,b,emit,if_true,List.nil_append]
  have qms : (menusQ x).flatMap (fun m => both F (ballot (base x) q m))=(menusQ x).flatMap K := by
    apply List.flatMap_congr
    intro m hm; exact q_program x ok S hq stable m (q_low x m hm) (by simp [rows,List.mem_map.mpr ⟨m,hm,rfl⟩])
  have spec := q_program x ok S hq stable [p] (fun a ha => by rw [List.mem_singleton.mp ha,p_reg]; decide) (by simp [rows])
  have refms : (refs x).flatMap (fun d => both F (ballot (base x) q [d]))=(refs x).flatMap (fun d => K [d]) := by
    apply List.flatMap_congr; intro d hd
    exact q_program x ok S hq stable [d] (fun a ha => by rw [List.mem_singleton.mp ha,(taggedRefs x).2 d hd]; decide)
      (List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  rw [n,rows]
  simp only [List.flatMap_append,List.flatMap_map,Function.comp_def,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change ((_++_)++both F (ballot (base x) q [p]))++_=( _++K [p])++_
  rw [zeros,List.nil_append,qms,refms,spec]
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord KemenyMembership DodgsonGains

def extrasQ (x : Formula) := fillsQ x++[p]++refs x
def semanticMenus (φ : DNF) (X : Fin φ.n → Bool) := (rowIds φ).map (fun r => (DodgsonMenus.menu φ X r).map targetId)++
  (extrasQ (forget φ)).map (fun a => [a])

theorem restrict_full (S : Finset ℕ) (m : Names) (h : ∀ a∈m,a∈S) : restrict S m=m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have eq := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa [restrict,h a (List.mem_cons_self ..)] using congrArg (a::·) eq

theorem variable_in_core (x : Formula) (v b : ℕ) (hv : v < x.2.1) : variableMenu x v b ⊆ coreQ x := by
  intro a ha; rcases List.mem_append.mp ha with tok|mark
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp tok
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨o,(List.mem_filter.mp ho).1,rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,List.mem_range.mpr hv,(List.mem_singleton.mp mark).symm⟩)
theorem extra_active (x : Formula) {a : ℕ} (ha : a∈extrasQ x) : a∈qOpponents x := by
  rcases List.mem_append.mp ha with old|ref
  · rcases List.mem_append.mp old with fill|p'
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_right _ fill)))
    · exact (List.mem_singleton.mp p').symm ▸ Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr ref))

theorem effective_rival (φ : DNF) (X : Fin φ.n → Bool) (S : Finset ℕ) (hq : q∈S) (stable : stableBanks (forget φ) S)
    (act : qOpponents (forget φ)⊆S) (agree : agreesWith φ X S) :
    visible (menuOn S (qOpponents (forget φ)) q) (votes (forget φ))=visible (clip (qOpponents (forget φ))) (semanticMenus φ X) := by
  let x := forget φ
  let T := qOpponents x
  let K := fun m => emit (clip T (restrict S m))
  let M := fun r => (DodgsonMenus.menu φ X r).map targetId
  let K' := fun r => emit (clip T (M r))
  have occ : ((occs x).map (occurrenceMenu x)).flatMap K=((DodgsonMenus.occs φ).map (fun o => Sum.inl o)).flatMap K' := by
    rw [show occs x=(DodgsonMenus.occs φ).map occurrenceId from (occurrence_list φ).symm]
    simp only [List.flatMap_map,Function.comp_def]
    apply List.flatMap_congr; intro o _
    exact congrArg emit (occurrence_row φ X S o act agree)
  have var (v : Fin φ.m) (b : Bool) :
      K (variableMenu x v.val b.toNat)=K' (.inr (v,b)) := by
    have inside {a} (mem : a∈variableMenu x v.val b.toNat) := act (core_target _ (variable_in_core x _ _ v.isLt mem))
    change emit (clip T (restrict S _))=emit (clip T _)
    rw [restrict_full S _ (fun a => inside),variable_row φ X]
  have vars : ((List.range x.2.1).flatMap (fun v => [variableMenu x v 0,variableMenu x v 1])).flatMap K=
      (((List.finRange φ.m).product [false,true]).map (fun t => Sum.inr t)).flatMap K' := by
    change ((List.range φ.m).flatMap _).flatMap _=_
    rw [←List.map_coe_finRange_eq_range,List.flatMap_map,List.flatMap_assoc]
    simp only [List.product,List.flatMap_map,List.flatMap_assoc,Function.comp_def]
    apply List.flatMap_congr; intro v _
    simpa [List.flatMap_cons] using congrArg₂ (·++·) (var v false) (var v true)
  have extras : ((extrasQ x).map (fun a => [a])).flatMap K=visible (clip T) ((extrasQ x).map (fun a => [a])) := by
    unfold visible; rw [List.flatMap_map,List.flatMap_map]; apply List.flatMap_congr
    intro a ha
    have yes := act (extra_active x ha)
    change emit (clip T (restrict S [a]))=_
    simp [restrict,yes,Function.comp_def]
  rw [q_visible (forget φ) (valid_forget φ) S hq stable]
  let regs := (occs x).map (occurrenceMenu x)
  let variableRows := (List.range x.2.1).flatMap (fun v => [variableMenu x v 0,variableMenu x v 1])
  have shape : menusQ x++[[p]]++(refs x).map (fun a => [a])=regs++variableRows++(extrasQ x).map (fun a => [a]) := by
    simp [menusQ,extrasQ,regs,variableRows,List.append_assoc]
  change (menusQ x++[[p]]++(refs x).map (fun a => [a])).flatMap K=_
  rw [shape,List.flatMap_append,List.flatMap_append,occ,vars,extras]
  simp only [visible,semanticMenus,rowIds,List.flatMap_append,List.flatMap_map,List.map_append,Function.comp_def]
  rfl

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord KemenyMembership DodgsonGains

private theorem extra_zone (x : Formula) {a : ℕ} (ha : a∈extrasQ x) : region a=0 ∨ region a=8 ∨ region a=9 := by
  rcases List.mem_append.mp ha with first|ref
  · rcases List.mem_append.mp first with fill|pp
    · exact Or.inr (Or.inl ((taggedQFill x).2 a fill))
    · exact Or.inl ((List.mem_singleton.mp pp).symm ▸ p_reg)
  · exact Or.inr (Or.inr ((taggedRefs x).2 a ref))
private theorem separate {φ : DNF} (a : DodgsonMenus.Target φ) : targetId a∉extrasQ (forget φ) := by
  intro h; have e := extra_zone _ h
  cases a <;> simp [targetId,clause,marker,token,guard,region,name] at e
theorem extra_unique (x : Formula) : (extrasQ x).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_append'.mpr ⟨(taggedQFill x).1,List.nodup_singleton _,?_⟩,(taggedRefs x).1,?_⟩
  · intro a ha hp; have e := (taggedQFill x).2 a ha
    rw [List.mem_singleton.mp hp,p_reg] at e; contradiction
  · intro a ha hr; have e := (taggedRefs x).2 a hr
    rcases List.mem_append.mp ha with fill|pp
    · have z := (taggedQFill x).2 a fill <;> omega
    · rw [List.mem_singleton.mp pp,p_reg] at e; contradiction
theorem q_partition (x : Formula) : qOpponents x=(coreQ x).toFinset∪(extrasQ x).toFinset := by
  ext a; simp only [qOpponents,extrasQ,targetsQ,Finset.mem_insert,Finset.mem_union,List.mem_toFinset,List.mem_append,List.mem_singleton]
  tauto

theorem rival_exact (φ : DNF) (X : Fin φ.n → Bool) (S : Finset ℕ) (hq : q∈S) (stable : stableBanks (forget φ) S)
    (act : qOpponents (forget φ)⊆S) (agree : agreesWith φ X S) :
    covers (forget φ) S q (qOpponents (forget φ)) ↔ DodgsonMenus.Exact φ X := by
  let x := forget φ
  let T := qOpponents x
  let F := fun v => clip T (upward q (restrict S v))
  let program := (rowIds φ).map (fun r => (DodgsonMenus.menu φ X r).map targetId)
  have eff := effective_rival φ X S hq stable act agree
  have all (z : Names) (eq : z.toFinset=T) :
      Choices ((votes x).map F) z ↔ Choices (semanticMenus φ X) z := by
    rw [←visible_equiv,show visible F (votes x)=visible (clip T) (semanticMenus φ X) from eff,visible_equiv]
    exact clip_choices _ _ _ (fun a ha => eq ▸ List.mem_toFinset.mpr ha)
  have both : covers x S q T ↔ coverRows (semanticMenus φ X) T := by
    constructor
    · rintro ⟨z,nd,eq,h⟩
      exact ⟨z,(all z eq).1 (by simpa only [F,List.map_map,Function.comp_def] using h),nd,eq⟩
    · rintro ⟨z,h,nd,eq⟩
      exact ⟨z,nd,eq,by simpa only [F,List.map_map,Function.comp_def] using (all z eq).2 h⟩
  rw [both]
  have apart (a : ℕ) (h : a∈extrasQ x) : a∉(coreQ x).toFinset := by
    intro mem; obtain ⟨t,_,rfl⟩ := (core_codes φ a).1 (List.mem_toFinset.mp mem)
    exact separate t h
  have clean (r) (hr : r∈program) (a) (ha : a∈r) : a∉extrasQ x := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact separate t
  change coverRows (program++(extrasQ x).map (fun a => [a])) (qOpponents x) ↔ _
  rw [q_partition,remove_isolated program _ _ (extra_unique x) apart clean]
  exact typed_cover φ X

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord BudgetCoreExchange

def omitted {n : ℕ} (X : Fin n → Bool) : Finset ℕ :=
  ((List.finRange n).map (fun i => blocker i.val (!X i).toNat)).toFinset

theorem omitted_mem {n : ℕ} (X : Fin n → Bool) (a : ℕ) :
    a∈omitted X ↔ ∃ i : Fin n,blocker i.val (!X i).toNat=a := by simp [omitted]

theorem omitted_card {n : ℕ} (X : Fin n → Bool) : (omitted X).card=n := by
  have inj : Function.Injective (fun i : Fin n => blocker i.val (!X i).toNat) :=
    fun i j h => Fin.ext ((name_eq.mp h).2.1)
  rw [omitted,List.toFinset_card_of_nodup ((List.nodup_finRange n).map inj),List.length_map,List.length_finRange]

theorem blocker_in (x : Formula) (i : Fin x.1) (b : Bool) : blocker i.val b.toNat∈blockers x := by
  apply List.mem_flatMap.mpr; refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  cases b <;> simp

theorem omitted_sub (x : Formula) (X : Fin x.1 → Bool) : omitted X⊆(blockers x).toFinset := by
  intro a ha; obtain ⟨i,rfl⟩ := (omitted_mem X a).1 ha
  exact List.mem_toFinset.mpr (blocker_in x i _)

theorem blocker_omitted {n : ℕ} (X : Fin n → Bool) (i : Fin n) (b : Bool) :
    blocker i.val b.toNat∈omitted X ↔ X i≠b := by
  rw [omitted_mem]; constructor
  · rintro ⟨j,h⟩
    obtain ⟨_,eq,bb⟩ := name_eq.mp h
    have ji : j=i := Fin.ext eq
    subst j; revert bb; cases X i <;> cases b <;> decide
  · intro h
    refine ⟨i,?_⟩
    have v : (!X i).toNat=b.toNat := by revert h; cases X i <;> cases b <;> decide
    rw [v]

theorem assignment_survivors (φ : DNF) (X : Fin φ.n → Bool) :
    agreesWith φ X ((base (forget φ)).toFinset \ omitted X) := by
  intro i b
  have inside := ord_in (block_sub (forget φ) (blocker_in (forget φ) i b))
  simp [Finset.mem_sdiff,inside,blocker_omitted]

/-- Opening at least one gate for every variable exhausts the entire unrestricted deletion budget. -/
theorem canonical_deletion (x : Formula) (D : Finset ℕ) (small : D.card ≤ x.1)
    (openGate : ∀ i : Fin x.1,blocker i.val 0∈D ∨ blocker i.val 1∈D) :
    ∃ X : Fin x.1 → Bool, D=omitted X := by
  let X := fun i : Fin x.1 => decide (blocker i.val 0∈D)
  have sub : omitted X⊆D := by
    intro a ha
    obtain ⟨i,rfl⟩ := (omitted_mem X a).1 ha
    by_cases h : blocker i.val 0∈D
    · simpa [X,h] using h
    · simpa [X,h] using (openGate i).resolve_left h
  exact ⟨X,(Finset.eq_of_subset_of_card_le sub ((omitted_card X).symm ▸ small)).symm⟩

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open BudgetCoreExchange VCMAWord KemenyMembership DodgsonGains

def keepsRegistered (x : Formula) (S : Finset ℕ) := ∀ a∈base x,a∉blockers x → a∈S
theorem registered_p (x : Formula) {S : Finset ℕ} (keep : keepsRegistered x S) : p∈S :=
  keep p (p_in x) (fun h => ordinary_not_p (block_sub x h) rfl)
theorem registered_q (x : Formula) {S : Finset ℕ} (keep : keepsRegistered x S) : q∈S :=
  keep q (q_in x) (fun h => ordinary_not_q (block_sub x h) rfl)

theorem p_active (x : Formula) {S : Finset ℕ} (keep : keepsRegistered x S) : pOpponents x⊆S := by
  intro a ha; rcases Finset.mem_insert.mp ha with rfl|target
  · exact registered_q x keep
  · have t := List.mem_toFinset.mp target
    apply keep a (ord_in (pt_sub x t))
    intro h; have z := (taggedBlocks x).2 a h; have e := pset x t <;> omega
theorem q_active (x : Formula) {S : Finset ℕ} (keep : keepsRegistered x S) : qOpponents x⊆S := by
  intro a ha; rcases Finset.mem_insert.mp ha with rfl|target
  · exact registered_p x keep
  · rcases Finset.mem_union.mp target with d|t
    · have r := List.mem_toFinset.mp d
      exact keep a (ref_in r) (fun h => ref_not_ordinary r (block_sub x h))
    · have qt := List.mem_toFinset.mp t
      apply keep a (ord_in (qt_sub x qt))
      intro h; have z := (taggedBlocks x).2 a h; have e := qset x qt <;> omega

theorem stable_registered (x : Formula) {S : Finset ℕ} (keep : keepsRegistered x S) : stableBanks x S := by
  intro j hj
  have all (a) (h : a∈bank x j) : a∈S := by
    have ord : a∈ordinary x := List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩)
    apply keep a (ord_in ord)
    intro b
    have := (taggedBlocks x).2 a b
    have := (taggedBank x j).2 a h
    omega
  rw [restrict_full S _ all]
  simp [bank]

theorem valid_winner (φ : DNF) (X : Fin φ.n → Bool) (S : Finset ℕ) (sub : S⊆(base (forget φ)).toFinset)
    (keep : keepsRegistered (forget φ) S) (agree : agreesWith φ X S) :
    DodgsonWinner S (votes (forget φ)) p ↔ ∀ y,φ.Eval X y := by
  let x := forget φ
  have hp := registered_p x keep
  have hq := registered_q x keep
  have pAct := p_active x keep
  have qAct := q_active x keep
  have openGate (i : ℕ) (hi : i∈List.range x.1) : blocker i 0∉S ∨ blocker i 1∉S := by
    let v : Fin φ.n := ⟨i,List.mem_range.mp hi⟩
    by_cases e : X v=true
    · exact Or.inl (fun h => Bool.noConfusion ((e.symm.trans ((agree v false).1 h))))
    · exact Or.inr (fun h => e ((agree v true).1 h))
  have pc := preferred_cover x (valid_forget φ) hp pAct openGate
  rw [race x (valid_forget φ) sub hp pAct qAct, and_iff_right pc,rival_exact φ X S hq (stable_registered x keep) qAct agree]
  constructor
  · intro no y; by_contra fail
    exact no (DodgsonMenus.complete φ X ⟨y,fail⟩)
  · intro all cover; obtain ⟨y,fail⟩ := DodgsonMenus.sound φ X cover
    exact fail (all y)

theorem canonical_winner (φ : DNF) (X : Fin φ.n → Bool) :
    DodgsonWinner ((base (forget φ)).toFinset \ omitted X) (votes (forget φ)) p ↔ ∀ y,φ.Eval X y := by
  apply valid_winner φ X _ Finset.sdiff_subset _ (assignment_survivors φ X)
  intro a ha no
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ha,fun h => no (List.mem_toFinset.mp (omitted_sub (forget φ) X h))⟩
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

/-- Every short upward prefix pays at least one nontarget crossing per locked gate crossed. -/
def Window (G T : Finset ℕ) (k : ℕ) (row : Names) :=
  ∀ h t : Names,row=h++t → h.length ≤ k →
    (h.filter (·∈G)).length ≤ (h.filter (·∉T)).length

theorem window_nil (G T : Finset ℕ) (k : ℕ) : Window G T k [] := by
  intro h t e n; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm; simp

theorem window_nogates (G T : Finset ℕ) (k : ℕ) (u : Names) (none : ∀ a∈u,a∉G) : Window G T k u := by
  intro h t eq n
  have empty : h.filter (·∈G)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha; simpa using none a (eq.symm ▸ List.mem_append_left t ha)
  simp [empty]

theorem window_bank (G T : Finset ℕ) (k : ℕ) (g r : Names) (len : k ≤ g.length) (safe : ∀ a∈g,a∉G) :
    Window G T k (g++r) := by
  intro h t eq n
  have take := congrArg (List.take h.length) eq
  rw [List.take_left,List.take_append_of_le_length (n.trans len)] at take
  have free : ∀ a∈h,a∉G := fun a ha => safe a (List.mem_of_mem_take (take.symm ▸ ha))
  exact window_nogates G T k h free h [] (List.append_nil h).symm n

theorem window_skip (G T : Finset ℕ) (k a : ℕ) (u : Names) (no : a∉G) (h : Window G T k u) :
    Window G T k (a::u) := by
  intro pre t eq n
  cases pre with
  | nil => simp
  | cons b pre =>
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    have prev := h pre t e (by simp at n <;> omega)
    by_cases aT : a∈T <;> simp [no,aT,List.filter_cons] at * <;> omega

def gateGroup (x : Formula) (i : ℕ) := ((List.range (copies x)).map (gate i)).toFinset
theorem in_group (x : Formula) (i a : ℕ) : a∈gateGroup x i ↔ ∃ j,j < copies x ∧ gate i j=a := by simp [gateGroup]
theorem group_zone (x : Formula) {i a : ℕ} (h : a∈gateGroup x i) : region a=3 := by
  obtain ⟨j,_,rfl⟩ := (in_group x i a).1 h
  exact names_region _ _ _ (by decide)
theorem group_size (x : Formula) (i : ℕ) : (gateGroup x i).card=copies x := by
  have ne : Function.Injective (gate i) := fun _ _ h => (name_eq.mp h).2.2
  rw [gateGroup,List.toFinset_card_of_nodup (List.nodup_range.map ne),List.length_map,List.length_range]

def longBanks (x : Formula) (S : Finset ℕ) (keep : ℕ → Bool) :=
  ∀ j : ℕ,j < 4 → bound x ≤ (restrict S ((bank x j).filter keep)).length

theorem long_filter (x : Formula) (S : Finset ℕ) (many : ∀ j : ℕ,j < 4 → bound x+4≤(restrict S (bank x j)).length)
    (keep : ℕ → Bool) (missing : ∀ j : ℕ,j < 4 → ∃ D : Finset ℕ,D.card ≤ 2 ∧ ∀ a∈bank x j,keep a=false → a∈D) :
    longBanks x S keep := by
  intro j hj
  obtain ⟨D,small,abs⟩ := missing j hj
  have z := surviving_length (restrict S (bank x j)) ((taggedBank x j).1.filter _) keep D
    (fun a ha => abs a (List.mem_filter.mp ha).1)
  have eq : restrict S ((bank x j).filter keep)=(restrict S (bank x j)).filter keep := by
    simp only [restrict,List.filter_filter]; congr 1; funext a; apply Bool.and_comm
  rw [eq]
  have := many j hj
  omega

theorem long_pair (x : Formula) (S : Finset ℕ) (many : ∀ j : ℕ,j < 4 → bound x+4≤(restrict S (bank x j)).length)
    (a b : ℕ) : longBanks x S (fun v => decide (v≠a ∧ v≠b)) := by
  apply long_filter x S many
  intro j hj; refine ⟨{a,b},by by_cases e : a=b <;> simp [e],?_⟩
  intro v _ h; by_cases va : v=a
  · simp [va]
  · have vb : v=b := by by_contra nb; simp [va,nb] at h
    simp [vb]

theorem long_menu (x : Formula) (S : Finset ℕ) (many : ∀ j : ℕ,j < 4 → bound x+4≤(restrict S (bank x j)).length)
    (c : ℕ) (m : Names) (rc : region c < 10) (rm : ∀ a∈m,region a < 10) : longBanks x S (fun a => decide (a≠c ∧ a∉m)) := by
  apply long_filter x S many; intro j hj
  refine ⟨∅,by simp,?_⟩
  intro a ha fail; have z := (taggedBank x j).2 a ha
  have ne : a≠c := by rintro rfl <;> omega
  have no : a∉m := by intro am; have := rm a am <;> omega
  simp [ne,no] at fail
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

private theorem window_sum (G T : Finset ℕ) (k : ℕ) (s : List Move)
    (short : total s ≤ k) (valid : ∀ m∈s,(old p m).Nodup ∧ Window G T k (upward p (old p m))) :
    ((crossed s).filter (·∈G)).length ≤ ((crossed s).filter (·∉T)).length := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    have cost : m.2.1.length+total s ≤ k := short
    have tail := ih (by omega) (fun u hu => valid u (List.mem_cons_of_mem _ hu))
    obtain ⟨nd,win⟩ := valid m (List.mem_cons_self ..)
    have up : upward p (old p m)=m.2.1.reverse++m.1.reverse := by
      rw [old,above_split _ _ nd,List.reverse_append]
    have one := win m.2.1.reverse _ up (by rw [List.length_reverse] <;> omega)
    simp only [List.filter_reverse,List.length_reverse] at one
    simp only [crossed,List.flatMap_cons,List.filter_append,List.length_append] at tail ⊢
    omega

private theorem hit_count (U : Finset ℕ) (l : Names) (hit : U⊆l.toFinset) :
    U.card≤(l.filter (·∈U)).length := by
  have sub : U⊆(l.filter (·∈U)).toFinset := fun a ha => List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨List.mem_toFinset.mp (hit ha),decide_eq_true ha⟩)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem window_floor (x : Formula) (ok : formulaOK x=true) (S : Finset ℕ) (sub : S⊆(base x).toFinset)
    (hp : p∈S) (G : Finset ℕ) (group : G⊆pOpponents x)
    (rows : ∀ v∈votes x,Window G (pOpponents x) (bound x) (upward p (restrict S v)))
    (feas : feasible S (votes x) p (bound x)) :
    (S∩pOpponents x).card+(S∩G).card ≤ bound x := by
  let T := pOpponents x
  let W := (votes x).map (restrict S)
  have full' : CompleteVotes S W := DodgsonProfiles.restricted_complete (full x ok) sub
  obtain ⟨s,eq,cost,won⟩ := (threshold full' hp).1 feas
  have hit : S∩T⊆(crossed s).toFinset := by
    intro d h; obtain ⟨hd,dt⟩ := Finset.mem_inter.mp h
    have ne : d≠p := fun e => p_self x (e ▸ dt)
    have win := (shifted_wins p hp s (eq.symm ▸ full')).1 won d hd ne
    rw [eq] at win; dsimp only [W] at win
    have a := tally x ok sub hd hp ne
    have b := tally x ok sub hp hd ne.symm
    have zero := (from_p x (List.mem_toFinset.mp (sub hd)) ne).2 dt
    rw [zero,into_p] at a b
    exact List.mem_toFinset.mpr ((crossed_pos s d).1 (by omega))
  have valid (m) (hm : m∈s) : (old p m).Nodup ∧ Window G T (bound x) (upward p (old p m)) := by
    have mv : old p m∈W := eq ▸ List.mem_map.mpr ⟨m,hm,rfl⟩
    obtain ⟨v,hv,e⟩ := List.mem_map.mp mv
    exact ⟨(full' _ mv).1,e ▸ rows v hv⟩
  have extra := window_sum G T (bound x) s cost valid
  have count (U F : Finset ℕ) (h : U⊆F) (all : U⊆(crossed s).toFinset) :
      U.card≤((crossed s).filter (·∈F)).length := by
    have inside : U⊆((crossed s).filter (·∈F)).toFinset := fun a ha => List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp (all ha),decide_eq_true (h ha)⟩)
    exact (Finset.card_le_card inside).trans (List.toFinset_card_le _)
  have t := count _ T Finset.inter_subset_right hit
  have g := count (S∩G) G Finset.inter_subset_right (fun a ha => hit (Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp ha).1,group (Finset.mem_inter.mp ha).2⟩))
  have length := (crossed s).length_eq_length_filter_add (fun a => decide (a∈T))
  have split : (fun a => !(decide (a∈T)))=(fun a => decide (a∉T)) := by funext a; by_cases h : a∈T <;> simp [h]
  rw [split,crossed_length] at length
  change (S∩T).card+(S∩G).card ≤ bound x
  omega

theorem survivors_card (S D T : Finset ℕ) (surv : ∀ a∈T,a∉S → a∈D) : T.card≤(S∩T).card+D.card := by
  have sub : T⊆(S∩T)∪D := by
    intro a ha; by_cases hs : a∈S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs,ha⟩)
    · exact Finset.mem_union_right _ (surv a ha hs)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)

end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains
abbrev SafeRow (x : Formula) (S : Finset ℕ) (i : ℕ) (v : Names) :=
  Window (gateGroup x i) (pOpponents x) (bound x) (upward p (restrict S v))
private theorem bank_free (x : Formula) (i j : ℕ) {a : ℕ} (ha : a∈bank x j) : a∉gateGroup x i := by
  intro h; have := (taggedBank x j).2 a ha; have := group_zone x h <;> omega

theorem front_window (x : Formula) (S : Finset ℕ) (i : ℕ) (f : ℕ → Bool) (long : longBanks x S f) :
    Window (gateGroup x i) (pOpponents x) (bound x) (restrict S ((base x).filter f)) := by
  let R := [p]++bank x 1++[q]++bank x 2++refs x++blockers x++targetsP x++targetsQ x++bank x 3
  have shape : base x=bank x 0++R := by simp [base,R,List.append_assoc]
  rw [shape,List.filter_append,restrict,List.filter_append]
  exact window_bank _ _ _ _ _ (long 0 (by decide))
    (fun a h => bank_free x i 0 (List.mem_filter.mp (List.mem_filter.mp h).1).1)

theorem p_long_shield (x : Formula) (S : Finset ℕ) (i : ℕ) (f : ℕ → Bool) (long : longBanks x S f)
    (A B v : Names) (hp : p∈S) (fp : f p=true) (eq : v=A++(base x).filter f++B) (nd : v.Nodup) :
    SafeRow x S i v ∧ SafeRow x S i v.reverse := by
  let R := [q]++bank x 2++refs x++blockers x++targetsP x++targetsQ x++bank x 3
  let L := A++(bank x 0).filter f
  let tail := R.filter f++B
  let right := (bank x 1).filter f++tail
  have shape : base x=bank x 0++p::(bank x 1++R) := by simp [base,R,List.append_assoc]
  have ballot : v=L++p::right := by rw [eq,shape]; simp [L,right,tail,List.filter_append,fp,List.append_assoc]
  have oldnd : (L++p::right).Nodup := ballot ▸ nd
  constructor
  · change Window _ _ _ (upward p (restrict S v))
    rw [ballot,restricted_upward S p L right hp oldnd]
    change Window _ _ _ (((A++(bank x 0).filter f).filter (·∈S)).reverse)
    rw [List.filter_append,List.reverse_append]
    apply window_bank
    · simpa [restrict] using long 0 (by decide)
    · intro a ha
      exact bank_free x i 0 (List.mem_filter.mp (List.mem_filter.mp (List.mem_reverse.mp ha)).1).1
  · change Window _ _ _ (upward p (restrict S v.reverse))
    rw [ballot,reversed_upward S p L right hp oldnd]
    change Window _ _ _ ((((bank x 1).filter f)++tail).filter (·∈S))
    rw [List.filter_append]
    exact window_bank _ _ _ _ _ (long 1 (by decide)) (fun a ha => bank_free x i 1 (List.mem_filter.mp (List.mem_filter.mp ha).1).1)

theorem p_edge_window (x : Formula) (S : Finset ℕ) (i : ℕ) (hp : p∈S)
    (many : ∀ j : ℕ,j < 4 → bound x+4≤(restrict S (bank x j)).length) (e : I) (he : e∈edges x) :
    ∀ v∈Kem.pairVotes (base x) e, SafeRow x S i v := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ne,ha,hb⟩ := edge_valid x _ he
  have bp : b≠p := by
    rintro rfl; have n := List.count_pos_iff.mpr he
    rw [edge_count,into_p] at n <;> omega
  let f := fun z => decide (z≠a ∧ z≠b)
  let r := Kem.rest (base x) a b
  let v := a::b::r
  let w := b::a::r
  have eq₂ : r.reverse++[a,b]=w.reverse := by simp [w,List.append_assoc]
  have ranks := pair_rank (base x) (base_nodup x) a b ne ha hb
  have nv : v.Nodup := (ranks v (by simp [v,r,Kem.pairVotes])).1
  have nw : w.Nodup := List.nodup_reverse.mp (ranks _ (show w.reverse∈[v,r.reverse++[a,b]] from List.mem_cons_of_mem _ (List.mem_singleton.mpr eq₂.symm))).1
  have long := long_pair x S many a b
  have pair : SafeRow x S i v ∧ SafeRow x S i w.reverse := by
    by_cases aP : a=p
    · subst a
      constructor
      · change Window _ _ _ (upward p (restrict S ([]++p::b::r)))
        rw [restricted_upward S p [] (b::r) hp nv]; exact window_nil _ _ _
      · change Window _ _ _ (upward p (restrict S ([b]++p::r).reverse))
        rw [reversed_upward S p [b] r hp nw]; exact front_window x S i f long
    · have keep : f p=true := decide_eq_true ⟨Ne.symm aP,Ne.symm bp⟩
      exact ⟨(p_long_shield x S i f long [a,b] [] v hp keep (by simp [v,r,f,Kem.rest]) nv).1,
        (p_long_shield x S i f long [b,a] [] w hp keep (by simp [w,r,f,Kem.rest]) nw).2⟩
  intro ballot h; change ballot∈[v,r.reverse++[a,b]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,eq₂] at h
  rcases h with rfl|rfl
  · exact pair.1
  · exact pair.2
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains

theorem block_not_target (x : Formula) (v b : ℕ) : blocker v b∉pOpponents x := by
  have z : region (blocker v b)=2 := names_region _ _ _ (by decide)
  intro h; rcases Finset.mem_insert.mp h with eq|t
  · rw [eq,q_reg] at z; contradiction
  · have := pset x (List.mem_toFinset.mp t) <;> omega

private theorem clip_sub (T : Finset ℕ) (u : Names) : clip T u⊆u := by
  obtain ⟨w,e⟩ := clip_prefix T u
  exact fun a h => e.symm ▸ List.mem_append_left w h

theorem locked_program (x : Formula) (S : Finset ℕ) (i j : ℕ) (b0 : blocker i 0∈S) (b1 : blocker i 1∈S)
    (m : Names) (hm : m∈menusP x) : gate i j∉clip (pOpponents x) (restrict S m) := by
  intro h
  have mem := (List.mem_filter.mp (clip_sub _ _ h)).1
  rcases List.mem_append.mp hm with grp|fill
  · obtain ⟨k,hk,g⟩ := List.mem_flatMap.mp grp
    obtain ⟨l,hl,alt⟩ := List.mem_flatMap.mp g
    have bad (b : ℕ) (hb : blocker i b∈S) (choice : m=[blocker k b,gate k l]) : False := by
      subst m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with be|ge
      · simp [gate,blocker,name_eq] at be
      · have ik := (name_eq.mp ge).2.1
        subst k
        simp [restrict,hb,clip,block_not_target] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
    exact alt.elim (bad 0 b0) (bad 1 b1)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp fill
    have e := List.mem_singleton.mp mem
    have fillZone := (taggedPFill x).2 a ha
    have gateZone : region (gate i j)=3 := names_region _ _ _ (by decide)
    rw [e] at gateZone <;> omega

private theorem special_pair (S T : Finset ℕ) (c d : ℕ) (R : Names) (nd : (c::d::R).Nodup)
    (hc : c∈S) (hd : d∈S) (dt : d∈T) (shield : clip T (restrict S R)=[]) :
    menuOn S T c (c::d::R)=[] ∧ menuOn S T c (c::d::R).reverse=[d] := by
  have h₁ := restricted_upward S c [] (d::R) hc nd
  have h₂ := reversed_upward S c [] (d::R) hc nd
  have eq : restrict S (d::R)=d::restrict S R := by simp [restrict,hd]
  constructor
  · unfold menuOn; rw [show c::d::R=[]++c::d::R from rfl,h₁]; rfl
  · unfold menuOn; rw [show c::d::R=[]++c::d::R from rfl,h₂,eq,clip,if_pos dt,shield]

set_option maxHeartbeats 1600000 in
theorem special_p (x : Formula) (S : Finset ℕ) (hp : p∈S) (hq : q∈S) (ok : formulaOK x=true) (stable : stableBanks x S) :
    let v := ballot (base x) q [p]
    menuOn S (pOpponents x) p v=[] ∧ menuOn S (pOpponents x) p v.reverse=[q] := by
  let keep := fun a => decide (a≠q ∧ a∉[p])
  let R := (base x).filter keep
  have e : ballot (base x) q [p]=p::q::R := rfl
  have nd := (rows_rank x ok _ (by simp [rows] : ballot (base x) q [p]∈rows x)).1
  have stable' := menu_stable x S stable q [p] (by rw [q_reg]; decide) (fun a ha => by rw [List.mem_singleton.mp ha,p_reg]; decide)
  have shield := stop_at_front x S (pOpponents x) keep stable' (fun _ => not_guard_p x 0)
  have qt : q∈pOpponents x := Finset.mem_insert_self ..
  dsimp only
  rw [e]
  exact special_pair S (pOpponents x) p q R (e ▸ nd) hp hq qt shield

set_option maxHeartbeats 800000 in
theorem locked_profile (x : Formula) (S : Finset ℕ) (i j : ℕ) (hp : p∈S) (hq : q∈S) (ok : formulaOK x=true)
    (stable : stableBanks x S) (b0 : blocker i 0∈S) (b1 : blocker i 1∈S) (v : Names) (hv : v∈votes x) :
    gate i j∉menuOn S (pOpponents x) p v := by
  rcases List.mem_append.mp hv with row|edge
  · obtain ⟨w,hw,hwv⟩ := List.mem_flatMap.mp row
    have nd := (rows_rank x ok _ hw).1
    have pair (h : gate i j∉menuOn S (pOpponents x) p w) (k : gate i j∉menuOn S (pOpponents x) p w.reverse) :
        gate i j∉menuOn S (pOpponents x) p v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hwv
      rcases hwv with rfl|rfl <;> assumption
    simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at hw
    rcases hw with ((⟨m,hm,rfl⟩|⟨m,hm,rfl⟩)|rfl)|⟨d,hd,rfl⟩
    · apply pair
      · rw [ballot_menu _ _ _ _ p hp nd]; exact locked_program x S i j b0 b1 m hm
      · rw [ballot_back x S _ p m hp stable (by rw [p_reg]; decide) (p_low x m hm) (fun _ => not_guard_p x 0) nd]; simp
    · have hh := q_ballot_for_p x S m hp stable (q_low x m hm) (fun h => ordinary_not_p ((q_rows x ok hm).2 h) rfl) nd
      exact pair (by rw [hh.1]; simp) (by rw [hh.2]; simp)
    · have hh := special_p x S hp hq ok stable
      exact pair (by rw [hh.1]; simp) (by rw [hh.2]; simp [gate,q,name_eq])
    · have hh := q_ballot_for_p x S [d] hp stable
        (fun a ha => by rw [List.mem_singleton.mp ha,(taggedRefs x).2 d hd]; decide)
        (by simpa using (ref_not_p hd).symm) nd
      exact pair (by rw [hh.1]; simp) (by rw [hh.2]; simp)
  · rw [p_edge_menus x S hp stable v edge]; simp

theorem open_gates_of_cover (x : Formula) (S : Finset ℕ) (hp : p∈S) (hq : q∈S) (ok : formulaOK x=true)
    (stable : stableBanks x S) (cover : covers x S p (pOpponents x)) :
    ∀ i : Fin x.1, blocker i.val 0∉S ∨ blocker i.val 1∉S := by
  intro i; by_contra! closed
  obtain ⟨z,nd,eq,h⟩ := cover
  have gt : gate i.val 0∈pOpponents x := by
    apply Finset.mem_insert_of_mem; apply List.mem_toFinset.mpr; apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨0,List.mem_range.mpr (by simp [copies]),rfl⟩⟩
  have hit := List.mem_toFinset.mp (eq.symm ▸ gt)
  obtain ⟨u,hu,gu⟩ := choices_support h hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact locked_profile x S i.val 0 hp hq ok stable closed.1 closed.2 v hv gu
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord KemenyMembership DodgsonGains
private theorem short_row (G T : Finset ℕ) (k b : ℕ) (r : Names) (small : r.length ≤ 1) (outside : b∉T) (no : b∉G) :
    Window G T k (b::r) := by
  intro h t eq n
  cases h with
  | nil => simp
  | cons a h =>
    obtain ⟨rfl,rem⟩ := List.cons.inj eq
    have rr : r=h++t := rem
    have len : r.length=h.length+t.length := by rw [rr,List.length_append]
    have lim := List.length_filter_le (l:=h) (p:=fun v => decide (v∈G))
    simp [no,outside,List.filter_cons] <;> omega

theorem p_program_window (x : Formula) (S : Finset ℕ) (i : ℕ) (b0 : blocker i 0∈S) (b1 : blocker i 1∈S)
    (m : Names) (hm : m∈menusP x) : Window (gateGroup x i) (pOpponents x) (bound x) (restrict S m) := by
  let G := gateGroup x i
  rcases List.mem_append.mp hm with grp|fill
  · obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp grp
    obtain ⟨j,hj,alt⟩ := List.mem_flatMap.mp h
    have row (b : ℕ) (hs : v=i → blocker v b∈S) : Window G (pOpponents x) (bound x) (restrict S [blocker v b,gate v j]) := by
      have block : blocker v b∉G := by
        intro h; have z := group_zone x h; have w : region (blocker v b)=2 := names_region _ _ _ (by decide) <;> omega
      by_cases eq : v=i
      · have a := hs eq
        have filter : restrict S [blocker v b,gate v j]=blocker v b::restrict S [gate v j] := by simp [restrict,a]
        rw [filter]; apply short_row _ _ _ _ _ _ (block_not_target x _ _) block
        exact List.length_filter_le ..
      · apply window_nogates
        intro a ha; have mem := (List.mem_filter.mp ha).1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact block
        · intro h; obtain ⟨l,_,e⟩ := (in_group x i _).1 h
          exact eq (name_eq.mp e).2.1.symm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at alt
    rcases alt with rfl|rfl
    · exact row 0 (fun e => e.symm ▸ b0)
    · exact row 1 (fun e => e.symm ▸ b1)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp fill
    apply window_nogates; intro v hv h
    have e := List.mem_singleton.mp (List.mem_filter.mp hv).1
    have v3 := group_zone x h; have a8 := (taggedPFill x).2 a ha
    rw [e] at v3 <;> omega

theorem p_row_windows (x : Formula) (S : Finset ℕ) (i : ℕ) (ok : formulaOK x=true) (hp : p∈S)
    (b0 : blocker i 0∈S) (b1 : blocker i 1∈S) (many : ∀ j : ℕ,j < 4 → bound x+4≤(restrict S (bank x j)).length)
    (v : Names) (hv : v∈rows x) : SafeRow x S i v ∧ SafeRow x S i v.reverse := by
  have nd := (rows_rank x ok v hv).1
  have qlow : region q < 10 := by rw [q_reg]; decide
  have plow : region p < 10 := by rw [p_reg]; decide
  have other (m : Names) (low : ∀ a∈m,region a < 10) (abs : p∉m) (eq : v=ballot (base x) q m) :
      SafeRow x S i v ∧ SafeRow x S i v.reverse := by
    let f := fun a => decide (a≠q ∧ a∉m)
    exact p_long_shield x S i f (long_menu x S many q m qlow low) (m.reverse++[q]) [] v hp (decide_eq_true ⟨pq,abs⟩)
      (by rw [eq]; simp [ballot,f]) nd
  simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at hv
  rcases hv with ((⟨m,hm,rfl⟩|⟨m,hm,rfl⟩)|rfl)|⟨d,hd,rfl⟩
  · let f := fun a => decide (a≠p ∧ a∉m)
    let R := (base x).filter f
    have e : ballot (base x) p m=m.reverse++p::R := by simp [ballot,R,f,List.append_assoc]
    have nn : (m.reverse++p::R).Nodup := e ▸ nd
    constructor
    · change Window _ _ _ (upward p (restrict S _))
      rw [e,restricted_upward S p m.reverse R hp nn]
      simpa [restrict,List.filter_reverse] using p_program_window x S i b0 b1 m hm
    · change Window _ _ _ (upward p (restrict S _))
      rw [e,reversed_upward S p m.reverse R hp nn]
      exact front_window x S i f (long_menu x S many p m plow (p_low x m hm))
  · exact other m (q_low x m hm) (fun h => ordinary_not_p ((q_rows x ok hm).2 h) rfl) rfl
  · let f := fun a => decide (a≠q ∧ a∉[p])
    let R := (base x).filter f
    have e : ballot (base x) q [p]=p::q::R := rfl
    have nn : (p::q::R).Nodup := e ▸ nd
    have rest := front_window x S i f (long_menu x S many q [p] qlow (fun a ha => (List.mem_singleton.mp ha).symm ▸ plow))
    have nq : q∉gateGroup x i := by intro h; have := group_zone x h; have := q_reg <;> omega
    constructor
    · change Window _ _ _ (upward p (restrict S _))
      rw [e]; exact (restricted_upward S p [] (q::R) hp nn).symm ▸ window_nil _ _ _
    · change Window _ _ _ (upward p (restrict S _))
      have vv : upward p (restrict S (p::q::R).reverse)=restrict S (q::R) := reversed_upward S p [] (q::R) hp nn
      rw [e,vv]
      by_cases hq : q∈S
      · have e : restrict S (q::R)=q::restrict S R := by simp [restrict,hq]
        rw [e]; exact window_skip _ _ _ _ _ nq rest
      · have e : restrict S (q::R)=restrict S R := by simp [restrict,hq]
        rw [e]; exact rest
  · exact other [d] (fun a ha => by rw [List.mem_singleton.mp ha,(taggedRefs x).2 d hd]; decide)
      (by simpa using (ref_not_p hd).symm) rfl
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord BudgetCoreExchange
def registered (x : Formula) := (base x).filter (fun a => a∉blockers x)
theorem registered_mem (x : Formula) (a : ℕ) : a∈registered x ↔ a∈base x ∧ a∉blockers x := by simp [registered]
theorem block_inside (x : Formula) : (blockers x).toFinset⊆(base x).toFinset := by
  intro a h; exact List.mem_toFinset.mpr (ord_in (block_sub x (List.mem_toFinset.mp h)))
theorem registered_disjoint (x : Formula) : Disjoint (registered x).toFinset (blockers x).toFinset :=
  Finset.disjoint_left.mpr fun a ha hb => ((registered_mem x a).1 (List.mem_toFinset.mp ha)).2 (List.mem_toFinset.mp hb)
theorem registered_union (x : Formula) : (registered x).toFinset∪(blockers x).toFinset=(base x).toFinset := by
  ext a
  simp only [Finset.mem_union,List.mem_toFinset,registered_mem]
  constructor
  · rintro (⟨h,_⟩|h); exact h; exact ord_in (block_sub x h)
  · intro h; by_cases b : a∈blockers x
    · exact Or.inr b
    · exact Or.inl ⟨h,b⟩
theorem registered_p_mem (x : Formula) : p∈registered x :=
  (registered_mem x p).2 ⟨p_in x,fun h => ordinary_not_p (block_sub x h) rfl⟩
theorem added_canonical (x : Formula) (X : Fin x.1 → Bool) :
    (registered x).toFinset∪((blockers x).toFinset \ omitted X)=(base x).toFinset \ omitted X := by
  have sub := omitted_sub x X
  ext a; simp only [Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset,registered_mem]
  constructor
  · rintro (⟨h,no⟩|⟨b,no⟩)
    · exact ⟨h,fun o => no (List.mem_toFinset.mp (sub o))⟩
    · exact ⟨ord_in (block_sub x b),no⟩
  · rintro ⟨h,no⟩; by_cases ha : a∈blockers x
    · exact Or.inr ⟨ha,no⟩
    · exact Or.inl ⟨h,ha⟩
theorem block_size (x : Formula) : (blockers x).toFinset.card=2*x.1 := by
  rw [List.toFinset_card_of_nodup (taggedBlocks x).1]
  simp [blockers,List.length_flatMap,Nat.mul_comm]
theorem positive_control (φ : DNF) (truth : φ.QTrue) :
    CCAC DodgsonWinner (addition (forget φ)) ∧ CCDC DodgsonWinner (deletion (forget φ)) := by
  obtain ⟨X,h⟩ := truth
  let x := forget φ
  have win := (canonical_winner φ X).2 h
  have well := full x (valid_forget φ)
  constructor
  · refine ⟨registered_disjoint x,registered_p_mem x,by rw [show ((base x).filter (fun a => decide (a∉blockers x)))=registered x from rfl,registered_union]; exact well,
      (blockers x).toFinset \ omitted X,Finset.sdiff_subset,?_,?_⟩
    · exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (block_size x)
    · change DodgsonWinner ((registered x).toFinset∪((blockers x).toFinset \ omitted X)) (votes x) p
      exact (congrArg (fun C => DodgsonWinner C (votes x) p) (added_canonical x X)).mpr win
  · exact ⟨p_in x,well,omitted X,(omitted_sub x X).trans (block_inside x),(omitted_card X).le,win⟩
end VHC.DodgsonConstruction


namespace VHC.DodgsonConstruction
open VCMAWord BudgetCoreExchange KemenyMembership DodgsonGains

private theorem group_target (x : Formula) (i : Fin x.1) : gateGroup x i.val⊆pOpponents x := by
  intro a ha; obtain ⟨j,hj,rfl⟩ := (in_group x i.val a).1 ha
  exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩)))
private theorem p_targets_inside (x : Formula) : pOpponents x⊆(base x).toFinset := by
  intro a h; rcases Finset.mem_insert.mp h with rfl|t
  · exact List.mem_toFinset.mpr (q_in x)
  · exact List.mem_toFinset.mpr (ord_in (pt_sub x (List.mem_toFinset.mp t)))
private theorem ref_exists (x : Formula) (D : Finset ℕ) (small : D.card ≤ x.1) :
    ∃ d∈(base x).toFinset \ D,d∈refs x := by
  by_contra! no
  have sub : (refs x).toFinset⊆D := by
    intro d h; by_contra hd
    have ref := List.mem_toFinset.mp h
    exact no d (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (ref_in ref),hd⟩) ref
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (taggedRefs x).1] at count
  simp only [refs,List.length_range,List.length_map] at count
  omega

theorem deletion_penalty (x : Formula) (ok : formulaOK x=true) (D : Finset ℕ) (small : D.card ≤ x.1)
    (i : Fin x.1) (hp : p∈(base x).toFinset \ D) (closed0 : blocker i.val 0∉D) (closed1 : blocker i.val 1∉D) :
    ¬feasible ((base x).toFinset \ D) (votes x) p (bound x) := by
  let S := (base x).toFinset \ D
  have sub : S⊆(base x).toFinset := Finset.sdiff_subset
  have gone (a) (ha : a∈(base x).toFinset) (hs : a∉S) : a∈D := by by_contra nd; exact hs (Finset.mem_sdiff.mpr ⟨ha,nd⟩)
  have many := after_deletions x S D small (fun j hj a ha => gone a (List.mem_toFinset.mpr (ord_in
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,ha⟩) : a∈ordinary x))))
  have alive (b : Bool) (no : blocker i.val b.toNat∉D) : blocker i.val b.toNat∈S :=
    Finset.mem_sdiff.mpr ⟨block_inside x (List.mem_toFinset.mpr (blocker_in x i b)),no⟩
  have rowWindows (v) (hv : v∈votes x) : SafeRow x S i.val v := by
    rcases List.mem_append.mp hv with prog|edge
    · obtain ⟨w,hw,form⟩ := List.mem_flatMap.mp prog
      have hh := p_row_windows x S i.val ok hp (alive false closed0) (alive true closed1) many w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at form
      rcases form with rfl|rfl
      · exact hh.1
      · exact hh.2
    · obtain ⟨e,he,ev⟩ := List.mem_flatMap.mp edge
      exact p_edge_window x S i.val hp many e he v ev
  intro cheap
  have group := group_target x i
  have t := survivors_card S D (pOpponents x) (fun a h => gone a (p_targets_inside x h))
  have g := survivors_card S D (gateGroup x i.val) (fun a h => gone a (p_targets_inside x (group h)))
  have floor := window_floor x ok S sub hp (gateGroup x i.val) group rowWindows cheap
  rw [p_count] at t; rw [group_size,copies] at g
  omega

theorem deletion_sound (φ : DNF) (yes : CCDC DodgsonWinner (deletion (forget φ))) : φ.QTrue := by
  let x := forget φ
  obtain ⟨_,_,D,sub,small,win⟩ := yes
  let S := (base x).toFinset \ D
  have hp : p∈S := by obtain ⟨s,⟨w,sw,cond⟩,best⟩ := win; exact cond.1
  have ok := valid_forget φ
  obtain ⟨d,hd,hr,cheap⟩ := surviving_referee x ok Finset.sdiff_subset hp (ref_exists x D small)
  have openings (i : Fin x.1) : blocker i.val 0∈D ∨ blocker i.val 1∈D := by
    by_contra! closed
    exact loses_to_reference hd cheap (deletion_penalty x ok D small i hp closed.1 closed.2) win
  obtain ⟨X,eq⟩ := canonical_deletion x D small openings
  refine ⟨X,(canonical_winner φ X).1 ?_⟩
  subst D; exact win

theorem deletion_correct (φ : DNF) : φ.QTrue ↔ CCDC DodgsonWinner (deletion (forget φ)) :=
  ⟨fun h => (positive_control φ h).2,deletion_sound φ⟩
end VHC.DodgsonConstruction


open VHC
theorem solution (φ : BudgetCoreExchange.DNF) : φ.QTrue ↔ CCDC DodgsonWinner (DodControl.deleteInstance φ) :=
  DodgsonConstruction.deletion_correct φ
