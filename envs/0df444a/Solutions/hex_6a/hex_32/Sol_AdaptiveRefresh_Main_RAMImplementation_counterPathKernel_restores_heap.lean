-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.counterPathKernel_restores_heap
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:38:22.129472+00:00
-- url     : https://prove2.me/submissions/4f6866f4-9a83-4ad2-8233-39e48fb75af2

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private structure CounterPathState (s : ArithmeticState) (links summary node : ℕ) : Prop where
  pc : s.pc = 2
  links_reg : s.nr 84 = links
  node_reg : s.nr 85 = node
  summary_reg : s.nr 86 = summary
  zero_reg : s.nr 87 = 0
  one_reg : s.nr 89 = 1
  running : s.halted = false

private def leftSummary (base node : ℕ) : ℕ := base + (node+node)

private def rightSummary (base node : ℕ) : ℕ := leftSummary base node + 1

private noncomputable def counterSummaryUpdate (base node : ℕ) (values : ℕ → ℝ)
    (ids : ℕ → ℕ) : (ℕ → ℝ) × (ℕ → ℕ) :=
  let l := leftSummary base node
  let r := rightSummary base node
  let winner := if values r ≤ values l then l else r
  (Function.update values (base+node) (max (values l) (values r)),
   Function.update ids (base+node) (ids winner))

private theorem counter_path_step (s : ArithmeticState) (links summary node : ℕ)
    (hs : CounterPathState s links summary node) (hn : 0 < node)
    (hsep : links+node ≠ summary+node) :
    let a := (arithmeticStep counterPathKernel)^[15] s
    CounterPathState a links summary (s.nm (links+node)) ∧
      (a.rm, a.nm) = counterSummaryUpdate summary node s.rm s.nm := by
  classical
  by_cases h : s.rm (summary+(node+node)+1) ≤ s.rm (summary+(node+node))
  · have hmax := max_eq_left h
    constructor
    · constructor <;>
        simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
          relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
          hs.node_reg, hs.running, hn.not_ge, Function.update_of_ne hsep, h]
    · simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
        relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
        hs.node_reg, hs.running, hn.not_ge, counterSummaryUpdate, leftSummary, rightSummary, h]
  · have hmax := max_eq_right (le_of_lt (lt_of_not_ge h))
    constructor
    · constructor <;>
        simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
          relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
          hs.node_reg, hs.running, hn.not_ge, Function.update_of_ne hsep, h]
    · simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
        relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
        hs.node_reg, hs.running, hn.not_ge, counterSummaryUpdate, leftSummary, rightSummary,
        h, hmax]

private theorem counter_chain_congr (parents parents' : ℕ → ℕ) (links node : ℕ)
    (path : List ℕ) (hchain : RankParentChain parents links node path)
    (hSame : ∀ x ∈ path, parents' (links+x) = parents (links+x)) :
    RankParentChain parents' links node path := by
  induction path generalizing node with
  | nil => exact hchain
  | cons x rest ih =>
    obtain ⟨hx,hp,htail⟩ := hchain
    refine ⟨hx,hp,?_⟩
    rw [hSame x List.mem_cons_self]
    exact ih _ htail (fun y hy => hSame y (List.mem_cons_of_mem _ hy))

private noncomputable def counterSummariesAlong (summary : ℕ) (path : List ℕ)
    (mem : (ℕ → ℝ) × (ℕ → ℕ)) : (ℕ → ℝ) × (ℕ → ℕ) :=
  path.foldl (fun acc node => counterSummaryUpdate summary node acc.1 acc.2) mem

private theorem counter_path_loop (s : ArithmeticState) (links summary node : ℕ)
    (path : List ℕ) (hs : CounterPathState s links summary node)
    (hchain : RankParentChain s.nm links node path)
    (hsep : ∀ x ∈ path, ∀ y ∈ path, links+x ≠ summary+y) :
    let a := (arithmeticStep counterPathKernel)^[15*path.length+1] s
    a.pc = 21 ∧ a.halted = false ∧
      (a.rm,a.nm) = counterSummariesAlong summary path (s.rm,s.nm) := by
  classical
  induction path generalizing s node with
  | nil =>
    change node = 0 at hchain
    simp [Function.iterate_one, arithmeticStep, counterPathKernel, counterSummariesAlong,
      hs.pc,hs.running,hs.node_reg,hs.zero_reg,hchain]
  | cons current rest ih =>
    obtain ⟨rfl,hpos,htail⟩ := hchain
    let a := (arithmeticStep counterPathKernel)^[15] s
    obtain ⟨ha,hmem⟩ := counter_path_step s links summary node hs hpos
      (hsep _ List.mem_cons_self _ List.mem_cons_self)
    change CounterPathState a links summary (s.nm (links+node)) at ha
    change (a.rm,a.nm) = counterSummaryUpdate summary node s.rm s.nm at hmem
    have hchain' : RankParentChain a.nm links (s.nm (links+node)) rest := by
      apply counter_chain_congr s.nm _ _ _ _ htail
      intro x hx
      have hne := hsep x (List.mem_cons_of_mem _ hx) node List.mem_cons_self
      have he := congrArg Prod.snd hmem
      change a.nm = _ at he
      rw [he]
      simp [counterSummaryUpdate,Function.update_apply,hne]
    have hrec := ih a (s.nm (links+node)) ha hchain'
      (fun x hx y hy => hsep x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [show 15*(node :: rest).length+1 = (15*rest.length+1)+15 by simp; omega,
      Function.iterate_add_apply]
    change _ ∧ _ ∧ _ = counterSummariesAlong summary (node :: rest) (s.rm,s.nm)
    rw [show counterSummariesAlong summary (node :: rest) (s.rm,s.nm) =
      counterSummariesAlong summary rest (counterSummaryUpdate summary node s.rm s.nm) from rfl,
      ← hmem]
    exact hrec

private theorem counterPathKernel_correct (s : ArithmeticState) (links summary node : ℕ)
    (path : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 84 = links) (hs : s.nr 86 = summary) (hn : s.nr 85 = node)
    (hchain : RankParentChain s.nm links node path)
    (hsep : ∀ x ∈ path, ∀ y ∈ path, links+x ≠ summary+y) :
    let a := (arithmeticStep counterPathKernel)^[15*path.length+3] s
    a.pc = 21 ∧ a.halted = false ∧
      (a.rm,a.nm) = counterSummariesAlong summary path (s.rm,s.nm) := by
  let start := {s with pc := 2, nr := Function.update (Function.update s.nr 87 0) 89 1}
  have he : (arithmeticStep counterPathKernel)^[2] s = start := by
    simp [start,Function.iterate_succ_apply',arithmeticStep,counterPathKernel,hpc,hh]
  have hstart : CounterPathState start links summary node := by
    refine ⟨rfl,?_,?_,?_,?_,?_,hh⟩ <;> simp [start,hl,hs,hn]
  rw [show 15*path.length+3 = (15*path.length+1)+2 by omega, Function.iterate_add_apply,he]
  exact counter_path_loop start links summary node path hstart hchain hsep

/-- A complete heap path visits at most one node at each depth. -/
private theorem counter_path_depth (parents : ℕ → ℕ) (links node : ℕ) (path : List ℕ)
    (hchain : RankParentChain parents links node path)
    (hheap : ∀ v ∈ path, parents (links+v) = v / 2) :
    path.length ≤ node.log2+1 := by
  induction path generalizing node with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨rfl,hpositive,htail⟩ := hchain
    rw [hheap node List.mem_cons_self] at htail
    cases rest with
    | nil => simp
    | cons y rest =>
      have hp : 0 < node / 2 := by
        obtain ⟨he,hy,_⟩ := htail
        omega
      have hb := ih _ htail (fun v hv => hheap v (List.mem_cons_of_mem _ hv))
      have hshift : node >>> 1 = node / 2 := by simp [Nat.shiftRight_eq_div_pow]
      have hlog := Nat.log2_eq_succ_log2_shiftRight (n := node) (by rw [hshift]; omega)
      rw [hshift] at hlog
      simp only [List.length_cons] at hb ⊢
      omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

private theorem heapUpdatePath_chain (parents : ℕ → ℕ) (base node : ℕ)
    (hlinks : ∀ x ∈ heapUpdatePath node, parents (base+x) = x/2) :
    RankParentChain parents base node (heapUpdatePath node) := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hlinks ⊢
    split at hlinks
    · rename_i hzero
      simp [hzero,RankParentChain]
    · rename_i hpos
      simp only [if_neg hpos,RankParentChain]
      refine ⟨trivial, by omega, ?_⟩
      rw [hlinks n List.mem_cons_self]
      exact ih (n/2) (by omega) (fun x hx => hlinks x (List.mem_cons_of_mem _ hx))

private theorem heapUpdatePath_length (node : ℕ) : (heapUpdatePath node).length ≤ node.log2+1 := by
  let parents := fun x : ℕ => x/2
  have hlinks : ∀ x ∈ heapUpdatePath node, parents (0+x) = x/2 := by simp [parents]
  exact counter_path_depth parents 0 node _ (heapUpdatePath_chain parents 0 node hlinks) hlinks

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Once a changed leaf has been written, both children of the lowest dirty
parent are current. The existing counter-path kernel then restores every
ancestor bottom-up, preserving the leftmost winner on ties. -/
private theorem heapSummaries_restored (base limit node : ℕ) (value : ℕ → ℝ) (winner : ℕ → ℕ)
    (mem : (ℕ → ℝ) × (ℕ → ℕ))
    (hclean : ∀ j < limit, j ∉ heapUpdatePath node →
      mem.1 (base+j) = value j ∧ mem.2 (base+j) = winner j)
    (hcombine : ∀ j ∈ heapUpdatePath node, 2*j+1 < limit ∧
      value j = max (value (2*j)) (value (2*j+1)) ∧
      winner j = (if value (2*j+1) ≤ value (2*j) then winner (2*j) else winner (2*j+1))) :
    let updated := counterSummariesAlong base (heapUpdatePath node) mem
    ∀ j < limit, updated.1 (base+j) = value j ∧ updated.2 (base+j) = winner j := by
  induction node using Nat.strong_induction_on generalizing mem with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [heapUpdatePath,counterSummariesAlong] using hclean
    have path : heapUpdatePath n = n :: heapUpdatePath (n/2) := by rw [heapUpdatePath,if_neg hn]
    obtain ⟨bound,hv,hw⟩ := hcombine n (path ▸ List.mem_cons_self)
    have childOK (k : ℕ) (hk : n < k) (hl : k < limit) := hclean k hl
      (fun hm => (Nat.not_le_of_gt hk) (heapUpdatePath_le hm))
    obtain ⟨vl,wl⟩ := childOK (2*n) (by omega) (by omega)
    obtain ⟨vr,wr⟩ := childOK (2*n+1) (by omega) bound
    let m := counterSummaryUpdate base n mem.1 mem.2
    have correct : m.1 (base+n) = value n ∧ m.2 (base+n) = winner n := by
      by_cases hle : value (2*n+1) ≤ value (2*n) <;>
        simp [m,counterSummaryUpdate,leftSummary,rightSummary,←two_mul,Nat.add_assoc,
          vl,vr,wl,wr,hv,hw,hle]
    have update (k : ℕ) (hne : k ≠ n) :
        m.1 (base+k) = mem.1 (base+k) ∧ m.2 (base+k) = mem.2 (base+k) := by
      have ne : base+k ≠ base+n := by omega
      simp only [m,counterSummaryUpdate,Function.update_of_ne ne,and_self]
    have clean : ∀ j < limit, j ∉ heapUpdatePath (n/2) →
        m.1 (base+j) = value j ∧ m.2 (base+j) = winner j := by
      intro j hj hjp
      by_cases h : j = n
      · exact h ▸ correct
      obtain ⟨a,b⟩ := update j h
      obtain ⟨x,y⟩ := hclean j hj (by simpa [path,h] using hjp)
      exact ⟨a.trans x,b.trans y⟩
    rw [path]
    exact ih (n/2) (by omega) m clean (fun j hj => hcombine j (path ▸ List.mem_cons_of_mem _ hj))

theorem _root_.solution (s : ArithmeticState) (links base node limit : ℕ)
    (value : ℕ → ℝ) (winner : ℕ → ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 84 = links) (hs : s.nr 86 = base) (hn : s.nr 85 = node)
    (hlinks : ∀ j ∈ heapUpdatePath node, s.nm (links+j) = j/2)
    (hsep : ∀ x ∈ heapUpdatePath node, ∀ y ∈ heapUpdatePath node, links+x ≠ base+y)
    (hclean : ∀ j < limit, j ∉ heapUpdatePath node →
      s.rm (base+j) = value j ∧ s.nm (base+j) = winner j)
    (hcombine : ∀ j ∈ heapUpdatePath node, 2*j+1 < limit ∧
      value j = max (value (2*j)) (value (2*j+1)) ∧
      winner j = (if value (2*j+1) ≤ value (2*j) then winner (2*j) else winner (2*j+1))) :
    let cost := 15*(heapUpdatePath node).length+3
    let a := (arithmeticStep counterPathKernel)^[cost] s
    cost ≤ 15*(node.log2+1)+3 ∧ a.pc = 21 ∧ a.halted = false ∧
      ∀ j < limit, a.rm (base+j) = value j ∧ a.nm (base+j) = winner j := by
  obtain ⟨pc,hr,hm⟩ := counterPathKernel_correct s links base node _ hpc hh hl hs hn
    (heapUpdatePath_chain _ _ _ hlinks) hsep
  refine ⟨by have := heapUpdatePath_length node; omega,pc,hr,?_⟩
  have good := heapSummaries_restored base limit node value winner (s.rm,s.nm) hclean hcombine
  dsimp only at good
  rw [←hm] at good
  exact good

end AdaptiveRefresh.Main.RAMImplementation

end


