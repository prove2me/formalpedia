-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:29:40.580567+00:00
-- url     : https://prove2.me/submissions/af44b711-2f03-4e10-b9da-b0ec383c2b29

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running

import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_5b.hex_ac.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_init_header

import Theorems.hex_4b.hex_10.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_max_degree_scan

import Theorems.hex_c5.hex_a2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_dispatch

import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01

import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02

import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

private theorem AdaptiveRefresh.Main.RAMImplementation.counterContractCode_correct : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02)

private theorem AdaptiveRefresh.Main.RAMImplementation.refreshPrepCode_correct : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))))

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledInsertKernel_correct : type_of% (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))) := @And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))

local notation "budgetRateDispatch_correct" => AdaptiveRefresh.Main.RAMImplementation.ram_rate_dispatch

local notation "initDispatch_header" => AdaptiveRefresh.Main.RAMImplementation.ram_init_header

local notation "maxDegKernel_correct" => AdaptiveRefresh.Main.RAMImplementation.ram_max_degree_scan

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Deterministic edge samples at successive analytical tape indices. -/
private noncomputable def sampledBatch (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (edges : Graph) : Graph := by
  classical
  exact ((edges.zipIdx k).filter (fun e => ω e.2 < p)).map
    (fun e => {e.1 with weight := p⁻¹})

/-- Observables needed when matching actual sampling steps to a fixed transcript. -/
private structure RefreshBoundary {n : ℕ} (initial final : RefreshState n) (sampled : Graph) : Prop where
  stopped : final.stopped = false
  pending : final.pending = []
  live : final.live = initial.live
  sparsifier : final.H = initial.H ++ sampled
  refreshes : final.refreshes = initial.refreshes
  counterRepairs : final.counterRepairs = initial.counterRepairs
  deletions : final.deletions = initial.deletions

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem onlineStep_drawCount_mono (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.history.2.2.length ≤ (onlineStep P n m b T η G dec S ω s).history.2.2.length := by
  unfold onlineStep
  dsimp only
  split
  · exact le_rfl
  · split <;> first | exact le_rfl | simp only [List.length_append,List.length_singleton]; omega | skip
    split
    · exact le_rfl
    · split <;> exact le_rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Enumerating active leaves in heap order preserves the order of dense
edge indices, including distinct edges with identical endpoints. -/
private theorem activeTreeLeaves_eq_filter_range (alive : ℕ → Bool) (depth node : ℕ) :
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive := by
  induction depth generalizing node with
  | zero =>
    by_cases h : alive node = true <;> simp [activeTreeLeaves,h]
  | succ d ih =>
    rw [activeTreeLeaves,ih,ih,← List.filter_append]
    congr 1
    rw [show 2^d*(2*node+1) = 2^d*(2*node)+2^d by ring,List.range'_append_1]
    congr 1 <;> ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledGraph_readOutput {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm) :
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩ := by
  unfold readOutput
  refine List.ext_getElem ?_ ?_
  · simp [hinv.len_eq]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range, hinv.len_eq] at hk1
    have ho := hinv.out_edge k hk1
    have hmem : H[k] < G.length := hinv.memG _ (List.getElem_mem hk1)
    have hgd : G.getD H[k] ⟨0, 0, 0, 0⟩ = G[H[k]] := by
      simp [List.getD_eq_getElem?_getD, hmem]
    simp only [List.getElem_map, List.getElem_range, hgd]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

private theorem sampledGraph_half_bound {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ} (hinv : SampledGraphInv b G H halves w nm rm)
    {u x : ℕ} (hu : u < b.n) (hx : x ∈ halves u) :
    0 < x ∧ x < 2 * b.m + 1 := by
  obtain ⟨idx, _, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := (hinv.half_spec u hu x).mp hx <;>
    have := hinv.gm <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 600000 in
private theorem idDirectory_correct (s : ArithmeticState) (ids : List ℕ)
    (table base top i rem : ℕ) (hnd : ids.Nodup) (hlen : i+rem = ids.length)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (h1 : s.nr 133 = 1) (hg : s.nr 112 = ids.length) (hi : s.nr 150 = i)
    (ht : s.nr 107 = table) (hb : s.nr 119 = base) (hm : s.nr 151 = top)
    (hsep : table+ids.length ≤ base) (htop : base ≤ top)
    (hsrc : ∀ j (hj : j < ids.length), s.nm (table+j) = ids[j])
    (hprior : ∀ j (hj : j < i) (hj' : j < ids.length),
      s.nm (base+ids[j]) = j+1 ∧ base+ids[j] < top) :
    ∃ k ≤ 10*rem+1, let a := (arithmeticStep idDirectoryCode)^[k] s
      a.pc = 10 ∧ a.halted = false ∧ a.rm = s.rm ∧ a.rr = s.rr ∧
      (∀ r, r ≠ 150 → r ≠ 151 → r ≠ 152 → a.nr r = s.nr r) ∧
      base ≤ a.nr 151 ∧ (∀ j (hj : j < ids.length),
        a.nm (base+ids[j]) = j+1 ∧ base+ids[j] < a.nr 151) ∧
      ∀ j, j < base ∨ a.nr 151 ≤ j → a.nm j = s.nm j := by
  induction rem generalizing s i top with
  | zero =>
    have he : i = ids.length := by omega
    refine ⟨1,by decide,?_⟩
    simp [arithmeticStep,idDirectoryCode,hpc,hh,hg,hi,he,hm,htop]
    exact fun j hj => hprior j (by omega) hj
  | succ rem ih =>
    have il : i < ids.length := by omega
    let addr := base+ids[i]
    let high := max top (addr+1)
    let mid := {s with pc := 0,nm := Function.update s.nm addr (i+1),
                         nr := Function.update (Function.update (Function.update s.nr 150 (i+1)) 152 (addr+1)) 151 high}
    let k := if addr+1 ≤ top then 8 else 10
    have start : (arithmeticStep idDirectoryCode)^[k] s = mid := by
      have input := hsrc i il
      by_cases he : addr+1 ≤ top
      · have he' : base+ids[i]+1 ≤ top := he
        simp [k,he,he',Function.iterate_succ_apply',arithmeticStep,idDirectoryCode,hpc,hh,hg,hi,ht,hb,h1,hm,
          il.not_ge,input,mid,high,max_eq_left he,addr]
        all_goals ext j <;> by_cases ha : j = 151 <;> by_cases hb' : j = 152 <;> by_cases hc : j = 150 <;> simp [Function.update_apply,ha,hb',hc,addr,high,he',hm] <;> omega
      · have he' : ¬base+ids[i]+1 ≤ top := he
        have htop' := le_of_not_ge he
        simp [k,he,he',Function.iterate_succ_apply',arithmeticStep,idDirectoryCode,hpc,hh,hg,hi,ht,hb,h1,hm,hz,
          il.not_ge,input,mid,high,max_eq_right htop',addr]
        all_goals ext j <;> by_cases ha : j = 151 <;> by_cases hb' : j = 152 <;> by_cases hc : j = 150 <;> simp [Function.update_apply,ha,hb',hc,addr,high,he',hm] <;> omega
    have reg (j : ℕ) (h0 : j ≠ 150) (h1 : j ≠ 151) (h2 : j ≠ 152) : mid.nr j = s.nr j := by
      simp [mid,h0,h1,h2]
    have src (j) (hj : j < ids.length) : mid.nm (table+j) = ids[j] := by
      have ne : table+j ≠ addr := by dsimp [addr]; omega
      simpa [mid,ne] using hsrc j hj
    have old (j) (hj : j < i+1) (hj' : j < ids.length) :
        mid.nm (base+ids[j]) = j+1 ∧ base+ids[j] < high := by
      by_cases he : j = i
      · subst j
        exact ⟨by simp [mid,addr], Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩
      have hj0 : j < i := by omega
      have ne : base+ids[j] ≠ addr := by
        intro eq
        apply he
        exact (List.Nodup.getElem_inj_iff hnd).mp (Nat.add_left_cancel eq)
      obtain ⟨eq,lt⟩ := hprior j hj0 hj'
      exact ⟨by simpa [mid,ne] using eq,lt.trans_le (le_max_left _ _)⟩
    obtain ⟨l,hl,endpc,ehr,erm,err,er,etop,entries,frame⟩ :=
      ih mid high (i+1) (by omega) rfl hh ((reg 0 (by decide) (by decide) (by decide)).trans hz)
        ((reg _ (by decide) (by decide) (by decide)).trans h1)
        ((reg _ (by decide) (by decide) (by decide)).trans hg) (by simp [mid])
        ((reg _ (by decide) (by decide) (by decide)).trans ht)
        ((reg _ (by decide) (by decide) (by decide)).trans hb) (by simp [mid])
        (htop.trans (le_max_left _ _)) src old
    refine ⟨l+k,by dsimp [k]; split <;> omega,?_⟩
    dsimp only
    rw [Function.iterate_add_apply,start]
    refine ⟨endpc,ehr,erm,err,fun r a b c => (er r a b c).trans (reg _ a b c),etop,entries,?_⟩
    intro j hj
    have past := (entries i il).2
    have ne : j ≠ addr := by dsimp [addr]; omega
    simpa [mid,ne] using frame j hj

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem initialCoinBlock_correct (tail : OnlineProgram) (b : SampledBases)
    (hdisj : DisjointSampledBases b) (n m T : ℕ) (η p : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (idx : ℕ) (H : List ℕ)
    (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (hinv : SampledGraphInv b G H halves w s.machine.nm s.machine.rm)
    (hb : SampledBaseRegs b s.machine.nr) (hi : idx < G.length) (hnew : idx ∉ H)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hz : s.machine.nr 0 = 0) (hidx : s.machine.nr 20 = idx)
    (hp : s.machine.rr 131 = p) (hw : s.machine.rr 20 = p⁻¹) :
    let x := ω s.history.2.2.length
    ∃ k ≤ 67, ∃ hs' w',
      let t := (onlineStep (initialCoinBlock tail) n m 0 T η G true S ω)^[k] s
      t.machine.pc = 67 ∧ t.machine.halted = false ∧ t.done = false ∧
      t.work = s.work+k ∧ t.history = (s.history.1,s.history.2.1,s.history.2.2++[x]) ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
      SampledGraphInv b G (if x < p then H++[idx] else H) hs' w' t.machine.nm t.machine.rm ∧
      (x < p → w' idx = p⁻¹) ∧ (∀ j, j ≠ idx → w' j = w j) ∧
      (∀ r, 100 ≤ r → t.machine.nr r = s.machine.nr r) ∧ t.machine.nr 0 = 0 ∧
      t.machine.rr 131 = p ∧ t.machine.rr 20 = p⁻¹ ∧
      (∀ j, b.edgeIdBase ≤ j → t.machine.nm j = s.machine.nm j) ∧
      (∀ j, b.m ≤ j → t.machine.rm j = s.machine.rm j) := by
  let P := initialCoinBlock tail
  let step := onlineStep P n m 0 T η G true S ω
  let x := ω s.history.2.2.length
  let a := {s.machine with pc := 0, rr := Function.update s.machine.rr 34 x}
  let v := {s with machine := a,work := s.work+2, history := (s.history.1,s.history.2.1,s.history.2.2++[x])}
  have pre : step^[2] s = {v with machine := {a with pc := if p ≤ x then 67 else 2}} := by
    simp [step,P,initialCoinBlock,initialCoinHead,placedOnlineBlock,Function.iterate_succ_apply',
      onlineStep,arithmeticStep,hpc,hh,hd,a,v,x,hp,Nat.add_assoc]
  dsimp only
  by_cases yes : x < p
  · have pc := pre
    rw [if_neg (not_le.mpr yes)] at pc
    obtain ⟨j,hj,h⟩ := sampledInsertKernel_correct b hdisj G H halves w a idx p⁻¹
      hinv hb hi hnew rfl hh hz hidx (by simpa [a] using hw)
    dsimp only at h
    obtain ⟨hp2,hh2,hlo,_,hhi,hrr,hnm,hrm,hinv2⟩ := h
    have run := placed_online_iterate initialCoinHead tail sampledInsertKernel n m 0 T j η G true S ω
      v a hd hh2
    change step^[j] {v with machine := {a with pc := 2}} = _ at run
    refine ⟨j+2,by omega,Function.update (Function.update halves G[idx].u ((2*idx+1)::halves G[idx].u)) G[idx].v ((2*idx+2)::halves G[idx].v),Function.update w idx (p⁻¹),?_⟩
    change ω s.history.2.2.length < p at yes
    have he : (onlineStep (initialCoinBlock tail) n m 0 T η G true S ω)^[j+2] s = _ := (Function.iterate_add_apply step j 2 s).trans ((congrArg (step^[j]) pc).trans run)
    rw [he]
    simp only [arithmeticAt,show initialCoinHead.length = 2 from rfl,hp2,if_pos yes]
    refine ⟨trivial,hh2,hd,by dsimp [v]; omega,rfl,rfl,rfl,rfl,hinv2,fun _ => by simp,
      fun z hz' => Function.update_of_ne hz' _ _,hhi,(hlo 0 (by decide)).trans hz,?_,?_,hnm,hrm⟩
    · rw [hrr]; simpa [a] using hp
    · rw [hrr]; simpa [a] using hw
  · have pc := pre
    rw [if_pos (le_of_not_gt yes)] at pc
    refine ⟨2,by decide,halves,w,?_⟩
    rw [show (onlineStep (initialCoinBlock tail) n m 0 T η G true S ω)^[2] s = _ from pc]
    simp [v,a,yes,hh,hd,hz,hp,hw,hinv,x] at *

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]

private theorem refreshRun_flushPending (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (budgetRefreshRun K m n G η t exact S ω i).pending = edges)
    (hstop : (budgetRefreshRun K m n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i)
      (budgetRefreshRun K m n G η t exact S ω (i + edges.length))
      (sampledBatch (budgetSamplingRate K m η (initialMaxDegree n G)) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i) (budgetRefreshRun K m n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := budgetRefreshRun K m n G η t exact S ω i
    let u := budgetRefreshRun K m n G η t exact S ω (i + 1)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = budgetRefreshStep K m n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [budgetRefreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem activeTreeLeaves_length_le_pow (alive : ℕ → Bool) (depth node : ℕ) :
    (activeTreeLeaves alive depth node).length ≤ 2 ^ depth := by
  induction depth generalizing node with
  | zero =>
    unfold activeTreeLeaves
    split <;> simp
  | succ depth ih =>
    rw [activeTreeLeaves, List.length_append, pow_succ]
    have h1 := ih (2 * node)
    have h2 := ih (2 * node + 1)
    omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (le_max_right a _).trans (le_foldl_max ys _)
    · exact ih hx

private theorem exactBranch_delta_pos (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  obtain ⟨hu, hv, huv, _⟩ := hG.2 e he
  let eu : Fin n := ⟨e.u, hu⟩
  let ev : Fin n := ⟨e.v, hv⟩
  have h1 : (0 : ℝ) < pairWeights n G eu ev := by
    have hgen : ∀ (L : Graph), (∀ f ∈ L, f.weight = 1) → e ∈ L → 0 < pairWeights n L eu ev := by
      intro L hLw heL
      induction L with
      | nil => cases heL
      | cons x xs ih =>
        unfold pairWeights at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        have hx0 : 0 ≤ if (x.u = eu.val ∧ x.v = ev.val) ∨ (x.v = eu.val ∧ x.u = ev.val)
            then x.weight else 0 := by
          split
          · rw [hLw x List.mem_cons_self]; norm_num
          · exact le_rfl
        rcases List.mem_cons.mp heL with rfl | hxs
        · have hxnonneg : 0 ≤ (xs.map fun f =>
              if (f.u = eu.val ∧ f.v = ev.val) ∨ (f.v = eu.val ∧ f.u = ev.val)
              then f.weight else 0).sum := by
            apply List.sum_nonneg
            intro y hy
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
            split
            · rw [hLw f (List.mem_cons_of_mem e hf)]; norm_num
            · exact le_rfl
          have hc : (e.u = eu.val ∧ e.v = ev.val) ∨ (e.v = eu.val ∧ e.u = ev.val) :=
            Or.inl ⟨rfl, rfl⟩
          rw [if_pos hc, hLw e List.mem_cons_self]
          linarith
        · have hxs_pos := ih (fun f hf => hLw f (List.mem_cons_of_mem x hf)) hxs
          linarith
    exact hgen G hw he
  have hpw_nonneg : ∀ v : Fin n, 0 ≤ pairWeights n G eu v := by
    intro v
    apply List.sum_nonneg
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    split
    · rw [hw f hf]; norm_num
    · exact le_rfl
  have hdeg : 0 < degree n G eu := by
    change 0 < ∑ v : Fin n, pairWeights n G eu v
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun v _ => hpw_nonneg v) (Finset.mem_univ ev))
  exact lt_of_lt_of_le hdeg (mem_le_foldl_max (List.mem_ofFn.mpr ⟨eu, rfl⟩))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 1500000

/-- Complete ordered Bernoulli scan, including the actual draws, packed
graph and persistent storage needed by the subsequent repair loop. -/
private theorem initialScan_correct (tail : OnlineProgram) (b : SampledBases)
    (hdisj : DisjointSampledBases b) (n m T : ℕ) (η p : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (remaining idx : ℕ) (s : InteractionState) (H : List ℕ)
    (hs : ℕ → List ℕ) (w : ℕ → ℝ)
    (hcount : idx+remaining = G.length)
    (hinv : SampledGraphInv b G H hs w s.machine.nm s.machine.rm)
    (hb : SampledBaseRegs b s.machine.nr) (hprior : ∀ j ∈ H, j < idx)
    (hweights : ∀ j ∈ H, w j = p⁻¹)
    (hpc : s.machine.pc = 68) (hh : s.machine.halted = false) (hd : s.done = false)
    (hz : s.machine.nr 0 = 0) (hi : s.machine.nr 132 = idx) (hone : s.machine.nr 133 = 1)
    (hlen : s.machine.nr 112 = G.length) (hp : s.machine.rr 131 = p) (hw : s.machine.rr 20 = p⁻¹) :
    let start := s.history.2.2.length
    let hits := ((List.range remaining).filter fun j => decide (ω (start+j) < p)).map (idx+·)
    ∃ k ≤ 71*remaining+1, ∃ hs' w',
      let t := (onlineStep (initialScanProgram tail) n m 0 T η G true S ω)^[k] s
      t.machine.pc = 71 ∧ t.machine.halted = false ∧ t.done = false ∧ t.work = s.work+k ∧
      t.history = (s.history.1,s.history.2.1,s.history.2.2 ++ (List.range remaining).map (fun j => ω (start+j))) ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
      SampledGraphInv b G (H++hits) hs' w' t.machine.nm t.machine.rm ∧
      (∀ j ∈ H++hits, w' j = p⁻¹) ∧ t.machine.nr 0 = 0 ∧
      (∀ r, 100 ≤ r → r ≠ 132 → t.machine.nr r = s.machine.nr r) ∧
      t.machine.rr 20 = p⁻¹ ∧ t.machine.rr 131 = p ∧
      (∀ j, b.edgeIdBase ≤ j → t.machine.nm j = s.machine.nm j) ∧
      (∀ j, b.m ≤ j → t.machine.rm j = s.machine.rm j) := by
  let P := initialScanProgram tail
  let step := onlineStep P n m 0 T η G true S ω
  have f67 : P[67]? = some (.core (.natAdd 132 132 133)) := rfl
  have f68 : P[68]? = some (.core (.natBranch 112 132 71 69)) := rfl
  have f69 : P[69]? = some (.core (.natAdd 20 132 0)) := rfl
  have f70 : P[70]? = some (.core (.jump 0)) := rfl
  dsimp only
  induction remaining generalizing idx s H hs w with
  | zero =>
    have hi' : G.length ≤ idx := by omega
    refine ⟨1,by decide,hs,w,?_⟩
    simp [onlineStep,arithmeticStep,hpc,hh,hd,hi,hlen,hi',show (initialScanProgram tail)[68]? = _ from f68,
      hinv,hz,hp,hw]
    exact hweights
  | succ r ih =>
    have hlt : idx < G.length := by omega
    let v := {s with machine := {s.machine with pc := 0,nr := Function.update s.machine.nr 20 idx},work := s.work+3}
    have pre : step^[3] s = v := by
      simp [step,Function.iterate_succ_apply',onlineStep,arithmeticStep,hpc,hh,hd,hi,hlen,hz,
        f68,f69,f70,hlt.not_ge,v,Nat.add_assoc]
    have bv : SampledBaseRegs b v.machine.nr := by
      rcases hb with ⟨a,c,d,e,f,g,i,j,k,l⟩
      constructor <;> simp [v] <;> assumption
    obtain ⟨a,ha,hs1,w1,h⟩ := initialCoinBlock_correct (initialScanTail tail) b hdisj n m T η p G S ω v idx H hs w
      hinv bv hlt (fun hj => (Nat.lt_irrefl idx) (hprior _ hj)) rfl hh hd (by simp [v,hz]) (by simp [v]) hp hw
    let t := step^[a] v
    let x := ω s.history.2.2.length
    let H1 := if x < p then H++[idx] else H
    change t.machine.pc = 67 ∧ _ at h
    obtain ⟨ht,hrt,hdt,hwt,hht,hgt,hot,hmt,hin,hyes,hother,hreg,hzt,hpt,hwt',hnm,hrm⟩ := h
    change SampledGraphInv b G H1 hs1 w1 t.machine.nm t.machine.rm at hin
    change t.machine.halted = false at hrt
    change t.done = false at hdt
    change t.machine.nr 0 = 0 at hzt
    change ∀ i, 100 ≤ i → t.machine.nr i = v.machine.nr i at hreg
    let u := {t with machine := {t.machine with pc := 68,nr := Function.update t.machine.nr 132 (idx+1)},work := t.work+1}
    have h132 : t.machine.nr 132 = idx := (hreg 132 (by decide)).trans (by simp [v,hi])
    have h133 : t.machine.nr 133 = 1 := (hreg 133 (by decide)).trans (by simp [v,hone])
    have post : step t = u := by simp [step,onlineStep,arithmeticStep,hrt,hdt,ht,f67,h132,h133,u]
    have hregs (i : ℕ) (h100 : 100 ≤ i) (hne : i ≠ 132) : u.machine.nr i = s.machine.nr i := by
      have h20 : i ≠ 20 := by omega
      simpa [u,v,hne,h20] using hreg i h100
    have bu : SampledBaseRegs b u.machine.nr := by
      rcases hb with ⟨a,c,d,e,f,g,i,j,k,l⟩
      constructor <;> rw [hregs _ (by decide) (by decide)] <;> assumption
    have prior : ∀ j ∈ H1, j < idx+1 := by
      intro j hj
      unfold H1 at hj
      split at hj
      · simp only [List.mem_append,List.mem_singleton] at hj
        rcases hj with h | rfl
        · exact Nat.lt_succ_of_lt (hprior _ h)
        · omega
      · exact Nat.lt_succ_of_lt (hprior _ hj)
    have weights : ∀ j ∈ H1, w1 j = p⁻¹ := by
      intro j hj
      by_cases hji : j = idx
      · subst j
        by_cases hxp : x < p
        · exact hyes hxp
        · exact False.elim ((Nat.lt_irrefl idx) (hprior _ (by simpa [H1,hxp] using hj)))
      · rw [hother _ hji]
        apply hweights
        simpa [H1,hji,apply_ite (fun l => j ∈ l)] using hj
    obtain ⟨k,hk,hs2,w2,rest⟩ := ih (idx+1) u H1 hs1 w1 (by omega) hin bu prior weights rfl hrt hdt
      (by simp [u,hzt]) (by simp [u]) ((hregs 133 (by decide) (by decide)).trans hone)
      ((hregs 112 (by decide) (by decide)).trans hlen) hpt hwt'
    have mid : step^[1+(a+3)] s = u := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply _ a 3,pre,Function.iterate_one]
      exact post
    refine ⟨k+(1+(a+3)),by omega,hs2,w2,?_⟩
    have allrun : step^[k+(1+(a+3))] s = step^[k] u := by rw [Function.iterate_add_apply,mid]
    change (step^[k+(1+(a+3))] s).machine.pc = 71 ∧ _
    rw [allrun]
    obtain ⟨pc2,hh2,hd2,work2,hist2,g2,o2,m2,inv2,w2ok,z2,regs2,wt2,p2,nm2,rm2⟩ := rest
    change t.history = (s.history.1,s.history.2.1,s.history.2.2++[x]) at hht
    have uHist : u.history = (s.history.1,s.history.2.1,s.history.2.2++[x]) := hht
    have rangeEq : List.range (r+1) = 0 :: (List.range r).map Nat.succ := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      cases i <;> simp
    have hitsEq : H ++ ((List.range (r+1)).filter (fun j => decide (ω (s.history.2.2.length+j) < p))).map (idx+·) =
        H1 ++ ((List.range r).filter (fun j => decide (ω (u.history.2.2.length+j) < p))).map (idx+1+·) := by
      rw [rangeEq,uHist]
      by_cases hx : x < p <;>
        simp [H1,x] at hx ⊢ <;>
        simp [hx,List.filter_map,List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    refine ⟨pc2,hh2,hd2,?_,?_,g2.trans hgt,o2.trans hot,m2.trans hmt, hitsEq.symm ▸ inv2,
      hitsEq.symm ▸ w2ok,z2,fun i h1 h2 => (regs2 i h1 h2).trans (hregs i h1 h2),wt2,p2,
      fun j hj => (nm2 j hj).trans (hnm j hj), fun j hj => (rm2 j hj).trans (hrm j hj)⟩
    · change (step^[k] u).work = u.work+k at work2
      change t.work = (s.work+3)+a at hwt
      change (step^[k] u).work = s.work+_
      rw [work2]; change t.work+1+k = _; omega
    · rw [hist2,uHist,rangeEq]
      simp [x,List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem H_length_le_m {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) :
    H.length ≤ b.m := by
  classical
  have hsub : H.toFinset ⊆ Finset.range G.length := by
    intro x hx
    exact Finset.mem_range.mpr (hinv.memG x (List.mem_toFinset.mp hx))
  have hle : H.length ≤ G.length := by
    rw [← List.toFinset_card_of_nodup hinv.nodupH]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  exact hle.trans hinv.gm

private theorem sampledGraphInv_congr_below {b : SampledBases} (hdisj : DisjointSampledBases b)
    {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm nm' : ℕ → ℕ} {rm rm' : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    (hnm : ∀ addr < b.halfEdgeIdxBase + (2 * b.m + 1), nm' addr = nm addr)
    (hrm : ∀ addr < b.m, rm' addr = rm addr) :
    SampledGraphInv b G H halves w nm' rm' := by
  have hd_s := hdisj.hSlotIdx
  have hd_h1 := hdisj.hhSlot1
  have hd_d := hdisj.hdegH
  have hd_hd := hdisj.hheadH
  have hd_nx := hdisj.hnextH
  have hd_pv := hdisj.hprevH
  have hd_ei := hdisj.hedgeId
  have hd_eu := hdisj.hedgeU
  have hd_ev := hdisj.hedgeV
  have hd_hi := hdisj.hhalfIdx
  have hgm := hinv.gm
  have hHm := H_length_le_m hinv
  refine ⟨hinv.validG, hinv.gm, hinv.nodupH, hinv.memG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.half_spec⟩
  · rw [hnm 0 (by omega)]; exact hinv.len_eq
  · intro k hk
    rw [hnm _ (by omega)]; exact hinv.slot_eq k hk
  · intro k hk
    have hmem := hinv.memG H[k] (List.getElem_mem hk)
    rw [hnm _ (by omega)]; exact hinv.hSlot1_in k hk
  · intro idx hidx hnot
    rw [hnm _ (by omega)]; exact hinv.hSlot1_out idx hidx hnot
  · intro k hk
    have ho := hinv.out_edge k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact ho.1
    · rw [hnm _ (by omega)]; exact ho.2.1
    · rw [hnm _ (by omega)]; exact ho.2.2.1
    · rw [hrm _ (by omega)]; exact ho.2.2.2
  · intro idx hidx
    have het := hinv.edge_tables idx hidx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact het.1
    · rw [hnm _ (by omega)]; exact het.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.2.1
    · rw [hnm _ (by omega)]; exact het.2.2.2.2
  · intro u hu
    rw [hnm _ (by omega)]; exact hinv.deg_eq u hu
  · intro u hu
    have hi := hinv.half_inv u hu
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [hnm _ (by omega)]; exact hi.head_eq
    · intro x hx
      have hxb := (sampledGraph_half_bound hinv hu hx).2
      rw [hnm _ (by omega)]; exact hi.next_eq x hx
    · intro x hx
      have hxb := (sampledGraph_half_bound hinv hu hx).2
      rw [hnm _ (by omega)]; exact hi.prev_eq x hx

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Directly usable after the sampled scan. The inverse map in nr119 serves
deletionLookup; nr151 is the lower bound for subsequent heap allocations. -/
private theorem sampledDirectory_correct (n m : ℕ) (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (hn : s.nr 100 = n) (hm : s.nr 111 = m) (hlen : s.nr 112 = G.length)
    (hb : SampledBaseRegs (canonicalSampledBases n m) s.nr)
    (hinv : SampledGraphInv (canonicalSampledBases n m) G H halves w s.nm s.rm) :
    ∃ k ≤ 10*G.length+8, let t := (arithmeticStep sampledDirectoryCode)^[k] s
      t.pc = 17 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      SampledBaseRegs (canonicalSampledBases n m) t.nr ∧
      SampledGraphInv (canonicalSampledBases n m) G H halves w t.nm t.rm ∧
      t.nr 119 = (canonicalSampledBases n m).halfEdgeIdxBase+2*m+n+1 ∧ t.nr 119 ≤ t.nr 151 ∧
      (∀ j (hj : j < G.length), t.nm (t.nr 119+G[j].id) = j+1 ∧ t.nr 119+G[j].id < t.nr 151) ∧
      (∀ i, i ≠ 119 → i ≠ 133 → i ≠ 150 → i ≠ 151 → i ≠ 152 → t.nr i = s.nr i) ∧
      ∀ j < t.nr 119, t.nm j = s.nm j := by
  let b := canonicalSampledBases n m
  let base := b.halfEdgeIdxBase+2*m+n+1
  let nr := Function.update (Function.update (Function.update (Function.update s.nr 133 1) 119 base) 151 base) 150 0
  let a := {s with pc := 0,nr := nr}
  have first : (arithmeticStep sampledDirectoryCode)^[7] s = arithmeticAt 7 a := by
    simp [sampledDirectoryCode,placedArithBlock,directorySetup,Function.iterate_succ_apply',
      arithmeticStep,arithmeticAt,hp,hh,hz,hm,hn,hb.hhalfIdx,base,b,a,nr,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ar (i : ℕ) (h1 : i ≠ 119) (h2 : i ≠ 133) (h3 : i ≠ 150) (h4 : i ≠ 151) :
      a.nr i = s.nr i := by simp [a,nr,h1,h2,h3,h4]
  have sep : b.edgeIdBase+(G.map Edge.id).length ≤ base := by
    have hgm := hinv.gm
    change G.length ≤ m at hgm
    simp [base,b,canonicalSampledBases]; omega
  obtain ⟨k,hk,pc,hr,rm,rr,reg,high,entries,frame⟩ := idDirectory_correct a (G.map Edge.id)
    b.edgeIdBase base base 0 G.length hinv.validG.1 (by simp) rfl hh
    ((ar 0 (by decide) (by decide) (by decide) (by decide)).trans hz) (by simp [a,nr])
    (by simpa using (ar 112 (by decide) (by decide) (by decide) (by decide)).trans hlen)
    (by simp [a,nr]) ((ar 107 (by decide) (by decide) (by decide) (by decide)).trans hb.hedgeId)
    (by simp [a,nr]) (by simp [a,nr]) sep le_rfl
    (fun j hj => by simpa [a,b] using (hinv.edge_tables j (by simpa using hj)).1) (by simp)
  let t := (arithmeticStep idDirectoryCode)^[k] a
  have tr (i : ℕ) (h1 : i ≠ 119) (h2 : i ≠ 133) (h3 : i ≠ 150) (h4 : i ≠ 151) (h5 : i ≠ 152) :
      t.nr i = s.nr i := (reg i h3 h4 h5).trans (ar i h1 h2 h3 h4)
  have tb : SampledBaseRegs b t.nr := by
    rcases hb with ⟨a,c,d,e,f,g,i,j,k,l⟩
    constructor <;> rw [tr _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;> assumption
  have ti : SampledGraphInv b G H halves w t.nm t.rm :=
    sampledGraphInv_congr_below (canonicalSampledBases_disjoint n m) hinv
      (fun addr ha => frame addr (Or.inl (by change addr < b.halfEdgeIdxBase+(2*m+1) at ha; dsimp [base]; omega)))
      (fun addr _ => congrFun rm addr)
  have r119 : t.nr 119 = base := (reg 119 (by decide) (by decide) (by decide)).trans (by simp [a,nr])
  refine ⟨k+7,by omega,?_⟩
  dsimp only
  have last := placed_arith_iterate directorySetup idDirectoryCode [] k a hr
  rw [Function.iterate_add_apply,first]
  change (arithmeticStep sampledDirectoryCode)^[k] (arithmeticAt directorySetup.length a) = _ at last
  change (arithmeticStep sampledDirectoryCode)^[k] (arithmeticAt 7 a) = arithmeticAt 7 t at last
  rw [last]
  refine ⟨congrArg (7+·) pc,hr,rm,rr,tb,ti,r119,r119.symm ▸ high,?_,tr,?_⟩
  · intro j hj
    change t.nm (t.nr 119+G[j].id) = j+1 ∧ t.nr 119+G[j].id < t.nr 151
    rw [r119]
    have hj' : j < (G.map Edge.id).length := by simpa using hj
    have eid : (G.map Edge.id)[j]'hj' = G[j].id := List.getElem_map Edge.id
    have ent := entries j hj'
    rw [eid] at ent
    exact ent
  · intro j hj
    exact frame j (Or.inl (hj.trans_le r119.le))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem foldl_max_cast (l : List ℕ) (a : ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).foldl max (a : ℝ) = ((l.foldl max a : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ← Nat.cast_max]
    exact ih (max a x)

private theorem degree_eq_incident_length (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    degree n G u = ((incident G u.val).length : ℝ) := by
  induction G with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights, incident]
  | cons e es ih =>
    have hG' : ValidGraph n es :=
      ⟨(List.nodup_cons.mp hG.1).2, fun f hf => hG.2 f (List.mem_cons_of_mem e hf)⟩
    have hw' : ∀ f ∈ es, f.weight = 1 := fun f hf => hw f (List.mem_cons_of_mem e hf)
    have ihe := ih hG' hw'
    obtain ⟨heu, hev, heuv, _⟩ := hG.2 e List.mem_cons_self
    have hew : e.weight = 1 := hw e List.mem_cons_self
    have hsplit : degree n (e :: es) u = degree n es u +
        ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0 := by
      change (∑ v : Fin n, pairWeights n (e :: es) u v) =
        (∑ v : Fin n, pairWeights n es u v) + _
      simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      ring
    have hterm : (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0) = if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      by_cases h1 : e.u = u.val
      · rw [if_pos (Or.inl h1), Finset.sum_eq_single ⟨e.v, hev⟩]
        · simp [h1, hew]
        · intro v _ hvne
          have hvu : v.val ≠ e.v := fun h => hvne (Fin.ext h)
          have hu_ne : e.v ≠ u.val := by omega
          simp [hvu.symm, hu_ne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases h2 : e.v = u.val
        · rw [if_pos (Or.inr h2), Finset.sum_eq_single ⟨e.u, heu⟩]
          · simp [h2, hew]
          · intro v _ hvne
            have hvu : v.val ≠ e.u := fun h => hvne (Fin.ext h)
            simp [h1, hvu.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg (by tauto), Finset.sum_eq_zero]
          intro v _; simp [h1, h2]
    rw [hsplit, hterm, ihe]
    unfold incident
    by_cases hinc : e.u = u.val ∨ e.v = u.val
    · simp [hinc, add_comm]
    · simp [hinc]

private theorem initialMaxDegree_eq_natMax (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G =
      (((List.range n).map fun u => (incident G u).length).foldl max 0 : ℕ) := by
  unfold initialMaxDegree
  have hof : List.ofFn (degree n G) =
      (List.range n).map (fun u => ((incident G u).length : ℝ)) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact degree_eq_incident_length n G hG hw ⟨i, by simpa using hi1⟩
  rw [hof, show (fun u => ((incident G u).length : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun u => (incident G u).length) from rfl,
    ← List.map_map, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, foldl_max_cast]

private theorem foldl_max_range_le_length (G : Graph) (n acc : ℕ)
    (hacc : acc ≤ G.length) :
    ((List.range n).map (fun u => (incident G u).length)).foldl max acc ≤ G.length := by
  induction n generalizing acc with
  | zero => simp [hacc]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hle : ((List.range n).map (fun u => (incident G u).length)).foldl max acc ≤ G.length :=
      ih acc hacc
    have hinc : (incident G n).length ≤ G.length := List.length_filter_le _ _
    omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem degreeRateDispatch_correct (K n m scratch uBase vBase : ℕ) (G : Graph)
    (η : ℝ) (s : ArithmeticState) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hu : ∀ i < G.length, uBase+i < scratch) (hv : ∀ i < G.length, vBase+i < scratch)
    (htab : ∀ i (hi : i < G.length), s.nm (uBase+i) = G[i].u ∧ s.nm (vBase+i) = G[i].v)
    (hw : ∀ e ∈ G, e.weight = 1) (hpos : 0 < initialMaxDegree n G) (hη : 0 < η)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h18 : s.nr 18 = scratch) (h100 : s.nr 100 = n) (h108 : s.nr 108 = uBase)
    (h109 : s.nr 109 = vBase) (h111 : s.nr 111 = m) (h112 : s.nr 112 = G.length)
    (h45 : s.rr 45 = η) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∃ k ≤ 12*n + 15*G.length + 8 + (6*((max 2 m).log2+1) +
      ((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32),
      let a := (arithmeticStep (degreeRateDispatch K))^[k] s
      a.pc = (if p = 1 then 87 else 86) ∧ a.halted = false ∧
        a.rr 40 = (if p = 1 then 1 else 1-p) ∧ a.rr 20 = p⁻¹ ∧
        (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
        (∀ i < scratch, a.nm i = s.nm i) ∧ a.rm = s.rm := by
  dsimp only
  let D := ((List.range n).map fun u => (incident G u).length).foldl max 0
  have hD : initialMaxDegree n G = (D : ℝ) := initialMaxDegree_eq_natMax n G hg hw
  have hdpos : 1 ≤ D := by
    rw [hD] at hpos
    exact_mod_cast (show (1 : ℕ) ≤ D from Nat.succ_le_of_lt (by exact_mod_cast hpos))
  have hdle : D ≤ max 2 m := (foldl_max_range_le_length G n 0 (Nat.zero_le _)).trans
    (hm.trans (le_max_right _ _))
  obtain ⟨i,hi,hpc1,hh1,hmax,hn1,hm1,hr1,hrm1⟩ :=
    maxDegKernel_correct n scratch uBase vBase G hg hu hv s hpc hh h0 h18 h100 h108 h109 h112 htab
  let a := (arithmeticStep maxDegKernel)^[i] s
  let b := {a with pc := 0}
  have hlen : maxDegKernel.length = 32 := rfl
  have hab : arithmeticAt maxDegKernel.length b = a := by
    change a.pc = 32 at hpc1
    simp [b,arithmeticAt,hlen,← hpc1]
  have hprefix : (arithmeticStep (degreeRateDispatch K))^[i] s = a := by
    have hid (xs : List ArithmeticInstruction) : xs.map (relocateArithmetic 0) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [relocateArithmetic,ih]
    have hx := placed_arith_iterate [] maxDegKernel
      ((budgetRateDispatch K).map (relocateArithmetic 32)) i s hh1
    simpa [degreeRateDispatch,placedArithBlock,hid,arithmeticAt,hlen,a] using hx
  obtain ⟨j,hj,hpc2,hh2,hr40,hr20,hn2,hm2,hrm2⟩ :=
    budgetRateDispatch_correct K m D η b rfl hh1 ((hn1 0 (by omega)).trans h0)
      hmax ((hn1 111 (by omega)).trans h111) ((congrFun hr1 45).trans h45) hdpos hdle hη
  have hsecond := placed_arith_iterate maxDegKernel (budgetRateDispatch K) [] j b hh2
  rw [hab] at hsecond
  refine ⟨j+i,by omega,?_⟩
  rw [Function.iterate_add_apply,hprefix]
  unfold degreeRateDispatch
  rw [hsecond,hD]
  refine ⟨?_,hh2,hr40,hr20,?_,?_,hrm2.trans hrm1⟩
  · change maxDegKernel.length + _ = _
    rw [hlen,hpc2]
    split <;> rfl
  · intro r hr
    exact (hn2 r hr).trans (hn1 r (by omega))
  · intro r hr
    exact (congrFun hm2 r).trans (hm1 r hr)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem initDispatch_complete (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∃ k ≤ 46+25*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let s := interaction (initDispatchProgram K tail) n m 0 T η G true S ω k
      InitDispatchState n m G s ∧ s.work = k ∧
        s.machine.pc = (if G = [] ∨ p = 1 then 142 else 141) ∧
        (G ≠ [] → s.machine.rr 40 = (if p = 1 then 1 else 1-p) ∧ s.machine.rr 20 = p⁻¹) := by
  dsimp only
  obtain ⟨i,hi,h⟩ := initDispatch_header K n m T η G S ω tail hg hm
  let P := initDispatchProgram K tail
  let s := interaction P n m 0 T η G true S ω i
  change InitDispatchState n m G s ∧ _ at h
  obtain ⟨hstate,hwork,hpc,hscratch,he⟩ := h
  by_cases hempty : G = []
  · refine ⟨i,by omega,hstate,hwork,?_,fun hne => (hne hempty).elim⟩
    simpa [hempty] using hpc
  let b := canonicalSampledBases n m
  let scratch := b.halfEdgeIdxBase + (2*m+1)
  let a := {s.machine with pc := 0}
  have hd := canonicalSampledBases_disjoint n m
  have hu : ∀ j < G.length, b.edgeUBase+j < scratch := by
    have hu := hd.hedgeV
    have hv := hd.hhalfIdx
    change b.edgeUBase+m ≤ b.edgeVBase at hu
    change b.edgeVBase+m ≤ b.halfEdgeIdxBase at hv
    dsimp [scratch]; omega
  have hv : ∀ j < G.length, b.edgeVBase+j < scratch := by
    have hv := hd.hhalfIdx
    change b.edgeVBase+m ≤ b.halfEdgeIdxBase at hv
    dsimp [scratch]; omega
  have htab (j) (hj : j < G.length) := hstate.graph.edge_tables j hj
  obtain ⟨j,hj,hjpc,hjh,hq,hweight,hn,hnm,hrm⟩ :=
    degreeRateDispatch_correct K n m scratch b.edgeUBase b.edgeVBase G η a hg hm hu hv
      (fun j hj => ⟨(htab j hj).2.1,(htab j hj).2.2.1⟩) hw
      (exactBranch_delta_pos n G hg hw hempty) hη rfl hstate.running hstate.zero
      hscratch hstate.nreg hstate.bases.hedgeU hstate.bases.hedgeV hstate.mreg hstate.lenreg he
  have hlen : initDispatchPrefix.length = 55 := rfl
  change s.machine.pc = (if G.length = 0 then 142 else 55) at hpc
  have hs55 : s.machine.pc = 55 := by simpa [hempty] using hpc
  have hstart : {s with machine := arithmeticAt initDispatchPrefix.length a} = s := by
    simp [a,arithmeticAt,hlen,←hs55]
  have place := placed_online_iterate initDispatchPrefix tail (degreeRateDispatch K)
    n m 0 T j η G true S ω s a hstate.active hjh
  rw [hstart] at place
  let v := (arithmeticStep (degreeRateDispatch K))^[j] a
  change v.pc = _ at hjpc
  have hb : SampledBaseRegs b v.nr := by
    obtain ⟨hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,hs10⟩ := hstate.bases
    constructor <;> apply Eq.trans (hn _ (Or.inr (by decide))) <;> assumption
  have hinv : SampledGraphInv b G [] (fun _ => []) (fun _ => 0) v.nm v.rm :=
    sampledGraphInv_congr_below hd hstate.graph hnm (fun addr _ => congrFun hrm addr)
  have endstate : interaction (initDispatchProgram K tail) n m 0 T η G true S ω (j+i) =
      {s with machine := arithmeticAt initDispatchPrefix.length v,work := s.work+j} := by
    unfold interaction
    rw [Function.iterate_add_apply]
    exact place
  refine ⟨j+i,by omega,?_⟩
  rw [endstate]
  refine ⟨⟨hjh,hstate.active,(hn 100 (by decide)).trans hstate.nreg,
    (hn 111 (by decide)).trans hstate.mreg,(hn 112 (by decide)).trans hstate.lenreg,
    (hn 0 (by decide)).trans hstate.zero,hb,hinv,hstate.hist,hstate.live,hstate.msg,hstate.out⟩,
    ?_,?_,fun _ => ⟨hq,hweight⟩⟩
  · change s.work+j = j+i
    change s.work = i at hwork
    omega
  · change initDispatchPrefix.length+v.pc = _
    rw [hlen,hjpc]
    simp only [hempty,false_or]
    split <;> rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private def keepsRealMemory : OnlineInstruction → Bool
  | .core (.realStore ..) => false
  | _ => true

private theorem realMemory_step (P : OnlineProgram) (hP : P.all keepsRealMemory = true)
    (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    (onlineStep P n m 0 T η G true S ω s).machine.rm = s.machine.rm := by
  classical
  by_cases h : s.done ∨ s.machine.halted
  · simp [onlineStep,h]
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,h,he]
  | some op =>
    have hok := List.all_eq_true.mp hP op (List.mem_of_getElem? he)
    cases op with
    | core op =>
      have hh : s.machine.halted = false := Bool.eq_false_iff.mpr (fun hb => h (Or.inr hb))
      cases op <;> simp_all [onlineStep,arithmeticStep,keepsRealMemory,List.getElem?_map]
    | yield =>
      simp only [onlineStep,if_neg h,he]
      split <;> first | rfl | split <;> rfl
    | _ => simp [onlineStep,h,he]

/-- Every time along the standalone dispatcher has zero real memory. This
allows untouched rank-tree cells to represent inactive leaves immediately. -/
private theorem empty_real_memory_dispatch (K n m T k : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    (interaction (exactEntryPrefix K) n m 0 T η G true S ω k).machine.rm = fun _ => 0 := by
  have hP : (exactEntryPrefix K).all keepsRealMemory = true := by rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold interaction at ih ⊢
    rw [Function.iterate_succ_apply',realMemory_step _ hP,ih]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Concrete sampled entry with initially empty real tree memory, including
when the appended sampled code itself writes real memory. -/
private theorem sampledFront_entry (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (sampled : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    ∃ k ≤ 47+25*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let v := interaction (budgetRAMFront K sampled) n m 0 T η G true S ω k
      InitDispatchState n m G v ∧ v.work = k ∧ v.machine.pc = 201 ∧
        v.machine.rr 40 = 1-budgetSamplingRate K m η (initialMaxDegree n G) ∧
        v.machine.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ ∧
        v.machine.rm = fun _ => 0 := by
  have hne : G ≠ [] := by rintro rfl; simp at hdense
  obtain ⟨i,hi,h⟩ := initDispatch_complete K n m T η G S ω exactOrSampleSlots hg hm hw hη
  let P := exactEntryPrefix K
  let s := interaction P n m 0 T η G true S ω i
  let u := interaction P n m 0 T η G true S ω (i+1)
  change InitDispatchState n m G s ∧ _ at h
  obtain ⟨hs,hwk,hpc,hrr⟩ := h
  simp only [hne,hnp,or_self,if_false] at hpc
  change s.machine.pc = 141 at hpc
  have fetch : P[s.machine.pc]? = some (.core (.natBranch 112 100 143 201)) := by rw [hpc]; rfl
  have he : u = {s with machine := {s.machine with pc := 201},work := s.work+1} := by
    change (onlineStep P n m 0 T η G true S ω)^[i+1] _ = _
    rw [Function.iterate_succ_apply']
    change onlineStep P n m 0 T η G true S ω s = _
    simp [onlineStep,hs.active,hs.running,fetch,arithmeticStep,hs.lenreg,hs.nreg,
      Nat.not_le_of_lt hdense]
  have hh : u.machine.halted = false := he ▸ hs.running
  let suffix := exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ sampled
  have liftRun := OnlinePlacement.iterate_of_running [] P suffix n m 0 T (i+1) η G true S ω
    {G := G} hh
  have reloc : P.map (OnlinePlacement.relocateOnline 0) = P := by rfl
  have identical : interaction (budgetRAMFront K sampled) n m 0 T η G true S ω (i+1) = u := by
    simpa [interaction,budgetRAMFront,suffix,P,List.append_assoc,arithmeticAt,
      show (exactEntryPrefix K).map (OnlinePlacement.relocateOnline 0) = exactEntryPrefix K from reloc,u]
      using liftRun
  refine ⟨i+1,by omega,?_⟩
  dsimp only
  rw [identical]
  have hm0 := empty_real_memory_dispatch K n m T (i+1) η G S ω
  change u.machine.rm = _ at hm0
  obtain ⟨hq,hinv⟩ := hrr hne
  rw [he] at hm0 ⊢
  exact ⟨⟨hs.running,hs.active,hs.nreg,hs.mreg,hs.lenreg,hs.zero,hs.bases,hs.graph,
    hs.hist,hs.live,hs.msg,hs.out⟩,congrArg (·+1) hwk,rfl,hq.trans (if_neg hnp),hinv,hm0⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
private theorem sampledScanFront_correct (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (suffix : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let b := canonicalSampledBases n m
    let H := (List.range G.length).filter (fun i => decide (ω i < p))
    ∃ k ≤ 53+96*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      ∃ halves w, let s := interaction (sampledScanFront K suffix) n m 0 T η G true S ω k
      s.machine.pc = 277 ∧ s.machine.halted = false ∧ s.done = false ∧ s.work = k ∧
      s.history = ([],[],(List.range G.length).map ω) ∧ s.G = G ∧ s.outputs = [] ∧
      s.message = ([],[]) ∧ SampledGraphInv b G H halves w s.machine.nm s.machine.rm ∧
      (∀ j ∈ H, w j = p⁻¹) ∧ SampledBaseRegs b s.machine.nr ∧ s.machine.nr 0 = 0 ∧
      s.machine.nr 100 = n ∧ s.machine.nr 111 = m ∧ s.machine.nr 112 = G.length ∧
      s.machine.rr 20 = p⁻¹ ∧ s.machine.rr 131 = p ∧ ∀ j, m ≤ j → s.machine.rm j = 0 := by
  dsimp only
  let P := sampledScanFront K suffix
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let b := canonicalSampledBases n m
  let step := onlineStep P n m 0 T η G true S ω
  have layout : budgetRAMFront K (scanSetup ++ (initialScanProgram []).map (OnlinePlacement.relocateOnline 206) ++ suffix) = P := by
    simp [P,sampledScanFront,budgetRAMFront,scanPrefix,List.append_assoc]
  obtain ⟨i,hi,h⟩ := sampledFront_entry K n m T η G S ω _ hg hm hw hη hdense hnp
  rw [layout] at h
  let s := interaction P n m 0 T η G true S ω i
  change InitDispatchState n m G s ∧ s.work = i ∧ s.machine.pc = 201 ∧ s.machine.rr 40 = 1-p ∧
    s.machine.rr 20 = p⁻¹ ∧ s.machine.rm = _ at h
  obtain ⟨hs,hwk,hpc,hq,hinv,hmem⟩ := h
  let nr := Function.update (Function.update s.machine.nr 132 0) 133 1
  let v := {s with machine := {s.machine with pc := 68,nr := nr,rr := Function.update s.machine.rr 131 p},work := s.work+5}
  have f0 : P[201]? = some (.core (.natConst 132 0)) := rfl
  have f1 : P[202]? = some (.core (.natConst 133 1)) := rfl
  have f2 : P[203]? = some (.core (.realConst 131 1)) := rfl
  have f3 : P[204]? = some (.core (.realSub 131 131 40)) := rfl
  have f4 : P[205]? = some (.core (.jump 274)) := rfl
  have start : step^[5] s = {v with machine := arithmeticAt 206 v.machine} := by
    simp [step,Function.iterate_succ_apply',onlineStep,arithmeticStep,hs.running,hs.active,hpc,
      f0,f1,f2,f3,f4,v,nr,arithmeticAt,hq,Nat.add_assoc]
  have vr (j : ℕ) (hj : j ≠ 132) (hj' : j ≠ 133) : v.machine.nr j = s.machine.nr j := by simp [v,nr,hj,hj']
  have vb : SampledBaseRegs b v.machine.nr := by
    rcases hs.bases with ⟨a,c,d,e,f,g,i,j,k,l⟩
    constructor <;> rw [vr _ (by decide) (by decide)] <;> assumption
  obtain ⟨k,hk,halves,w,result⟩ := initialScan_correct [] b (canonicalSampledBases_disjoint n m)
    n m T η p G S ω G.length 0 v [] _ _ (by simp) hs.graph vb (by simp) (by simp) rfl hs.running hs.active
    ((vr 0 (by decide) (by decide)).trans hs.zero) (by simp [v,nr]) (by simp [v,nr])
    ((vr _ (by decide) (by decide)).trans hs.lenreg) (by simp [v]) (by simpa [v] using hinv)
  let t := (onlineStep (initialScanProgram []) n m 0 T η G true S ω)^[k] v
  change t.machine.pc = 71 ∧ _ at result
  obtain ⟨pc,hh,hd,cost,hist,live,outs,msg,graph,weights,hz,regs,hweight,hp,_,rm⟩ := result
  have pref : (scanPrefix K).length = 206 := rfl
  have lift := OnlinePlacement.iterate_of_running (scanPrefix K) (initialScanProgram []) suffix
    n m 0 T k η G true S ω v hh
  dsimp only at lift
  rw [pref] at lift
  have finish : interaction P n m 0 T η G true S ω (k+(5+i)) =
      {t with machine := arithmeticAt 206 t.machine} := by
    change step^[k+(5+i)] _ = _
    rw [Function.iterate_add_apply,Function.iterate_add_apply _ 5 i]
    change step^[k] (step^[5] s) = _
    rw [start]; exact lift
  refine ⟨k+(5+i),by omega,halves,w,?_⟩
  rw [finish]
  have vh : v.history = ([],[],[]) := hs.hist
  have reg (j : ℕ) (hj : 100 ≤ j) (h1 : j ≠ 132) (h2 : j ≠ 133) : t.machine.nr j = s.machine.nr j :=
    (regs _ hj h1).trans (vr _ h1 h2)
  have tb : SampledBaseRegs b t.machine.nr := by
    rcases hs.bases with ⟨a,c,d,e,f,g,i,j,k,l⟩
    constructor <;> rw [reg _ (by decide) (by decide) (by decide)] <;> assumption
  refine ⟨congrArg (206+·) pc,hh,hd,?_,?_,live.trans hs.live,outs.trans hs.out,msg.trans hs.msg,
    ?_,?_,tb,hz,(reg _ (by decide) (by decide) (by decide)).trans hs.nreg,
    (reg _ (by decide) (by decide) (by decide)).trans hs.mreg,
    (reg _ (by decide) (by decide) (by decide)).trans hs.lenreg,hweight,hp,?_⟩
  · change t.work = v.work+k at cost
    change t.work = _; rw [cost]; dsimp [v]; omega
  · simpa [vh] using hist
  · change SampledGraphInv b G ((List.range G.length).filter (fun j => decide (ω j < p))) halves w t.machine.nm t.machine.rm
    simpa [vh,t] using graph
  · simpa [vh] using weights
  · intro j hj
    exact (rm j hj).trans (congrFun hmem j)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The ordered packed output of the initialization scan is the reference
sample on the same draws. This includes parallel edges with distinct IDs. -/
private theorem sampledScan_output (b : SampledBases) (G : Graph) (p : ℝ) (ω : ℕ → ℝ)
    (k : ℕ) (s : ArithmeticState) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (H : List ℕ) (hits : H = (List.range G.length).filter (fun j => decide (ω (k+j) < p)))
    (inv : SampledGraphInv b G H halves w s.nm s.rm) (weights : ∀ j ∈ H, w j = p⁻¹) :
    readOutput s = sampledBatch p ω k G := by
  classical
  let edge := fun i => G.getD i ⟨0,0,0,0⟩
  have hz : G.zipIdx k = (List.range G.length).map (fun i => (edge i,k+i)) := by
    apply List.ext_getElem (by simp)
    intro i ha hb
    have hi : i < G.length := by simpa using ha
    simp [edge,List.getD_eq_getElem?_getD,hi]
  rw [sampledGraph_readOutput inv]
  let out := fun i => {(edge i) with weight := p⁻¹}
  have same : (H.map fun i => let e := edge i; (⟨e.id,e.u,e.v,w i⟩ : Edge)) = H.map out := by
    apply List.map_congr_left
    intro i hi
    simp [out,weights i hi]
  rw [show (H.map fun i => let e := G.getD i ⟨0,0,0,0⟩; (⟨e.id,e.u,e.v,w i⟩ : Edge)) = H.map out from same,
    hits]
  simp [sampledBatch,hz,List.filter_map,List.map_map,Function.comp_def,out]

private theorem sampledScan_matches_initial_reference (K n m T : ℕ) (G : Graph) (η : ℝ)
    (hne : G ≠ []) (S : Strategy) (ω : ℕ → ℝ) (b : SampledBases) (s : ArithmeticState)
    (hs : ℕ → List ℕ) (w : ℕ → ℝ) (H : List ℕ)
    (p : ℝ) (hp : p = budgetSamplingRate K m η (initialMaxDegree n G))
    (hits : H = (List.range G.length).filter (fun j => decide (ω j < p)))
    (inv : SampledGraphInv b G H hs w s.nm s.rm) (weights : ∀ j ∈ H, w j = p⁻¹) :
    readOutput s = (budgetRefreshRun K m n G η T false S ω G.length).H := by
  subst p
  have bound := BudgetReplay.refreshRun_flushPending K m n G η T false S ω 0 G rfl
    (by cases G <;> simp_all [budgetRefreshRun])
  have h := sampledScan_output b G _ ω 0 s hs w H (by simpa using hits) inv weights
  simpa [budgetRefreshRun] using h.trans (by simpa [budgetRefreshRun] using bound.sparsifier.symm)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem indexedScanFront_correct (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let b := canonicalSampledBases n m
    let H := (List.range G.length).filter (fun i => decide (ω i < p))
    ∃ k ≤ 61+106*G.length + (12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      ∃ halves w, let s := interaction (indexedScanFront K tail) n m 0 T η G true S ω k
      s.machine.pc = 294 ∧ s.machine.halted = false ∧ s.done = false ∧ s.work = k ∧
      s.history = ([],[],(List.range G.length).map ω) ∧ s.G = G ∧ s.outputs = [] ∧
      s.message = ([],[]) ∧ SampledGraphInv b G H halves w s.machine.nm s.machine.rm ∧
      (∀ j ∈ H, w j = p⁻¹) ∧ SampledBaseRegs b s.machine.nr ∧
      readOutput s.machine = (budgetRefreshRun K m n G η T false S' ω G.length).H ∧
      s.machine.nr 119 = b.halfEdgeIdxBase+2*m+n+1 ∧ s.machine.nr 119 ≤ s.machine.nr 151 ∧
      (∀ j (hj : j < G.length), s.machine.nm (s.machine.nr 119+G[j].id) = j+1 ∧ s.machine.nr 119+G[j].id < s.machine.nr 151) ∧
      s.machine.nr 0 = 0 ∧ s.machine.nr 100 = n ∧ s.machine.nr 111 = m ∧ s.machine.nr 112 = G.length ∧
      s.machine.rr 20 = p⁻¹ ∧ s.machine.rr 131 = p ∧ ∀ j, m ≤ j → s.machine.rm j = 0 := by
  let P := indexedScanFront K tail
  let beforeCode := sampledScanFront K []
  have plen : beforeCode.length = 277 := rfl
  have layout : placedOnlineBlock beforeCode sampledDirectoryCode tail = P := by
    unfold placedOnlineBlock
    rw [plen]
    simp [P,indexedScanFront,sampledScanFront,beforeCode,List.append_assoc]
  obtain ⟨i,hi,halves,w,h⟩ := sampledScanFront_correct K n m T η G S ω _ hg hm hw hη hdense hnp
  let s := interaction P n m 0 T η G true S ω i
  change s.machine.pc = 277 ∧ _ at h
  obtain ⟨pc,hr,hd,cost,hist,live,outs,msg,inv,weights,bases,hz,hn,hmreg,hlen,wreg,preg,empty⟩ := h
  let a := {s.machine with pc := 0}
  obtain ⟨j,hj,jpc,jhr,jrm,jrr,jb,ji,j119,jtop,jdir,jregs,_⟩ :=
    sampledDirectory_correct n m G _ halves w a rfl hr hz hn hmreg hlen bases inv
  let z := (arithmeticStep sampledDirectoryCode)^[j] a
  have place := placed_online_iterate beforeCode tail sampledDirectoryCode n m 0 T j η G true S ω s a hd jhr
  rw [layout,plen] at place
  have init : {s with machine := arithmeticAt 277 a} = s := by simp [arithmeticAt,a,←pc]
  rw [init] at place
  refine ⟨j+i,by omega,halves,w,?_⟩
  have finish : interaction P n m 0 T η G true S ω (j+i) =
      {s with machine := arithmeticAt 277 z,work := s.work+j} := by
    unfold interaction; rw [Function.iterate_add_apply]; exact place
  rw [finish]
  have hne : G ≠ [] := by rintro rfl; simp at hdense
  refine ⟨congrArg (277+·) jpc,jhr,hd,by change s.work+j = j+i; change s.work = i at cost; omega,hist,live,outs,msg,ji,weights,jb,
    ?_,j119,jtop,jdir,(jregs 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz,
    (jregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn,
    (jregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmreg,
    (jregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlen,
    (congrFun jrr 20).trans wreg,(congrFun jrr 131).trans preg,fun l hl => (congrFun jrm l).trans (empty l hl)⟩
  exact sampledScan_matches_initial_reference K n m T G η hne S' ω _ z halves w _ _ rfl rfl ji weights

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem phase1Arith_length : phase1Arith.length = 31 := by
  simp [phase1Arith, heapLeafUpdateCode_length]

private theorem phase2PrefixArith_length : phase2PrefixArith.length = 6 := rfl

private theorem phase45Arith_length : phase45Arith.length = 42 := by
  simp [phase45Arith, phase4Arith, heapLeafUpdateCode_length]

private theorem rankKernel_length' : rankKernel.length = 17 := by
  simp [rankKernel]

private theorem counterContractCode_length : counterContractCode.length = 98 := by
  simp [counterContractCode, phase1Arith_length, phase2PrefixArith_length,
    rankKernel_length', phase45Arith_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem arithmeticAt_pc_zero_eq (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem gapSelect_range_nodup (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    ∀ start offset : ℕ,
      (∀ x ∈ gapSelect q ω start offset length, offset ≤ x ∧ x < offset + length) ∧
      (gapSelect q ω start offset length).Nodup ∧
      (gapSelect q ω start offset length).length ≤ length := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro start offset
    cases length with
    | zero =>
      rw [gapSelect]
      simp
    | succ l =>
      rw [gapSelect]
      split
      · rename_i hg
        have hlt : l + 1 - geometricGap q (ω start) (l + 1) - 1 < l + 1 := by omega
        obtain ⟨hr, hnd, hlen⟩ := ih _ hlt (start + 1) (offset + geometricGap q (ω start) (l + 1) + 1)
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hr x hx'; omega
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hmem
          have := hr _ hmem
          omega
        · simp only [List.length_cons]; omega
      · simp

set_option maxRecDepth 8192 in
private theorem heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
  have len409 : (forestInitFront K []).length = 409 := by
    have len294 : (indexedScanFront K []).length = 294 := rfl
    have hbf : buildForestEntry.length = 48 := rfl
    have hfa : forestAddressCode.length = 15 := rfl
    have hfp : forestParentCode.length = 11 := rfl
    have hfl : forestLeafTablesCode.length = 9 := rfl
    have hfc : (forestCapacityCode K).length = 28 := by
      simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]
    have lenPre : (forestInitPrefix K).length = 115 := by
      simp [forestInitPrefix, placedOnlineBlock, forestPrepOnline, forestBuildArith,
        hfc, hfa, hfp, hfl, hbf]
    have hlay : forestInitFront K [] = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have h123 : heapInitCode.length = 123 := by
    simp [heapInitCode, heapAddrCode, counterHeapInitCode, degreeHeapInitCode]
    decide
  have hsplit : heapInitFront K [] =
      forestInitFront K [] ++ heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) := by
    simp only [heapInitFront, heapInitTail, forestInitFront, forestInitTail,
      indexedScanFront, sampledScanFront, List.append_nil, List.append_assoc]
  rw [hsplit, List.length_append, List.length_map, len409, h123]

private theorem sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

private theorem activeTreeLeaves_forest_mem {G : Graph} {d : ℕ} {liveBool : ℕ → Bool}
    {u l : ℕ} (hl : l ∈ activeTreeLeaves (incidentForestMask G d liveBool u) d 1) :
    2 ^ d ≤ l ∧ l - 2 ^ d < G.length ∧ liveBool (l - 2 ^ d) = true ∧
      ((G.getD (l - 2 ^ d) ⟨0, 0, 0, 0⟩).u = u ∨ (G.getD (l - 2 ^ d) ⟨0, 0, 0, 0⟩).v = u) := by
  rw [activeTreeLeaves_eq_filter_range, List.mem_filter] at hl
  obtain ⟨_, hm⟩ := hl
  simp only [incidentForestMask, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩

private theorem budgetSamplingRate_mem_Icc (K m : ℕ) (η Δ : ℝ) (hη : 0 < η) (hΔ : 0 ≤ Δ) :
    budgetSamplingRate K m η Δ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold budgetSamplingRate
  constructor
  · apply le_min (by norm_num)
    have : 0 ≤ Δ⁻¹ := inv_nonneg.mpr hΔ
    positivity
  · exact min_le_left _ _

private theorem le_foldl_max_loop (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem initialMaxDegree_nonneg (n : ℕ) (G : Graph) :
    0 ≤ initialMaxDegree n G := by
  unfold initialMaxDegree
  exact le_foldl_max_loop _ 0

private theorem counter_est_eq_contract {n d : ℕ} (G live : Graph) (liveBool : ℕ → Bool)
    (leaf : ℕ) (nm : ℕ → ℕ) (u : Fin n) (est : Fin n → ℝ) (x : ℝ)
    (hcap : G.length ≤ 2 ^ d)
    (hlive : live = ((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩))
    (hleaves : ∀ j < G.length, nm (leaf + (2 ^ d + j)) = j)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    let leaves := activeTreeLeaves (incidentForestMask G d liveBool u.val) d 1
    let est1 := Function.update est u 0
    (match leaves[⌊x * (leaves.length : ℝ)⌋₊]? with
    | none => est1
    | some l =>
      let e := G.getD (nm (leaf + l)) ⟨0, 0, 0, 0⟩
      let other := if e.u = u.val then e.v else e.u
      fun w : Fin n => est1 w + if w.val = other then (leaves.length : ℝ) else 0) =
    (let E := incident live u.val
     match incidentDraw E x with
     | none => est1
     | some e =>
       let other := if e.u = u.val then e.v else e.u
       fun w : Fin n => est1 w + if w.val = other then (E.length : ℝ) else 0) := by
  dsimp only
  let leaves := activeTreeLeaves (incidentForestMask G d liveBool u.val) d 1
  let E := incident live u.val
  have hord : leaves.map (fun l => G.getD (l - 2 ^ d) ⟨0, 0, 0, 0⟩) = E := by
    dsimp only [E]
    rw [hlive]
    exact incidentForestMask_leafOrder G d u.val liveBool hcap
  have hlen : leaves.length = E.length := by
    simpa [List.length_map] using congrArg List.length hord
  rw [incidentDraw, hlen]
  cases hE : E.length with
  | zero =>
    have hl0 : leaves.length = 0 := hlen.trans hE
    dsimp only [E] at hE
    rw [List.getElem?_eq_none (by dsimp only [leaves] at hl0 ⊢; omega),
      List.getElem?_eq_none (by omega)]
  | succ k =>
    have hpos : (0 : ℝ) < (E.length : ℝ) := by exact_mod_cast (by omega : 0 < E.length)
    have hfl_lt : ⌊x * (E.length : ℝ)⌋₊ < E.length := by
      rw [Nat.floor_lt (mul_nonneg hx.1 hpos.le)]
      exact mul_lt_of_lt_one_left hpos hx.2
    have hmin : min ⌊x * (E.length : ℝ)⌋₊ (E.length - 1) = ⌊x * (E.length : ℝ)⌋₊ := by omega
    have hE_cast : ((k + 1 : ℕ) : ℝ) = (E.length : ℝ) := by exact_mod_cast hE.symm
    rw [hE_cast, show k + 1 - 1 = E.length - 1 by omega, hmin]
    have hl_lt : ⌊x * (E.length : ℝ)⌋₊ < leaves.length := by rw [hlen]; exact hfl_lt
    rw [List.getElem?_eq_getElem (by simpa [leaves] using hl_lt),
      List.getElem?_eq_getElem (by simpa [E] using hfl_lt)]
    dsimp only
    set idx_f := ⌊x * (E.length : ℝ)⌋₊
    set l := leaves[idx_f]
    have hl_mem : l ∈ leaves := List.getElem_mem hl_lt
    obtain ⟨hl_ge, hl_sub, _, _⟩ := activeTreeLeaves_forest_mem hl_mem
    have hnm_l : nm (leaf + l) = l - 2 ^ d := by
      have heq : 2 ^ d + (l - 2 ^ d) = l := by omega
      have := hleaves (l - 2 ^ d) hl_sub
      rwa [heq] at this
    have he_eq : G.getD (nm (leaf + l)) ⟨0, 0, 0, 0⟩ = E[idx_f] := by
      rw [hnm_l]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hfl_lt, ← hord, List.getElem?_map,
        List.getElem?_eq_getElem hl_lt]
      rfl
    rw [he_eq]

private theorem vertexTreeBase_end_le (arena d n u : ℕ) (hu : u < n) :
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d) := by
  have h1 : (u + 1) * (2 * 2 ^ d) ≤ n * (2 * 2 ^ d) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
  have h2 : u * (2 ^ d * 2) + 2 ^ (d + 1) = (u + 1) * (2 * 2 ^ d) := by
    rw [Nat.succ_mul, pow_succ]; ring
  dsimp [vertexTreeBase]
  rw [Nat.add_assoc, h2]
  exact Nat.add_le_add_left h1 arena

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The RAM leaf table and reference incident list return the same edge
for each rank in a gap-sampled batch, including parallel edges. -/
private theorem refresh_gap_edges_eq_reference (G live : Graph) (d u table : ℕ)
    (active : ℕ → Bool) (nm : ℕ → ℕ) (q : ℝ) (ω : ℕ → ℝ) (start : ℕ)
    (hcap : G.length ≤ 2^d)
    (hlive : live = ((List.range G.length).filter active).map (fun i => G.getD i ⟨0,0,0,0⟩))
    (htable : ∀ i < G.length, nm (table + (2^d + i)) = i) :
    let leaves := activeTreeLeaves (incidentForestMask G d active u) d 1
    let ranks := gapSelect q ω start 0 leaves.length
    let indices := ranks.map (fun r => nm (table + leaves[r]?.getD 0))
    indices.map (fun i => G.getD i ⟨0,0,0,0⟩) =
      ranks.map (fun r => (incident live u).getD r ⟨0,0,0,0⟩) := by
  dsimp only
  let leaves := activeTreeLeaves (incidentForestMask G d active u) d 1
  have hord : leaves.map (fun l => G.getD (l-2^d) ⟨0,0,0,0⟩) = incident live u := by
    rw [hlive]
    exact incidentForestMask_leafOrder G d u active hcap
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  have hlt : r < leaves.length := by simpa only [Nat.zero_add] using ((gapSelect_range_nodup q ω leaves.length start 0).1 r hr).2
  have hl := activeTreeLeaves_forest_mem (List.getElem_mem hlt : leaves[r] ∈ leaves)
  have hsum : 2^d + (leaves[r]-2^d) = leaves[r] := by have := hl.1; omega
  have hidx := htable _ hl.2.1
  rw [hsum] at hidx
  change G.getD (nm (table + leaves[r]?.getD 0)) _ = (incident live u).getD r _
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, hidx, ← hord]
  simp [List.getD_eq_getElem?_getD, hlt]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem increased_at_uniform (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : s.history.2.2.length < (onlineStep P n m 0 T η G true S ω s).history.2.2.length) :
    s.done = false ∧ s.machine.halted = false ∧ ∃ r, P[s.machine.pc]? = some (.uniform r) := by
  by_cases hd : s.done
  · simp [onlineStep,hd] at h
  by_cases hh : s.machine.halted
  · simp [onlineStep,hh] at h
  refine ⟨by simpa using hd,by simpa using hh,?_⟩
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,hd,hh,he] at h
  | some op =>
    cases op <;> simp [onlineStep,hd,hh,he] at h ⊢
    repeat' split at h
    all_goals exact (lt_irrefl _ h).elim

/-- The counter block reads one uniform at its unique draw instruction. -/
private theorem counterBlock_draw_tick (n m T k : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : s.history.2.2.length <
      ((onlineStep counterContractCode n m 0 T η G true S ω)^[k] s).history.2.2.length) :
    DrawTick (onlineStep counterContractCode n m 0 T η G true S ω) s k s.history.2.2.length 37 (fun _ => True) := by
  classical
  let step := onlineStep counterContractCode n m 0 T η G true S ω
  let count := fun t => (step^[t] s).history.2.2.length
  have hex : ∃ t, count 0 < count t := ⟨k,h⟩
  let t := Nat.find hex
  have hpos : count 0 < count t := Nat.find_spec hex
  have hle : t ≤ k := Nat.find_min' hex h
  have hz : t ≠ 0 := fun he => (lt_irrefl _ (he ▸ hpos))
  have hsmall : ¬ count 0 < count (t-1) := Nat.find_min hex (show t-1<t by omega)
  have hm : Monotone count := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp only [count]
    rw [Function.iterate_succ_apply']
    apply onlineStep_drawCount_mono
  have hcnt := le_antisymm (le_of_not_gt hsmall) (hm (Nat.zero_le (t-1)))
  have hsuc : t-1+1=t := by omega
  have hi : count (t-1) < count (t-1+1) := by rw [hsuc,hcnt]; exact hpos
  dsimp only [count] at hi
  rw [Function.iterate_succ_apply'] at hi
  obtain ⟨hd,hh,r,hr⟩ := increased_at_uniform _ _ _ _ _ _ _ _ _ hi
  let z := step^[t-1] s
  change counterContractCode[z.machine.pc]? = some (.uniform r) at hr
  have hcheck : (List.range counterContractCode.length).filter
      (fun i => match counterContractCode[i]? with | some (.uniform _) => true | _ => false) = [37] := by rfl
  have hmem : z.machine.pc ∈ (List.range counterContractCode.length).filter
      (fun i => match counterContractCode[i]? with | some (.uniform _) => true | _ => false) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1,?_⟩
    simp [hr]
  rw [hcheck,List.mem_singleton] at hmem
  exact ⟨t-1,by omega,hd,hh,hmem,hcnt,trivial⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem repairBefore544_len (K : ℕ) : (repairBefore544 K).length = 544 := by
  simp only [repairBefore544, heapInitFront_nil_length, repairChoiceCode,
    List.length_append, List.length_map, List.length_cons, List.length_nil]

private theorem repair_get544 (K : ℕ) :
    (sampledRefreshProgram K)[544]? = some (.core (.natAdd 150 10 0)) := by
  rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
    heapInitFront_nil_length]
  rfl

private theorem repairBefore545_len (K : ℕ) : (repairBefore545 K).length = 545 := by
  simp only [repairBefore545, repairBefore544_len, List.length_append, List.length_cons, List.length_nil]

private def repairSuffix545 : OnlineProgram :=
  refreshPrepCode.map (OnlineInstruction.core ∘ relocateArithmetic 643) ++
  [.core (.realConst 40 1), .core (.realSub 40 40 131), .core (.jump 836)] ++
  (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++
  [.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine

private theorem repair_placed545 (K : ℕ) :
    repairBefore545 K ++ counterContractCode.map (OnlinePlacement.relocateOnline 545) ++ repairSuffix545 =
      sampledRefreshProgram K := by
  simp only [repairBefore545, repairBefore544, repairSuffix545, sampledRefreshProgram_split_tail,
    sampledLoopTail, repairSubroutine, List.append_assoc]

private theorem repairBefore643_len (K : ℕ) : (repairBefore643 K).length = 643 := by
  simp only [repairBefore643, repairBefore545_len, counterContractCode_length, List.length_append, List.length_map]

private def repairSuffix643 : OnlineProgram :=
  [.core (.realConst 40 1), .core (.realSub 40 40 131), .core (.jump 836)] ++
  (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++
  [.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine

private theorem repair_placed643 (K : ℕ) :
    placedOnlineBlock (repairBefore643 K) refreshPrepCode repairSuffix643 = sampledRefreshProgram K := by
  dsimp only [placedOnlineBlock]
  rw [repairBefore643_len]
  simp only [repairBefore643, repairBefore545, repairBefore544, repairSuffix643,
    sampledRefreshProgram_split_tail, sampledLoopTail, repairSubroutine, List.append_assoc]

set_option maxHeartbeats 1200000 in
private theorem repairSubroutine_part1a1 (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 544) (h10 : s.machine.nr 10 = u.val)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hheap_deg : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score s.machine.nm s.machine.rm) :
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let drawCtr := ω s.history.2.2.length
    let bound1a1 := 1 + (30 * (d + 1) + 9 * d + 52)
    ∃ k1a1 ≤ bound1a1, DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω) s k1a1 s.history.2.2.length 582 (fun _ => True) ∧ ∃ est' : Fin n → ℝ, ∃ t2 : InteractionState,
      t2 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k1a1] s ∧
      t2.machine.pc = 643 ∧ t2.machine.halted = false ∧ t2.done = false ∧
      t2.work = s.work + k1a1 ∧
      t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [drawCtr]) ∧
      t2.G = s.G ∧ t2.outputs = s.outputs ∧ t2.message = s.message ∧
      (∀ r, r ≠ 10 → r ≠ 21 → r ≠ 22 → (r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 150 →
        t2.machine.nr r = s.machine.nr r) ∧
      t2.machine.nr 10 = u.val ∧ t2.machine.nr 150 = u.val ∧
      (∀ r, r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81) → t2.machine.rr r = s.machine.rr r) ∧
      (∀ addr < s.machine.nr 135, t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr) ∧
      est' = (contract u true false drawCtr ref).estimated ∧
      (∀ v, 0 ≤ est' v) ∧
      MaxHeapInv n width (s.machine.nr 135) est' t2.machine.nm t2.machine.rm ∧
      MaxHeapInv n width (s.machine.nr 136) score t2.machine.nm t2.machine.rm := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let table := s.machine.nr 151
  let leaf := table + n
  let dense := leaf + stride
  let links := dense + m
  let arena := links + stride
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let posStart := worklistBase + (2 * m + 2)
  let gapScratchBase := posStart + (m + 2)
  let treeBase := vertexTreeBase arena d u.val
  let mask := incidentForestMask G d liveBool
  let leaves := activeTreeLeaves (mask u.val) d 1
  let len := (incident ref.live u.val).length
  have hh0 : s.machine.halted = false := hinv_base.halted_eq
  have hd0 : s.done = false := hinv_base.done_eq
  have hinv0 := hinv_base.inv
  have hdisj := canonicalSampledBases_disjoint n m
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hle_n : n ≤ width := hdense.le.trans hcap_G
  have hlen_ord : leaves.map (fun l => G.getD (l - width) ⟨0, 0, 0, 0⟩) = incident ref.live u.val := by
    rw [hinv_base.live_sub]
    exact incidentForestMask_leafOrder G d u.val liveBool hcap_G
  have hlen_eq : leaves.length = len := by
    simpa [List.length_map] using congrArg List.length hlen_ord
  have hlen_lt : leaves.length < 2 ^ (d + 1) := by
    have h1 : leaves.length ≤ 2 ^ d := activeTreeLeaves_length_le_pow (mask u.val) d 1
    have hp := Nat.two_pow_pos d
    rw [pow_succ']
    omega
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
    budgetSamplingRate_mem_Icc K m η Δ hη (initialMaxDegree_nonneg n G)
  have hq_mem : (1 - p) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hp_mem.2, by linarith [hp_mem.1]⟩
  have h119_le : s.machine.nr 119 ≤ table := hinv_base.dir_le.2
  have h119_eq : s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 := hinv_base.dir_le.1
  have hbm_eq : b.m = m := rfl
  have hbn_eq : b.n = n := rfl
  have h0_s : s.machine.nr 0 = 0 := hinv_base.nr0
  have h113_s : s.machine.nr 113 = width := hinv_base.nr113
  have h114_s : s.machine.nr 114 = d := hinv_base.nr114
  have h117_s : s.machine.nr 117 = leaf := hinv_base.nr117
  have h118_s : s.machine.nr 118 = links := hinv_base.nr118
  have h120_s : s.machine.nr 120 = table := hinv_base.table_eq
  have h133_s : s.machine.nr 133 = 1 := hinv_base.nr133
  have h135_s : s.machine.nr 135 = counterHeapBase := hinv_base.nr135
  have h136_s : s.machine.nr 136 = degreeHeapBase := by
    have := hinv_base.nr136
    change s.machine.nr 136 = s.machine.nr 135 + stride at this
    rwa [h135_s] at this
  have h137_s : s.machine.nr 137 = worklistBase := by
    have := hinv_base.nr137
    change s.machine.nr 137 = s.machine.nr 136 + stride at this
    rwa [h136_s] at this
  have h138_s : s.machine.nr 138 = posStart := by
    have := hinv_base.nr138
    change s.machine.nr 138 = s.machine.nr 137 + (2 * m + 2) at this
    rwa [h137_s] at this
  have h139_s : s.machine.nr 139 = gapScratchBase := by
    have := hinv_base.nr139
    change s.machine.nr 139 = s.machine.nr 138 + (m + 2) at this
    rwa [h138_s] at this
  have h153_s : s.machine.nr 153 = arena := hinv_base.nr153
  have hdisj_b : DisjointSampledBases b := hdisj
  have hb_edgeId_edgeU : b.edgeIdBase + m ≤ b.edgeUBase := hdisj_b.hedgeU
  have hb_edgeU_edgeV : b.edgeUBase + m ≤ b.edgeVBase := hdisj_b.hedgeV
  have hb_edgeV_half : b.edgeVBase + m ≤ b.halfEdgeIdxBase := hdisj_b.hhalfIdx
  have hb_prev_edgeId : b.prevHBase + (2 * m + 1) ≤ b.edgeIdBase := hdisj_b.hedgeId
  have hb_next_prev : b.nextHBase + (2 * m + 1) ≤ b.prevHBase := hdisj_b.hprevH
  have hb_head_next : b.headHBase + n ≤ b.nextHBase := hdisj_b.hnextH
  have hb_deg_head : b.degHBase + n ≤ b.headHBase := hdisj_b.hheadH
  have hb_half_table : b.halfEdgeIdxBase + 2 * m + n + 1 ≤ table := by linarith [h119_eq, h119_le]
  have hb_edgeId_table : b.edgeIdBase ≤ table := by omega
  have htable_le_leaf : table + n = leaf := rfl
  have hleaf_le_links : leaf + stride ≤ links := by dsimp [links, dense]; omega
  have hlinks_le_ch : links + stride ≤ counterHeapBase := by dsimp [counterHeapBase, arena]; omega
  have hch_le_deg : counterHeapBase + stride = degreeHeapBase := rfl
  have hdeg_le_wl : degreeHeapBase + stride = worklistBase := rfl
  have hwl_le_pos : worklistBase + (2 * m + 2) = posStart := rfl
  have hpos_le_gap : posStart + (m + 2) = gapScratchBase := rfl
  have hstride_def : stride = 2 * width := rfl
  have htree_end_ch (v : Fin n) : vertexTreeBase arena d v.val + 2 ^ (d + 1) ≤ counterHeapBase :=
    (vertexTreeBase_end_le arena d n v.val v.isLt).trans_eq rfl
  have htab_s : ∀ j < n, s.machine.nm (table + j) = vertexTreeBase arena d j := by
    intro j hj; have := hinv_base.table_ptrs j hj
    change s.machine.nm (table + j) = vertexTreeBase (s.machine.nr 153) d j at this
    rwa [h153_s] at this
  have hlinks_s : ∀ x < 2 ^ d * 2, s.machine.nm (links + x) = x / 2 := by
    intro x hx; have := hinv_base.links_ok x hx
    change s.machine.nm (s.machine.nr 118 + x) = x / 2 at this
    rwa [h118_s] at this
  have hfor_s : ∀ v : Fin n, ValidActiveTree s.machine.rm (vertexTreeBase arena d v.val) (mask v.val) d 1 := by
    intro v; have := hinv_base.forest_inv.tree v.val v.isLt
    change ValidActiveTree s.machine.rm (vertexTreeBase (s.machine.nr 153) d v.val) (mask v.val) d 1 at this
    rwa [h153_s] at this
  -- Step 1: 1 step saving nr 150 := u.val (pc 544 -> 545)
  have hget544 : P[544]? = some (.core (.natAdd 150 10 0)) := repair_get544 K
  let s1 : InteractionState :=
    { s with
      machine := { s.machine with pc := 545, nr := Function.update s.machine.nr 150 u.val }
      work := s.work + 1 }
  have run1 : onlineStep P n m 0 T η G true S ω s = s1 := by
    simp [P, onlineStep, hh0, hd0, hpc, hget544, arithmeticStep, h0_s, h10, s1]
  have hs1_nr (r : ℕ) (h150 : r ≠ 150) : s1.machine.nr r = s.machine.nr r :=
    Function.update_of_ne h150 _ _
  -- Step 2: counterContractCode (98 instrs at 545 -> 643)
  let a1 : InteractionState := { s1 with machine := { s1.machine with pc := 0 } }
  have ha1_nm : a1.machine.nm = s.machine.nm := rfl
  have ha1_rm : a1.machine.rm = s.machine.rm := rfl
  have ha1_nr (r : ℕ) (h150 : r ≠ 150) : a1.machine.nr r = s.machine.nr r := hs1_nr r h150
  have ha1_tab : a1.machine.nm (table + u.val) = treeBase := htab_s u.val u.isLt
  have htree_hi : treeBase + 2 ^ (d + 1) ≤ counterHeapBase := by
    calc treeBase + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d) := vertexTreeBase_end_le arena d n u.val u.isLt
      _ = counterHeapBase := rfl
  have hsep_links : links + 2 ^ d * 2 ≤ counterHeapBase := by
    dsimp [links, arena, counterHeapBase, stride, width]; omega
  have ha1_hedge : ∀ l ∈ leaves,
      let idx := a1.machine.nm (leaf + l)
      ∃ (_ : idx < G.length),
        a1.machine.nm (b.edgeUBase + idx) = G[idx].u ∧
        a1.machine.nm (b.edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧ (G[idx].u = u.val ∨ G[idx].v = u.val) ∧
        leaf + l < counterHeapBase ∧ b.edgeUBase + idx < counterHeapBase ∧ b.edgeVBase + idx < counterHeapBase := by
    intro l hl
    obtain ⟨hl_ge, hsub, _, hinc⟩ := activeTreeLeaves_forest_mem hl
    have hl_eq : width + (l - width) = l := by omega
    have hleaf_l : a1.machine.nm (leaf + l) = l - width := by
      have := (hinv_base.leaves_ok (l - width) hsub).1
      change s.machine.nm (s.machine.nr 117 + (width + (l - width))) = l - width at this
      rw [h117_s, hl_eq] at this
      exact this
    rw [hleaf_l]
    have het := hinv0.edge_tables (l - width) hsub
    have hvg := hg.2 _ (List.getElem_mem hsub)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub, Option.getD_some] at hinc
    have hinc' : G[l - width].u = u.val ∨ G[l - width].v = u.val := hinc
    have hbU_hi : b.edgeUBase + (l - width) < counterHeapBase := by
      have h1 : b.edgeUBase + (l - width) < b.edgeUBase + m := Nat.add_lt_add_left (hsub.trans_le hm) _
      dsimp [table, leaf, dense, links, arena, counterHeapBase, stride, width] at hb_half_table ⊢
      omega
    have hbV_hi : b.edgeVBase + (l - width) < counterHeapBase := by
      have h1 : b.edgeVBase + (l - width) < b.edgeVBase + m := Nat.add_lt_add_left (hsub.trans_le hm) _
      dsimp [table, leaf, dense, links, arena, counterHeapBase, stride, width] at hb_half_table ⊢
      omega
    refine ⟨hsub, het.2.1, het.2.2.1, hvg.1, hvg.2.1, hinc', ?_, hbU_hi, hbV_hi⟩
    dsimp [leaf, dense, links, arena, counterHeapBase, stride, width]; omega
  have hfor_u : ValidActiveTree a1.machine.rm treeBase (mask u.val) d 1 := by
    have ht := hinv_base.forest_inv.tree u.val u.isLt
    change ValidActiveTree a1.machine.rm (vertexTreeBase (s.machine.nr 153) d u.val) (mask u.val) d 1 at ht
    rwa [h153_s] at ht
  have hlinks_a1 : ∀ x < 2 ^ d * 2, a1.machine.nm (links + x) = x / 2 := by
    intro x hx
    have hl := hinv_base.links_ok x hx
    change a1.machine.nm (s.machine.nr 118 + x) = x / 2 at hl
    rwa [h118_s] at hl
  have hcheap_a1 : MaxHeapInv n (2 ^ d) counterHeapBase ref.estimated a1.machine.nm a1.machine.rm := by
    have hc := hinv_base.counter_heap
    change MaxHeapInv n (2 ^ d) (s.machine.nr 135) ref.estimated a1.machine.nm a1.machine.rm at hc
    rwa [h135_s] at hc
  have hctr := counterContractCode_correct a1 m 0 T d b.edgeUBase b.edgeVBase table leaf links
    counterHeapBase treeBase η G true S ω (mask u.val) u ref.estimated rfl hh0 hd0 hle_n
    ((ha1_nr 0 (by decide)).trans h0_s)
    ((ha1_nr 10 (by decide)).trans h10)
    ((ha1_nr 108 (by decide)).trans hinv_base.bases.hedgeU)
    ((ha1_nr 109 (by decide)).trans hinv_base.bases.hedgeV)
    ((ha1_nr 113 (by decide)).trans h113_s)
    ((ha1_nr 114 (by decide)).trans h114_s)
    ((ha1_nr 117 (by decide)).trans h117_s)
    ((ha1_nr 118 (by decide)).trans h118_s)
    ((ha1_nr 120 (by decide)).trans h120_s)
    ((ha1_nr 133 (by decide)).trans h133_s)
    ((ha1_nr 135 (by decide)).trans h135_s)
    hfor_u
    ha1_tab
    (by dsimp [table, leaf, dense, links, arena, counterHeapBase, stride, width]; omega)
    htree_hi
    hlinks_a1
    hsep_links
    hcheap_a1
    (hω s.history.2.2.length)
    ha1_hedge
  obtain ⟨k1, hk1, pc1, hh1, hd1, wk1, hist1, G1, out1, msg1, hheap1, nr1, rr1, hframe1⟩ := hctr
  let s2 := (onlineStep counterContractCode n m 0 T η G true S ω)^[k1] a1
  let est' := (contract u true false (ω s.history.2.2.length) ref).estimated
  have hest'_eq : (match leaves[⌊ω s.history.2.2.length * (leaves.length : ℝ)⌋₊]? with
      | none => Function.update ref.estimated u 0
      | some l =>
        let e := G.getD (a1.machine.nm (leaf + l)) ⟨0, 0, 0, 0⟩
        let other := if e.u = u.val then e.v else e.u
        fun w : Fin n => Function.update ref.estimated u 0 w + if w.val = other then (leaves.length : ℝ) else 0) = est' := by
    apply counter_est_eq_contract G ref.live liveBool leaf a1.machine.nm u ref.estimated
      (ω s.history.2.2.length) hcap_G hinv_base.live_sub (fun j hj => by
        have hl := (hinv_base.leaves_ok j hj).1
        change a1.machine.nm (s.machine.nr 117 + (width + j)) = j at hl
        rwa [h117_s] at hl) (hω _)
  have hheap1' : MaxHeapInv n (2 ^ d) counterHeapBase est' s2.machine.nm s2.machine.rm :=
    Eq.subst (motive := fun f => MaxHeapInv n (2 ^ d) counterHeapBase f s2.machine.nm s2.machine.rm)
      hest'_eq hheap1
  clear hheap1
  rename' hheap1' => hheap1
  have hpl1 := OnlinePlacement.iterate_of_running (repairBefore545 K) counterContractCode repairSuffix545
    n m 0 T k1 η G true S ω a1 hh1
  rw [repairBefore545_len, repair_placed545] at hpl1
  have hst1 : { a1 with machine := arithmeticAt 545 a1.machine } = s1 := by
    simp [a1, s1, arithmeticAt]
  rw [hst1] at hpl1
  let t2 : InteractionState := { s2 with machine := arithmeticAt 545 s2.machine }
  have ht2_step : (onlineStep P n m 0 T η G true S ω)^[k1] s1 = t2 := hpl1
  have ht2_pc : t2.machine.pc = 643 := by change 545 + s2.machine.pc = 643; rw [pc1]
  have ht2_hh : t2.machine.halted = false := hh1
  have ht2_hd : t2.done = false := hd1
  have ht2_wk : t2.work = s.work + 1 + k1 := by
    change s2.work = s.work + 1 + k1; change s2.work = a1.work + k1 at wk1; omega
  have ht2_hist : t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]) := hist1
  have ht2_G : t2.G = s.G := G1
  have ht2_out : t2.outputs = s.outputs := out1
  have ht2_msg : t2.message = s.message := msg1
  have ht2_nr (r : ℕ) (h10n : r ≠ 10) (h21 : r ≠ 21) (h22 : r ≠ 22)
      (hr : r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) (h150 : r ≠ 150) :
      t2.machine.nr r = s.machine.nr r := by
    change s2.machine.nr r = s.machine.nr r
    rw [nr1 r h21 h22 hr]
    exact ha1_nr r h150
  have ht2_10 : t2.machine.nr 10 = u.val := by
    change s2.machine.nr 10 = u.val
    rw [nr1 10 (by decide) (by decide) (Or.inl (by decide))]
    exact (ha1_nr 10 (by decide)).trans h10
  have ht2_150 : t2.machine.nr 150 = u.val := by
    change s2.machine.nr 150 = u.val
    rw [nr1 150 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
    simp [a1, s1]
  have ht2_rr (r : ℕ) (hr : r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81)) :
      t2.machine.rr r = s.machine.rr r := rr1 r hr
  have ht2_below (addr : ℕ) (ha : addr < counterHeapBase) :
      t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr :=
    hframe1 addr (Or.inl ha)
  have ht2_degHeap : MaxHeapInv n width degreeHeapBase score t2.machine.nm t2.machine.rm := by
    intro j hj
    have hge : counterHeapBase + 2 * 2 ^ d ≤ degreeHeapBase + j := by
      dsimp [degreeHeapBase, stride, width]; omega
    have hf := hframe1 (degreeHeapBase + j) (Or.inr hge)
    change t2.machine.nm _ = s.machine.nm _ ∧ t2.machine.rm _ = s.machine.rm _ at hf
    rw [hf.1, hf.2, ← h136_s]
    exact hheap_deg j hj
  have hest'_nonneg : ∀ v : Fin n, 0 ≤ est' v := by
    intro v
    rw [← hest'_eq]
    split
    · rw [Function.update_apply]; split_ifs <;> [exact le_rfl; exact hinv_base.est_nonneg v]
    · refine add_nonneg ?_ (by split_ifs <;> positivity)
      rw [Function.update_apply]; split_ifs <;> [exact le_rfl; exact hinv_base.est_nonneg v]
  let k1a1 := k1 + 1
  have hk1a1 : k1a1 ≤ 1 + (30 * (d + 1) + 9 * d + 52) := by dsimp only [k1a1]; omega
  have hcomp1a1 : (onlineStep P n m 0 T η G true S ω)^[k1a1] s = t2 := by
    rw [Function.iterate_add_apply, Function.iterate_one, run1, ht2_step]
  have hcount : a1.history.2.2.length < s2.history.2.2.length := by
    change a1.history.2.2.length < _; rw [show s2.history = _ from hist1]; simp
  obtain ⟨i,hi,hd0,hh0,hpc0,hcnt,_⟩ := counterBlock_draw_tick n m T k1 η G S ω a1 hcount
  have hpi := OnlinePlacement.iterate_of_running (repairBefore545 K) counterContractCode repairSuffix545
    n m 0 T i η G true S ω a1 hh0
  rw [repairBefore545_len,repair_placed545,hst1] at hpi
  refine ⟨k1a1,hk1a1,?_,est', t2, hcomp1a1.symm, ht2_pc, ht2_hh, ht2_hd, ht2_wk.trans (by dsimp only [k1a1]; omega),
    ht2_hist, ht2_G, ht2_out, ht2_msg, ht2_nr, ht2_10, ht2_150, ht2_rr, ?_, rfl, hest'_nonneg, ?_, ?_⟩
  · refine ⟨i+1,by dsimp [k1a1]; omega,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_one,run1,hpi]
    exact ⟨hd0,hh0,by change 545+_ = 582; rw [hpc0],hcnt,trivial⟩
  · intro addr ha; rw [h135_s] at ha; exact ht2_below addr ha
  · rw [h135_s]; exact hheap1
  · rw [h136_s]; exact ht2_degHeap

set_option maxHeartbeats 1200000 in
private theorem repairSubroutine_part1a2_prep (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t2 : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (ht2_pc : t2.machine.pc = 643) (ht2_hh : t2.machine.halted = false) (ht2_hd : t2.done = false)
    (ht2_hist : t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]))
    (ht2_G : t2.G = s.G) (ht2_out : t2.outputs = s.outputs) (ht2_msg : t2.message = s.message)
    (ht2_nr : ∀ r, r ≠ 10 → r ≠ 21 → r ≠ 22 → (r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 150 →
      t2.machine.nr r = s.machine.nr r)
    (ht2_10 : t2.machine.nr 10 = u.val) (ht2_150 : t2.machine.nr 150 = u.val)
    (ht2_rr : ∀ r, r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81) → t2.machine.rr r = s.machine.rr r)
    (ht2_below_s : ∀ addr < s.machine.nr 135, t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr)
    (hheap1 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t2.machine.nm t2.machine.rm)
    (ht2_degHeap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t2.machine.nm t2.machine.rm) :
    let b := canonicalSampledBases n m
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let stride := 2 * width
    let table := s.machine.nr 151
    let leaf := table + n
    let dense := leaf + stride
    let links := dense + m
    let arena := links + stride
    let treeBase := vertexTreeBase (s.machine.nr 153) d u.val
    let posStart := s.machine.nr 137 + (2 * m + 2)
    let gapScratchBase := posStart + (m + 2)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let boundPrep := 6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25
    ∃ k2 ≤ boundPrep, ∃ t3 : InteractionState,
      t3 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k2] t2 ∧
      t3.machine.pc = 681 ∧ t3.machine.halted = false ∧ t3.done = false ∧
      t3.work = t2.work + k2 ∧
      t3.history = t2.history ∧
      t3.G = s.G ∧ t3.outputs = s.outputs ∧ t3.message = s.message ∧
      SampledGraphInv b G H halves w t3.machine.nm t3.machine.rm ∧
      SampledBaseRegs b t3.machine.nr ∧
      ValidActiveTree t3.machine.rm treeBase (incidentForestMask G d liveBool u.val) d 1 ∧
      t3.machine.nr 0 = 0 ∧ t3.machine.nr 10 = u.val ∧
      t3.machine.nr 40 = (incident ref.live u.val).length ∧
      t3.machine.nr 41 = gapScratchBase ∧
      t3.machine.nr 55 = treeBase ∧ t3.machine.nr 56 = d ∧
      t3.machine.nr 57 = leaf ∧ t3.machine.nr 58 = posStart ∧
      t3.machine.nr 147 = s.machine.nr 137 + (halves u.val).length ∧
      t3.machine.nr 150 = u.val ∧
      (∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
        t3.machine.nr r = s.machine.nr r) ∧
      t3.machine.rr 20 = p⁻¹ ∧ t3.machine.rr 131 = p ∧
      t3.machine.rr 140 = 8 * initialMaxDegree n G ∧
      t3.machine.rr 141 = η * initialMaxDegree n G / 2 ∧
      MaxHeapInv n width (s.machine.nr 135) est' t3.machine.nm t3.machine.rm ∧
      MaxHeapInv n width (s.machine.nr 136) score t3.machine.nm t3.machine.rm ∧
      (∀ (i : ℕ) (hi : i < (halves u.val).length),
        t3.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi) ∧
      (∀ addr, b.edgeIdBase ≤ addr → addr < s.machine.nr 135 →
        t3.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, m ≤ addr → addr < s.machine.nr 135 →
        t3.machine.rm addr = s.machine.rm addr) := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let table := s.machine.nr 151
  let leaf := table + n
  let dense := leaf + stride
  let links := dense + m
  let arena := links + stride
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let posStart := worklistBase + (2 * m + 2)
  let gapScratchBase := posStart + (m + 2)
  let treeBase := vertexTreeBase arena d u.val
  let mask := incidentForestMask G d liveBool
  let leaves := activeTreeLeaves (mask u.val) d 1
  let len := (incident ref.live u.val).length
  have hinv0 := hinv_base.inv
  have hdisj := canonicalSampledBases_disjoint n m
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hlen_ord : leaves.map (fun l => G.getD (l - width) ⟨0, 0, 0, 0⟩) = incident ref.live u.val := by
    rw [hinv_base.live_sub]
    exact incidentForestMask_leafOrder G d u.val liveBool hcap_G
  have hlen_eq : leaves.length = len := by
    simpa [List.length_map] using congrArg List.length hlen_ord
  have hlen_lt : leaves.length < 2 ^ (d + 1) := by
    have h1 : leaves.length ≤ 2 ^ d := activeTreeLeaves_length_le_pow (mask u.val) d 1
    have hp := Nat.two_pow_pos d
    rw [pow_succ']
    omega
  have h119_le : s.machine.nr 119 ≤ table := hinv_base.dir_le.2
  have h119_eq : s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 := hinv_base.dir_le.1
  have h0_s : s.machine.nr 0 = 0 := hinv_base.nr0
  have h114_s : s.machine.nr 114 = d := hinv_base.nr114
  have h117_s : s.machine.nr 117 = leaf := hinv_base.nr117
  have h120_s : s.machine.nr 120 = table := hinv_base.table_eq
  have h133_s : s.machine.nr 133 = 1 := hinv_base.nr133
  have h135_s : s.machine.nr 135 = counterHeapBase := hinv_base.nr135
  have h136_s : s.machine.nr 136 = degreeHeapBase := by
    have := hinv_base.nr136
    change s.machine.nr 136 = s.machine.nr 135 + stride at this
    rwa [h135_s] at this
  have h137_s : s.machine.nr 137 = worklistBase := by
    have := hinv_base.nr137
    change s.machine.nr 137 = s.machine.nr 136 + stride at this
    rwa [h136_s] at this
  have h138_s : s.machine.nr 138 = posStart := by
    have := hinv_base.nr138
    change s.machine.nr 138 = s.machine.nr 137 + (2 * m + 2) at this
    rwa [h137_s] at this
  have h139_s : s.machine.nr 139 = gapScratchBase := by
    have := hinv_base.nr139
    change s.machine.nr 139 = s.machine.nr 138 + (m + 2) at this
    rwa [h138_s] at this
  have h153_s : s.machine.nr 153 = arena := hinv_base.nr153
  have hdisj_b : DisjointSampledBases b := hdisj
  have hb_edgeId_edgeU : b.edgeIdBase + m ≤ b.edgeUBase := hdisj_b.hedgeU
  have hb_edgeU_edgeV : b.edgeUBase + m ≤ b.edgeVBase := hdisj_b.hedgeV
  have hb_edgeV_half : b.edgeVBase + m ≤ b.halfEdgeIdxBase := hdisj_b.hhalfIdx
  have hb_prev_edgeId : b.prevHBase + (2 * m + 1) ≤ b.edgeIdBase := hdisj_b.hedgeId
  have hb_next_prev : b.nextHBase + (2 * m + 1) ≤ b.prevHBase := hdisj_b.hprevH
  have hb_head_next : b.headHBase + n ≤ b.nextHBase := hdisj_b.hnextH
  have hb_deg_head : b.degHBase + n ≤ b.headHBase := hdisj_b.hheadH
  have hb_half_table : b.halfEdgeIdxBase + 2 * m + n + 1 ≤ table := by linarith [h119_eq, h119_le]
  have hb_edgeId_table : b.edgeIdBase ≤ table := by omega
  have htable_le_leaf : table + n = leaf := rfl
  have hleaf_le_links : leaf + stride ≤ links := by dsimp [links, dense]; omega
  have hlinks_le_ch : links + stride ≤ counterHeapBase := by dsimp [counterHeapBase, arena]; omega
  have hch_le_deg : counterHeapBase + stride = degreeHeapBase := rfl
  have hdeg_le_wl : degreeHeapBase + stride = worklistBase := rfl
  have hwl_le_pos : worklistBase + (2 * m + 2) = posStart := rfl
  have hpos_le_gap : posStart + (m + 2) = gapScratchBase := rfl
  have hstride_def : stride = 2 * width := rfl
  have htree_end_ch (v : Fin n) : vertexTreeBase arena d v.val + 2 ^ (d + 1) ≤ counterHeapBase :=
    (vertexTreeBase_end_le arena d n v.val v.isLt).trans_eq rfl
  have htab_s : ∀ j < n, s.machine.nm (table + j) = vertexTreeBase arena d j := by
    intro j hj; have := hinv_base.table_ptrs j hj
    change s.machine.nm (table + j) = vertexTreeBase (s.machine.nr 153) d j at this
    rwa [h153_s] at this
  have hfor_u : ValidActiveTree s.machine.rm treeBase (mask u.val) d 1 := by
    have ht := hinv_base.forest_inv.tree u.val u.isLt
    change ValidActiveTree s.machine.rm (vertexTreeBase (s.machine.nr 153) d u.val) (mask u.val) d 1 at ht
    rwa [h153_s] at ht
  have ha1_tab : s.machine.nm (table + u.val) = treeBase := htab_s u.val u.isLt
  have ht2_below (addr : ℕ) (ha : addr < counterHeapBase) :
      t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr :=
    ht2_below_s addr (by rw [h135_s]; exact ha)
  -- Step 3: refreshPrepCode (38 instrs at 643 -> 681)
  let a2 : ArithmeticState := { t2.machine with pc := 0 }
  let xs := halves u.val
  have hxs_half : HalfListInv s.machine.nm (b.headHBase + u.val) b.nextHBase b.prevHBase xs :=
    hinv0.half_inv u.val u.isLt
  have hsep_next_ch : ∀ x ∈ xs, b.nextHBase + x < counterHeapBase := by
    intro x hx
    have hxb : x < 2 * m + 1 := (sampledGraph_half_bound hinv0 u.isLt hx).2
    omega
  have hsep_next : ∀ x ∈ xs, b.nextHBase + x < worklistBase := by
    intro x hx
    have hch := hsep_next_ch x hx
    omega
  have hrm_len : a2.rm (treeBase + 1) = (leaves.length : ℝ) := by
    rw [(ht2_below (treeBase + 1) (by
      have hp1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
      have htu := htree_end_ch u
      dsimp only [treeBase]
      omega)).2]
    exact hfor_u.1
  have hprep := refreshPrepCode_correct a2 d b.headHBase b.nextHBase table leaf posStart
    gapScratchBase worklistBase treeBase leaves.length u xs p rfl ht2_hh
    ((ht2_nr 0 (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)).trans h0_s)
    ht2_10
    ((ht2_nr 104 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans hinv_base.bases.hheadH)
    ((ht2_nr 105 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans hinv_base.bases.hnextH)
    ((ht2_nr 114 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h114_s)
    ((ht2_nr 117 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h117_s)
    ((ht2_nr 120 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h120_s)
    ((ht2_nr 133 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h133_s)
    ((ht2_nr 137 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h137_s)
    ((ht2_nr 138 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h138_s)
    ((ht2_nr 139 (by decide) (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h139_s)
    ((ht2_rr 131 (Or.inr ⟨by decide, by decide, by decide⟩)).trans hinv_base.rr131)
    (by rw [(ht2_below _ (by
          have := u.isLt
          omega)).1]
        exact hxs_half.head_eq)
    hxs_half.nodup hxs_half.pos
    (fun x hx => by
      rw [(ht2_below _ (hsep_next_ch x hx)).1]
      exact hxs_half.next_eq x hx)
    hsep_next
    (by rw [(ht2_below _ (by have := u.isLt; omega)).1]
        exact ha1_tab)
    (by have := u.isLt; omega)
    hrm_len hlen_lt
  obtain ⟨k2, hk2, pc2, hh2, n40_2, n41_2, n55_2, n56_2, n57_2, n58_2, n147_2, r40_2,
    buf2, nmfr2, rm2, nr2, rr2⟩ := hprep
  have hpl2 := placed_online_iterate (repairBefore643 K) repairSuffix643 refreshPrepCode n m 0 T k2 η G true S ω t2 a2 ht2_hd hh2
  rw [repair_placed643, repairBefore643_len, arithmeticAt_pc_zero_eq 643 t2.machine ht2_pc] at hpl2
  let m3 := (arithmeticStep refreshPrepCode)^[k2] a2
  let t3 : InteractionState := { t2 with machine := arithmeticAt 643 m3, work := t2.work + k2 }
  have ht3_step : (onlineStep P n m 0 T η G true S ω)^[k2] t2 = t3 := hpl2
  -- Step 4: 3 steps setting rr 40 := 1 - p and jumping to 836 (= 684 + 152)
  have ht3_pc : t3.machine.pc = 681 := by change 643 + m3.pc = 681; rw [pc2]
  have hbm_eq : b.m = m := rfl
  have ht3_nr0 : t3.machine.nr 0 = 0 := by
    change m3.nr 0 = 0
    rw [nr2 0 (Or.inl (by decide))]
    exact (ht2_nr 0 (by decide) (by decide) (by decide) (Or.inl (by decide)) (by decide)).trans h0_s
  have ht3_nr10 : t3.machine.nr 10 = u.val := by
    change m3.nr 10 = u.val
    rw [nr2 10 (Or.inl (by decide))]
    exact ht2_10
  have ht3_nr40 : t3.machine.nr 40 = len := by
    change m3.nr 40 = len
    rw [n40_2]; exact hlen_eq
  have ht3_nr41 : t3.machine.nr 41 = gapScratchBase := by
    change m3.nr 41 = gapScratchBase
    exact n41_2
  have ht3_nr55 : t3.machine.nr 55 = treeBase := by
    change m3.nr 55 = treeBase
    exact n55_2
  have ht3_nr56 : t3.machine.nr 56 = d := n56_2
  have ht3_nr57 : t3.machine.nr 57 = leaf := n57_2
  have ht3_nr58 : t3.machine.nr 58 = posStart := by
    change m3.nr 58 = posStart
    exact n58_2
  have ht3_nr147 : t3.machine.nr 147 = s.machine.nr 137 + xs.length := by
    change m3.nr 147 = _; rw [n147_2, h137_s]
  have ht3_nr150 : t3.machine.nr 150 = u.val := by
    change m3.nr 150 = u.val
    rw [nr2 150 (Or.inr ⟨by decide, by decide, by decide, Or.inr (by decide), by decide, by decide, by decide, by decide⟩)]
    exact ht2_150
  have ht3_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      t3.machine.nr r = s.machine.nr r := by
    intro r hr h144 h145 h146 h147 h150
    have h1 : m3.nr r = a2.nr r :=
      nr2 r (Or.inr ⟨by omega, by omega, by omega, Or.inr (by omega), h144, h145, h146, h147⟩)
    have h2 : a2.nr r = s.machine.nr r :=
      ht2_nr r (by omega) (by omega) (by omega) (Or.inr ⟨by omega, Or.inr (by omega)⟩) h150
    exact h1.trans h2
  have ht3_bases : SampledBaseRegs b t3.machine.nr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (ht3_nr100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by first
          | exact hinv_base.bases.hSlotIdx | exact hinv_base.bases.hhSlot1
          | exact hinv_base.bases.hdegH | exact hinv_base.bases.hheadH
          | exact hinv_base.bases.hnextH | exact hinv_base.bases.hprevH
          | exact hinv_base.bases.hedgeId | exact hinv_base.bases.hedgeU
          | exact hinv_base.bases.hedgeV | exact hinv_base.bases.hhalfIdx)
  have ht3_nm_all : ∀ addr < counterHeapBase, t3.machine.nm addr = s.machine.nm addr := by
    intro addr h1
    have h1_wl : addr < worklistBase := by omega
    change m3.nm addr = _
    exact (nmfr2 addr (Or.inl h1_wl)).trans (ht2_below addr h1).1
  have ht3_nm_lo : ∀ addr, b.edgeIdBase ≤ addr → addr < counterHeapBase →
      t3.machine.nm addr = s.machine.nm addr :=
    fun addr _ h1 => ht3_nm_all addr h1
  have ht3_rm_lo : ∀ addr, m ≤ addr → addr < counterHeapBase →
      t3.machine.rm addr = s.machine.rm addr := by
    intro addr _ h1
    change m3.rm addr = _; rw [rm2]; exact (ht2_below addr h1).2
  have ht3_rm_all : ∀ addr < counterHeapBase, t3.machine.rm addr = s.machine.rm addr := by
    intro addr h1
    change m3.rm addr = _; rw [rm2]; exact (ht2_below addr h1).2
  have ht3_inv : SampledGraphInv b G H halves w t3.machine.nm t3.machine.rm := by
    apply sampledGraphInv_congr_below hdisj hinv0
    · intro addr ha
      change addr < b.halfEdgeIdxBase + (2 * b.m + 1) at ha
      rw [hbm_eq] at ha
      exact ht3_nm_all addr (by omega)
    · intro addr ha; rw [hbm_eq] at ha; exact ht3_rm_all addr (by omega)
  have ht3_valid : ValidActiveTree t3.machine.rm treeBase (mask u.val) d 1 := by
    apply ValidActiveTree.of_agree_below d 1 hfor_u
    intro x hx
    have hx' : x < 2 ^ (d + 1) := by rw [pow_succ']; change x < 2 ^ d * 2 at hx; omega
    have htu := htree_end_ch u
    have hlt_ch : treeBase + x < counterHeapBase := by dsimp only [treeBase] at htu ⊢; omega
    exact ht3_rm_all _ hlt_ch
  have ht3_rr20 : t3.machine.rr 20 = p⁻¹ := by
    change m3.rr 20 = p⁻¹
    rw [rr2 20 (by decide) (by decide) (by decide)]
    exact (ht2_rr 20 (Or.inl (by decide))).trans hinv_base.rr20
  have ht3_rr131 : t3.machine.rr 131 = p := by
    change m3.rr 131 = p
    rw [rr2 131 (by decide) (by decide) (by decide)]
    exact (ht2_rr 131 (Or.inr ⟨by decide, by decide, by decide⟩)).trans hinv_base.rr131
  have ht3_rr140 : t3.machine.rr 140 = 8 * Δ := by
    change m3.rr 140 = 8 * Δ
    rw [rr2 140 (by decide) (by decide) (by decide)]
    exact (ht2_rr 140 (Or.inr ⟨by decide, by decide, by decide⟩)).trans hinv_base.rr140
  have ht3_rr141 : t3.machine.rr 141 = η * Δ / 2 := by
    change m3.rr 141 = η * Δ / 2
    rw [rr2 141 (by decide) (by decide) (by decide)]
    exact (ht2_rr 141 (Or.inr ⟨by decide, by decide, by decide⟩)).trans hinv_base.rr141
  have hheap1_t3 : MaxHeapInv n width counterHeapBase est' t3.machine.nm t3.machine.rm := by
    intro j hj
    have hlt_wl : counterHeapBase + j < worklistBase := by
      dsimp [worklistBase, degreeHeapBase, counterHeapBase, stride, width]; omega
    change m3.rm (counterHeapBase + j) = _ ∧ m3.nm (counterHeapBase + j) = _
    rw [rm2, nmfr2 _ (Or.inl hlt_wl), ← h135_s]
    exact hheap1 j hj
  have hheap_deg_t3 : MaxHeapInv n width degreeHeapBase score t3.machine.nm t3.machine.rm := by
    intro j hj
    have hlt_wl : degreeHeapBase + j < worklistBase := by
      dsimp [degreeHeapBase, worklistBase, stride, width]; omega
    change m3.rm (degreeHeapBase + j) = _ ∧ m3.nm (degreeHeapBase + j) = _
    rw [rm2, nmfr2 _ (Or.inl hlt_wl), ← h136_s]
    exact ht2_degHeap j hj
  have hbuf_t3 : ∀ (i : ℕ) (hi : i < xs.length), t3.machine.nm (s.machine.nr 137 + i) = xs[i]'hi := by
    intro i hi; rw [h137_s]; exact buf2 i hi
  refine ⟨k2, hk2, t3, ht3_step.symm, ht3_pc, hh2, ht2_hd, rfl, rfl, ht2_G, ht2_out, ht2_msg,
    ht3_inv, ht3_bases, ?_, ht3_nr0, ht3_nr10, ht3_nr40, by rw [h137_s]; exact ht3_nr41, ?_, ht3_nr56, ht3_nr57,
    by rw [h137_s]; exact ht3_nr58, ht3_nr147, ht3_nr150, ht3_nr100, ht3_rr20, ht3_rr131, ht3_rr140, ht3_rr141,
    ?_, ?_, hbuf_t3, ?_, ?_⟩
  · rw [h153_s]; exact ht3_valid
  · rw [h153_s]; exact ht3_nr55
  · rw [h135_s]; exact hheap1_t3
  · rw [h136_s]; exact hheap_deg_t3
  · intro addr h0 h1; rw [h135_s] at h1; exact ht3_nm_lo addr h0 h1
  · intro addr h0 h1; rw [h135_s] at h1; exact ht3_rm_lo addr h0 h1

end AdaptiveRefresh.Main.RAMImplementation

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.indexedScanFront_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.refresh_gap_edges_eq_reference)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a1)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a2_prep)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.indexedScanFront_correct,
    @AdaptiveRefresh.Main.RAMImplementation.refresh_gap_edges_eq_reference,
    @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a1,
    @AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_part1a2_prep,
    @AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below⟩


