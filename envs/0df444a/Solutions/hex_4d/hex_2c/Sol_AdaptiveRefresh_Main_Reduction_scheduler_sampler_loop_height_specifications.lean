-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_loop_height_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:42:13.503723+00:00
-- url     : https://prove2.me/submissions/0ad68f66-c495-426c-a0b4-58c7492506b3

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01
import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02
import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04
import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation


private theorem AdaptiveRefresh.Main.RAMImplementation.activeLeaves_live_degree : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)

private theorem AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode_correct : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))

private theorem AdaptiveRefresh.Main.RAMImplementation.onlineDeletion_full : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode_correct : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_length : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))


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

private theorem heapUpdatePath_nodup (node : ℕ) : (heapUpdatePath node).Nodup := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath]
    split
    · simp
    · apply List.nodup_cons.mpr
      refine ⟨fun hx => ?_, ih (n/2) (by omega)⟩
      have := heapUpdatePath_le hx
      omega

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

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory


end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem vertexTreeBase_separate {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2) :
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y := by
  let stride := 2^d*2
  have monotone (i j : ℕ) (h : i < j) : i*stride+stride ≤ j*stride := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem halves_length_lt_pow {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n) :
    (halves v.val).length ≤ 2 * b.m := by
  have hnodup : (halves v.val).Nodup := (hinv.half_inv v.val v.isLt).nodup
  have hsub : (halves v.val).toFinset ⊆ ((List.range (2 * b.m)).map (· + 1)).toFinset := by
    intro h hh
    rw [List.mem_toFinset] at hh ⊢
    obtain ⟨j, _, hjG, hdir⟩ := (hinv.half_spec v.val v.isLt h).mp hh
    have hjm : j < b.m := hjG.trans_le hinv.gm
    have hpos : 1 ≤ h ∧ h ≤ 2 * b.m := by rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact List.mem_map.mpr ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard.trans (by simpa using List.toFinset_card_le ((List.range (2 * b.m)).map (· + 1)))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_head {p : ℕ} (hp : 0 < p) : p ∈ heapUpdatePath p := by
  rw [heapUpdatePath, if_neg (by omega)]
  exact List.mem_cons_self

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

private theorem degreeVertexUpdateCode_length : degreeVertexUpdateCode.length = 62 := by
  simp [degreeVertexUpdateCode, natToRealKernel, heapLeafUpdateCode_length]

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

private theorem filter_getD_sublist (G : Graph) (liveBool : ℕ → Bool) :
    (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).Sublist G := by
  have hsub : ((List.range G.length).filter liveBool).Sublist (List.range G.length) := List.filter_sublist
  have hm := hsub.map (fun j => G.getD j ⟨0, 0, 0, 0⟩)
  have hG : (List.range G.length).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) = G := by
    apply List.ext_getElem (by simp)
    intro i _ h2
    simp [List.getD_eq_getElem?_getD, h2]
  rwa [hG] at hm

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem DrawTick.extend {step s k draw pc test} (h : DrawTick step s k draw pc test)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total) :
    DrawTick step z total draw pc test := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t+before,by omega,by simpa only [Function.iterate_add_apply,he] using hs⟩

private theorem RepairDrawTrace.extend {step s k draw q ω len} (h : RepairDrawTrace step s k draw q ω len)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total) :
    RepairDrawTrace step z total draw q ω len :=
  ⟨h.counter.extend he hk,fun j rem hj => (h.gaps j rem hj).extend he hk⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem deliver_dec_some {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G') :
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id) := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i id
    split at h
    · exact ⟨id, rfl, ‹_›, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem degree_filter_id_ne_eq {n : ℕ} (L : Graph) (id : ℕ) (e : Edge) (w : Fin n)
    (he_mem : e ∈ L) (hnd : (L.map Edge.id).Nodup) (hid : e.id = id)
    (hwu : w.val ≠ e.u) (hwv : w.val ≠ e.v) :
    degree n (L.filter (fun x => decide (x.id ≠ id))) w = degree n L w := by
  unfold degree SpectralSparsify.Sampling.wDegree pairWeights
  congr 1
  funext v
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    have hnd_cons : a.id ∉ as.map Edge.id ∧ (as.map Edge.id).Nodup := List.nodup_cons.mp hnd
    by_cases hai : a.id = id
    · have hae : a = e := by
        rcases List.mem_cons.mp he_mem with rfl | hmem
        · rfl
        · exfalso
          exact hnd_cons.1 (List.mem_map.mpr ⟨e, hmem, hid.trans hai.symm⟩)
      subst hae
      rw [if_neg (by simp [hai]), List.map_cons, List.sum_cons]
      have hsub : as.filter (fun x => decide (x.id ≠ id)) = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hbad
        exact hnd_cons.1 (List.mem_map.mpr ⟨x, hx, hbad.trans hai.symm⟩)
      rw [hsub]
      simp [hwu, hwv, hwu.symm, hwv.symm]
    · have he_tail : e ∈ as := (List.mem_cons.mp he_mem).resolve_left (fun h => hai (h ▸ hid))
      rw [if_pos (by simp [hai])]
      simp only [List.map_cons, List.sum_cons]
      rw [ih he_tail hnd_cons.2]

private theorem filter_liveBool_erase (G : Graph) (liveBool : ℕ → Bool) (idx id : ℕ)
    (hnd : (G.map Edge.id).Nodup) (hidx : idx < G.length) (hid : G[idx].id = id) :
    ((List.range G.length).filter (Function.update liveBool idx false)).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) =
      (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).filter (fun e => decide (e.id ≠ id)) := by
  have hf : ∀ j ∈ List.range G.length,
      (G.getD j ⟨0, 0, 0, 0⟩).id = id ↔ j = idx := by
    intro j hj
    have hjlt := List.mem_range.mp hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
    constructor
    · intro h
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨j, by simp [hjlt]⟩ : Fin (G.map Edge.id).length) = ⟨idx, by simp [hidx]⟩ :=
        hinj (by simp [List.getElem_map, h, hid])
      exact Fin.val_eq_of_eq hfin
    · rintro rfl; exact hid
  rw [List.filter_map]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro j hj
  dsimp [Function.comp]
  simp only [hf j hj]
  by_cases hji : j = idx
  · simp [hji, Function.update]
  · simp [Function.update_of_ne hji, hji, Bool.and_comm]

private theorem sampledBatchPost_of_match (flag : Bool) {G incidentEdges : Graph} {edges ranks : List ℕ}
    (hl : edges.length = ranks.length)
    (he : edges.map (fun i => G.getD i ⟨0,0,0,0⟩) = ranks.map (fun r => incidentEdges.getD r ⟨0,0,0,0⟩)) :
    sampledBatchPost flag G incidentEdges edges ranks := by
  cases flag
  · exact hl
  · exact ⟨hl,he⟩

private theorem withDrawTrace_intro (flag : Bool) {trace post : Prop} (ht : trace) (hp : post) :
    withDrawTrace flag trace post := by cases flag <;> first | exact hp | exact ⟨ht,hp⟩

end AdaptiveRefresh.Main.RAMImplementation
end

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ {node x : ℕ} (hx : x ∈ heapUpdatePath node),
    x ≤ node) ∧
  (∀ (node : ℕ),
    (heapUpdatePath node).Nodup) ∧
  (∀ (parents : ℕ → ℕ) (base node : ℕ)
    (hlinks : ∀ x ∈ heapUpdatePath node, parents (base+x) = x/2),
    RankParentChain parents base node (heapUpdatePath node)) ∧
  (∀ {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm),
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩) ∧
  (∀ {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)),
    ValidActiveTree rm' base alive d node) ∧
  (∀ (n m : ℕ),
    DisjointSampledBases (canonicalSampledBases n m)) ∧
  (∀ {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2),
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y) ∧
  (∀ {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n),
    (halves v.val).length ≤ 2 * b.m) ∧
  (∀ {p : ℕ} (hp : 0 < p),
    p ∈ heapUpdatePath p) ∧
  (degreeVertexUpdateCode.length = 62) ∧
  (∀ (off : ℕ) (x : ArithmeticState) (hx : x.pc = off),
    arithmeticAt off { x with pc := 0 } = x) ∧
  (∀ (G : Graph) (liveBool : ℕ → Bool),
    (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).Sublist G) ∧
  (∀ (K : ℕ),
    (heapInitFront K []).length = 532) ∧
  (∀ (K : ℕ),
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail) ∧
  (∀ (arena d n u : ℕ) (hu : u < n),
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d)) ∧
  (∀ {step s k draw q ω len} (h : RepairDrawTrace step s k draw q ω len)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total),
    RepairDrawTrace step z total draw q ω len) ∧
  (∀ {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G'),
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id)) ∧
  (∀ {n : ℕ} (L : Graph) (id : ℕ) (e : Edge) (w : Fin n)
    (he_mem : e ∈ L) (hnd : (L.map Edge.id).Nodup) (hid : e.id = id)
    (hwu : w.val ≠ e.u) (hwv : w.val ≠ e.v),
    degree n (L.filter (fun x => decide (x.id ≠ id))) w = degree n L w) ∧
  (∀ (G : Graph) (liveBool : ℕ → Bool) (idx id : ℕ)
    (hnd : (G.map Edge.id).Nodup) (hidx : idx < G.length) (hid : G[idx].id = id),
    ((List.range G.length).filter (Function.update liveBool idx false)).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) =
      (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).filter (fun e => decide (e.id ≠ id))) ∧
  (∀ (flag : Bool) {G incidentEdges : Graph} {edges ranks : List ℕ}
    (hl : edges.length = ranks.length)
    (he : edges.map (fun i => G.getD i ⟨0,0,0,0⟩) = ranks.map (fun r => incidentEdges.getD r ⟨0,0,0,0⟩)),
    sampledBatchPost flag G incidentEdges edges ranks) ∧
  (∀ (flag : Bool) {trace post : Prop} (ht : trace) (hp : post),
    withDrawTrace flag trace post) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_le,
   @AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_nodup,
   @AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_chain,
   @AdaptiveRefresh.Main.RAMImplementation.sampledGraph_readOutput,
   @AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree.of_agree_below,
   @AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases_disjoint,
   @AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase_separate,
   @AdaptiveRefresh.Main.RAMImplementation.halves_length_lt_pow,
   @AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_head,
   @AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode_length,
   @AdaptiveRefresh.Main.RAMImplementation.arithmeticAt_pc_zero_eq,
   @AdaptiveRefresh.Main.RAMImplementation.filter_getD_sublist,
   @AdaptiveRefresh.Main.RAMImplementation.heapInitFront_nil_length,
   @AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram_split_tail,
   @AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase_end_le,
   @AdaptiveRefresh.Main.RAMImplementation.RepairDrawTrace.extend,
   @AdaptiveRefresh.Main.RAMImplementation.deliver_dec_some,
   @AdaptiveRefresh.Main.RAMImplementation.degree_filter_id_ne_eq,
   @AdaptiveRefresh.Main.RAMImplementation.filter_liveBool_erase,
   @AdaptiveRefresh.Main.RAMImplementation.sampledBatchPost_of_match,
   @AdaptiveRefresh.Main.RAMImplementation.withDrawTrace_intro⟩

#print axioms solution
