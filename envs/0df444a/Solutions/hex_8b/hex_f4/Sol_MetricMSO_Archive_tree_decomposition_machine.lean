-- Prove2me | solution 1 for MetricMSO.Archive.tree_decomposition_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T12:39:48.446679+00:00
-- url     : https://prove2.me/submissions/aca91601-3a5b-4642-869a-8a4c6bd0252c

import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_a6.hex_14.Def_OAILP_QF_BitStackChoice
import Definitions.hex_e9.hex_87.Def_OAILP_QF_BitStackComposition
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision
import Definitions.hex_e2.hex_14.Def_OAILP_QF_BitStackFold
import Definitions.hex_a4.hex_ab.Def_OAILP_QF_BitStackIntegers
import Definitions.hex_b6.hex_b4.Def_PlantedSubgraphLD_tw
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE
import Mathlib
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_19.hex_b5.Thm_BinaryTM2_run_dialogue_with_partial_subroutine
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs
import Theorems.hex_af.hex_92.Thm_Lax689794_Bodlaender_bounded_output_word_ram
import Theorems.hex_08.hex_df.Thm_Lax759944Proofs_GenericTimeSimulation_ramInTime_to_turingInPolynomialOverhead

section CourcelleCaseProcedure

-- CourcelleCaseProcedure
namespace MetricMSO.Archive
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

def caseCode {α δ : Type} (ea : α → List Bool) (ed : δ → List Bool) : α ⊕ δ → List Bool
  | .inl a => false :: ea a
  | .inr d => true :: ed d

/-- Branch between independently encoded input types. The bit-stack proof adapts the
Apache-2.0 implementation of BitStackProgram.Procedure.chooseBit. -/
noncomputable def caseProcedure {α δ β : Type} {ea : α → List Bool} {ed : δ → List Bool}
    {eb : β → List Bool} {f : α → β} {g : δ → β}
    (p : Procedure ea eb f) (q : Procedure ed eb g) :
    Procedure (caseCode ea ed) eb (Sum.elim f g) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    cases x with
    | inl a =>
      have hpmono:=Procedure.eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
      obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    | inr a =>
      have hqmono:=Procedure.eval_nat_mono q.shared.bound (Nat.le_succ (ed a).length)
      obtain ⟨c,hc,hd⟩:=q.shared.runs a
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::ed a)) (Sum.inr 0) (ed a)=singletonStore (Sum.inr 0) (ed a):=by
          simp [singletonStore]
        simpa only [hu,caseCode] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=ed a) (s:=singletonStore (Sum.inr 0) (true::ed a)) (by simp [singletonStore])
          (by rw [hu];exact hh)


end MetricMSO.Archive

end CourcelleCaseProcedure

section CourcelleFirstWidth

-- CourcelleFirstWidth
namespace MetricMSO.Archive.Search
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

abbrev Word := List Bool
abbrev Trial := ℕ × Word
abbrev queryCode := prodCode Nat.bits (id : Word → Word)

def saved (k : ℕ) (g : Word) : Word := true :: queryCode (k+1,g)

private def ask (x : Trial) : Word := false :: pairBits (queryCode x) (saved x.1 x.2)
private def answer (x : Trial × Word) : Word :=
  if x.2.tail.tail.isEmpty then ask x.1 else true::x.2

private noncomputable def askP : Procedure queryCode (id : Word → Word) ask := by
  let k := Procedure.first Nat.bits (id : Word → Word)
  let g := Procedure.second Nat.bits (id : Word → Word)
  let add := Procedure.binaryAdd.comp (k.pair (Procedure.constant queryCode Nat.bits 1))
  let next := add.pair g
  let keep := (Procedure.prepend queryCode [true]).comp next
  let req := (Procedure.identity queryCode).pair keep
  let tag := (Procedure.prepend _ [false]).comp req
  exact tag.result (fun _ => rfl)

private abbrev resumeCode := prodCode queryCode (id : Word → Word)
private def reply (x : Trial × Word) := true :: resumeCode x

private noncomputable def resumeP : Procedure reply (id : Word → Word) answer := by
  let st := Procedure.first queryCode (id : Word → Word)
  let y := Procedure.second queryCode (id : Word → Word)
  let short := Procedure.isEmpty.comp (Procedure.tail.comp (Procedure.tail.comp y))
  let finish : Procedure resumeCode (id : Word → Word) (fun x => true::x.2) :=
    ((Procedure.prepend (id : Word → Word) [true]).comp y).result (fun _ => rfl)
  let respond := Procedure.conditional short (askP.comp st) finish
  exact (respond.comp (Procedure.unprefix resumeCode true)).result (fun _ => rfl)

private noncomputable def initialP : Procedure (id : Word → Word) id (fun g => ask (0,g)) :=
  askP.comp ((Procedure.constant (id : Word → Word) Nat.bits 0).pair (Procedure.identity id))

private theorem controller :
    ∃ (C : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      (∀ g : Word, OutputsWithin C (false::g) (ask (0,g)) (p.eval (g.length+1)+1)) ∧
      ∀ (k : ℕ) (g y : Word), OutputsWithin C (pairBits (true::queryCode (k,g)) y)
        (answer ((k,g),y)) (p.eval (pairBits (true::queryCode (k,g)) y).length+1) := by
  let P := caseProcedure initialP resumeP
  obtain ⟨C,hC⟩ := BinaryTM2.run_bitstack_procedure P
  exact ⟨C,P.bound,fun g => hC (.inl g),fun k g y => hC (.inr ((k,g),y))⟩

private def firstField : Word → Word
  | true :: b :: w => b :: firstField w
  | _ => []

private theorem parse_field (v t : Word) : firstField (pairBits v t) = v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change b :: firstField (pairBits v t) = _
    rw [ih]

private def indexOf (w : Word) : ℕ := binaryValue (firstField w)

private theorem get_index (k : ℕ) (g : Word) : indexOf (queryCode (k,g)) = k := by
  simp [indexOf,prodCode,parse_field,binaryValue_bits]

private theorem increase {M : Turing.TM2ComputableAux Bool Bool} {x y : Word} {t u : ℕ}
    (h : OutputsWithin M x y t) (le : t ≤ u) : OutputsWithin M x y u := by
  obtain ⟨s⟩ := h
  exact ⟨⟨⟨s.steps,s.evals_in_steps⟩,s.steps_le_m.trans le⟩⟩

/-- A single machine tests trial bounds in order and returns the first response with
more than two bits. Each unsuccessful call and the final successful call are charged. -/
theorem first_success_machine (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ) (p : Polynomial ℕ),
      ∀ (g : Word) (k A N : ℕ) (responses : ℕ → Word),
        (∀ i ≤ k, OutputsWithin S (queryCode (i,g)) (responses i) N ∧ (responses i).length ≤ A) →
        (∀ i < k, (responses i).length ≤ 2) → 2 < (responses k).length →
        let Q := 2*(k+1).bits.length+1+g.length
        let L := Q+A+2
        let T := p.eval (3*L+g.length+3)+1
        OutputsWithin M g (responses k) (a*((k+2)*(T+3*Q+4*L+12)+2)*(N+Q+1)) := by
  obtain ⟨C,p,start,resume⟩ := controller
  obtain ⟨M,a,dialogue⟩ := BinaryTM2.run_dialogue_with_partial_subroutine C S
  have frame_eq : (fun x y : Word => x.flatMap (fun b => [true,b]) ++ false::y) = pairBits := by
    funext x y; simp [pairBits,quoteBits,List.append_assoc]
  rw [frame_eq] at dialogue
  refine ⟨M,a,p,?_⟩
  intro g k A N responses oracle short hit
  let Q := 2*(k+1).bits.length+1+g.length
  let L := Q+A+2
  let T := p.eval (3*L+g.length+3)+1
  let query := fun i : ℕ => queryCode (i,g)
  let st := fun i : ℕ => saved i g
  let state : ℕ → Word
    | 0 => false::g
    | i+1 => pairBits (st i) (responses i)
  let O := fun w : Word => responses (indexOf w)
  have oq (i : ℕ) : O (query i) = responses i := by simp [O,query,get_index]
  have qlen (i : ℕ) (hi : i ≤ k+1) : (query i).length ≤ Q := by
    change (pairBits i.bits g).length ≤ _
    rw [pairBits_length]
    have hh := Nat.size_le_size hi
    simp only [Q,Nat.size_eq_bits_len]; omega
  have slen (i : ℕ) (hi : i ≤ k) : (st i).length ≤ L := by
    have hh := qlen (i+1) (by omega)
    change (query (i+1)).length + 1 ≤ L
    dsimp [L]; omega
  have clen (i : ℕ) (hi : i ≤ k) : (state (i+1)).length ≤ 3*L+g.length+3 := by
    change (pairBits (st i) (responses i)).length ≤ _
    rw [pairBits_length]
    have hs := slen i hi
    have hy := (oracle i hi).2
    have ha : A ≤ L := by dsimp [L]; omega
    omega
  have htime {x : Word} (h : x.length ≤ 3*L+g.length+3) :
      p.eval x.length+1 ≤ T := Nat.add_le_add_right (Procedure.eval_nat_mono p h) 1
  have next (i : ℕ) (hi : i ≤ k) :
      OutputsWithin C (state (i+1)) (answer ((i+1,g),responses i)) T :=
    increase (resume (i+1) g _) (htime (clen i hi))
  apply dialogue O g (responses k) (k+1) T Q L N state query st rfl
  · intro i hi
    rw [oq]
    refine ⟨?_,qlen i (by omega),slen i (by omega),?_,(oracle i (by omega)).1,rfl⟩
    · cases i with
      | zero => apply increase (start g); exact htime (x:=false::g) (by simp <;> omega)
      | succ j =>
        have small : (responses j).tail.tail.isEmpty = true := by
          have := short j (by omega)
          simp [List.isEmpty_iff,List.eq_nil_iff_length_eq_zero]; omega
        simpa only [answer,small,if_true,ask,query,st] using next j (by omega)
    · have := (oracle i (by omega)).2
      dsimp [L]; omega
  · have big : (responses k).tail.tail.isEmpty = false := by
      simp [List.isEmpty_iff,List.eq_nil_iff_length_eq_zero]; omega
    simpa only [answer,big,Bool.false_eq_true,if_false] using next k le_rfl

end MetricMSO.Archive.Search

end CourcelleFirstWidth

section CourcelleTreewidthBridge

-- CourcelleTreewidthBridge
namespace RobertsonSeymour1986.GM5

open SimpleGraph

/-- The path and connected-bag versions of the running-intersection condition agree
on the same decomposition tree, with exactly the same bags. -/
theorem isTreeDecomposition_iff_connected_bags {V T : Type} [DecidableEq V]
    (G : SimpleGraph V) (tree : SimpleGraph T) (bag : T → Finset V) :
    IsTreeDecomposition G tree bag ↔ tree.IsTree ∧
      (∀ v, ∃ t, v ∈ bag t) ∧ (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      ∀ v, (tree.induce {t | v ∈ bag t}).Connected := by
  classical
  constructor
  · rintro ⟨ht,hv,he,hpath⟩
    refine ⟨ht,hv,he,?_⟩
    intro v
    obtain ⟨u,hu⟩ := hv v
    letI : Nonempty {t : T | v ∈ bag t} := ⟨⟨u,hu⟩⟩
    constructor
    intro x y
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath x.val y.val
    have inside : ∀ z ∈ p.support, z ∈ {t | v ∈ bag t} := fun z hz =>
      hpath x.val z y.val p hp hz (Finset.mem_inter.mpr ⟨x.property,y.property⟩)
    exact ⟨p.induce _ inside⟩
  · rintro ⟨ht,hv,he,hconn⟩
    refine ⟨ht,hv,he,?_⟩
    intro x z y p hp hz v hvxy
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hvxy
    let S : Set T := {t | v ∈ bag t}
    obtain ⟨q,hq⟩ := (hconn v).exists_isPath (⟨x,hx⟩ : S) (⟨y,hy⟩ : S)
    let emb := SimpleGraph.Embedding.induce (G := tree) S
    have hmap : (q.map emb.toHom).IsPath := hq.map emb.injective
    have eqpath : q.map emb.toHom = p :=
      congrArg Subtype.val (ht.isAcyclic.path_unique ⟨_,hmap⟩ ⟨p,hp⟩)
    erw [← eqpath,SimpleGraph.Walk.support_map] at hz
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hz
    exact ha ▸ a.property

/-- Width bounds transfer unchanged to a decomposition specified by connected occurrence sets. -/
theorem treewidthLE_iff_connected_bags {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    TreewidthLE G k ↔ ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (bag : T → Finset V),
      tree.IsTree ∧ (∀ v, ∃ t, v ∈ bag t) ∧
      (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      (∀ v, (tree.induce {t | v ∈ bag t}).Connected) ∧ ∀ t, (bag t).card ≤ k+1 := by
  constructor
  · rintro ⟨T,ht,tr,b,decomp,width⟩
    obtain ⟨tree,hv,he,hc⟩ := (isTreeDecomposition_iff_connected_bags G tr b).mp decomp
    exact ⟨T,ht,tr,b,tree,hv,he,hc,width⟩
  · rintro ⟨T,ht,tr,b,tree,hv,he,hc,width⟩
    exact ⟨T,ht,tr,b,(isTreeDecomposition_iff_connected_bags G tr b).mpr ⟨tree,hv,he,hc⟩,width⟩

end RobertsonSeymour1986.GM5

end CourcelleTreewidthBridge

section CourcelleLaxTreewidth

-- CourcelleLaxTreewidth
/- The imported archive definition is from Lax228581, commit
1e200ffac8b69e63b802f0aaf1dfee79561ca39a, under the Apache License 2.0. -/
namespace MetricMSO

theorem lax_hasTreewidthAtMost_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Lax228581.Treewidth.HasTreewidthAtMost G k ↔ RobertsonSeymour1986.GM5.TreewidthLE G k := by
  rw [RobertsonSeymour1986.GM5.treewidthLE_iff_connected_bags]
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D.Node,D.nodeFintype,D.tree,D.bag,D.isTree,D.vertex_mem_bag,
      fun _ _ h => D.edge_mem_bag h,D.bag_indices_connected,h⟩
  · rintro ⟨T,ht,tree,bag,htree,hv,he,hc,hw⟩
    let D : Lax228581.Treewidth.TreeDecomposition G :=
      { Node := T
        nodeFintype := ht
        tree := tree
        bag := bag
        isTree := htree
        vertex_mem_bag := hv
        edge_mem_bag := fun {_ _} h => he _ _ h
        bag_indices_connected := hc }
    exact ⟨D,hw⟩

theorem lax_treewidth_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Lax228581.Treewidth.treewidth G = PlantedSubgraphLD.tw G := by
  unfold Lax228581.Treewidth.treewidth PlantedSubgraphLD.tw
  congr 1
  ext k
  exact lax_hasTreewidthAtMost_iff G k

end MetricMSO

end CourcelleLaxTreewidth

section CourcelleArchiveGraphInput

-- CourcelleArchiveGraphInput
namespace MetricMSO
open ExponomialAssortment.FPTAS (encodeNat)

private def rowIndex {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by
  change j.val + n*i.val = i.val*n+j.val
  ac_rfl

private theorem flatten_rows {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) :
    (List.ofFn fun i : Fin m => List.ofFn (f i)).flatten =
      List.ofFn (fun k : Fin (m*n) => let ij := finProdFinEquiv.symm k; f ij.1 ij.2) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hlt : i.val*n+j.val < m*n := by rw [← rowIndex i j]; exact (finProdFinEquiv (i,j)).isLt
  have eqi : (⟨i.val*n+j.val, hlt⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (rowIndex i j).symm
  simp only [eqi,Equiv.symm_apply_apply]

open Classical in
noncomputable def graphWords {n : ℕ} (G : SimpleGraph (Fin n)) : List ℕ :=
  n :: ((List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => decide (G.Adj a b)).flatten.map Bool.toNat)

/-- The graph extracted from a public input has the exact row-major word representation
expected by the archive's uniform tree-decomposition program. -/
theorem graphWords_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    Lax689794.GraphWords.EncodesGraph (graphWords G) G := by
  classical
  let f := fun a b : Fin n => decide (G.Adj a b)
  let entry := fun k : Fin (n*n) => let ij := finProdFinEquiv.symm k; f ij.1 ij.2
  have hg : graphWords G = n :: (List.ofFn entry).map Bool.toNat := by
    change n :: List.map Bool.toNat (List.ofFn fun a : Fin n => List.ofFn (f a)).flatten = _
    rw [flatten_rows]
  constructor
  · simp [hg,Nat.add_comm]
  · simp [hg]
  · intro u v
    let k := finProdFinEquiv (u,v)
    have hk : k.val = u.val*n+v.val := rowIndex u v
    have hr : 1+u.val*n+v.val = k.val+1 := by omega
    rw [hg,hr]
    change ((List.ofFn entry).map Bool.toNat).getD k.val (Bool.toNat false) = _
    rw [List.getD_map,List.getD_eq_getElem (List.ofFn entry) false (by simpa only [List.length_ofFn] using k.isLt),List.getElem_ofFn]
    change (f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).toNat = _
    simp only [k,Equiv.symm_apply_apply]
    by_cases h : G.Adj u v <;> simp [f,h]

open Classical in
theorem encodeGraph_eq_graphWords {n : ℕ} (G : SimpleGraph (Fin n)) :
    encodeGraph G = encodeNat n ++ (graphWords G).tail.map (fun x => decide (x = 1)) := by
  simp only [encodeGraph,graphWords,List.tail_cons,List.map_map]
  have h : (fun x : ℕ => decide (x=1)) ∘ Bool.toNat = id := by funext b; cases b <;> rfl
  simp [h]

end MetricMSO

end CourcelleArchiveGraphInput

section CourcelleDecompositionTrials

-- CourcelleDecompositionTrials
namespace MetricMSO
open Lax689794.GraphWords
open Lax228581.Treewidth
open Lax808846.Ram
open PlantedSubgraphLD (tw)

/-- One word width works for every trial bound up to the number of vertices. -/
def decompositionWidth (c l : ℕ) : ℕ := c + c*l^3 + (2*l+2)*c + 1

private theorem width_guard (c k l v : ℕ) (hk : k ≤ l) (hv : v ≤ l) :
    c * 2^(c*k^3) * (l+1+v+1)^c ≤ 2^decompositionWidth c l := by
  have two (x : ℕ) : x ≤ 2^x := (Nat.lt_two_pow_self).le
  have hbase : l+1+v+1 ≤ 2^(l+1+v+1) := two _
  have hlow : c * 2^(c*k^3) ≤ 2^c * 2^(c*k^3) := Nat.mul_le_mul_right _ (two c)
  calc
    _ ≤ (2^c * 2^(c*k^3)) * (2^(l+1+v+1))^c :=
      Nat.mul_le_mul hlow (Nat.pow_le_pow_left hbase _)
    _ = 2^(c+c*k^3+(l+1+v+1)*c) := by rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h₁ := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hk 3)
      have h₂ := Nat.mul_le_mul_right c (show l+1+v+1 ≤ 2*l+2 by omega)
      unfold decompositionWidth
      omega

theorem graph_word_value {n : ℕ} (G : SimpleGraph (Fin n)) (v : ℕ) (h : v ∈ graphWords G) :
    v ≤ (graphWords G).length := by
  have len := (graphWords_spec G).length_eq
  have hn := Nat.le_mul_self n
  rcases List.mem_cons.mp h with rfl|hm
  · omega
  · obtain ⟨b,_,hb⟩ := List.mem_map.mp hm
    have one : b.toNat ≤ 1 := by cases b <;> decide
    omega

private theorem oneBag {n : ℕ} (G : SimpleGraph (Fin n)) : HasTreewidthAtMost G n := by
  classical
  let D : TreeDecomposition G := {
    Node := Unit
    tree := ⊥
    isTree := .of_subsingleton
    bag := fun _ => Finset.univ
    vertex_mem_bag := fun _ => ⟨(),Finset.mem_univ _⟩
    edge_mem_bag := fun {_ _} _ => ⟨(),Finset.mem_univ _,Finset.mem_univ _⟩
    bag_indices_connected := fun v => by
      exact @SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨(),by simp⟩⟩ inferInstance }
  exact ⟨D,by intro _; simp [D]⟩

theorem treewidth_trial_range {n : ℕ} (G : SimpleGraph (Fin n)) :
    tw G ≤ n ∧ HasTreewidthAtMost G (tw G) := by
  rw [← lax_treewidth_eq G]
  exact ⟨Nat.sInf_le (s := {k | HasTreewidthAtMost G k}) (oneBag G),
    Nat.sInf_mem (s := {k | HasTreewidthAtMost G k}) ⟨n,oneBag G⟩⟩

theorem nice_has_width {n k : ℕ} {G : SimpleGraph (Fin n)} {D : List ℕ}
    (h : NiceDecomposition G k D) : HasTreewidthAtMost G k := by
  classical
  let dec : TreeDecomposition G := {
    Node := Fin (nodeCount D)
    tree := treeGraph D
    isTree := h.isTree
    bag := fun i => bagAt n D i.val
    vertex_mem_bag := fun v => by
      obtain ⟨i,hi,hv⟩ := h.covers v
      exact ⟨⟨i,hi⟩,hv⟩
    edge_mem_bag := fun {_ _} ha => by
      obtain ⟨i,hi,hu,hv⟩ := h.edges _ _ ha
      exact ⟨⟨i,hi⟩,hu,hv⟩
    bag_indices_connected := h.connected }
  exact ⟨dec,fun i => h.width i.val i.isLt⟩

theorem graph_word_guard {n : ℕ} (G : SimpleGraph (Fin n)) (c k W : ℕ) (hk : k ≤ n)
    (width : decompositionWidth c (graphWords G).length ≤ W) :
    ∀ v ∈ graphWords G ++ [k],
      c * 2^(c*k^3) * (((graphWords G ++ [k]).length)+v+1)^c ≤ 2^W := by
  let g := graphWords G
  have enc := graphWords_spec G
  have hn : n ≤ g.length := by rw [show g.length = 1+n*n from enc.length_eq]; have := Nat.le_mul_self n; omega
  intro v hv
  apply le_trans (b := 2^decompositionWidth c g.length) ?_ (Nat.pow_le_pow_right (by decide) width)
  have hv' : v ≤ g.length := by
    rcases List.mem_append.mp hv with hv|hv
    · exact graph_word_value G v hv
    · simp only [List.mem_singleton] at hv; exact hv ▸ hk.trans hn
  simpa only [List.length_append,List.length_singleton] using width_guard c k g.length v (hk.trans hn) hv'

/-- The success flag distinguishes the exact width threshold at any admissible word width. -/
theorem program_trials (P : Program) (c : ℕ)
    (hp : ∀ (W k n : ℕ) (G : SimpleGraph (Fin n)) (g : List ℕ),
      EncodesGraph g G →
      (∀ v ∈ g ++ [k], c * 2^(c*k^3) * ((g ++ [k]).length+v+1)^c ≤ 2^W) →
      ∃ (out : List ℕ) (t : ℕ), t ≤ c * 2^(c*k^3) * (g.length+2)^c ∧
        RunsTo W P (g ++ [k]) out t ∧
        (out = [0] ∧ ¬ HasTreewidthAtMost G k ∨ ∃ D, out = 1 :: D ∧ NiceDecomposition G k D)) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k W : ℕ), k ≤ n → decompositionWidth c (graphWords G).length ≤ W →
      let g := graphWords G
      ∃ (out : List ℕ) (t : ℕ), t ≤ c * 2^(c*k^3) * (g.length+2)^c ∧
        RunsTo W P (g ++ [k]) out t ∧
        (k < tw G → out = [0]) ∧
        (tw G ≤ k → ∃ D, out = 1 :: D ∧ NiceDecomposition G k D) := by
  classical
  intro n G k W hk width
  let g := graphWords G
  have enc := graphWords_spec G
  obtain ⟨o,t,ht,run,hresult⟩ := hp _ k n G g enc (graph_word_guard G c k W hk width)
  refine ⟨o,t,ht,run,?_,?_⟩
  · intro low
    rcases hresult with ⟨r,_⟩|⟨D,_,hd⟩
    · exact r
    · have htw : tw G ≤ k := (lax_treewidth_eq G) ▸
        Nat.sInf_le (s := {k | HasTreewidthAtMost G k}) (nice_has_width hd)
      omega
  · intro high
    rcases hresult with ⟨_,no⟩|yes
    · obtain ⟨D,hh⟩ := (treewidth_trial_range G).2
      exact False.elim (no ⟨D,fun i => (hh i).trans (Nat.add_le_add_right high 1)⟩)
    · exact yes

end MetricMSO

end CourcelleDecompositionTrials

section BinPackingCompose

-- BinPackingCompose
/- The sequential TM2 compiler below is adapted from Prove2Me submission
70c7eb16-aa64-45fc-9619-d6fd621972a7 for Turing.TM2ComputableInPolyTime.comp_of_polytime,
under Apache-2.0, through IntConeFPT.runsWithin_chain (2b0f5061-8f91-4167-87d5-7e0dac78f2f3). We keep the actual-run bound rather than a global polynomial clock. -/
set_option autoImplicit true

open Turing

/-!
# Core of a general composition lemma for `Turing.TM2ComputableInPolyTime`

Given two machines `tm₁`, `tm₂` we build the stack/key/state packaging in which `tm₁` and `tm₂` can
run inside one machine:

* `Key := tm₁.K ⊕ (tm₂.K ⊕ Unit)` — the two machines' stacks plus one temporary stack (used to
  reverse the copied word, because stacks are LIFO);
* `Gam` — the corresponding (dependent) stack alphabets;
* `Lab := tm₁.Λ ⊕ (Unit ⊕ tm₂.Λ)` — the two label sets plus a copy-phase label;
* `Sta := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))` — both internal states plus a one-symbol buffer.

`tr₁`/`tr₂` push each machine's statements through this packaging, and `stepAux_tr₁`/`stepAux_tr₂`
are the exact one-step commutation lemmas: one composite step simulates one step of the machine.
-/

namespace Turing

/-- Once a deterministic step function has halted, iterating it stays at `none`. -/
theorem iterate_none {α : Type*} (f : α → Option α) : ∀ m : ℕ,
    (flip bind f)^[m] (none : Option α) = none
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_none f m

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

/-- Stack index type of the composite. -/
abbrev Key : Type := tm₁.K ⊕ (tm₂.K ⊕ Unit)

/-- Stack alphabets of the composite. -/
abbrev Gam : Key tm₁ tm₂ → Type
  | .inl a => tm₁.Γ a
  | .inr (.inl b) => tm₂.Γ b
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

/-- Label type of the composite: machine 1's labels, machine 2's labels, and one copy-phase label
(stored as `Unit`). -/
abbrev Lab : Type := tm₁.Λ ⊕ (Fin 2 ⊕ tm₂.Λ)

/-- Internal state of the composite: both machines' states plus a one-symbol buffer. -/
abbrev Sta : Type := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))

/-- The stack contents of the composite as a dependent function. -/
def pack (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) : (k : Key tm₁ tm₂) → List (Gam tm₁ tm₂ k)
  | .inl a => S₁ a
  | .inr (.inl b) => S₂ b
  | .inr (.inr _) => T

theorem pack_update_left (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inl k) x
      = pack tm₁ tm₂ (Function.update S₁ k x) S₂ T := by
  funext j
  rcases j with a | (b | u)
  · by_cases h : a = k
    · subst h; simp [pack]
    · simp only [pack, Function.update_of_ne (by simp [h] : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inl k),
        Function.update_of_ne h]
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ Sum.inl k)]
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ Sum.inl k)]

theorem pack_update_right (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (k : tm₂.K) (x : List (tm₂.Γ k)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inr (Sum.inl k)) x
      = pack tm₁ tm₂ S₁ (Function.update S₂ k x) T := by
  funext j
  rcases j with a | (b | u)
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inr (Sum.inl k))]
  · by_cases h : b = k
    · subst h; simp [pack]
    · have hne : ¬ ((Sum.inr (Sum.inl b) : Key tm₁ tm₂) = Sum.inr (Sum.inl k)) :=
        fun hh => h (by simpa using hh)
      rw [Function.update_of_ne (a := Sum.inr (Sum.inl b)) (a' := Sum.inr (Sum.inl k))
            (v := x) (f := pack tm₁ tm₂ S₁ S₂ T) hne]
      simp only [pack, Function.update_of_ne (a := b) (a' := k) (v := x) (f := S₂) h]
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ Sum.inr (Sum.inl k))]

theorem pack_update_tmp (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : List (tm₂.Γ tm₂.k₀)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inr (Sum.inr ())) x
      = pack tm₁ tm₂ S₁ S₂ x := by
  funext j
  rcases j with a | (b | u)
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inr (Sum.inr ()))]
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ Sum.inr (Sum.inr ()))]
  · simp only [pack]
    congr 1
    cases u
    rfl

/-- Label translation for machine 1: its own labels, and its halting label is turned into a jump to
the copy phase. -/
def lab₁ : Option tm₁.Λ → Option (Lab tm₁ tm₂)
  | none => some (Sum.inr (Sum.inl 0))
  | some l => some (Sum.inl l)

/-- Label translation for machine 2: its halting label stays a halting label. -/
def lab₂ : Option tm₂.Λ → Option (Lab tm₁ tm₂)
  | none => none
  | some l => some (Sum.inr (Sum.inr l))

/-- Reindex machine 1's statements into the composite. -/
def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .push k g q => .push (Sum.inl k) (fun s => g s.1) (tr₁ q)
  | .peek k g q => .peek (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .pop k g q => .pop (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .load g q => .load (fun s => (g s.1, s.2)) (tr₁ q)
  | .branch g q r => .branch (fun s => g s.1) (tr₁ q) (tr₁ r)
  | .goto g => .goto (fun s => Sum.inl (g s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl 0))

/-- Reindex machine 2's statements into the composite. -/
def tr₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .push k g q => .push (Sum.inr (Sum.inl k)) (fun s => g s.2.1) (tr₂ q)
  | .peek k g q => .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, (g s.2.1 o, s.2.2))) (tr₂ q)
  | .pop k g q => .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, (g s.2.1 o, s.2.2))) (tr₂ q)
  | .load g q => .load (fun s => (s.1, (g s.2.1, s.2.2))) (tr₂ q)
  | .branch g q r => .branch (fun s => g s.2.1) (tr₂ q) (tr₂ r)
  | .goto g => .goto (fun s => Sum.inr (Sum.inr (g s.2.1)))
  | .halt => .halt

theorem stepAux_tr₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ)
    (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (tr₁ tm₁ tm₂ q) (v₁, v₂, b) (pack tm₁ tm₂ S₁ S₂ T)
      = ⟨lab₁ tm₁ tm₂ (TM2.stepAux q v₁ S₁).l,
          ((TM2.stepAux q v₁ S₁).var, v₂, b),
          pack tm₁ tm₂ (TM2.stepAux q v₁ S₁).stk S₂ T⟩ := by
  induction q generalizing v₁ S₁ with
  | push k g q ih =>
      simp only [tr₁, TM2.stepAux, pack_update_left tm₁ tm₂]
      exact ih _ _
  | peek k g q ih =>
      simp only [tr₁, TM2.stepAux]
      exact ih _ _
  | pop k g q ih =>
      simp only [tr₁, TM2.stepAux, pack_update_left tm₁ tm₂]
      exact ih _ _
  | load g q ih =>
      simp only [tr₁, TM2.stepAux]
      exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₁
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_false]
        exact ihr _ _
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_true]
        exact ihq _ _
  | goto g => simp only [tr₁, TM2.stepAux, lab₁]
  | halt => simp only [tr₁, TM2.stepAux, lab₁]

theorem stepAux_tr₂ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ)
    (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (tr₂ tm₁ tm₂ q) (v₁, v₂, b) (pack tm₁ tm₂ S₁ S₂ T)
      = ⟨lab₂ tm₁ tm₂ (TM2.stepAux q v₂ S₂).l,
          (v₁, ((TM2.stepAux q v₂ S₂).var, b)),
          pack tm₁ tm₂ S₁ (TM2.stepAux q v₂ S₂).stk T⟩ := by
  induction q generalizing v₂ S₂ with
  | push k g q ih =>
      simp only [tr₂, TM2.stepAux, pack_update_right tm₁ tm₂]
      exact ih _ _
  | peek k g q ih =>
      simp only [tr₂, TM2.stepAux]
      exact ih _ _
  | pop k g q ih =>
      simp only [tr₂, TM2.stepAux, pack_update_right tm₁ tm₂]
      exact ih _ _
  | load g q ih =>
      simp only [tr₂, TM2.stepAux]
      exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₂
      · simp only [tr₂, TM2.stepAux, hg, Bool.cond_false]
        exact ihr _ _
      · simp only [tr₂, TM2.stepAux, hg, Bool.cond_true]
        exact ihq _ _
  | goto g => simp only [tr₂, TM2.stepAux, lab₂]
  | halt => simp only [tr₂, TM2.stepAux, lab₂]
end CompCore

end Turing


namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

/-- Program of the composite: machine 1's code, the copy phase, then machine 2's code. -/
def compCode (copy : TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :
    Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl _) => copy
  | .inr (.inr l) => tr₂ tm₁ tm₂ (tm₂.m l)

/-- The composite step function. -/
def compStep (copy : TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) →
      Option (TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :=
  TM2.step (compCode tm₁ tm₂ copy)

/-- Embed machine 1's configuration into the composite. -/
def cfg₁ (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  ⟨lab₁ tm₁ tm₂ c.l, (c.var, v₂, b), pack tm₁ tm₂ c.stk S₂ T⟩

theorem step_cfg₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) {c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ}
    (h : tm₁.step c = some c') :
    TM2.step M (cfg₁ tm₁ tm₂ c v₂ b S₂ T) = some (cfg₁ tm₁ tm₂ c' v₂ b S₂ T) := by
  obtain ⟨l, v₁, S₁⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hh : c' = TM2.stepAux (tm₁.m l) v₁ S₁ := (Option.some.inj h).symm
      subst hh
      simp only [cfg₁, lab₁, hM, TM2.step.eq_2, FinTM2.step, stepAux_tr₁]

/-- Run lifting for machine 1: any `m`-step run of `tm₁` is an `m`-step run of the composite. -/
theorem iterate_cfg₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) :
    ∀ (m : ℕ) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ),
      (flip bind tm₁.step)^[m] (some c) = some c' →
      (flip bind (TM2.step M))^[m] (some (cfg₁ tm₁ tm₂ c v₂ b S₂ T))
        = some (cfg₁ tm₁ tm₂ c' v₂ b S₂ T)
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      have h' : c = c' := Option.some.inj h
      subst h'; rfl
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      rw [show (flip bind tm₁.step) (some c) = tm₁.step c from rfl] at h
      cases hstep : tm₁.step c with
      | none => rw [hstep] at h; exact absurd h (by rw [iterate_none]; simp)
      | some d =>
          rw [hstep] at h
          rw [show (flip bind (TM2.step M)) (some (cfg₁ tm₁ tm₂ c v₂ b S₂ T))
                = TM2.step M (cfg₁ tm₁ tm₂ c v₂ b S₂ T) from rfl,
              step_cfg₁ tm₁ tm₂ M hM v₂ b S₂ T hstep]
          exact iterate_cfg₁ M hM v₂ b S₂ T m d c' h

/-- Embed machine 2's configuration into the composite. -/
def cfg₂ (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀))
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  ⟨lab₂ tm₁ tm₂ c.l, (v₁, (c.var, b)), pack tm₁ tm₂ S₁ c.stk T⟩

theorem step_cfg₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) {c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ}
    (h : tm₂.step c = some c') :
    TM2.step M (cfg₂ tm₁ tm₂ c v₁ b S₁ T) = some (cfg₂ tm₁ tm₂ c' v₁ b S₁ T) := by
  obtain ⟨l, v₂, S₂⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hh : c' = TM2.stepAux (tm₂.m l) v₂ S₂ := (Option.some.inj h).symm
      subst hh
      simp only [cfg₂, lab₂, hM, TM2.step.eq_2, FinTM2.step, stepAux_tr₂]

/-- Run lifting for machine 2. -/
theorem iterate_cfg₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) :
    ∀ (m : ℕ) (c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ),
      (flip bind tm₂.step)^[m] (some c) = some c' →
      (flip bind (TM2.step M))^[m] (some (cfg₂ tm₁ tm₂ c v₁ b S₁ T))
        = some (cfg₂ tm₁ tm₂ c' v₁ b S₁ T)
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      have h' : c = c' := Option.some.inj h
      subst h'; rfl
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      rw [show (flip bind tm₂.step) (some c) = tm₂.step c from rfl] at h
      cases hstep : tm₂.step c with
      | none => rw [hstep] at h; exact absurd h (by rw [iterate_none]; simp)
      | some d =>
          rw [hstep] at h
          rw [show (flip bind (TM2.step M)) (some (cfg₂ tm₁ tm₂ c v₁ b S₁ T))
                = TM2.step M (cfg₂ tm₁ tm₂ c v₁ b S₁ T) from rfl,
              step_cfg₂ tm₁ tm₂ M hM v₁ b S₁ T hstep]
          exact iterate_cfg₂ M hM v₁ b S₁ T m d c' h

end CompCore

end Turing


namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

/-- Copy pass 1: move `tm₁`'s output stack onto the temporary stack, through the two alphabets'
equivalences (this pass reverses the word, since stacks are LIFO). -/
def copyStmt₁ (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inl tm₁.k₁) (fun v o => (v.1, (v.2.1, o.map (fun x => ia₂.invFun (oa₁ x)))))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inr ()))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 0))))
      (.goto (fun _ => Sum.inr (Sum.inl 1))))

/-- Copy pass 2: move the temporary stack onto `tm₂`'s input stack, restoring the order. -/
def copyStmt₂ (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, (v.2.1, o)))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inl tm₂.k₀))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 1))))
      (.goto (fun _ => Sum.inr (Sum.inr tm₂.main))))

/-- The composite program: `tm₁`'s code, the two copy passes, `tm₂`'s code. -/
def compProg (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl 0) => copyStmt₁ tm₁ tm₂ oa₁ ia₂
  | .inr (.inl 1) => copyStmt₂ tm₁ tm₂ ia₂
  | .inr (.inr l) => tr₂ tm₁ tm₂ (tm₂.m l)

theorem compProg_inl (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) (l : tm₁.Λ) :
    compProg tm₁ tm₂ oa₁ ia₂ (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l) := rfl

theorem compProg_inr_inr (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (l : tm₂.Λ) :
    compProg tm₁ tm₂ oa₁ ia₂ (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l) := rfl

/-- One step of copy pass 1 on a nonempty source stack. -/
theorem step_copy₁_some (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS₁ : S₁ tm₁.k₁ = x :: xs) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 0)), (v.1, (v.2.1, some (ia₂.invFun (oa₁ x)))),
          pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ xs) S₂
            (ia₂.invFun (oa₁ x) :: T)⟩ := by
  simp only [compProg, copyStmt₁, TM2.step, TM2.stepAux, hS₁, Option.map_some,
    Option.isSome_some, Option.getD_some, cond_true, List.head?_cons, List.tail_cons,
    pack, pack_update_left, pack_update_tmp, pack_update_right]

/-- One step of copy pass 1 on an empty source stack. -/
theorem step_copy₁_nil (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (hS₁ : S₁ tm₁.k₁ = []) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ S₂ T⟩ := by
  have hupd : Function.update S₁ tm₁.k₁ ([] : List (tm₁.Γ tm₁.k₁)) = S₁ := by
    rw [← hS₁]; exact Function.update_eq_self _ _
  rw [← hupd]
  simp [compProg, copyStmt₁, TM2.step, TM2.stepAux, pack, pack_update_tmp, pack_update_right,
    pack_update_left]

/-- One step of copy pass 2 on a nonempty temporary stack. -/
theorem step_copy₂_some (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : tm₂.Γ tm₂.k₀) (xs : List (tm₂.Γ tm₂.k₀)) (hT : T = x :: xs) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, some x)),
          pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀)) xs⟩ := by
  subst hT
  simp [compProg, copyStmt₂, TM2.step, TM2.stepAux, pack, pack_update_tmp, pack_update_right,
    pack_update_left]

/-- One step of copy pass 2 on an empty temporary stack: the composite enters `tm₂`. -/
theorem step_copy₂_nil (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) (hT : T = []) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inr tm₂.main)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ S₂ T⟩ := by
  subst hT
  simp only [compProg, copyStmt₂, TM2.step, TM2.stepAux, List.head?_nil, Option.map_none,
    Option.isSome_none, Bool.false_eq_true, cond_false, pack]
  rw [show ([] : List (tm₂.Γ tm₂.k₀)).tail = [] from rfl, pack_update_tmp]

end CompCore

end Turing

open StateTransition
namespace QMCExit

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ : Type*} {σ : Type*}

open Turing.TM2.Stmt

/-! ### Utilities on `EvalsToInTime` -/

/-- Chaining `EvalsToInTime` steps when the intermediate configuration is given explicitly. -/
def EvalsToInTime.trans' {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₂ + m₁) :=
  EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂

/-- Weakening the step bound. -/
def EvalsToInTime.mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

/-- `flip bind` of the step function of a TM2 machine is the step function itself. -/
theorem flip_bind_step (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c : Turing.TM2.Cfg Γ Λ σ) :
    (flip bind (Turing.TM2.step M)) c = Turing.TM2.step M c := by
  rcases c with ⟨l, v, S⟩
  cases l <;> rfl

def EvalsToInTime.congr_cfg {α : Type*} {f : α → Option α} {a a' : α} {b b' : Option α} {m : ℕ}
    (ha : a = a') (hb : b = b') (h : EvalsToInTime f a b m) : EvalsToInTime f a' b' m := by
  subst ha; subst hb; exact h

/-! ### Bridge to `TM2OutputsInTime` -/

/-- A configuration-level run that ends in the (exact) halting configuration gives
`TM2OutputsInTime`. -/
def tm2OutputsInTime_of_cfg {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {n : ℕ} {c : tm.Cfg}
    (h : EvalsToInTime (Turing.TM2.step tm.m) (Turing.initList tm l) (some c) n)
    (hc : c = Turing.haltList tm out) : Turing.TM2OutputsInTime tm l (some out) n := by
  subst c
  unfold Turing.TM2OutputsInTime
  exact h

/-- Conversely, `TM2OutputsInTime` is a configuration-level run into `haltList`. -/
def cfg_of_tm2OutputsInTime {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {n : ℕ} (h : Turing.TM2OutputsInTime tm l (some out) n) :
    EvalsToInTime (Turing.TM2.step tm.m) (Turing.initList tm l) (some (Turing.haltList tm out)) n := by
  unfold Turing.TM2OutputsInTime at h
  exact h

/-- The stack family of the *initial* configuration, written exactly as `initList` writes it. -/
def initStacks (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
    (fun h => by rw [h]; exact l) fun _ => []

/-- A configuration with the main label, the initial state and the initial stack family *is*
`initList`. -/
theorem mk_initList {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)} {v : tm.σ}
    {S : ∀ k, List (tm.Γ k)} (hv : v = tm.initialState) (hS : S = initStacks tm l) :
    (⟨some tm.main, v, S⟩ : tm.Cfg) = Turing.initList tm l := by
  subst hv
  subst hS
  rfl

/-- A program step that is a bare `goto`: one step, everything unchanged. -/
def goto_step {M : Λ → Turing.TM2.Stmt Γ Λ σ} {A B : Λ} (h : M A = goto (fun _ => B))
    (v : σ) (S : ∀ j, List (Γ j)) :
    EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩ (some ⟨some B, v, S⟩) 1 := by
  have hstep : Turing.TM2.step M ⟨some A, v, S⟩ = some ⟨some B, v, S⟩ := by
    show some (Turing.TM2.stepAux (M A) v S) = _
    rw [h]
    rfl
  exact ⟨⟨1, by rw [Function.iterate_one, flip_bind_step M, hstep]⟩, by simp⟩

/-- The stack family of the halting configuration, written with an explicit `if` and cast. -/
def haltStacks (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁)
    (fun h => by rw [h]; exact out) fun _ => []

/-- A configuration with the halting label, the initial state and the halting stack family *is*
`haltList`. -/
theorem mk_haltList {tm : Turing.FinTM2} {out : List (tm.Γ tm.k₁)} {v : tm.σ}
    {S : ∀ k, List (tm.Γ k)} (hv : v = tm.initialState) (hS : S = haltStacks tm out) :
    (⟨none, v, S⟩ : tm.Cfg) = Turing.haltList tm out := by
  subst hv
  subst hS
  rfl

/-! ### The final halt step -/

/-- A single `load (fun _ => v₀) halt` step halts with the state reset to `v₀`. -/
@[simp] theorem haltStacks_k1 (tm : FinTM2) (out : List (tm.Γ tm.k₁)) :
    haltStacks tm out tm.k₁ = out := by simp [haltStacks]

def tm2OutputsInTime_mono {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : Option (List (tm.Γ tm.k₁))} {m m' : ℕ} (h : Turing.TM2OutputsInTime tm l out m)
    (hm : m ≤ m') : Turing.TM2OutputsInTime tm l out m' :=
  EvalsToInTime.mono h hm

end QMCExit



namespace Turing

namespace CompCore

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]
/-- **Copy pass 1, whole word** (`EvalsToInTime` form): moves `L` from `tm₁`'s output stack onto the
temporary stack through the two alphabets' equivalences (reversing it) in `|L| + 1` steps. -/
noncomputable def copy₁_trace (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    ∀ (L : List (tm₁.Γ tm₁.k₁)) (v : Sta tm₁ tm₂)
      (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
      (T : List (tm₂.Γ tm₂.k₀)), S₁ tm₁.k₁ = L →
      EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
        ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
        (some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ []) S₂
            ((L.map (fun x => ia₂.invFun (oa₁ x))).reverse ++ T)⟩) (L.length + 1)
  | [], v, S₁, S₂, T, hL => by
      have hupd : Function.update S₁ tm₁.k₁ ([] : List (tm₁.Γ tm₁.k₁)) = S₁ := by
        rw [← hL]; exact Function.update_eq_self _ _
      rw [hupd]
      have hstep := step_copy₁_nil tm₁ tm₂ oa₁ ia₂ v S₁ S₂ T hL
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      refine ⟨⟨1, ?_⟩, by simp⟩
      rw [Function.iterate_one, this]
      exact hstep
  | x :: xs, v, S₁, S₂, T, hL => by
      have hstep := step_copy₁_some tm₁ tm₂ oa₁ ia₂ v S₁ S₂ T x xs hL
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
          (some ⟨some (Sum.inr (Sum.inl 0)), (v.1, (v.2.1, some (ia₂.invFun (oa₁ x)))),
            pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T)⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (QMCExit.EvalsToInTime.trans' e1 (copy₁_trace oa₁ ia₂ xs (v.1, (v.2.1, some (ia₂.invFun (oa₁ x))))
        (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T) (by simp)))
        |> QMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.map_cons, List.reverse_cons, List.map_append, List.append_assoc,
              List.singleton_append, List.append_nil, List.nil_append, Function.update_idem])
        |> fun h => QMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

/-- **Copy pass 2, whole word** (`EvalsToInTime` form). -/
noncomputable def copy₂_trace (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    ∀ (L : List (tm₂.Γ tm₂.k₀)) (v : Sta tm₁ tm₂)
      (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k)),
      EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
        ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ L⟩
        (some ⟨some (Sum.inr (Sum.inr tm₂.main)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (L.reverse ++ S₂ tm₂.k₀)) []⟩) (L.length + 1)
  | [], v, S₁, S₂ => by
      have hstep := step_copy₂_nil tm₁ tm₂ oa₁ ia₂ v S₁ S₂ [] rfl
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ []⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have hupd : Function.update S₂ tm₂.k₀ (([] : List (tm₂.Γ tm₂.k₀)).reverse ++ S₂ tm₂.k₀)
          = S₂ := by simp
      rw [hupd]
      refine ⟨⟨1, ?_⟩, by simp⟩
      rw [Function.iterate_one, this]
      exact hstep
  | x :: xs, v, S₁, S₂ => by
      have hstep := step_copy₂_some tm₁ tm₂ oa₁ ia₂ v S₁ S₂ (x :: xs) x xs rfl
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩
          (some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, some x)),
            pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀)) xs⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (QMCExit.EvalsToInTime.trans' e1 (copy₂_trace oa₁ ia₂ xs (v.1, (v.2.1, some x)) S₁
        (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀))))
        |> QMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
              Function.update_idem, Function.update_self])
        |> fun h => QMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

end CompCore

end Turing


/-! ### Growth and size bounds (from the swarm's `Growth.lean`) -/

attribute [instance] Turing.FinTM2.kDecidableEq Turing.FinTM2.kFin Turing.FinTM2.ΛFin
  Turing.FinTM2.σFin Turing.FinTM2.Γk₀Fin

namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The number of `push` statements executed inside a single statement chain.

A single `TM2.step` runs a whole chain (`push`/`peek`/`pop`/`load`/`branch` continue within the
same step), ending at `goto` or `halt`; `pushes` therefore bounds the number of symbols that a step
can add to the stacks. -/
def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

variable [Fintype K] [DecidableEq K]

/-- Total number of symbols stored on all stacks. -/
def volume (s : (k : K) → List (Γ k)) : ℕ := ∑ k, (s k).length

theorem length_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    (fun j => (Function.update s k v j).length) =
      Function.update (fun j => (s j).length) k v.length := by
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem volume_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    volume (Function.update s k v) + (s k).length = volume s + v.length := by
  classical
  unfold volume
  rw [length_update, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hh := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (s j).length)
    (Finset.mem_univ k)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

theorem stepAux_volume (q : Stmt Γ Λ σ) (v : σ) (s : (k : K) → List (Γ k)) :
    volume (TM2.stepAux q v s).stk ≤ volume s + pushes q := by
  induction q generalizing v s with
  | push k g q ih =>
      have hv := volume_update s k (g v :: s k)
      simp only [List.length_cons] at hv
      have hq := ih v (Function.update s k (g v :: s k))
      simp only [TM2.stepAux, pushes]
      omega
  | peek k g q ih => exact ih _ _
  | pop k g q ih =>
      have hv := volume_update s k (s k).tail
      have hl := List.length_tail (l := s k)
      have hq := ih (g v (s k).head?) (Function.update s k (s k).tail)
      simp only [TM2.stepAux, pushes]
      omega
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v
      · simp only [TM2.stepAux, hg, Bool.cond_false, pushes]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right (pushes q) _) _)
      · simp only [TM2.stepAux, hg, Bool.cond_true, pushes]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ (pushes r)) _)
  | goto g => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _
  | halt => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _

end TM2

open TM2 in
/-- Number of symbols a machine can add to all of its stacks in one step, summed over its program. -/
noncomputable def FinTM2.growth (tm : FinTM2) : ℕ := ∑ l, TM2.pushes (tm.m l)

namespace FinTM2

variable (tm : FinTM2)

theorem flip_bind_none : (flip bind tm.step) (none : Option tm.Cfg) = none := rfl

theorem flip_bind_some (c : tm.Cfg) : (flip bind tm.step) (some c) = tm.step c := rfl

theorem step_volume {a b : tm.Cfg} (h : tm.step a = some b) :
    TM2.volume b.stk ≤ TM2.volume a.stk + tm.growth := by
  classical
  obtain ⟨l, v, s⟩ := a
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
      have hb : b = TM2.stepAux (tm.m l) v s := (Option.some.inj h).symm
      rw [hb, FinTM2.growth]
      refine (TM2.stepAux_volume _ _ _).trans (Nat.add_le_add_left ?_ _)
      exact Finset.single_le_sum (f := fun x => TM2.pushes (tm.m x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

theorem iterate_volume (tm : FinTM2) : ∀ (m : ℕ) (a b : tm.Cfg),
    (flip bind tm.step)^[m] (some a) = some b →
      TM2.volume b.stk ≤ TM2.volume a.stk + m * tm.growth
  | 0, a, b, h => by
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h; simp
  | m + 1, a, b, h => by
      rw [Function.iterate_succ_apply'] at h
      cases hprev : (flip bind tm.step)^[m] (some a) with
      | none => rw [hprev, tm.flip_bind_none] at h; exact absurd h (by simp)
      | some c =>
          rw [hprev, tm.flip_bind_some] at h
          have ih := iterate_volume tm m a c hprev
          have hs := tm.step_volume h
          have hmul : (m + 1) * tm.growth = m * tm.growth + tm.growth := Nat.succ_mul _ _
          rw [hmul]
          omega

theorem volume_initList (s : List (tm.Γ tm.k₀)) : TM2.volume (initList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp only [initList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem volume_haltList (s : List (tm.Γ tm.k₁)) : TM2.volume (haltList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₁]
  · simp [haltList]
  · intro k _ hk
    simp only [haltList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

end FinTM2

end Turing

namespace StateTransition

variable {α : Type*}

/-- A step bound may always be weakened. -/
def EvalsToInTime.mono {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

end StateTransition

namespace Turing

/-- **Output length bound for an arbitrary `FinTM2`.** If `tm` outputs `t` on input `s` within `n`
steps, then `t` has at most `s.length + n * growth` symbols. -/
theorem TM2OutputsInTime.output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) : t.length ≤ s.length + n * tm.growth := by
  have hvol := tm.iterate_volume h.steps (initList tm s) (haltList tm t) h.evals_in_steps
  rw [tm.volume_initList, tm.volume_haltList] at hvol
  exact hvol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Turing
namespace Turing

namespace CompCore

open Polynomial

/-- `initStacks` is "put `l` on the input stack, nothing elsewhere". -/
theorem initStacks_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    QMCExit.initStacks tm l = Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [QMCExit.initStacks]
  · simp [QMCExit.initStacks, Function.update, h]

/-- Internal initial state of the composite. -/
def compInit (tm₁ tm₂ : FinTM2) : Sta tm₁ tm₂ :=
  (tm₁.initialState, (tm₂.initialState, none))

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

/-- **The composite machine**: run `tm₁`, copy its output onto `tm₂`'s input, run `tm₂`.
(An `abbrev`, so that its stack indices reduce definitionally.) -/
noncomputable abbrev compTM (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) : FinTM2 where
  K := Key tm₁ tm₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl tm₁.k₀
  k₁ := Sum.inr (Sum.inl tm₂.k₁)
  Γ := Gam tm₁ tm₂
  Λ := Lab tm₁ tm₂
  main := Sum.inl tm₁.main
  ΛFin := inferInstance
  σ := Sta tm₁ tm₂
  initialState := compInit tm₁ tm₂
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := compProg tm₁ tm₂ oa₁ ia₂

/-- The composite's input stack family is `pack` of `tm₁`'s. -/
theorem pack_initStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (l : List (tm₁.Γ tm₁.k₀)) :
    pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []
      = QMCExit.initStacks (compTM oa₁ ia₂) l := by
  funext k
  rcases k with a | (b | u)
  · show QMCExit.initStacks tm₁ l a = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inl a)
    unfold QMCExit.initStacks
    by_cases h : a = tm₁.k₀
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inl b))))
        = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inl b))
    unfold QMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr u))))
        = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inr u))
    unfold QMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]

/-- The composite's halting stack family is `pack` of `tm₂`'s. -/
theorem pack_haltStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (u : List (tm₂.Γ tm₂.k₁)) :
    pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []
      = QMCExit.haltStacks (compTM oa₁ ia₂) u := by
  funext k
  rcases k with a | (b | uu)
  · show ([] : List (Gam tm₁ tm₂ (Sum.inl a)))
        = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inl a)
    unfold QMCExit.haltStacks
    rw [dif_neg (show (Sum.inl a : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]
  · show QMCExit.haltStacks tm₂ u b = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inl b))
    unfold QMCExit.haltStacks
    by_cases h : b = tm₂.k₁
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr uu))))
        = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inr uu))
    unfold QMCExit.haltStacks
    rw [dif_neg (show (Sum.inr (Sum.inr uu) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]

/-- The stack that copy pass 1 leaves behind is empty. -/
theorem update_haltStacks_self (t : List (tm₁.Γ tm₁.k₁)) :
    Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm₁.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]
    simp [QMCExit.haltStacks, h]

/-- **Phase 1**: machine 1's run, lifted into the composite. -/
noncomputable def phase₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {N : ℕ}
    (h : TM2OutputsInTime tm₁ l (some t) N) :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨some (Sum.inr (Sum.inl 0)), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.haltStacks tm₁ t) (fun _ => []) []⟩) N := by
  have h1 := iterate_cfg₁ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₂.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) (fun _ => []) [] h.steps
    (Turing.initList tm₁ l) (Turing.haltList tm₁ t) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

/-- **Phase 2**: machine 2's run, lifted into the composite. -/
noncomputable def phase₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    {S₁ : (k : tm₁.K) → List (tm₁.Γ k)}
    {l : List (tm₂.Γ tm₂.k₀)} {u : List (tm₂.Γ tm₂.k₁)} {M' : ℕ}
    (h : TM2OutputsInTime tm₂ l (some u) M') :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inr (Sum.inr tm₂.main)), compInit tm₁ tm₂,
        pack tm₁ tm₂ S₁ (QMCExit.initStacks tm₂ l) []⟩
      (some ⟨none, compInit tm₁ tm₂, pack tm₁ tm₂ S₁ (QMCExit.haltStacks tm₂ u) []⟩) M' := by
  have h1 := iterate_cfg₂ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₁.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) S₁ [] h.steps
    (Turing.initList tm₂ l) (Turing.haltList tm₂ u) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

/-- **The composite run**: machine 1, the two copy passes, machine 2. -/
noncomputable def comp_run (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {u : List (tm₂.Γ tm₂.k₁)}
    {N M' : ℕ} (h₁ : TM2OutputsInTime tm₁ l (some t) N)
    (h₂ : TM2OutputsInTime tm₂ (t.map (fun x => ia₂.invFun (oa₁ x))) (some u) M') :
    EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []⟩)
      (M' + ((t.length + 1) + ((t.length + 1) + N))) := by
  have hP1 := phase₁ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl) h₁
  have hC1 := copy₁_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂ t (compInit tm₁ tm₂)
    (QMCExit.haltStacks tm₁ t) (fun _ => []) [] (QMCExit.haltStacks_k1 tm₁ t)
  have hC2 := copy₂_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂
    ((t.map (fun x => ia₂.invFun (oa₁ x))).reverse) (compInit tm₁ tm₂)
    (Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ []) (fun _ => [])
  have hP2 := phase₂ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl)
    (S₁ := Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ []) h₂
  -- copy pass 1, with its endpoint written for copy pass 2
  have hC1' := hC1
  simp only [compInit, List.append_nil] at hC1'
  -- copy pass 2, with its endpoint written for machine 2
  have hC2' := hC2
  simp only [compInit, ← initStacks_eq_update, List.reverse_reverse, List.append_nil] at hC2'
  have hchain := QMCExit.EvalsToInTime.trans'
    (QMCExit.EvalsToInTime.trans' (QMCExit.EvalsToInTime.trans' hP1 hC1') hC2') hP2
  simpa only [update_haltStacks_self, List.length_reverse, List.length_map] using hchain

/-- The composite run, packaged as `TM2OutputsInTime` for `compTM`. -/
noncomputable def tm2OutputsInTime_comp (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ)
    (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {u : List (tm₂.Γ tm₂.k₁)}
    {N M' : ℕ} (h₁ : TM2OutputsInTime tm₁ l (some t) N)
    (h₂ : TM2OutputsInTime tm₂ (t.map (fun x => ia₂.invFun (oa₁ x))) (some u) M') :
    TM2OutputsInTime (compTM oa₁ ia₂) l (some u)
      (M' + ((t.length + 1) + ((t.length + 1) + N))) := by
  have hrun := comp_run (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂ h₁ h₂
  have hstart : Turing.initList (compTM oa₁ ia₂) l =
      (⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := by
    have h1 : Turing.initList (compTM oa₁ ia₂) l =
        (⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
          QMCExit.initStacks (compTM oa₁ ia₂) l⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_initStacks]
  have hend : (⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      = Turing.haltList (compTM oa₁ ia₂) u := by
    have h1 : Turing.haltList (compTM oa₁ ia₂) u =
        (⟨none, compInit tm₁ tm₂, QMCExit.haltStacks (compTM oa₁ ia₂) u⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_haltStacks]
  have h := hrun
  rw [← hstart, hend] at h
  exact QMCExit.tm2OutputsInTime_of_cfg h rfl

end CompCore
end Turing


open Turing HMBinPacking

end BinPackingCompose

section CourcelleBinaryAlphabet

-- CourcelleBinaryAlphabet
namespace MetricMSO.Archive
open Turing Lax759944.BinaryWordEncoding

/-- One separating symbol and two digit symbols, encoded with fixed binary blocks. -/
def bits : Symbol → List Bool
  | .separator => [false,false]
  | .zero => [false,true]
  | .one => [true,false]

/-- The reversed symbol order allows both alphabet adapters to stream to their output stack. -/
def wire (xs : List Symbol) : List Bool := xs.reverse.flatMap bits

abbrev Runs {α β : Type} (M : TM2ComputableAux α β) (x : List α) (y : List β) (t : ℕ) :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.symm) (some (y.map M.outputAlphabet.symm)) t)

private theorem comp {α β γ : Type} [Inhabited β] (M : TM2ComputableAux α β) (N : TM2ComputableAux β γ) :
    ∃ W : TM2ComputableAux α γ, ∀ x y z t u, Runs M x y t → Runs N y z u →
      Runs W x z (t+u+2*(y.length+1)) := by
  let W : TM2ComputableAux α γ := ⟨CompCore.compTM M.outputAlphabet N.inputAlphabet,
    M.inputAlphabet,N.outputAlphabet⟩
  refine ⟨W,?_⟩
  rintro x y z t u ⟨h₁⟩ ⟨h₂⟩
  have eqMap : (y.map M.outputAlphabet.invFun).map (fun v => N.inputAlphabet.invFun (M.outputAlphabet v)) =
      y.map N.inputAlphabet.invFun := by
    simp only [List.map_map,Function.comp_def]
    congr 1; funext v
    exact congrArg N.inputAlphabet.invFun (M.outputAlphabet.apply_symm_apply v)
  have h := CompCore.tm2OutputsInTime_comp (tm₁ := M.tm) (tm₂ := N.tm)
    M.outputAlphabet N.inputAlphabet h₁ (eqMap ▸ h₂)
  have he : u+((y.map M.outputAlphabet.invFun).length+1+
      ((y.map M.outputAlphabet.invFun).length+1+t)) = t+u+2*(y.length+1) := by simp; omega
  exact ⟨he ▸ h⟩

private def alph (α β : Type) : Bool → Type
  | false => α
  | true => β

private def tapes {α β : Type} (x : List α) (y : List β) : (i : Bool) → List (alph α β i)
  | false => x
  | true => y

private def wordTM {α β : Type} [Fintype α] [Fintype β]
    (code : TM2.Stmt (alph α β) Unit (Option α)) : TM2ComputableAux α β where
  tm := { k₀ := false, k₁ := true, Γ := alph α β, Λ := Unit, main := (), σ := Option α,
          initialState := none, m := fun _ => code, Γk₀Fin := inferInstanceAs (Fintype α) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private abbrev Decode := TM2.Stmt (alph Bool Symbol) Unit (Option Bool)
private abbrev Encode := TM2.Stmt (alph Symbol Bool) Unit (Option Symbol)

private def emit (s : Symbol) : Decode :=
  .push true (fun _ => s) (.load (fun _ => none) (.goto (fun _ => ())))
private def secondBit (f t : Symbol) : Decode :=
  .pop false (fun _ b => b) (.branch (fun x => x.getD false) (emit t) (emit f))
private def decode : Decode :=
  .pop false (fun _ b => b) (.branch Option.isSome
    (.branch (fun b => b.getD false) (secondBit .one .one) (secondBit .separator .zero)) .halt)
private def two (a b : Bool) : Encode :=
  .push true (fun _ => b) (.push true (fun _ => a) (.load (fun _ => none) (.goto (fun _ => ()))))
private def encodeStep : Encode :=
  .pop false (fun _ x => x) (.branch Option.isSome
    (.branch (fun x => decide (x = some .separator)) (two false false)
      (.branch (fun x => decide (x = some .zero)) (two false true) (two true false))) .halt)

private def cfg {α β : Type} [Fintype α] [Fintype β] (p : TM2.Stmt (alph α β) Unit (Option α))
    (m : Option Unit) (x : List α) (y : List β) : (wordTM p).tm.Cfg := ⟨m,none,tapes x y⟩
private def step {α β : Type} [Fintype α] [Fintype β] (p : TM2.Stmt (alph α β) Unit (Option α))
    (s : Option (wordTM p).tm.Cfg) := s.bind (wordTM p).tm.step

private theorem readPair (s : Symbol) (xs : List Bool) (ys : List Symbol) :
    step decode (some (cfg decode (some ()) (bits s ++ xs) ys)) =
      some (cfg decode (some ()) xs (s::ys)) := by
  change some (TM2.stepAux decode none (tapes (bits s ++ xs) ys)) = _
  cases s <;> apply congrArg some <;>
    apply congrArg (fun data => (⟨some (),none,data⟩ : (wordTM decode).tm.Cfg)) <;>
    funext i <;> cases i <;> rfl

private theorem writePair (s : Symbol) (xs : List Symbol) (ys : List Bool) :
    step encodeStep (some (cfg encodeStep (some ()) (s::xs) ys)) =
      some (cfg encodeStep (some ()) xs (bits s ++ ys)) := by
  change some (TM2.stepAux encodeStep none (tapes (s::xs) ys)) = _
  cases s <;> apply congrArg some <;>
    apply congrArg (fun data => (⟨some (),none,data⟩ : (wordTM encodeStep).tm.Cfg)) <;>
    funext i <;> cases i <;> rfl

private theorem decode_many (ss : List Symbol) (xs : List Bool) (ys : List Symbol) :
    (step decode)^[ss.length] (some (cfg decode (some ()) (ss.flatMap bits ++ xs) ys)) =
      some (cfg decode (some ()) xs (ss.reverse ++ ys)) := by
  induction ss generalizing ys with
  | nil => rfl
  | cons s ss ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,readPair,ih]
    simp

private theorem encode_many (ss : List Symbol) (xs : List Symbol) (ys : List Bool) :
    (step encodeStep)^[ss.length] (some (cfg encodeStep (some ()) (ss ++ xs) ys)) =
      some (cfg encodeStep (some ()) xs (wire ss ++ ys)) := by
  induction ss generalizing ys with
  | nil => rfl
  | cons s ss ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.cons_append,writePair,ih]
    simp [wire,List.append_assoc]

private theorem finish {α β : Type} [Fintype α] [Fintype β]
    (p : TM2.Stmt (alph α β) Unit (Option α)) (x : List α) (y : List β) (t : ℕ)
    (h : (step p)^[t] (some (cfg p (some ()) x [])) = some (cfg p (some ()) [] y))
    (endStep : step p (some (cfg p (some ()) [] y)) = some (cfg p none [] y)) :
    Runs (wordTM p) x y (t+1) := by
  have hi : initList (wordTM p).tm (x.map (wordTM p).inputAlphabet.symm) = cfg p (some ()) x [] := by
    change initList (wordTM p).tm (x.map id) = _
    have hm : (x.map id : List α) = x := List.map_id x
    exact (congrArg (fun v : List α => initList (wordTM p).tm v) hm).trans (by
      unfold initList cfg; congr 1; funext i; cases i <;> rfl)
  have ho : haltList (wordTM p).tm (y.map (wordTM p).outputAlphabet.symm) = cfg p none [] y := by
    change haltList (wordTM p).tm (y.map id) = _
    have hm : (y.map id : List β) = y := List.map_id y
    exact (congrArg (fun v : List β => haltList (wordTM p).tm v) hm).trans (by
      unfold haltList cfg; congr 1; funext i; cases i <;> rfl)
  refine ⟨⟨⟨t+1,?_⟩,le_rfl⟩⟩
  change (step p)^[t+1] (some (initList (wordTM p).tm _)) = some (haltList (wordTM p).tm _)
  rw [hi,ho,Function.iterate_succ_apply',h,endStep]

private theorem decoding (x : List Symbol) : Runs (wordTM decode) (wire x) x (x.length+1) := by
  apply finish
  · simpa [wire] using decode_many x.reverse [] []
  · change some (TM2.stepAux decode none (tapes [] x)) = _
    apply congrArg some
    apply congrArg (fun data => (⟨none,none,data⟩ : (wordTM decode).tm.Cfg))
    funext i; cases i <;> rfl

private theorem encoding (x : List Symbol) : Runs (wordTM encodeStep) x (wire x) (x.length+1) := by
  apply finish
  · simpa using encode_many x [] []
  · change some (TM2.stepAux encodeStep none (tapes [] (wire x))) = _
    apply congrArg some
    apply congrArg (fun data => (⟨none,none,data⟩ : (wordTM encodeStep).tm.Cfg))
    funext i; cases i <;> rfl

/-- Wrap any ternary archive machine in one machine with binary input and output. Both
conversions and both complete intermediate-word transfers are included in the bound. -/
theorem binary_simulator (M : TM2ComputableAux Symbol Symbol) :
    ∃ B : TM2ComputableAux Bool Bool, ∀ (x y : List Symbol) (t : ℕ), Runs M x y t →
      HMBinPacking.OutputsWithin B (wire x) (wire y) (t + 3*(x.length+y.length) + 6) := by
  obtain ⟨C,hc⟩ := comp (wordTM decode) M
  obtain ⟨B,hb⟩ := comp C (wordTM encodeStep)
  refine ⟨B,?_⟩
  intro x y t hm
  have h := hb _ _ _ _ _ (hc _ _ _ _ _ (decoding x) hm) (encoding y)
  obtain ⟨v⟩ := h
  refine ⟨⟨⟨v.steps,v.evals_in_steps⟩,v.steps_le_m.trans ?_⟩⟩
  omega

end MetricMSO.Archive

end CourcelleBinaryAlphabet

section CourcelleArchiveGraphMachine

-- CourcelleArchiveGraphMachine
namespace MetricMSO.Archive
open OAI.ExactQuantumFactoring.BitStackProgram
open Lax759944.BinaryWordEncoding
open HMBinPacking (OutputsWithin)

private abbrev Word := List Bool
private def revBlocks (z o xs : Word) : Word :=
  xs.reverse.flatMap (fun b => if b then o else z)

private noncomputable def pre (b : Word) : Procedure (id : Word → Word) id (fun s => b++s) :=
  (Procedure.prepend (id : Word → Word) b).result (fun _ => rfl)

private lemma fold_pre (z o xs acc : Word) :
    xs.foldl (bitAction (fun s => z++s) (fun s => o++s)) acc = revBlocks z o xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [List.foldl_cons,bitAction,ih,revBlocks,List.append_assoc]

private noncomputable def blocks (z o : Word) : Procedure (id : Word → Word) id (revBlocks z o) := by
  let f := Procedure.foldBitsLinear (pre z) (pre o) (z.length+o.length)
    (by intro a; simp; omega) (by intro a; simp; omega)
  let start := (Procedure.identity (id : Word → Word)).pair (Procedure.constant id id ([] : Word))
  apply (f.comp start).congrFun
  intro xs
  change xs.foldl (bitAction (fun s => z++s) (fun s => o++s)) [] = _
  simp [fold_pre]

private theorem wire_append (x y : List Symbol) : wire (x++y) = wire y ++ wire x := by
  simp [wire]

private theorem wire_nat (n : ℕ) :
    wire (Lax759944.BinaryWordEncoding.encodeNat n) =
      revBlocks [false,true] [true,false] n.bits ++ [false,false] := by
  simp only [Lax759944.BinaryWordEncoding.encodeNat,wire,List.reverse_cons,
    List.flatMap_append,List.flatMap_singleton,bits,revBlocks,← List.map_reverse,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro b _
  cases b <;> rfl

private noncomputable def natP : Procedure Nat.bits id (fun n => wire (Lax759944.BinaryWordEncoding.encodeNat n)) := by
  let d := (blocks [false,true] [true,false]).precompose Nat.bits
  let tail := Procedure.constant Nat.bits id ([false,false] : Word)
  exact (Procedure.append.comp (d.pair tail)).congrFun (fun n => (wire_nat n).symm)

private theorem wire_matrix (xs : Word) :
    wire (encode (xs.map Bool.toNat)) = revBlocks [false,false] [true,false,false,false] xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change wire (Lax759944.BinaryWordEncoding.encodeNat b.toNat ++ encode (xs.map Bool.toNat)) = _
    rw [wire_append,ih]
    have digit : wire (Lax759944.BinaryWordEncoding.encodeNat b.toNat) =
        (if b then [true,false,false,false] else [false,false]) := by cases b <;> rfl
    rw [digit]; simp [revBlocks]

private def publicGraph (p : ℕ × Word) := ExponomialAssortment.FPTAS.encodeNat p.1 ++ p.2
private abbrev packed := prodCode Nat.bits (id : Word → Word)

/-- Convert the self-delimiting vertex count and the adjacency bits, plus a trial bound,
to the archive simulator's binary transport of the entire word input. -/
theorem graph_word_query_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (n : ℕ)
      (G : SimpleGraph (Fin n)) (k : ℕ),
      OutputsWithin M (prodCode Nat.bits (id : Word → Word) (k,encodeGraph G))
        (wire (encode (graphWords G ++ [k])))
        (p.eval (prodCode Nat.bits (id : Word → Word) (k,encodeGraph G)).length + 1) := by
  classical
  obtain ⟨⟨⟨read⟩,_⟩,_⟩ := BinaryTM2.self_delimiting_arithmetic_codecs
  let number := natP.comp (Procedure.first Nat.bits (id : Word → Word))
  let matrix := (blocks [false,false] [true,false,false,false]).comp (Procedure.second Nat.bits (id : Word → Word))
  let graph := (Procedure.append.comp (matrix.pair number)).comp read
  let trial := natP.comp (Procedure.first Nat.bits publicGraph)
  let restP := graph.comp (Procedure.second Nat.bits publicGraph)
  let proc := Procedure.append.comp (trial.pair restP)
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure proc
  refine ⟨M,proc.bound,?_⟩
  intro n G k
  let xs := (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => decide (G.Adj a b)).flatten
  change OutputsWithin M (prodCode Nat.bits publicGraph (k,(n,xs))) _ _
  have result := hM (k,(n,xs))
  change OutputsWithin M _ (wire (Lax759944.BinaryWordEncoding.encodeNat k) ++
    (revBlocks [false,false] [true,false,false,false] xs ++ wire (Lax759944.BinaryWordEncoding.encodeNat n))) _ at result
  have form : graphWords G = n :: xs.map Bool.toNat := rfl
  have words : wire (encode (graphWords G ++ [k])) = wire (Lax759944.BinaryWordEncoding.encodeNat k) ++
      (revBlocks [false,false] [true,false,false,false] xs ++ wire (Lax759944.BinaryWordEncoding.encodeNat n)) := by
    have h : encode (graphWords G ++ [k]) = encode (graphWords G) ++ Lax759944.BinaryWordEncoding.encodeNat k := by simp [encode]
    rw [h,wire_append,form]
    change _ ++ wire (Lax759944.BinaryWordEncoding.encodeNat n ++ encode (xs.map Bool.toNat)) = _
    rw [wire_append,wire_matrix]
  rw [words]
  exact result

end MetricMSO.Archive

end CourcelleArchiveGraphMachine

section CourcelleTrialSize

-- CourcelleTrialSize
namespace MetricMSO.Archive
open Lax759944.BinaryWordEncoding

theorem graph_input_size {n : ℕ} (G : SimpleGraph (Fin n)) :
    n ≤ (encodeGraph G).length ∧ (graphWords G).length ≤ (encodeGraph G).length := by
  classical
  let row := (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => decide (G.Adj a b)).flatten
  have len : row.length = n*n := by
    simp only [row,List.length_flatten,← List.ofFn_comp',List.length_ofFn]
    simp
  change _ ≤ (ExponomialAssortment.FPTAS.encodeNat n ++ row).length ∧ _ ≤ _
  have hg := (graphWords_spec G).length_eq
  have henc : 1 ≤ (ExponomialAssortment.FPTAS.encodeNat n).length := by
    simp [ExponomialAssortment.FPTAS.encodeNat] <;> omega
  simp only [List.length_append,len]
  have hn := Nat.le_mul_self n
  exact ⟨by omega,by change _ ≤ (ExponomialAssortment.FPTAS.encodeNat n ++ row).length; rw [List.length_append,len]; omega⟩

private lemma bounded_word (x : List ℕ) (a : ℕ) (h : ∀ i ∈ x, i ≤ a) :
    bitSize x ≤ x.length*(a+1) := by
  induction x with
  | nil => simp [bitSize,encode]
  | cons b x ih =>
    have hb := h b (by simp)
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem b hi))
    have bs : b.bits.length ≤ a := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=b))).trans hb
    change (encodeNat b ++ encode x).length ≤ (x.length+1)*(a+1)
    rw [List.length_append]
    simp only [encodeNat,List.length_cons,List.length_map,Nat.add_mul,one_mul]
    change b.bits.length+1+bitSize x ≤ _
    omega

theorem trial_input_bits {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n) :
    bitSize (graphWords G ++ [k]) ≤ ((encodeGraph G).length+1)^2 := by
  let N := (encodeGraph G).length
  obtain ⟨hn,hg⟩ := graph_input_size G
  have bh : ∀ i ∈ graphWords G ++ [k], i ≤ N := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (graph_word_value G i hi).trans hg
    · simp only [List.mem_singleton] at hi; exact hi ▸ hk.trans hn
  apply (bounded_word _ N bh).trans
  rw [List.length_append,List.length_singleton,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hg 1)

/-- A uniform bound for the length of every trial response in the binary transport. -/
noncomputable def responsePolynomial : Polynomial ℕ :=
  let a : Polynomial ℕ := (Polynomial.X+2)^2
  2*(3*a+2)*(4+Polynomial.X+a)

theorem wire_length (xs : List Symbol) : (wire xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hw : wire (x::xs) = wire xs ++ bits x := by simp [wire]
    rw [hw,List.length_append,ih,List.length_cons]
    cases x <;> simp [bits] <;> omega

theorem response_bits {n : ℕ} (G : SimpleGraph (Fin n)) (out : List ℕ)
    (hlen : out.length ≤ 3*(n+2)^2+2) (words : ∀ v ∈ out, v ≤ 3+n+(n+2)^2) :
    (wire (encode out)).length ≤ responsePolynomial.eval (encodeGraph G).length := by
  let N := (encodeGraph G).length
  have hn := (graph_input_size G).1
  have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 2
  have bv := bounded_word out _ words
  change (wire (encode out)).length ≤ _
  rw [wire_length]
  change 2*bitSize out ≤ _
  apply (Nat.mul_le_mul_left 2 bv).trans
  simp only [responsePolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_X]
  change 2*(out.length*(3+n+(n+2)^2+1)) ≤ _
  nlinarith only [Nat.mul_le_mul hlen (show 3+n+(n+2)^2+1 ≤ 4+N+(N+2)^2 by dsimp [N]; omega),
    Nat.mul_le_mul_right (4+N+(N+2)^2) (show 3*(n+2)^2+2 ≤ 3*(N+2)^2+2 by dsimp [N]; omega)]

end MetricMSO.Archive

end CourcelleTrialSize

section CourcelleFPTBounds

-- CourcelleFPTBounds
namespace MetricMSO.Archive

/-- A bivariate time bound with a computable parameter factor and a uniform input exponent. -/
def FPTBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∃ d : ℕ, ∀ k n, cost k n ≤ f k*(n+1)^d

namespace FPTBound

theorem parameter {f : ℕ → ℕ} (hf : Computable f) : FPTBound (fun k _ => f k) :=
  ⟨f,hf,0,fun _ _ => by simp⟩

theorem constant (a : ℕ) : FPTBound (fun _ _ => a) := parameter (Computable.const a)

theorem input : FPTBound (fun _ n => n) :=
  ⟨fun _ => 1,Computable.const 1,1,fun _ _ => by simp⟩

theorem add {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n + v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_add.to_comp.comp hf hg,max d e,?_⟩
  intro k n
  change _ ≤ (f k + g k)*_
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h₁ k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.succ_pos _) (le_max_left _ _)))) ((h₂ k n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

theorem mul {u v : ℕ → ℕ → ℕ} (hu : FPTBound u) (hv : FPTBound v) :
    FPTBound (fun k n => u k n * v k n) := by
  obtain ⟨f,hf,d,h₁⟩ := hu
  obtain ⟨g,hg,e,h₂⟩ := hv
  refine ⟨_,Primrec.nat_mul.to_comp.comp hf hg,d+e,?_⟩
  intro k n
  change _ ≤ (f k * g k)*_
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul (h₁ k n) (h₂ k n)]

theorem pow {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (e : ℕ) :
    FPTBound (fun k n => (u k n)^e) := by
  induction e with
  | zero => simpa using constant 1
  | succ e ih => simpa only [pow_succ] using ih.mul hu

theorem poly {u : ℕ → ℕ → ℕ} (hu : FPTBound u) (p : Polynomial ℕ) :
    FPTBound (fun k n => p.eval (u k n)) := by
  induction p using Polynomial.recOnHorner with
  | M0 => simpa using constant 0
  | MC p a _ _ ih => simpa only [Polynomial.eval_add,Polynomial.eval_C] using ih.add (constant a)
  | MX p _ ih => simpa only [Polynomial.eval_mul,Polynomial.eval_X] using ih.mul hu

theorem bodlaender_factor (c : ℕ) : FPTBound (fun k _ => 2^(c*k^3)) := by
  apply parameter
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp (Computable.const c)
    (hp.to_comp.comp Computable.id (Computable.const 3)))

end FPTBound
end MetricMSO.Archive

end CourcelleFPTBounds

section CourcelleDecompositionSimulation

-- CourcelleDecompositionSimulation
namespace MetricMSO.Archive
open Lax808846.Ram Lax689794.GraphWords
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open HMBinPacking (OutputsWithin)
open OAI.ExactQuantumFactoring.BitStackProgram

private theorem word_count (x : List ℕ) : x.length ≤ bitSize x := by
  induction x with
  | nil => simp [bitSize,encode]
  | cons a x ih =>
    change x.length+1 ≤ (encodeNat a ++ encode x).length
    rw [List.length_append]
    simp only [encodeNat,List.length_cons,List.length_map]
    change x.length+1 ≤ a.bits.length+1+bitSize x
    omega

private noncomputable def widthPolynomial (c : ℕ) : Polynomial ℕ :=
  Polynomial.C c + Polynomial.C c*Polynomial.X^3 + (2*Polynomial.X+2)*Polynomial.C c +
    5+Polynomial.X+(Polynomial.X+2)^2

private lemma width_eval (c b : ℕ) : (widthPolynomial c).eval b =
    c+c*b^3+(2*b+2)*c+5+b+(b+2)^2 := by simp [widthPolynomial]

private theorem bits_fit {c n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n) (answer : List ℕ → List ℕ)
    (words : ∀ v ∈ answer (graphWords G ++ [k]), v ≤ 3+n+(n+2)^2) :
    let x := graphWords G ++ [k]
    decompositionWidth c (graphWords G).length ≤ (widthPolynomial c).eval (bitSize x) ∧
      FitsInWords ((widthPolynomial c).eval (bitSize x)) ((x.length::x) ++ answer x) := by
  let g := graphWords G
  let x := g ++ [k]
  let b := bitSize x
  change decompositionWidth c g.length ≤ (widthPolynomial c).eval b ∧
      FitsInWords ((widthPolynomial c).eval b) ((x.length::x) ++ answer x)
  have llen : x.length = g.length+1 := by simp [x]
  have lx : x.length ≤ b := word_count x
  have ln : g.length = 1+n*n := (graphWords_spec G).length_eq
  have hn : n ≤ b := by have := Nat.le_mul_self n; omega
  have hl : g.length ≤ b := by omega
  have hk3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl 3)
  have htw := Nat.mul_le_mul_right c (show 2*g.length+2 ≤ 2*b+2 by omega)
  have hn2 := Nat.pow_le_pow_left (show n+2 ≤ b+2 by omega) 2
  rw [width_eval]
  constructor
  · unfold decompositionWidth; omega
  · intro v hv
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := _))
    rcases List.mem_append.mp hv with hi|ho
    · rcases List.mem_cons.mp hi with rfl|hp
      · omega
      · rcases List.mem_append.mp hp with h|h
        · have := graph_word_value G v h; change v ≤ g.length at this; omega
        · simp only [List.mem_singleton] at h; omega
    · have h := words v ho
      omega

/-- Binary simulation of a trial, including the input header and both alphabet conversions.
The output is the canonical decomposition produced by the verified graph algorithm. -/
theorem binary_decomposition_of_simulator
    (simulate : type_of% @Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ) (p : Polynomial ℕ) (answer : List ℕ → List ℕ),
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
        let out := answer (graphWords G ++ [k])
        out.length ≤ 3*(n+2)^2+2 ∧ (∀ v ∈ out, v ≤ 3+n+(n+2)^2)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), k ≤ n →
        let g := graphWords G
        let x := g ++ [k]
        let out := answer x
        OutputsWithin M (wire (encode x)) (wire (encode out))
          (p.eval (bitSize x + (c*2^(c*k^3)*(g.length+2)^c+2)) +
            3*(bitSize x+bitSize out)+6) ∧
        (out = [0] ∧ ¬ Lax228581.Treewidth.HasTreewidthAtMost G k ∨
          ∃ D, out = 1::D ∧ NiceDecomposition G k D) := by
  obtain ⟨P,c,answer,spec⟩ := Lax689794.Bodlaender.bounded_output_word_ram
  obtain ⟨H,width,p,hwidth,hrun⟩ := simulate P (widthPolynomial c)
  obtain ⟨M,hm⟩ := binary_simulator H
  refine ⟨M,c,p,answer,?_,?_⟩
  · intro n G k
    have facts := spec n G (graphWords G) k (graphWords_spec G)
    exact ⟨facts.1,facts.2.1⟩
  intro n G k hk
  let g := graphWords G
  let x := g ++ [k]
  have enc := graphWords_spec G
  have facts := spec n G g k enc
  obtain ⟨width_ok,fit⟩ := bits_fit (c:=c) G k hk answer facts.2.1
  have guard := graph_word_guard G c k (width.eval (bitSize x)) hk (width_ok.trans (hwidth _))
  obtain ⟨t,ht,run,correct⟩ := facts.2.2 (width.eval (bitSize x)) guard
  refine ⟨?_,correct⟩
  have hs := hrun x _ t fit run
  obtain ⟨vm⟩ := hm _ _ _ hs
  refine ⟨⟨⟨vm.steps,vm.evals_in_steps⟩,vm.steps_le_m.trans ?_⟩⟩
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Procedure.eval_nat_mono
  change bitSize x+t ≤ bitSize x+(c*2^(c*k^3)*(g.length+2)^c+2)
  omega

end MetricMSO.Archive

end CourcelleDecompositionSimulation

section CourcelleOptimalDecomposition

-- CourcelleOptimalDecomposition
namespace MetricMSO.Archive
open PlantedSubgraphLD (tw)
open Lax689794.GraphWords Lax759944.BinaryWordEncoding
open OAI.ExactQuantumFactoring.BitStackProgram
open HMBinPacking (OutputsWithin)

private def queryBound (n : ℕ) := 2*(n+1)+1+n

private noncomputable def trialTime (r s : Polynomial ℕ) (c k n : ℕ) :=
  let B := (n+1)^2
  let A := responsePolynomial.eval n
  r.eval (queryBound n)+1 + (s.eval (B+(c*2^(c*k^3)*(n+2)^c+2)) +3*(B+A)+6) +
    2*(2*B+1)

private noncomputable def totalTime (r s p : Polynomial ℕ) (c a k n : ℕ) :=
  let Q := queryBound n
  let L := Q+responsePolynomial.eval n+2
  let T := p.eval (3*L+n+3)+1
  a*((n+2)*(T+3*Q+4*L+12)+2)*(trialTime r s c k n+Q+1)

private theorem totalTime_fpt (r s p : Polynomial ℕ) (c a : ℕ) :
    FPTBound (totalTime r s p c a) := by
  change FPTBound (fun k n => totalTime r s p c a k n)
  unfold totalTime trialTime queryBound
  dsimp only
  repeat' first
    | exact FPTBound.input
    | apply FPTBound.bodlaender_factor
    | apply FPTBound.constant
    | apply FPTBound.poly
    | apply FPTBound.pow
    | apply FPTBound.mul
    | apply FPTBound.add

private lemma bits_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

private theorem trial_spec {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (out : List ℕ)
    (h : out = [0] ∧ ¬ Lax228581.Treewidth.HasTreewidthAtMost G i ∨
      ∃ D, out = 1::D ∧ NiceDecomposition G i D) :
    (i < tw G → out = [0]) ∧
      (i = tw G → ∃ D, out = 1::D ∧ NiceDecomposition G (tw G) D) := by
  constructor
  · intro hi
    rcases h with ⟨r,_⟩|⟨D,_,hw⟩
    · exact r
    · have low : tw G ≤ i := (lax_treewidth_eq G) ▸
        Nat.sInf_le (s := {k | Lax228581.Treewidth.HasTreewidthAtMost G k}) (nice_has_width hw)
      omega
  · rintro rfl
    rcases h with ⟨_,no⟩|yes
    · exact (no (treewidth_trial_range G).2).elim
    · exact yes

private theorem success_length (D : List ℕ) : 2 < (wire (encode (1::D))).length := by
  rw [wire_length]
  change 2 < 2*((encodeNat 1)++encode D).length
  rw [List.length_append]
  have one : (encodeNat 1).length = 2 := rfl
  omega

/-- Read the public adjacency representation alone, try bounds from zero, and return a
certified width-optimal nice decomposition. Both data movement and every failed trial
contribute to the binary machine's parameterized step bound. -/
theorem optimal_decomposition_of_simulator
    (simulate : type_of% @Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ), Computable f ∧ ∃ d : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ D, NiceDecomposition G (tw G) D ∧
        OutputsWithin M (encodeGraph G) (wire (encode (1::D)))
          (f (tw G)*((encodeGraph G).length+1)^d) := by
  obtain ⟨I,r,read⟩ := graph_word_query_machine
  obtain ⟨S,c,s,answer,sizes,trial⟩ := binary_decomposition_of_simulator simulate
  obtain ⟨O,combine⟩ := BinaryTM2.compose_outputs_within I S
  obtain ⟨M,a,p,search⟩ := Search.first_success_machine O
  obtain ⟨f,hf,d,bound⟩ := totalTime_fpt r s p c a
  refine ⟨M,f,hf,d,?_⟩
  intro n G
  let raw := encodeGraph G
  let N := raw.length
  let k := tw G
  let x := fun i => graphWords G ++ [i]
  let out := fun i => answer (x i)
  let resp := fun i => wire (encode (out i))
  have hkn : k ≤ n := (treewidth_trial_range G).1
  obtain ⟨hn,hg⟩ := graph_input_size G
  change n ≤ N at hn
  change (graphWords G).length ≤ N at hg
  have asklen (i : ℕ) (hin : i ≤ N+1) : (Search.queryCode (i,raw)).length ≤ queryBound N := by
    change (pairBits i.bits raw).length ≤ _
    rw [pairBits_length]
    have h := bits_le i
    dsimp [queryBound,N]; omega
  have joined (i : ℕ) (hi : i ≤ k) :
      OutputsWithin O (Search.queryCode (i,raw)) (resp i) (trialTime r s c k N) ∧
      (resp i).length ≤ responsePolynomial.eval N := by
    have hin : i ≤ n := hi.trans hkn
    have hx := trial_input_bits G i hin
    change bitSize (x i) ≤ (N+1)^2 at hx
    have hy := response_bits G (out i) (sizes n G i).1 (sizes n G i).2
    change (resp i).length ≤ responsePolynomial.eval N at hy
    have ho : bitSize (out i) ≤ responsePolynomial.eval N := by
      have hw := wire_length (encode (out i))
      change (resp i).length = 2*bitSize (out i) at hw
      omega
    have e := Nat.pow_le_pow_right (show 0<2 by decide)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hi 3))
    obtain ⟨vm⟩ := combine _ _ _ _ _ (read n G i) (trial n G i hin).1
    refine ⟨⟨⟨⟨vm.steps,vm.evals_in_steps⟩,vm.steps_le_m.trans ?_⟩⟩,hy⟩
    change r.eval (Search.queryCode (i,raw)).length+1 +
      (s.eval (bitSize (x i)+(c*2^(c*i^3)*((graphWords G).length+2)^c+2))+
        3*(bitSize (x i)+bitSize (out i))+6)+2*((wire (encode (x i))).length+1) ≤ _
    rw [wire_length]
    change _+2*(2*bitSize (x i)+1) ≤ _
    unfold trialTime
    have hs := Procedure.eval_nat_mono s (Nat.add_le_add hx (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left c e) (Nat.pow_le_pow_left
        (Nat.add_le_add_right hg 2) c)) 2))
    have hr := Procedure.eval_nat_mono r (asklen i (by omega))
    dsimp only at hs hr ⊢
    omega
  have hspec (i : ℕ) (hi : i ≤ k) := trial_spec G i (out i) (trial n G i (hi.trans hkn)).2
  obtain ⟨D,hD,hvalid⟩ := (hspec k le_rfl).2 rfl
  have short (i : ℕ) (hi : i < k) : (resp i).length ≤ 2 := by
    have h := (hspec i hi.le).1 hi
    change (wire (encode (out i))).length ≤ 2
    rw [h]; decide
  have hit : 2 < (resp k).length := by
    change 2 < (wire (encode (out k))).length
    rw [hD]; exact success_length D
  obtain ⟨run⟩ := search raw k (responsePolynomial.eval N) (trialTime r s c k N) resp joined short hit
  have word : resp k = wire (encode (1::D)) := by dsimp [resp]; rw [hD]
  refine ⟨D,hvalid,?_⟩
  rw [← word]
  refine ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans (le_trans ?_ (bound k N))⟩⟩
  let Q := 2*(k+1).bits.length+1+raw.length
  have hq : Q ≤ queryBound N := by
    have h := bits_le (k+1)
    change 2*(k+1).bits.length+1+N ≤ 2*(N+1)+1+N
    omega
  let A := responsePolynomial.eval N
  let L := Q+A+2
  let U := queryBound N+A+2
  have hl : L ≤ U := by dsimp [L,U]; omega
  have hp := Procedure.eval_nat_mono p (show 3*L+N+3 ≤ 3*U+N+3 by omega)
  dsimp only at hp
  change a*((k+2)*(p.eval (3*L+N+3)+1+3*Q+4*L+12)+2)*(trialTime r s c k N+Q+1) ≤
    a*((N+2)*(p.eval (3*U+N+3)+1+3*queryBound N+4*U+12)+2)*
      (trialTime r s c k N+queryBound N+1)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.add_le_add_right
    (Nat.mul_le_mul (by omega) (by omega)) 2)) (by omega)

end MetricMSO.Archive

end CourcelleOptimalDecomposition

section CourcelleGraphInput

-- CourcelleGraphInput
namespace MetricMSO

open ExponomialAssortment.FPTAS (encodeNat)
open HMBinPacking (OutputsWithin)
open OAI.ExactQuantumFactoring.BitStackProgram

private abbrev Word := List Bool
private abbrev St := ℕ × Word
private def stateCode : St → Word := prodCode Nat.bits (id : Word → Word)
private def plain (x : St) := encodeNat x.1 ++ x.2

private def takeStep (b : Bool) (s : St) : St :=
  if s.1 = 0 then s else (s.1-1,b::s.2)

private noncomputable def takeStepP (b : Bool) : Procedure stateCode stateCode (takeStep b) := by
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let pred := Procedure.binarySub.comp (fst.pair (Procedure.constant stateCode Nat.bits 1))
  let add := Procedure.cons.comp ((Procedure.constant stateCode Procedure.boolCode b).pair snd)
  let action := pred.pair add
  let both := (Procedure.binaryZero.comp fst).pair (Procedure.identity stateCode)
  exact ((action.choose (Procedure.identity stateCode)).comp both).congrFun (fun s => by
    simp [Function.comp_def, takeStep])

private theorem step_growth (b : Bool) (s : St) :
    (stateCode (takeStep b s)).length ≤ (stateCode s).length+1 := by
  rcases s with ⟨k,x⟩
  by_cases h : k=0
  · simp [takeStep,h]
  · have hn := Nat.size_le_size (Nat.sub_le k 1)
    simp only [takeStep,h,if_false,stateCode,prodCode,pairBits_length,id_eq,List.length_cons,
      Nat.size_eq_bits_len]
    omega

private theorem takeFold (xs : Word) (k : ℕ) (acc : Word) :
    xs.foldl (bitAction (takeStep false) (takeStep true)) (k,acc) =
      (k-xs.length,(xs.take k).reverse ++ acc) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons b xs ih =>
    cases k with
    | zero => cases b <;> simpa [bitAction,takeStep] using ih 0 acc
    | succ k =>
      cases b <;> simp [bitAction,takeStep,ih,List.reverse_cons,List.append_assoc]

private noncomputable def takeP : Procedure stateCode (id : Word → Word) (fun p => p.2.take p.1) := by
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let init := snd.pair (fst.pair (Procedure.constant stateCode (id : Word → Word) []))
  let fold := Procedure.foldBitsLinear (takeStepP false) (takeStepP true) 1
    (step_growth false) (step_growth true)
  exact (Procedure.reverse.comp (snd.comp (fold.comp init))).congrFun (fun x => by
    simp [Function.comp_def,takeFold])

private theorem graphPrefix :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (tag n : ℕ) (xs : Word),
      OutputsWithin M (encodeNat tag ++ (encodeNat n ++ xs)) (encodeNat n ++ xs.take (n*n))
        (p.eval (encodeNat tag ++ (encodeNat n ++ xs)).length + 1) := by
  obtain ⟨⟨⟨read⟩,⟨write⟩⟩,_⟩ := BinaryTM2.self_delimiting_arithmetic_codecs
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let square := Procedure.binaryMul.comp (fst.pair fst)
  let cut := takeP.comp (square.pair snd)
  let matrix := write.comp ((fst.pair cut).comp read)
  let strip := (snd.comp read).precompose (fun x : ℕ × St => (x.1, plain x.2))
  let decoded : Procedure (fun x : ℕ × St => encodeNat x.1 ++ plain x.2) plain Prod.snd :=
    strip.result (fun _ => rfl)
  let proc := matrix.comp decoded
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure proc
  exact ⟨M,proc.bound,fun tag n xs => hM (tag,n,xs)⟩

/-- One machine extracts the exact published adjacency matrix prefix from all six task inputs.
Its polynomial charges for decoding binary dimensions, scanning the suffix and emitting the graph. -/
theorem extract_graph_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (task : Task) (I : Instance)
      (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      OutputsWithin M (encodeInput task I φ rV rE w) (encodeGraph I.G)
        (p.eval (encodeInput task I φ rV rE w).length + 1) := by
  classical
  obtain ⟨M,p,hp⟩ := graphPrefix
  refine ⟨M,p,?_⟩
  intro task I φ rV rE w
  let bits := (List.ofFn fun a : Fin I.n => List.ofFn fun b : Fin I.n => decide (I.G.Adj a b)).flatten
  have len : bits.length = I.n*I.n := by
    simp only [bits,List.length_flatten,← List.ofFn_comp',List.length_ofFn]
    simp
  have hi : ∃ tail, encodeInput task I φ rV rE w =
      encodeNat task.index ++ (encodeNat I.n ++ (bits ++ tail)) := by
    simp [encodeInput,encodeInstance,encodeGraph,bits,List.append_assoc]
  obtain ⟨tail,he⟩ := hi
  have hg : encodeGraph I.G = encodeNat I.n ++ bits := rfl
  rw [he,hg]
  have h := hp task.index I.n (bits ++ tail)
  rwa [← len,List.take_left] at h

end MetricMSO

end CourcelleGraphInput

section CourcellePublicDecomposition

-- CourcellePublicDecomposition
namespace MetricMSO.Archive
open HMBinPacking (OutputsWithin)
open PlantedSubgraphLD (tw)
open Lax689794.GraphWords Lax759944.BinaryWordEncoding

/-- One graph preprocessor for all six public tasks. Its input consists solely of the
original binary instance, with no width, decomposition or extra work tape contents. -/
theorem decompose_public_input_of_simulator
    (simulate : type_of% @Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ), Computable f ∧ ∃ d : ℕ,
      ∀ (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      ∃ D, NiceDecomposition I.G (tw I.G) D ∧
        OutputsWithin M (encodeInput task I φ rV rE w) (wire (encode (1::D)))
          (f (tw I.G)*((encodeInput task I φ rV rE w).length+1)^d) := by
  obtain ⟨R,p,read⟩ := extract_graph_machine
  obtain ⟨S,f,hf,d,hs⟩ := optimal_decomposition_of_simulator simulate
  obtain ⟨M,compose⟩ := BinaryTM2.compose_outputs_within R S
  have ub : FPTBound (fun k n => p.eval n+1 + f k*(n+1)^d + 2*(n+1)) :=
    (((FPTBound.input.poly p).add (FPTBound.constant 1)).add ((FPTBound.parameter hf).mul
      ((FPTBound.input.add (FPTBound.constant 1)).pow d))).add
        ((FPTBound.constant 2).mul (FPTBound.input.add (FPTBound.constant 1)))
  obtain ⟨g,hg,e,ht⟩ := ub
  refine ⟨M,g,hg,e,?_⟩
  intro task I φ rV rE w
  obtain ⟨D,hd,run⟩ := hs I.n I.G
  obtain ⟨vm⟩ := compose _ _ _ _ _ (read task I φ rV rE w) run
  refine ⟨D,hd,⟨⟨⟨vm.steps,vm.evals_in_steps⟩,vm.steps_le_m.trans (le_trans ?_ (ht _ _))⟩⟩⟩
  have h : (encodeGraph I.G).length ≤ (encodeInput task I φ rV rE w).length := by
    simp only [encodeInput,encodeInstance,List.length_append]
    omega
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right h 1) _)) _) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h 1))

end MetricMSO.Archive

end CourcellePublicDecomposition

open MetricMSO MetricMSO.Archive Lax689794.GraphWords Lax759944.BinaryWordEncoding
open HMBinPacking (OutputsWithin)
open PlantedSubgraphLD (tw)
theorem solution :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ), Computable f ∧ ∃ d : ℕ,
      ∀ (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      ∃ D, NiceDecomposition I.G (tw I.G) D ∧
        OutputsWithin M (encodeInput task I φ rV rE w) ((encode (1::D)).reverse.flatMap (fun ch => match ch with
          | .separator => [false,false] | .zero => [false,true] | .one => [true,false]))
          (f (tw I.G)*((encodeInput task I φ rV rE w).length+1)^d) :=
  MetricMSO.Archive.decompose_public_input_of_simulator
    Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead
