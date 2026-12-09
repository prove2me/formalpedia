-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_physical_post_with_protected_wires
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:21:30.26998+00:00
-- url     : https://prove2.me/submissions/292990f8-3440-45eb-bd90-6fb3ace2e2b0

import Theorems.hex_e2.hex_78.Thm_QuantumLTF_Membership_Supplement_compile_physical_tomography_post
import Theorems.hex_a7.hex_7b.Thm_QuantumLTF_Membership_Supplement_prepare_one_flag
import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_a1.hex_00.Thm_QuantumLTF_Membership_Supplement_embed_physical_circuit
import Theorems.hex_56.hex_03.Thm_QuantumLTF_Membership_Supplement_reversible_choose_fixed_point_component

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open QAlgorithms QuantumLTF.Membership Thm410Router HKOT23
open QuantumLTF.Membership.Supplement Matrix

private theorem ket_entry {m : ℕ} (U : Matrix (Qubits m) (Qubits m) ℂ) (z y : Qubits m) :
    act U (ket z) y = U y z := by
  simp [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq']

private theorem ket_inj {m : ℕ} {a b : Qubits m}
    (h : ket a = ket b) : a = b := by
  by_contra hn
  have H := congrFun (congrArg WithLp.ofLp h) a
  simpa [ket,PiLp.single_apply,hn,Ne.symm hn] using H

private theorem chronological_apply {m : ℕ} (A B : Circuit gatesRev m)
    (u : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (A++B)) u = act B.unitary (act A.unitary u) := by
  simp only [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
  simp [act,Matrix.mulVec_mulVec]

theorem solution {b m n a total : ℕ} (P : PureTomography b m)
    (hwidth : a+1 = P.width) (iota : Fin n → Qubits b)
    (post : Fin (P.seedBits+m*b+P.workspace) ↪ Fin total)
    (p : Fin (2*a+n+2) ↪ Fin total) (anc : Fin (2*a+n+3) ↪ Fin total)
    (dst : Fin (n*(a+1)) ↪ Fin total) (one temp : Fin total)
    (hp : ∀ i, p i ∉ Set.range post) (ha : ∀ i, anc i ∉ Set.range post)
    (hd : ∀ i, dst i ∉ Set.range post)
    (ho : one ∉ Set.range post) (ht : temp ∉ Set.range post)
    (locked : Set (Fin total))
    (lp : ∀ i, post i ∉ locked) (lw : ∀ i, p i ∉ locked) (la : ∀ i, anc i ∉ locked)
    (ld : ∀ i, dst i ∉ locked) (lo : one ∉ locked) (lt : temp ∉ locked)
    (hOneAnc : ∀ i, one ≠ anc i) (hOneDst : ∀ i, one ≠ dst i)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p) (hpd : ∀ i, dst i ∉ Set.range p) :
    ∃ (C : Circuit gatesRev total) (π : Equiv.Perm (Qubits total))
      (postPerm : Equiv.Perm (Qubits (P.seedBits+m*b+P.workspace))),
      C.size ≤ 1 + P.post.size +
        (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1))) ∧
      (∀ z, act C.unitary (ket z) = ket (π z)) ∧
      (∀ z, act P.post.unitary (ket z) = ket (postPerm z)) ∧
      (∀ z j, j ∈ locked → π z j = z j) ∧
      (∀ z z' : Qubits total, (∀ j, j ∉ locked → z j = z' j) →
        ∀ j, j ∉ locked → π z j = π z' j) ∧
      ∀ z : Qubits total, z one = false → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let decoded := postPerm (z ∘ post)
        let r : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.realWires (iota i) (k.cast hwidth))))
        let im : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.imagWires (iota i) (k.cast hwidth))))
        (π z ∘ post = decoded) ∧
        (∀ k, k ∉ Set.range post → k ∉ Set.range p → k ∉ Set.range dst → k ≠ one → π z k = z k) ∧
        (WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => π z (dst (finProdFinEquiv (i,k))))) : EuclideanSpace ℝ (Fin n)) =
          if ‖im‖ ≤ ‖r‖ then r else im := by
  classical
  let W := {i : Fin total // i ∉ locked}
  let l := Fintype.card W
  let equiv := Fintype.equivFin W
  let e : Fin l ↪ Fin total := equiv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let loc (i : Fin total) (h : i ∉ locked) : Fin l := equiv ⟨i,h⟩
  have E (i : Fin total) (h : i ∉ locked) : e (loc i h) = i := by
    change (equiv.symm (equiv ⟨i,h⟩)).val = i
    rw [Equiv.symm_apply_apply]
  have rangeE (i : Fin total) : i ∈ Set.range e ↔ i ∉ locked := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (equiv.symm j).property
    · intro hi
      exact ⟨_,E _ hi⟩
  let lift {r : ℕ} (a : Fin r ↪ Fin total) (h : ∀ j, a j ∉ locked) : Fin r ↪ Fin l :=
    ⟨fun i => loc (a i) (h i),by
      intro i j hh
      have H := congrArg e hh
      rw [E,E] at H
      exact a.injective H⟩
  have lread {r : ℕ} (a : Fin r ↪ Fin total) (h : ∀ j, a j ∉ locked) (j : Fin r) :
      e (lift a h j) = a j := E _ _
  have aux {r : ℕ} (a : Fin r ↪ Fin total) (h : ∀ j, a j ∉ locked) {j : Fin l} :
      j ∈ Set.range (lift a h) ↔ e j ∈ Set.range a := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,(lread _ _ _).symm⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,e.injective ((lread _ _ _).trans hi)⟩
  have adapt {j k : Fin total} (hj : j ∉ locked) (hk : k ∉ locked) (h : j ≠ k) :
      loc j hj ≠ loc k hk := by
    intro he
    exact h ((E j hj).symm.trans ((congrArg e he).trans (E k hk)))
  obtain ⟨D,δ,postPerm,hD,hδ,hPostPerm,hDact⟩ :=
    compile_physical_tomography_post P hwidth iota (lift post lp) (lift p lw) (lift anc la)
      (lift dst ld) (loc one lo) (loc temp lt)
      (fun i h => hp i (by simpa only [lread] using (aux post lp).1 h))
      (fun i h => ha i (by simpa only [lread] using (aux post lp).1 h))
      (fun i h => hd i (by simpa only [lread] using (aux post lp).1 h))
      (fun h => ho (by simpa only [E] using (aux post lp).1 h))
      (fun h => ht (by simpa only [E] using (aux post lp).1 h))
      (fun i j => adapt _ _ (hpa i j))
      (fun h => htp (by simpa only [E] using (aux p lw).1 h))
      (fun i => adapt _ _ (hta i)) (adapt _ _ hot)
      (fun h => hop (by simpa only [E] using (aux p lw).1 h))
      (fun i h => hpd i (by simpa only [lread] using (aux p lw).1 h))
  obtain ⟨X,hX,hXact⟩ := prepare_one_flag (loc one lo)
  let L : Circuit gatesRev l := X++D
  let f (z : Qubits l) : Qubits l := δ (Function.update z (loc one lo) (!z (loc one lo)))
  have lperm (z : Qubits l) : act L.unitary (ket z) = ket (f z) := by
    rw [chronological_apply,hXact,hδ]
  have mat (x y : Qubits l) : L.unitary y x = if y = f x then 1 else 0 := by
    have H := congrFun (congrArg WithLp.ofLp (lperm x)) y
    change act L.unitary (ket x) y = ket (f x) y at H
    rw [ket_entry] at H
    simpa [ket,PiLp.single_apply,eq_comm] using H
  obtain ⟨C,hC,_,hCmat⟩ := embed_physical_circuit L e
  obtain ⟨π,hπ⟩ := section5_reversible_circuit_permutation C
  have πeq (z : Qubits total) : π z = updateOn e z (f (z ∘ e)) := by
    apply ket_inj
    rw [← hπ z]
    apply WithLp.ofLp_injective
    funext y
    change act C.unitary (ket z) y = _
    rw [ket_entry,hCmat f mat]
    simp [ket,PiLp.single_apply,eq_comm]
  have far (z : Qubits total) (i : Fin total) (h : i ∉ locked) :
      π z i = f (z ∘ e) (loc i h) := by
    rw [πeq]
    conv_lhs => rw [← E i h]
    exact updateOn_apply_emb _ _ _ _
  have keepLocked (z : Qubits total) (i : Fin total) (hi : i ∈ locked) : π z i = z i := by
    rw [πeq]
    exact updateOn_apply_not_mem _ _ _ (fun h => (rangeE i).mp h hi)
  have noInfluence (z z' : Qubits total) (hz : ∀ j, j ∉ locked → z j=z' j)
      (i : Fin total) (hi : i ∉ locked) : π z i = π z' i := by
    rw [far z i hi,far z' i hi]
    have H : z ∘ e = z' ∘ e := funext (fun j => hz _ ((rangeE _).mp ⟨j,rfl⟩))
    rw [H]
  refine ⟨C,π,postPerm,?_,hπ,hPostPerm,keepLocked,noInfluence,?_⟩
  · have H : L.size = 1+D.size := by
      simp only [L,Circuit.size,List.length_append]
      change X.length = 1 at hX
      rw [hX]
    rw [hC,H]
    omega
  intro z hone htemp hanc hpzero hdst decoded re im
  let localZ := z ∘ e
  let flipped := Function.update localZ (loc one lo) true
  have preserve (i : Fin total) (h : i ∉ locked) (hne : i ≠ one) :
      flipped (loc i h) = z i := by
    change Function.update localZ (loc one lo) true (loc i h) = _
    rw [Function.update_of_ne (adapt h lo hne)]
    exact congrArg z (E i h)
  have hLocalOne : localZ (loc one lo) = false := by change z (e _) = false; rwa [E]
  have hD' : f localZ = δ flipped := by simp [f,flipped,hLocalOne]
  have hReadPost (i : Fin (P.seedBits+m*b+P.workspace)) : flipped (lift post lp i) = z (post i) :=
    preserve (post i) (lp i) (fun h => ho ⟨_,h⟩)
  have hDecoded : postPerm (flipped ∘ lift post lp) = decoded := by
    exact congrArg postPerm (funext hReadPost)
  obtain ⟨hEnd,hRest,hRead⟩ := hDact flipped (Function.update_self _ _ _)
    ((preserve _ lt hot.symm).trans htemp)
    (fun i => (preserve _ (la i) (hOneAnc i).symm).trans (hanc i))
    (fun i => (preserve _ (lw i) (fun h => hop ⟨_,h⟩)).trans (hpzero i))
    (fun i => (preserve _ (ld i) (hOneDst i).symm).trans (hdst i))
  refine ⟨?_,?_,?_⟩
  · funext i
    change π z (post i) = decoded i
    rw [far z _ (lp i)]
    change f localZ (lift post lp i) = _
    have H := congrFun hEnd i
    change δ flipped (lift post lp i) = postPerm (flipped ∘ lift post lp) i at H
    rw [hD',H,hDecoded]
  · intro j hpost hw hd hOne
    by_cases H : j ∈ locked
    · exact keepLocked _ _ H
    · rw [far z _ H,hD']
      have hwp : loc j H ∉ Set.range (lift p lw) := fun h =>
        hw (by simpa only [E] using (aux _ _).1 h)
      have hd' : loc j H ∉ Set.range (lift dst ld) := fun h =>
        hd (by simpa only [E] using (aux _ _).1 h)
      have hpo : loc j H ∉ Set.range (lift post lp) := fun h =>
        hpost (by simpa only [E] using (aux _ _).1 h)
      exact (hRest _ hpo hwp hd').trans (preserve j H hOne)
  · have hDst (i : Fin (n*(a+1))) : π z (dst i) = δ flipped (lift dst ld i) := by
      rw [far z _ (ld i)]
      exact congrFun hD' _
    simp_rw [hDst]
    simpa only [hDecoded,re,im] using hRead
