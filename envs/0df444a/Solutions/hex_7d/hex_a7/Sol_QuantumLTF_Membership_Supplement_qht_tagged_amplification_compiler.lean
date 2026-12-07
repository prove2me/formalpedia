-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_tagged_amplification_compiler
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T14:52:44.351068+00:00
-- url     : https://prove2.me/submissions/0a6d9fc2-ae44-4e95-ad4c-bda8c4c2b5eb

import Theorems.hex_70.hex_21.Thm_QSVT19_Main_corollary_18
import Theorems.hex_75.hex_5e.Thm_QSVT19_Main_definition_11_svd_exists
import Theorems.hex_cf.hex_9b.Thm_QuantumLTF_Membership_Supplement_qht_svt_singular_pair
import Theorems.hex_23.hex_61.Thm_QuantumLTF_Membership_Supplement_qht_controlled_projector_phase
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives QSVT19.Main
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private def cleanWord {n a : ℕ} (x : Qubits n) : Qubits (n+a) :=
  Fin.append x (fun _ : Fin a => false)

private def CleanOn {n a : ℕ} (C : Circuit gates12 (n+a)) (U : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  ∀ y : Qubits (n+a), ∀ z : Qubits n,
    C.unitary y (cleanWord z) =
      if ∀ j : Fin a, y (Fin.natAdd n j) = false then
        U (y ∘ Fin.castAddEmb a) z
      else 0

private def TagOn {N : ℕ} (q : ℕ) (e : Fin q ↪ Fin N) (C : Circuit gates12 N) : Prop :=
  ∀ y z : Qubits N, y ∘ e ≠ z ∘ e → C.unitary y z = 0

private theorem trace_front {n a : ℕ} (x : Qubits n) (w : Qubits a) :
    Fin.append x w ∘ Fin.castAddEmb a = x := by
  funext j
  exact Fin.append_left _ _ _

private theorem trace_rest {n a : ℕ} (x : Qubits n) (w : Qubits a) :
    (fun j => Fin.append x w (Fin.natAdd n j)) = w := by
  funext j
  exact Fin.append_right _ _ _

private def productWord (n a : ℕ) : (Qubits n × Qubits a) ≃ Qubits (n+a) where
  toFun p := Fin.append p.1 p.2
  invFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd n j))
  left_inv p := Prod.ext (trace_front p.1 p.2) (trace_rest p.1 p.2)
  right_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

private theorem clean_comp {n a : ℕ} {A B : Circuit gates12 (n+a)}
    {U V : Matrix (Qubits n) (Qubits n) ℂ} (hA : CleanOn A U) (hB : CleanOn B V) :
    CleanOn (A++B) (V*U) := by
  classical
  intro y z
  rw [circuit_unitary_append,Matrix.mul_apply,← Equiv.sum_comp (productWord n a)]
  rw [Fintype.sum_prod_type]
  have h (x : Qubits n) (w : Qubits a) :
      A.unitary (productWord n a (x,w)) (cleanWord z) =
        if w = (fun _ => false) then U x z else 0 := by
    rw [hA]
    have he : (∀ j : Fin a, (productWord n a (x,w)) (Fin.natAdd n j) = false) ↔ w = fun _ => false := by
      exact ⟨fun H => funext (fun j => (Fin.append_right x w j).symm.trans (H j)),
        fun H j => (Fin.append_right x w j).trans (congrFun H j)⟩
    simp only [he]
    change (if w = (fun _ => false) then U (Fin.append x w ∘ Fin.castAddEmb a) z else 0) = _
    rw [trace_front]
  simp_rw [h,mul_ite,mul_zero,Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  change (∑ x : Qubits n, B.unitary y (cleanWord x) * U x z) = _
  by_cases hz : ∀ j : Fin a, y (Fin.natAdd n j) = false
  · rw [if_pos hz,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [hB y x,if_pos hz]
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro x _
    rw [hB y x,if_neg hz,zero_mul]

private theorem tag_comp {N q : ℕ} {e : Fin q ↪ Fin N} {A B : Circuit gates12 N}
    (hA : TagOn q e A) (hB : TagOn q e B) : TagOn q e (A++B) := by
  intro y z hyz
  rw [circuit_unitary_append,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : y ∘ e = x ∘ e
  · rw [hA x z (fun he => hyz (h.trans he)),mul_zero]
  · rw [hB y x h,zero_mul]

private theorem clean_seq {n a : ℕ} (M : List (Matrix (Qubits n) (Qubits n) ℂ))
    (C : List (Circuit gates12 (n+a))) (h : List.Forall₂ (fun U V => CleanOn V U) M C) :
    CleanOn C.reverse.flatten M.prod := by
  induction h with
  | nil =>
    classical
    intro y z
    simp only [List.reverse_nil,List.flatten_nil,circuit_unitary_nil,List.prod_nil,Matrix.one_apply]
    have H : y = cleanWord z ↔ (∀ j : Fin a, y (Fin.natAdd n j) = false) ∧ y ∘ Fin.castAddEmb a = z := by
      constructor
      · rintro rfl
        exact ⟨fun j => Fin.append_right _ _ _,trace_front _ _⟩
      · rintro ⟨hw,he⟩
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · exact (congrFun he i).trans (Fin.append_left _ _ _).symm
        · exact (hw i).trans (Fin.append_right z (fun _ : Fin a => false) i).symm
    simp [H,ite_and]
    rfl
  | @cons U V Ms Vs huv hrest ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.prod_cons]
    exact clean_comp ih huv

private theorem tag_seq {N q : ℕ} {e : Fin q ↪ Fin N} (C : List (Circuit gates12 N))
    (h : ∀ D ∈ C, TagOn q e D) : TagOn q e C.reverse.flatten := by
  induction C with
  | nil =>
    intro y z he
    have H : y ≠ z := fun hyz => he (hyz ▸ rfl)
    simp [circuit_unitary_nil,Matrix.one_apply,H]
  | cons D C ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact tag_comp (ih (fun E hE => h E (List.mem_cons_of_mem _ hE))) (h D (by simp))

private def placeOffset {L N a : ℕ} (hL : L ≤ N) (ha : L ≤ a) :
    Fin (L+1+L) ↪ Fin (N+1+a) where
  toFun i := ⟨(N-L)+i.val,by have := i.isLt; omega⟩
  inj' _ _ h := Fin.ext (by have E := congrArg Fin.val h; dsimp at E; omega)

private def flagWire (N : ℕ) : Fin (N+1) := Fin.last N

private def suffixWire (N L : ℕ) (j : Fin L) : Fin (N+1) :=
  if h : L ≤ N then ⟨N-L+j.val,by have := j.isLt; omega⟩ else Fin.last N

private noncomputable def signedProjectorDiag (N L : ℕ) (pat : Qubits L) (φ : ℝ) :
    Matrix (Qubits (N+1)) (Qubits (N+1)) ℂ :=
  Matrix.diagonal fun z =>
    section5_phase (if z (Fin.last N) then
      (if ∀ j : Fin L, z (suffixWire N L j) = pat j then -φ else φ)
    else (if ∀ j : Fin L, z (suffixWire N L j) = pat j then φ else -φ))

private theorem clean_projector_placement (L N a q : ℕ) (hL : L ≤ N) (ha : L ≤ a) (hq : q ≤ N-L)
    (pat : Qubits L) (φ : ℝ)
    (hex : ∃ C : Circuit gates12 (L+1+L), C.size ≤ 12*(L+1)+1 ∧
      ∀ y z : Qubits (L+1+L), (∀ j : Fin L, z (Fin.natAdd (L+1) j) = false) →
        C.unitary y z = if y = z then
          section5_phase (if z ((Fin.last L).castAdd L) then
            (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then -φ else φ)
          else (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then φ else -φ))
        else 0) :
    ∃ C : Circuit gates12 (N+1+a), C.size ≤ 12*(L+1)+1 ∧
      CleanOn C (signedProjectorDiag N L pat φ) ∧
      TagOn q ⟨(Fin.castLE (show q ≤ N+1+a by omega)),Fin.castLE_injective _⟩ C := by
  classical
  obtain ⟨E,hE,hEU⟩ := hex
  let e := placeOffset hL ha
  let C : Circuit gates12 (N+1+a) := E.map (Thm49Primitives.GateApp.mapWires e)
  have hc : C.unitary = embedOp E.unitary e := map_unitary e E
  refine ⟨C,by simpa [C,Circuit.size] using hE,?_,?_⟩
  · intro y z
    let x := cleanWord (a := a) z
    have Hscr (j : Fin L) : (x ∘ e) (Fin.natAdd (L+1) j) = false := by
      have hh : e (Fin.natAdd (L+1) j) = Fin.natAdd (N+1) (j.castLE ha) := by
        apply Fin.ext
        change (N-L)+(L+1+j.val) = N+1+j.val
        omega
      change x (e _) = _
      rw [hh]
      exact Fin.append_right _ _ _
    have Hbit (j : Fin L) : (x ∘ e) ((j.castAdd 1).castAdd L) = z (suffixWire N L j) := by
      have hh : e ((j.castAdd 1).castAdd L) = (suffixWire N L j).castAdd a := by
        apply Fin.ext
        simp only [Fin.val_castAdd,suffixWire,dif_pos hL]
        rfl
      change x (e _) = _
      rw [hh]
      exact Fin.append_left _ _ _
    have Hsignal : (x ∘ e) ((Fin.last L).castAdd L) = z (Fin.last N) := by
      have hh : e ((Fin.last L).castAdd L) = (Fin.last N).castAdd a := by
        apply Fin.ext
        change N-L+L = N
        omega
      change x (e _) = _
      rw [hh]
      exact Fin.append_left _ _ _
    have Hfull : y = x ↔ (∀ w ∉ Set.range e, y w = x w) ∧ y ∘ e = x ∘ e := by
      constructor
      · rintro rfl
        exact ⟨fun _ _ => rfl,rfl⟩
      · rintro ⟨ho,hi⟩
        funext j
        by_cases h : j ∈ Set.range e
        · obtain ⟨i,rfl⟩ := h
          exact congrFun hi i
        · exact ho j h
    change C.unitary y x = _
    rw [hc,embedOp,Matrix.of_apply]
    have hC := hEU (y ∘ e) (x ∘ e) Hscr
    rw [hC]
    have Hds : y = x ↔ (∀ j : Fin a, y (Fin.natAdd (N+1) j) = false) ∧ y ∘ Fin.castAddEmb a = z := by
      constructor
      · rintro rfl
        exact ⟨fun _ => Fin.append_right _ _ _,trace_front _ _⟩
      · rintro ⟨hw,hf⟩
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · exact (congrFun hf i).trans (Fin.append_left _ _ _).symm
        · exact (hw i).trans (Fin.append_right z (fun _ : Fin a => false) i).symm
    by_cases h : y = x
    · subst y
      have hf : x ∘ Fin.castAddEmb a = z := trace_front _ _
      have hscr : ∀ j : Fin a, x (Fin.natAdd (N+1) j) = false := fun j => Fin.append_right _ _ _
      simp only [Hbit,Hsignal,hf,if_pos hscr,if_pos rfl,signedProjectorDiag,Matrix.diagonal_apply_eq]
      simp
    · have hnot := mt Hfull.mpr h
      have hbad := mt Hds.mpr h
      have Hlhs (θ : ℝ) : (if (∀ w ∉ Set.range e, y w = x w) then
          (if y ∘ e = x ∘ e then section5_phase θ else 0) else 0) = 0 := by
        by_cases ho : ∀ w ∉ Set.range e, y w = x w
        · rw [if_pos ho,if_neg (fun H => hnot ⟨ho,H⟩)]
        · rw [if_neg ho]
      rw [Hlhs]
      by_cases hy : ∀ j : Fin a, y (Fin.natAdd (N+1) j) = false
      · rw [if_pos hy,signedProjectorDiag,Matrix.diagonal_apply_ne _ (fun H => hbad ⟨hy,H⟩)]
      · rw [if_neg hy]
  · intro y z htag
    rw [hc,embedOp,Matrix.of_apply]
    apply if_neg
    intro ho
    apply htag
    funext j
    apply ho
    rintro ⟨i,hi⟩
    have H := congrArg Fin.val hi
    change N-L+i.val = j.val at H
    have := j.isLt
    omega

private def flagEquiv (N : ℕ) : Qubits (N+1) ≃ Fin 2 × Qubits N where
  toFun x := (if x (Fin.last N) then 1 else 0, Fin.init x)
  invFun x := Fin.snoc (α := fun _ => Bool) x.2 (decide (x.1 = 1))
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Fin.snoc_last]
    · change Fin.snoc (α := fun _ => Bool) (Fin.init x) _ i.castSucc = _
      rw [Fin.snoc_castSucc]
      rfl
  right_inv x := by
    rcases x with ⟨b,x⟩
    fin_cases b
    all_goals simp [Fin.snoc_last,Fin.init_snoc]

private noncomputable def flagHadMatrix (N : ℕ) :
    Matrix (Qubits (N+1)) (Qubits (N+1)) ℂ :=
  fun y z => if Fin.init y = Fin.init z then hadamard (y (Fin.last N)) (z (Fin.last N)) else 0

private def frontEmb (n a : ℕ) : Fin n ↪ Fin (n+a) := Fin.castAddEmb a

private theorem prefix_entry {n a : ℕ} (C : Circuit gates12 n) (y z : Qubits (n+a)) :
    Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires (frontEmb n a))) y z =
      if ∀ j : Fin a, y (Fin.natAdd n j) = z (Fin.natAdd n j) then
        C.unitary (y ∘ frontEmb n a) (z ∘ frontEmb n a)
      else 0 := by
  rw [map_unitary,embedOp,Matrix.of_apply]
  have H : (∀ j ∉ Set.range (frontEmb n a), y j = z j) ↔
      (∀ j : Fin a, y (Fin.natAdd n j) = z (Fin.natAdd n j)) := by
    constructor
    · intro h j
      apply h
      rintro ⟨i,hi⟩
      have hh := congrArg Fin.val hi
      have := i.isLt
      simp [frontEmb] at hh
      omega
    · intro h j
      refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j
      · exact (hi ⟨i,rfl⟩).elim
      · exact h i
  simp only [H]

private theorem prefix_clean {n a : ℕ} (C : Circuit gates12 n) :
    CleanOn (C.map (Thm49Primitives.GateApp.mapWires (frontEmb n a))) C.unitary := by
  intro y z
  rw [prefix_entry]
  change (if ∀ j : Fin a, y (Fin.natAdd n j) = Fin.append z (fun _ : Fin a => false) (Fin.natAdd n j) then
    C.unitary (y ∘ frontEmb n a) (Fin.append z (fun _ : Fin a => false) ∘ frontEmb n a) else 0) = _
  rw [show Fin.append z (fun _ : Fin a => false) ∘ frontEmb n a = z from trace_front _ _]
  simp only [Fin.append_right]
  rfl

private theorem prefix_tag {n a q : ℕ} (C : Circuit gates12 n) (e : Fin q ↪ Fin n)
    (hC : TagOn q e C) :
    TagOn q (e.trans (frontEmb n a)) (C.map (Thm49Primitives.GateApp.mapWires (frontEmb n a))) := by
  intro y z h
  rw [prefix_entry]
  split_ifs
  · exact hC _ _ h
  · rfl

private theorem payload_op {N : ℕ} (C : Circuit gates12 N) :
    Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires (frontEmb N 1))) =
      (ctrlSel C.unitary C.unitary).submatrix (flagEquiv N) (flagEquiv N) := by
  ext y z
  rw [prefix_entry,Matrix.submatrix_apply]
  obtain ⟨⟨b,x⟩,rfl⟩ := (flagEquiv N).symm.surjective y
  obtain ⟨⟨b',x'⟩,rfl⟩ := (flagEquiv N).symm.surjective z
  have H (b : Fin 2) (x : Qubits N) :
      ((flagEquiv N).symm (b,x)) ∘ frontEmb N 1 = x := by
    funext j
    change Fin.snoc (α := fun _ => Bool) x (decide (b=1)) j.castSucc = x j
    exact Fin.snoc_castSucc _ _ _
  rw [(flagEquiv N).apply_symm_apply,(flagEquiv N).apply_symm_apply,H,H]
  have HE : (∀ j : Fin 1, (flagEquiv N).symm (b,x) (Fin.natAdd N j) =
       (flagEquiv N).symm (b',x') (Fin.natAdd N j)) ↔ b = b' := by
    have H (j : Fin 1) : Fin.natAdd N j = Fin.last N := by fin_cases j; rfl
    simp_rw [H]
    fin_cases b <;> fin_cases b' <;> simp [flagEquiv,Fin.snoc_last]
  simp only [HE]
  fin_cases b <;> fin_cases b' <;>
    simp [ctrlSel,Matrix.kroneckerMap_apply,Matrix.single]

private theorem flag_hadamard_exists (N : ℕ) :
    ∃ H : Circuit gates12 (N+1), H.size = 1 ∧ H.unitary = flagHadMatrix N ∧
      ∀ q : ℕ, ∀ e : Fin q ↪ Fin N, TagOn q (e.trans (frontEmb N 1)) H := by
  let G := hadamardGate (Fin.last N)
  refine ⟨G.toCircuit,by rfl,?_,?_⟩
  · ext y z
    change G.unitary y z = _
    rw [show G = gate1 hadamard hadamard_mem_unitaryGroup (Fin.last N) from rfl,gate1,
      LayeredCircuit.single_unitary,embedOp_gate1App_entry]
    have H : (∀ i : Fin (N+1), i ≠ Fin.last N → y i = z i) ↔ Fin.init y = Fin.init z := by
      constructor
      · intro h
        funext i
        exact h i.castSucc (Fin.castSucc_ne_last i)
      · intro h i hi
        revert hi
        refine Fin.lastCases (fun h => False.elim (h rfl)) (fun k _ => congrFun h k) i
    rw [flagHadMatrix]
    simp only [H]
  · intro q e y z h
    change G.unitary y z = 0
    rw [show G = gate1 hadamard hadamard_mem_unitaryGroup (Fin.last N) from rfl,gate1,
      LayeredCircuit.single_unitary,embedOp_gate1App_entry]
    apply if_neg
    intro he
    apply h
    funext j
    exact he ((e j).castSucc) (Fin.castSucc_ne_last _)

private theorem ctrlSel_apply {I : Type*} (V W : Matrix I I ℂ)
    (b b' : Fin 2) (i j : I) :
    ctrlSel V W (b,i) (b',j) = if b = b' then (if b = 0 then V i j else W i j) else 0 := by
  fin_cases b <;> fin_cases b' <;>
    simp [ctrlSel,Matrix.kroneckerMap_apply,Matrix.single]

private theorem ctrlSel_mul {I : Type*} [Fintype I] (A B C D : Matrix I I ℂ) :
    ctrlSel A B * ctrlSel C D = ctrlSel (A*C) (B*D) := by
  classical
  ext ⟨b,i⟩ ⟨b',j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,ctrlSel_apply]
  simp_rw [ctrlSel_apply]
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two, Matrix.mul_apply]

private theorem ctrlSel_one {I : Type*} [DecidableEq I] :
    ctrlSel (1 : Matrix I I ℂ) 1 = 1 := by
  ext ⟨b,i⟩ ⟨b',j⟩
  rw [ctrlSel_apply,Matrix.one_apply]
  by_cases h : b = b' <;> simp [h,Matrix.one_apply]

private theorem ctrlSel_zip {I α : Type*} [Fintype I] [DecidableEq I]
    (V W : α → Matrix I I ℂ) (l : List α) :
    ctrlSel (l.map V).prod (l.map W).prod =
      (l.map (fun j => ctrlSel (V j) (W j))).prod := by
  induction l with
  | nil => simp [ctrlSel_one]
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← ctrlSel_mul,ih]

theorem oscillator_qsvt_controlled_schedule {I : Type*} [Fintype I] [DecidableEq I]
    (U P Q : Matrix I I ℂ) {n : ℕ} (Φ : Fin n → ℝ) :
    ctrlSel (altPhaseSeq U P Q Φ) (altPhaseSeq U P Q (-Φ)) =
      (List.ofFn fun j : Fin n =>
        if (n-1-j.val)%2 = 0 then
          ctrlSel (phaseRefl (Φ j) Q) (phaseRefl (-(Φ j)) Q) * ctrlSel U U
        else
          ctrlSel (phaseRefl (Φ j) P) (phaseRefl (-(Φ j)) P) * ctrlSel Uᴴ Uᴴ).prod := by
  let V (j : Fin n) := if (n-1-j.val)%2 = 0 then phaseRefl (Φ j) Q * U else phaseRefl (Φ j) P * Uᴴ
  let W (j : Fin n) := if (n-1-j.val)%2 = 0 then phaseRefl (-(Φ j)) Q * U else phaseRefl (-(Φ j)) P * Uᴴ
  change ctrlSel (List.ofFn V).prod (List.ofFn W).prod = _
  rw [List.ofFn_comp' (fun j : Fin n => j) V, List.ofFn_comp' (fun j : Fin n => j) W,ctrlSel_zip]
  rw [← List.ofFn_comp']
  congr 2
  funext j
  unfold V W
  split_ifs <;> rw [ctrlSel_mul]


open Classical
private def baseTag {q a : ℕ} (u : Qubits (q+(q+a))) : Qubits q := u ∘ Fin.castAddEmb (q+a)

private def inGood (q a : ℕ) (u : Qubits (q+(q+a))) : Prop :=
  ∀ j : Fin (q+a), u (Fin.natAdd q j) = false

private def outGood (q a : ℕ) (u : Qubits (q+(q+a))) : Prop :=
  ∀ j : Fin a, u (Fin.natAdd q (Fin.natAdd q j)) = false

private noncomputable def inputProj (q a : ℕ) : Matrix (Qubits (q+(q+a))) (Qubits (q+(q+a))) ℂ :=
  Matrix.diagonal fun u => if inGood q a u then 1 else 0

private noncomputable def outputProj (q a : ℕ) : Matrix (Qubits (q+(q+a))) (Qubits (q+(q+a))) ℂ :=
  Matrix.diagonal fun u => if outGood q a u then 1 else 0

private theorem projector_of_mask {I : Type*} [Fintype I] [DecidableEq I] (p : I → Prop) :
    IsStarProjection (Matrix.diagonal (fun i => if p i then (1:ℂ) else 0)) := by
  classical
  constructor
  · unfold IsIdempotentElem
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : p j <;> simp [h]
  · unfold IsSelfAdjoint
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : p j <;> simp [h]

private def entryTag (q a : ℕ) : Qubits q ↪ Qubits (q+(q+a)) where
  toFun k := Fin.append k (fun _ : Fin (q+a) => false)
  inj' x y h := by
    funext j
    simpa [Fin.append_left] using congrFun h (Fin.castAddEmb (q+a) j)

private theorem input_iff_range {q a : ℕ} (z : Qubits (q+(q+a))) :
    inGood q a z ↔ z ∈ Set.range (entryTag q a) := by
  constructor
  · intro h
    refine ⟨baseTag z,?_⟩
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left (baseTag z) (fun _ : Fin (q+a) => false) k
    · exact (Fin.append_right (baseTag z) (fun _ : Fin (q+a) => false) k).trans (h k).symm
  · rintro ⟨x,rfl⟩
    intro j
    exact Fin.append_right x (fun _ : Fin (q+a) => false) j

private theorem tagged_block_entry {q a : ℕ} (A : Circuit gates12 (q+(q+a))) (y z : Qubits (q+(q+a))) :
    (outputProj q a*A.unitary*inputProj q a) y z =
      if outGood q a y ∧ inGood q a z then A.unitary y z else 0 := by
  classical
  rw [inputProj,outputProj,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hy : outGood q a y <;> by_cases hz : inGood q a z <;> simp [hy,hz]

private theorem selected_column {q a : ℕ} (A : Circuit gates12 (q+(q+a)))
    (hA : qhtPreservesTag A) (k : ℕ) :
    (fun y => (outputProj q a*A.unitary*inputProj q a) y (entryTag q a (natToBits q k))) =
      (qhtTagOutput q a k (qhtGoodSamples A k)).ofLp := by
  classical
  funext y
  have H (z : Qubits (q+(q+a))) :
      act A.unitary (qhtTagInput q a k) z = A.unitary z (entryTag q a (natToBits q k)) := by
    let x := entryTag q a (natToBits q k)
    change (∑ i, A.unitary z i * (ket x : EuclideanSpace ℂ _) i) = A.unitary z x
    simp [ket,mul_ite]
  simp only [tagged_block_entry,(input_iff_range _).mpr (Set.mem_range_self _),and_true]
  unfold qhtTagOutput qhtGoodSamples
  simp only [WithLp.ofLp_toLp]
  by_cases hw : outGood q a y
  · by_cases ht : baseTag y = natToBits q k
    · have htagout : y ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
          ∀ j : Fin a, y (Fin.natAdd q (Fin.natAdd q j)) = false := ⟨ht,hw⟩
      rw [if_pos hw,if_pos htagout,H]
      congr 1
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact (congrFun ht i).trans (Fin.append_left _ _ _).symm
      · refine Fin.addCases (fun p => ?_) (fun p => ?_) i
        · simp only [Fin.append_right,Fin.append_left]
        · rw [Fin.append_right,Fin.append_right]
          exact hw p
    · have htagout : ¬(y ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
          ∀ j : Fin a, y (Fin.natAdd q (Fin.natAdd q j)) = false) := fun H => ht H.1
      rw [if_pos hw,if_neg htagout]
      apply hA
      change baseTag y ≠ _
      have h : (entryTag q a (natToBits q k)) ∘ Fin.castAddEmb (q+a) = natToBits q k := by
        funext j
        exact Fin.append_left (natToBits q k) (fun _ : Fin (q+a) => false) j
      rwa [h]
  · have htagout : ¬(y ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        ∀ j : Fin a, y (Fin.natAdd q (Fin.natAdd q j)) = false) := fun H => hw H.2
    rw [if_neg hw,if_neg htagout]

private theorem phase_mask {I : Type*} [Fintype I] [DecidableEq I] (p : I → Prop) [DecidablePred p] (φ : ℝ) :
    phaseRefl φ (Matrix.diagonal (fun i => if p i then (1:ℂ) else 0)) =
      Matrix.diagonal (fun i => section5_phase (if p i then φ else -φ)) := by
  classical
  ext i j
  unfold phaseRefl section5_phase
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

private theorem prefixOfEq {q N W : ℕ} (h : q ≤ N) (e : Fin q ↪ Fin (N+1+W))
    (he : ∀ i, (e i).val = i.val) :
    e = (⟨Fin.castLE h,Fin.castLE_injective h⟩ : Fin q ↪ Fin N).trans
      ((frontEmb N 1).trans (frontEmb (N+1) W)) :=
  Function.Embedding.ext (fun i => Fin.ext (he i))

private theorem invert_eq {n : ℕ} (C : Circuit gates12 n) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons G C ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]

private theorem suffix_phase_to_matrix (N L : ℕ) (hL : L ≤ N) (pat : Qubits L) (φ : ℝ) :
    signedProjectorDiag N L pat φ =
      (ctrlSel
        (phaseRefl φ (Matrix.diagonal fun x : Qubits N =>
          if ∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j then 1 else 0))
        (phaseRefl (-φ) (Matrix.diagonal fun x : Qubits N =>
          if ∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j then 1 else 0))).submatrix
            (flagEquiv N) (flagEquiv N) := by
  classical
  ext y z
  let good (x : Qubits N) : Prop := ∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j
  let inst : DecidablePred good := fun x => inferInstanceAs (Decidable
    (∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j))
  rw [Matrix.submatrix_apply,phase_mask good φ,phase_mask good (-φ),show (flagEquiv N y) = ((flagEquiv N y).1,(flagEquiv N y).2) by rfl,
    show (flagEquiv N z) = ((flagEquiv N z).1,(flagEquiv N z).2) by rfl,ctrlSel_apply]
  have H (x : Qubits (N+1)) (j : Fin L) :
      ((flagEquiv N x).2) ⟨N-L+j.val,by have := j.isLt; omega⟩ = x (suffixWire N L j) := by
    unfold suffixWire
    rw [dif_pos hL]
    rfl
  by_cases h : y = z
  · subst y
    rw [signedProjectorDiag,Matrix.diagonal_apply_eq,if_pos rfl]
    have Hgood : good ((flagEquiv N z).2) ↔ ∀ j : Fin L, z (suffixWire N L j)=pat j := by
      unfold good
      simp_rw [H]
    have Hs : ((flagEquiv N z).1 = 0) ↔ z (Fin.last N) = false := by cases h : z (Fin.last N) <;> simp [flagEquiv,h]
    simp only [Matrix.diagonal_apply_eq,Hgood,Hs]
    cases hb : z (Fin.last N) <;> by_cases hw : ∀ j : Fin L, z (suffixWire N L j) = pat j <;> simp [hb,hw]
  · have H' : (flagEquiv N y).1 = (flagEquiv N z).1 →
        (flagEquiv N y).2 ≠ (flagEquiv N z).2 := by
      intro hx hy
      exact h ((flagEquiv N).injective (Prod.ext hx hy))
    rw [signedProjectorDiag,Matrix.diagonal_apply_ne _ h]
    split_ifs with he
    · exact (Matrix.diagonal_apply_ne _ (H' he)).symm
    · exact (Matrix.diagonal_apply_ne _ (H' he)).symm
    · rfl

private theorem projector_test_input (q a : ℕ) (W : ℕ) (hW : q+a ≤ W) (φ : ℝ) :
    let N := q+(q+a)
    ∃ C : Circuit gates12 (N+1+W), C.size ≤ 12*(q+a+1)+1 ∧
      CleanOn C ((ctrlSel (phaseRefl φ (inputProj q a)) (phaseRefl (-φ) (inputProj q a))).submatrix
        (flagEquiv N) (flagEquiv N)) ∧
      TagOn q ⟨(Fin.castLE (show q ≤ N+1+W by omega)),Fin.castLE_injective _⟩ C := by
  intro N
  let L := q+a
  have HL : L ≤ N := by dsimp [L,N]; omega
  have HG : q ≤ N-L := by dsimp [L,N]; omega
  let pat : Qubits L := fun _ => false
  obtain ⟨C,hC,hClean,hTag⟩ := clean_projector_placement L N W q HL hW HG pat φ
    (qht_controlled_projector_phase L pat φ)
  refine ⟨C,hC,?_,hTag⟩
  have HP : (Matrix.diagonal (fun x : Qubits N =>
          if ∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j then (1:ℂ) else 0)) =
      inputProj q a := by
    unfold inputProj inGood
    congr 1
    funext x
    have H (j : Fin L) : (⟨N-L+j.val,by have := j.isLt; omega⟩ : Fin N) = Fin.natAdd q j := by
      apply Fin.ext
      change N-L+j.val = q+j.val
      dsimp [N,L]
      omega
    by_cases hw : ∀ j : Fin (q+a), x (Fin.natAdd q j) = false
    · have h' : ∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j := by simpa [H,pat] using hw
      rw [if_pos h',if_pos hw]
    · have h' : ¬∀ j : Fin L, x ⟨N-L+j.val, by have := j.isLt; omega⟩ = pat j := by simpa [H,pat] using hw
      rw [if_neg h',if_neg hw]
  have H := suffix_phase_to_matrix N L HL pat φ
  rw [HP] at H
  exact H ▸ hClean

private theorem projector_test_output (q a : ℕ) (W : ℕ) (hW : q+a ≤ W) (φ : ℝ) :
    let N := q+(q+a)
    ∃ C : Circuit gates12 (N+1+W), C.size ≤ 12*(a+1)+1 ∧
      CleanOn C ((ctrlSel (phaseRefl φ (outputProj q a)) (phaseRefl (-φ) (outputProj q a))).submatrix
        (flagEquiv N) (flagEquiv N)) ∧
      TagOn q ⟨(Fin.castLE (show q ≤ N+1+W by omega)),Fin.castLE_injective _⟩ C := by
  intro N
  have HL : a ≤ N := by dsimp [N]; omega
  have HG : q ≤ N-a := by dsimp [N]; omega
  let pat : Qubits a := fun _ => false
  obtain ⟨C,hC,hClean,hTag⟩ := clean_projector_placement a N W q HL (by omega) HG pat φ
    (qht_controlled_projector_phase a pat φ)
  refine ⟨C,hC,?_,hTag⟩
  have HP : (Matrix.diagonal (fun x : Qubits N =>
          if ∀ j : Fin a, x ⟨N-a+j.val, by have := j.isLt; omega⟩ = pat j then (1:ℂ) else 0)) =
      outputProj q a := by
    unfold outputProj outGood
    congr 1
    funext x
    have H (j : Fin a) : (⟨N-a+j.val,by have := j.isLt; omega⟩ : Fin N) = Fin.natAdd q (Fin.natAdd q j) := by
      apply Fin.ext
      change N-a+j.val = q+(q+j.val)
      dsimp [N]
      omega
    simp [H,pat]
  have H := suffix_phase_to_matrix N a HL pat φ
  rw [HP] at H
  exact H ▸ hClean

private theorem reindex_prod {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (l : List (Matrix J J ℂ)) :
    (l.map (fun M => M.submatrix e e)).prod = l.prod.submatrix e e := by
  induction l with
  | nil => simp [Matrix.submatrix_one_equiv]
  | cons M l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    exact Matrix.submatrix_mul_equiv M l.prod e e e

private theorem clean_ofFn {n N W : ℕ} (C : Fin n → Circuit gates12 (N+W))
    (M : Fin n → Matrix (Qubits N) (Qubits N) ℂ)
    (h : ∀ j, CleanOn (C j) (M j)) :
    CleanOn (List.ofFn C).reverse.flatten (List.ofFn M).prod := by
  apply clean_seq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih (C ∘ Fin.succ) (M ∘ Fin.succ) (fun j => h j.succ))

private theorem sequence_size {n N W : ℕ} (C : Fin n → Circuit gates12 (N+W)) (K : ℕ)
    (h : ∀ j, (C j).size ≤ K) :
    (List.ofFn C).reverse.flatten.length ≤ n*K := by
  rw [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp

private theorem clean_amplification_sequence
    (q a W : ℕ) (hW : q+a ≤ W) (A : Circuit gates12 (q+(q+a))) (hA : qhtPreservesTag A)
    {n : ℕ} (Φ : Fin n → ℝ) :
    let N := q+(q+a)
    let X := ctrlSel (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) Φ)
      (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) (-Φ))
    ∃ C : Circuit gates12 (N+1+W), C.size ≤ n*(A.size+12*(q+a+1)+1) ∧
      CleanOn C (X.submatrix (flagEquiv N) (flagEquiv N)) ∧
      TagOn q ⟨(Fin.castLE (show q ≤ N+1+W by dsimp [N]; omega)),Fin.castLE_injective _⟩ C := by
  intro N X
  let pre : Fin q ↪ Fin N := Fin.castAddEmb (q+a)
  let pre2 := (pre.trans (frontEmb N 1)).trans (frontEmb (N+1) W)
  have he : pre2 = (⟨(Fin.castLE (show q ≤ N+1+W by dsimp [N]; omega)),Fin.castLE_injective _⟩ : Fin q ↪ Fin (N+1+W)) :=
    Function.Embedding.ext (fun i => Fin.ext rfl)
  let op (B : Circuit gates12 N) : Circuit gates12 (N+1+W) :=
    (B.map (Thm49Primitives.GateApp.mapWires (frontEmb N 1))).map
      (Thm49Primitives.GateApp.mapWires (frontEmb (N+1) W))
  have hop (B : Circuit gates12 N) :
      CleanOn (op B) ((ctrlSel B.unitary B.unitary).submatrix (flagEquiv N) (flagEquiv N)) := by
    have H := prefix_clean (a := W) (B.map (Thm49Primitives.GateApp.mapWires (frontEmb N 1)))
    rw [payload_op] at H
    exact H
  have htag (B : Circuit gates12 N) (hB : TagOn q pre B) : TagOn q pre2 (op B) :=
    prefix_tag _ _ (prefix_tag _ _ hB)
  let Ainv : Circuit gates12 N := A.reverse.map Thm49Primitives.GateApp.adj
  have hinv : Ainv.unitary = star A.unitary := invert_eq A
  have hAI : TagOn q pre Ainv := by
    intro y z h
    rw [hinv,Matrix.star_apply,hA z y (Ne.symm h),star_zero]
  let rotMat (j : Fin n) :=
    if (n-1-j.val)%2 = 0 then
      ctrlSel (phaseRefl (Φ j) (outputProj q a)) (phaseRefl (-(Φ j)) (outputProj q a))
    else ctrlSel (phaseRefl (Φ j) (inputProj q a)) (phaseRefl (-(Φ j)) (inputProj q a))
  have H (j : Fin n) : ∃ C : Circuit gates12 (N+1+W), C.size ≤ 12*(q+a+1)+1 ∧
      CleanOn C ((rotMat j).submatrix (flagEquiv N) (flagEquiv N)) ∧ TagOn q pre2 C := by
    by_cases hj : (n-1-j.val)%2 = 0
    · obtain ⟨C,hC,hClean,hTag⟩ := projector_test_output q a W hW (Φ j)
      exact ⟨C,by omega,by simpa [rotMat,hj] using hClean,he.symm ▸ hTag⟩
    · obtain ⟨C,hC,hClean,hTag⟩ := projector_test_input q a W hW (Φ j)
      exact ⟨C,hC,by simpa [rotMat,hj] using hClean,he.symm ▸ hTag⟩
  choose L hL hLC hLT using H
  let B (j : Fin n) : Circuit gates12 N := if (n-1-j.val)%2 = 0 then A else Ainv
  let Do (j : Fin n) := op (B j) ++ L j
  let M (j : Fin n) := rotMat j * ctrlSel (B j).unitary (B j).unitary
  have ht (j : Fin n) : TagOn q pre (B j) := by
    unfold B
    split_ifs
    · exact hA
    · exact hAI
  have hc (j : Fin n) : CleanOn (Do j) ((M j).submatrix (flagEquiv N) (flagEquiv N)) := by
    have H := clean_comp (hop (B j)) (hLC j)
    rw [Matrix.submatrix_mul_equiv] at H
    exact H
  have hsize (j : Fin n) : (Do j).size ≤ A.size+12*(q+a+1)+1 := by
    have HB : (B j).size = A.size := by
      unfold B Ainv
      split_ifs <;> simp [Circuit.size]
    unfold Do op
    simp only [Circuit.size,List.length_append,List.length_map] at HB ⊢
    have H := hL j
    simp only [Circuit.size] at H
    omega
  refine ⟨(List.ofFn Do).reverse.flatten,sequence_size Do _ hsize,?_,?_⟩
  · have H := clean_ofFn Do (fun j => (M j).submatrix (flagEquiv N) (flagEquiv N)) hc
    rw [List.ofFn_comp' M (fun U => U.submatrix (flagEquiv N) (flagEquiv N)),reindex_prod] at H
    have E : X = (List.ofFn M).prod := by
      unfold X
      rw [oscillator_qsvt_controlled_schedule]
      congr 2
      funext j
      unfold M rotMat B
      split_ifs <;> simp [hinv,Matrix.star_eq_conjTranspose]
    rw [E]
    exact H
  · rw [← he]
    apply tag_seq
    intro C hC
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hC
    exact tag_comp (htag (B j) (ht j)) (hLT j)

open Polynomial
open scoped InnerProductSpace
private def appendSplit (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private theorem tagged_norm_sq (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
    ‖tagged‖^2 = ‖u‖^2 := by
  classical
  intro tagged
  let z₀ : Qubits a := fun _ => false
  let e := (appendSplit q (q+a)).trans
    (Equiv.prodCongr (Equiv.refl (Qubits q)) (appendSplit q a))
  have entry (r x : Qubits q) (y : Qubits a) :
      ‖tagged (e.symm (r,x,y))‖^2 =
        if r = natToBits q k then (if y = z₀ then ‖u x‖^2 else 0) else 0 := by
    change ‖(if Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x y) (Fin.natAdd q (Fin.natAdd q j)) = false)
          then u (fun j => Fin.append r (Fin.append x y) (Fin.natAdd q (j.castAdd a))) else 0)‖^2 = _
    have hr : Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = r := by
      funext j
      exact Fin.append_left _ _ _
    rw [hr]
    simp only [Fin.append_right, Fin.append_left]
    have hy : (∀ j : Fin a, y j = false) ↔ y = z₀ :=
      ⟨fun h => funext h, fun h j => congrFun h j⟩
    by_cases hr : r = natToBits q k <;> by_cases hy' : y = z₀ <;>
      simp [hr,hy',hy,z₀]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp e.symm (fun i => ‖tagged i‖^2), Fintype.sum_prod_type]
  change (∑ r : Qubits q, ∑ xy : Qubits q × Qubits a, ‖tagged (e.symm (r,xy))‖^2) = _
  simp_rw [Fintype.sum_prod_type, entry]
  rw [Finset.sum_eq_single (natToBits q k)]
  · simp
  · intro r _ hr
    simp [hr]
  · simp


private theorem tag_norm (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    ‖qhtTagOutput q a k u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tagged_norm_sq q a k u)

private theorem tag_smul (q a k : ℕ) (r : ℂ) (u : EuclideanSpace ℂ (Qubits q)) :
    qhtTagOutput q a k (r • u) = r • qhtTagOutput q a k u := by
  ext z
  change (if _ then r*u _ else 0) = r*(if _ then u _ else 0)
  split_ifs <;> simp

private theorem tag_sub (q a k : ℕ) (u v : EuclideanSpace ℂ (Qubits q)) :
    qhtTagOutput q a k (u-v) = qhtTagOutput q a k u - qhtTagOutput q a k v := by
  ext z
  change (if _ then u _ - v _ else 0) = (if _ then u _ else 0) - (if _ then v _ else 0)
  split_ifs <;> simp

private noncomputable def plusScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private noncomputable def plusVec {I : Type*} (v : I → ℂ) : Fin 2 × I → ℂ :=
  fun i => plusScale*v i.2

private theorem plus_ket_action {I : Type*} [Fintype I] (P : Matrix I I ℂ) (v : I → ℂ) :
    plusKet P *ᵥ v = plusVec (P *ᵥ v) := by
  ext i
  change (∑ j, plusScale * P i.2 j * v j) = plusScale*(∑ j, P i.2 j*v j)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private noncomputable def plusRead {I : Type*} (x : Fin 2 × I → ℂ) : I → ℂ :=
  fun j => plusScale*(x (0,j)+x (1,j))

private theorem plus_bra_action {I : Type*} [Fintype I] (Q : Matrix I I ℂ) (x : Fin 2 × I → ℂ) :
    plusBra Q *ᵥ x = Q *ᵥ plusRead x := by
  ext i
  change (∑ p : Fin 2 × I, plusScale*Q i p.2*x p) =
    ∑ j : I, Q i j*(plusScale*(x (0,j)+x (1,j)))
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  ring

theorem oscillator_qsvt_readout {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ)
    (u v : I → ℂ) (z : ℂ)
    (hu : star u ⬝ᵥ u = 1) (hq : Qᴴ *ᵥ u = u) (hp : P *ᵥ v = v)
    (hW : (plusBra Q * W * plusKet P) *ᵥ v = z • u) :
    star u ⬝ᵥ plusRead (W *ᵥ plusVec v) = z := by
  have H := congrArg (fun x => star u ⬝ᵥ x) hW
  rw [← mulVec_mulVec,← mulVec_mulVec,plus_ket_action,hp,plus_bra_action] at H
  have h : star u ᵥ* Q = star u := by
    have H := congrArg star hq
    simpa only [star_mulVec,conjTranspose_conjTranspose] using H
  rwa [dotProduct_mulVec,h,dotProduct_smul,hu,smul_eq_mul,mul_one] at H

theorem oscillator_rank_one_tag_singular_pair
    {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (e : T ↪ I) (tag : I → T) (B : Matrix I I ℂ)
    (hcol : ∀ i j, j ∉ Set.range e → B i j = 0)
    (htag : ∀ (i : I) (j : T), tag i ≠ j → B i (e j) = 0)
    (j : T) (s : ℝ) (hs : 0 < s) (hS : ∑ i : I, ‖B i (e j)‖^2 = s^2) :
    let v := Pi.single (e j) (1:ℂ)
    let u := fun i : I => (s:ℂ)⁻¹*B i (e j)
    B *ᵥ v = (s:ℂ) • u ∧ Bᴴ *ᵥ u = (s:ℂ) • v := by
  classical
  intro v u
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  constructor
  · ext i
    change (∑ l : I, B i l * (Pi.single (e j) (1:ℂ) : I → ℂ) l) =
      (s:ℂ)*((s:ℂ)⁻¹*B i (e j))
    rw [← mul_assoc,mul_inv_cancel₀ hsc,one_mul]
    simp [Pi.single_apply, mul_ite,eq_comm]
  · ext l
    change (∑ i : I, star (B i l)*((s:ℂ)⁻¹*B i (e j))) =
      (s:ℂ)*(Pi.single (e j) (1:ℂ) : I → ℂ) l
    by_cases h : l = e j
    · subst l
      rw [Pi.single_eq_same,mul_one]
      calc
        _ = (s:ℂ)⁻¹*(∑ i : I, star (B i (e j))*B i (e j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (s:ℂ)⁻¹*((∑ i : I, ‖B i (e j)‖^2 : ℝ):ℂ) := by
          push_cast
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          let z : ℂ := B i (e j)
          change star z*z = (‖z‖:ℂ)^2
          rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq]
          exact Complex.normSq_eq_conj_mul_self.symm
        _ = _ := by
          rw [hS,Complex.ofReal_pow,pow_two,← mul_assoc,inv_mul_cancel₀ hsc,one_mul]
    · rw [Pi.single_eq_of_ne h,mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hl : l ∈ Set.range e
      · obtain ⟨k,rfl⟩ := hl
        have hk : k ≠ j := fun H => h (congrArg e H)
        by_cases ht : tag i = j
        · rw [htag i k (ht.trans_ne hk.symm),star_zero,zero_mul]
        · rw [htag i j ht,mul_zero,mul_zero]
      · rw [hcol i l hl,star_zero,zero_mul]

private theorem qsvt_tag_pair {q a : ℕ} (A : Circuit gates12 (q+(q+a))) (hA : qhtPreservesTag A)
    (k : ℕ) (hk : 0 < ‖qhtGoodSamples A k‖) :
    let s := ‖qhtGoodSamples A k‖
    let u := qhtTagOutput q a k (((s:ℂ)⁻¹) • qhtGoodSamples A k)
    let v := qhtTagInput q a k
    let B := outputProj q a*A.unitary*inputProj q a
    B *ᵥ v.ofLp = (s:ℂ) • u.ofLp ∧ Bᴴ *ᵥ u.ofLp = (s:ℂ) • v.ofLp := by
  intro s u v B
  have ha (i j : Qubits (q+(q+a))) (hj : j ∉ Set.range (entryTag q a)) : B i j = 0 := by
    unfold B
    rw [tagged_block_entry]
    exact if_neg (fun H => hj ((input_iff_range _).mp H.2))
  have hb (i : Qubits (q+(q+a))) (j : Qubits q) (h : baseTag i ≠ j) : B i (entryTag q a j) = 0 := by
    unfold B
    rw [tagged_block_entry]
    split_ifs
    · apply hA
      have H : entryTag q a j ∘ Fin.castAddEmb (q+a) = j := by
        funext i
        exact Fin.append_left j (fun _ : Fin (q+a) => false) i
      rw [H]
      exact h
    · rfl
  have hs : ∑ i : Qubits (q+(q+a)), ‖B i (entryTag q a (natToBits q k))‖^2 = s^2 := by
    have H := EuclideanSpace.norm_sq_eq (qhtTagOutput q a k (qhtGoodSamples A k))
    rw [tag_norm] at H
    simpa only [s,← selected_column A hA k] using H.symm
  have H := oscillator_rank_one_tag_singular_pair (entryTag q a) baseTag B ha hb (natToBits q k) s hk hs
  have Hu : u.ofLp = (fun i => (s:ℂ)⁻¹ * B i (entryTag q a (natToBits q k))) := by
    unfold u
    rw [tag_smul]
    simp only [WithLp.ofLp_smul,← selected_column A hA k]
    rfl
  rw [Hu]
  exact H

private theorem qsvt_tag_overlap {q a : ℕ} (A : Circuit gates12 (q+(q+a))) (hA : qhtPreservesTag A)
    (m : ℕ) (p : ℝ[X]) (hp : p.natDegree = 2*m+1) (hpar : HasParity (p.map Complex.ofRealHom) (2*m+1))
    (hbd : ∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) :
    let N := q+(q+a)
    ∃ Φ : Fin (2*m+1) → ℝ, ∀ k : ℕ, 0 < ‖qhtGoodSamples A k‖ →
      let X := ctrlSel (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) Φ)
        (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) (-Φ))
      let s := ‖qhtGoodSamples A k‖
      let u := qhtTagOutput q a k (((s:ℂ)⁻¹) • qhtGoodSamples A k)
      let v := qhtTagInput q a k
      let result : Qubits N → ℂ := plusRead (X *ᵥ plusVec v.ofLp)
      star u.ofLp ⬝ᵥ result = ((p.eval s:ℝ):ℂ) := by
  intro N
  let U := A.unitary
  let P := inputProj q a
  let Q := outputProj q a
  have hU := circuit_unitary_mem_unitaryGroup A
  have hP : IsStarProjection P := projector_of_mask (inGood q a)
  have hQ : IsStarProjection Q := projector_of_mask (outGood q a)
  obtain ⟨S,_,_⟩ := definition_11_svd_exists U P Q hU hP hQ
  obtain ⟨Φ,hΦ⟩ := corollary_18 U P Q hU hP hQ (2*m+1) (by omega) p hp hpar hbd
  refine ⟨Φ,?_⟩
  intro k hk X s u v result
  have hOdd : Odd (2*m+1) := ⟨m,by ring⟩
  have h := (hΦ S).1 hOdd
  have hPair := qsvt_tag_pair A hA k hk
  have hSVT := qht_svt_singular_pair S (fun x => ((p.eval x:ℝ):ℂ)) hk v.ofLp u.ofLp hPair.1 hPair.2
  have hX : (plusBra Q * X * plusKet P) *ᵥ v.ofLp = ((p.eval s:ℝ):ℂ) • u.ofLp := by
    change (plusBra Q * _ * plusKet P) *ᵥ _ = _
    rw [← h]
    exact hSVT
  have hQfix : Qᴴ *ᵥ u.ofLp = u.ofLp := by
    have he := hQ.isSelfAdjoint
    rw [← Matrix.star_eq_conjTranspose,he]
    ext z
    unfold Q outputProj
    simp only [Matrix.mulVec_diagonal]
    unfold u qhtTagOutput
    change (if outGood q a z then (1:ℂ) else 0)*_ = _
    by_cases H : outGood q a z
    · rw [if_pos H,one_mul]
    · have H' : ¬(z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
          ∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) := fun h => H h.2
      rw [if_neg H]
      simp only [WithLp.ofLp_toLp,if_neg H',zero_mul]
  have hPfix : P *ᵥ v.ofLp = v.ofLp := by
    ext z
    unfold P inputProj
    simp only [Matrix.mulVec_diagonal]
    let e := entryTag q a (natToBits q k)
    change (if inGood q a z then (1:ℂ) else 0)*(Pi.single e (1:ℂ) : Qubits N → ℂ) z = (Pi.single e (1:ℂ) : Qubits N → ℂ) z
    by_cases he : z = e
    · subst z
      rw [if_pos ((input_iff_range _).mpr (Set.mem_range_self _)),one_mul]
    · simp [Pi.single_apply,he]
  have hNorm : ‖u‖ = 1 := by
    unfold u
    rw [tag_norm,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    exact inv_mul_cancel₀ hk.ne'
  have hu : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have H := EuclideanSpace.norm_sq_eq u
    rw [hNorm,one_pow] at H
    change ∑ i, star (u i)*u i = _
    have E (w : ℂ) : star w*w = (‖w‖^2:ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Complex.normSq_eq_conj_mul_self.symm
    simp_rw [E,← Complex.ofReal_sum,← H]
    rfl
  exact oscillator_qsvt_readout P Q X u.ofLp v.ofLp ((p.eval s:ℝ):ℂ) hu hQfix hPfix hX

private noncomputable def modelH {I : Type*} [DecidableEq I] : Matrix (Fin 2×I) (Fin 2×I) ℂ :=
  fun y z => if y.2 = z.2 then hadamard (decide (y.1=1)) (decide (z.1=1)) else 0

private noncomputable def signalZero {I : Type*} (v : I → ℂ) : Fin 2×I → ℂ :=
  fun y => if y.1 = 0 then v y.2 else 0

private theorem modelH_physical (N : ℕ) :
    flagHadMatrix N = (modelH (I := Qubits N)).submatrix (flagEquiv N) (flagEquiv N) := by
  ext y z
  have H (x : Qubits (N+1)) : decide ((flagEquiv N x).1 = 1) = x (Fin.last N) := by
    cases h : x (Fin.last N) <;> simp [flagEquiv,h]
  simp [flagHadMatrix, modelH,flagEquiv,H]

private theorem modelH_flat {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℂ) :
    modelH *ᵥ signalZero v = plusVec v := by
  ext ⟨b,i⟩
  change (∑ j : Fin 2 × I, modelH (b,i) j * signalZero v j) = _
  rw [Fintype.sum_prod_type_right]
  change (∑ j : I, ∑ b' : Fin 2,
      (if i = j then hadamard (decide (b=1)) (decide (b'=1)) else 0) *
        (if b'=0 then v j else 0)) = _
  rw [Finset.sum_eq_single i]
  · fin_cases b <;> simp [Fin.sum_univ_two,QAlgorithms.hadamard,plusVec,plusScale,div_eq_mul_inv]
  · intro j _ hj
    simp [hj.symm]
  · simp

private theorem modelH_read {I : Type*} [Fintype I] [DecidableEq I] (x : Fin 2×I → ℂ) (i : I) :
    (modelH *ᵥ x) (0,i) = plusRead x i := by
  change (∑ j : Fin 2 × I, modelH (0,i) j * x j) = _
  rw [Fintype.sum_prod_type_right]
  change (∑ j : I, ∑ b' : Fin 2, (if i=j then hadamard false (decide (b'=1)) else 0)*x (b',j)) = _
  rw [Finset.sum_eq_single i]
  · simp [Fin.sum_univ_two,QAlgorithms.hadamard,plusRead,plusScale,div_eq_mul_inv,mul_add]
  · intro j _ hj
    simp [hj.symm]
  · simp

private theorem clean_column {N W : ℕ} (C : Circuit gates12 (N+W))
    (M : Matrix (Qubits N) (Qubits N) ℂ) (hC : CleanOn C M) (y z : Qubits N) :
    act C.unitary (ket (cleanWord (a := W) z)) (cleanWord y) = M y z := by
  classical
  have H : act C.unitary (ket (cleanWord (a := W) z)) (cleanWord y) =
      C.unitary (cleanWord y) (cleanWord z) := by
    change (∑ i, C.unitary (cleanWord y) i * (ket (cleanWord z) : EuclideanSpace ℂ _) i) = _
    simp [ket,mul_ite]
  rw [H,hC]
  have hw : ∀ j : Fin W, (cleanWord y) (Fin.natAdd N j) = false := fun j => Fin.append_right _ _ _
  rw [if_pos hw]
  change M (Fin.append y (fun _ : Fin W => false) ∘ Fin.castAddEmb W) z = _
  rw [trace_front]

private theorem clean_signal_col {N W : ℕ} (C : Circuit gates12 (N+1+W))
    (X : Matrix (Fin 2×Qubits N) (Fin 2×Qubits N) ℂ)
    (hC : CleanOn C ((modelH*X*modelH).submatrix (flagEquiv N) (flagEquiv N))) (y z : Qubits N) :
    act C.unitary (ket (cleanWord (a := W) (Fin.snoc z false))) (cleanWord (Fin.snoc y false)) =
      plusRead (X *ᵥ plusVec (fun i => if i = z then 1 else 0)) y := by
  classical
  rw [clean_column C _ hC, Matrix.submatrix_apply]
  have H (z : Qubits N) : flagEquiv N (Fin.snoc (α := fun _ => Bool) z false) = (0,z) := by
    simp [flagEquiv,Fin.snoc_last,Fin.init_snoc]
  rw [H,H]
  let v : Qubits N → ℂ := fun i => if i=z then 1 else 0
  have he (M : Matrix (Fin 2×Qubits N) (Fin 2×Qubits N) ℂ) :
      M (0,y) (0,z) = (M *ᵥ signalZero v) (0,y) := by
    change M (0,y) (0,z) =
      ∑ i : Fin 2×Qubits N, M (0,y) i*(if i.1 = 0 then if i.2 = z then 1 else 0 else 0)
    rw [Finset.sum_eq_single (0,z)]
    · simp
    · rintro ⟨i,j⟩ _ h
      by_cases hi : i=0
      · have hj : j ≠ z := fun H => h (Prod.ext hi H)
        simp [hi,hj]
      · simp [hi]
    · simp
  rw [he (modelH * X * modelH),← mulVec_mulVec,← mulVec_mulVec,modelH_flat,modelH_read]

private def encodedWord (n q : ℕ) (t x : Qubits q) (i : Fin n) : Bool :=
  if h : i.val < q then t ⟨i.val,h⟩
  else if h' : i.val < q+q then x ⟨i.val-q,by omega⟩
  else false

private theorem tagged_word (q a : ℕ) (t x : Qubits q) :
    Fin.append t (Fin.append x (fun _ : Fin a => false)) = encodedWord (q+(q+a)) q t x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,encodedWord,dif_pos (by simpa using j.isLt)]
    rfl
  · rw [Fin.append_right]
    refine Fin.addCases (fun p => ?_) (fun p => ?_) j
    · rw [Fin.append_left,encodedWord]
      simp only [Fin.val_natAdd,Fin.val_castAdd]
      rw [dif_neg (by omega),dif_pos (by have := p.isLt; omega)]
      congr 1
      apply Fin.ext
      change p.val = q + p.val - q
      omega
    · rw [Fin.append_right,encodedWord]
      simp only [Fin.val_natAdd]
      rw [dif_neg (by omega),dif_neg (by omega)]

private theorem tagged_zero_word (q a : ℕ) (t : Qubits q) :
    Fin.append t (fun _ : Fin (q+a) => false) =
      encodedWord (q+(q+a)) q t (fun _ : Fin q => false) := by
  rw [← tagged_word]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (Fin.append_left (fun _ : Fin q => false) (fun _ : Fin a => false) i).symm
  · exact (Fin.append_right (fun _ : Fin q => false) (fun _ : Fin a => false) i).symm

private theorem signal_clean_word (q a W : ℕ) (t x : Qubits q) :
    cleanWord (a := W) (Fin.snoc (α := fun _ => Bool)
      (Fin.append t (Fin.append x (fun _ : Fin a => false))) false) =
      encodedWord (q+(q+a)+1+W) q t x := by
  rw [tagged_word]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Fin.append (Fin.snoc (α := fun _ => Bool) _ false) _ (i.castAdd W) = _
    rw [Fin.append_left]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last,encodedWord]
      simp only [Fin.val_castAdd,Fin.val_last]
      rw [dif_neg (by omega),dif_neg (by omega)]
    · rw [Fin.snoc_castSucc]
      rfl
  · change Fin.append (Fin.snoc (α := fun _ => Bool) _ false) _ (Fin.natAdd _ i) = _
    rw [Fin.append_right,encodedWord]
    simp only [Fin.val_natAdd]
    rw [dif_neg (by omega),dif_neg (by omega)]

private theorem tag_inner {q a : ℕ} (u : EuclideanSpace ℂ (Qubits q))
    (v : EuclideanSpace ℂ (Qubits (q+(q+a)))) (k : ℕ) :
    ⟪v,qhtTagOutput q a k u⟫_ℂ =
      ∑ x : Qubits q, star (v (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false)))) * u x := by
  classical
  let e := (productWord q (q+a)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Qubits q)) (productWord q a).symm)
  have he (r x : Qubits q) (w : Qubits a) :
      qhtTagOutput q a k u (e.symm (r,x,w)) =
        if r = natToBits q k then (if w = (fun _ => false) then u x else 0) else 0 := by
    change (if Fin.append r (Fin.append x w) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x w) (Fin.natAdd q (Fin.natAdd q j)) = false)
          then u (fun j => Fin.append r (Fin.append x w) (Fin.natAdd q (j.castAdd a))) else 0) = _
    rw [trace_front]
    simp only [Fin.append_right,Fin.append_left]
    have H : (∀ j, w j = false) ↔ w = fun _ => false :=
      ⟨fun h => funext h,fun h j => congrFun h j⟩
    by_cases hr : r = natToBits q k <;> by_cases hw : w = (fun _ => false) <;> simp [H,hr,hw]
  rw [PiLp.inner_apply,← Equiv.sum_comp e.symm (fun j => ⟪v j, qhtTagOutput q a k u j⟫_ℂ),Fintype.sum_prod_type]
  have hi (r x : Qubits q) (w : Qubits a) :
      ⟪v (e.symm (r,x,w)), qhtTagOutput q a k u (e.symm (r,x,w))⟫_ℂ =
        if r = natToBits q k then
          if w = (fun _ : Fin a => false) then star (v (e.symm (r,x,w))) * u x else 0
        else 0 := by
    rw [he, RCLike.inner_apply']
    split_ifs <;> simp
  simp_rw [Fintype.sum_prod_type,hi]
  rw [Finset.sum_eq_single (natToBits q k)]
  · simp
    rfl
  · intro j _ hj
    simp [hj]
  · simp

private theorem embed_full_apply {N N' : ℕ} (he : N=N') (C : Circuit gates12 N)
    (y z : Qubits N') :
    act (Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires (finCongr he).toEmbedding))) (ket z) y =
      act C.unitary (ket (z ∘ finCongr he)) (y ∘ finCongr he) := by
  classical
  have H {n : ℕ} (C : Circuit gates12 n) (y z : Qubits n) :
      act C.unitary (ket z) y = C.unitary y z := by
    change (∑ j, C.unitary y j * (ket z : EuclideanSpace ℂ _) j) = C.unitary y z
    simp [ket,mul_ite]
  rw [H,H,map_unitary,embedOp,Matrix.of_apply]
  have h : ∀ i ∉ Set.range (finCongr he).toEmbedding, y i = z i :=
    fun i hi => (hi ((finCongr he).surjective i)).elim
  rw [if_pos h]
  rfl

private theorem embed_full_tag {q N N' : ℕ} (he : N=N') (C : Circuit gates12 N)
    (e : Fin q ↪ Fin N) (hC : TagOn q e C) :
    TagOn q (e.trans (finCongr he).toEmbedding)
      (C.map (Thm49Primitives.GateApp.mapWires (finCongr he).toEmbedding)) := by
  intro y z h
  rw [map_unitary,embedOp,Matrix.of_apply]
  split_ifs
  · exact hC _ _ h
  · rfl

theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (q a : ℕ) (A : Circuit gates12 (q+(q+a))), qhtPreservesTag A →
      ∀ (m : ℕ) (p : ℝ[X]), p.natDegree = 2*m+1 →
      HasParity (p.map Complex.ofRealHom) (2*m+1) →
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) →
      ∃ a₀ : ℕ, ∀ a' : ℕ, a₀ ≤ a' →
        ∃ P : Circuit gates12 (q+(q+a')),
          (P.size:ℝ) ≤ K*(m+1)*(A.size+2*q+a+1) ∧ qhtPreservesTag P ∧
          ∀ k : ℕ, k < 2^q → 0 < ‖qhtGoodSamples A k‖ →
            (⟪act P.unitary (qhtTagInput q a' k),
                qhtTagOutput q a' k (((‖qhtGoodSamples A k‖:ℂ)⁻¹) • qhtGoodSamples A k)⟫_ℂ).re =
              p.eval ‖qhtGoodSamples A k‖ := by
  classical
  refine ⟨30,by norm_num,?_⟩
  intro q a A hA m p hp hpar hbd
  obtain ⟨Φ,hΦ⟩ := qsvt_tag_overlap A hA m p hp hpar hbd
  let N := q+(q+a)
  let a₀ := a+1+(q+a)
  refine ⟨a₀,?_⟩
  intro a' hActive
  let W := a'-(a+1)
  have hW : q+a ≤ W := by dsimp [a₀,W] at *; omega
  have he : N+1+W = q+(q+a') := by dsimp [N,W,a₀] at *; omega
  obtain ⟨S,hS,hScl,hSt⟩ := clean_amplification_sequence q a W hW A hA Φ
  obtain ⟨H,hHs,hHu,hHt⟩ := flag_hadamard_exists N
  let H' : Circuit gates12 (N+1+W) := H.map (Thm49Primitives.GateApp.mapWires (frontEmb (N+1) W))
  let C := H'++S++H'
  let X := ctrlSel (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) Φ)
    (altPhaseSeq A.unitary (inputProj q a) (outputProj q a) (-Φ))
  have hHcl : CleanOn H' ((modelH (I := Qubits N)).submatrix (flagEquiv N) (flagEquiv N)) := by
    rw [← modelH_physical,← hHu]
    exact prefix_clean H
  have hCcl : CleanOn C ((modelH*X*modelH).submatrix (flagEquiv N) (flagEquiv N)) := by
    have H := clean_comp (clean_comp hHcl hScl) hHcl
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv] at H
    simpa only [C,X,List.append_assoc,Matrix.mul_assoc] using H
  let e : Fin q ↪ Fin (N+1+W) := ⟨Fin.castLE (show q ≤ N+1+W by dsimp [N]; omega),Fin.castLE_injective _⟩
  let e₀ : Fin q ↪ Fin N := Fin.castAddEmb (q+a)
  have htt := prefix_tag (a := W) H (e₀.trans (frontEmb N 1)) (hHt q e₀)
  have he' : (e₀.trans (frontEmb N 1)).trans (frontEmb (N+1) W) = e :=
    Function.Embedding.ext (fun i => Fin.ext rfl)
  have hHt' : TagOn q e H' := he' ▸ htt
  have hCt : TagOn q e C := tag_comp (tag_comp hHt' hSt) hHt'
  let P : Circuit gates12 (q+(q+a')) :=
    C.map (Thm49Primitives.GateApp.mapWires (finCongr he).toEmbedding)
  have heP : e.trans (finCongr he).toEmbedding = Fin.castAddEmb (q+a') :=
    Function.Embedding.ext (fun i => Fin.ext rfl)
  have hPt := embed_full_tag he C e hCt
  rw [heP] at hPt
  refine ⟨P,?_,hPt,?_⟩
  · have hSz : P.size ≤ 30*(m+1)*(A.size+2*q+a+1) := by
      have hH' : H'.size = 1 := by simpa [H',Circuit.size] using hHs
      have H : P.size = S.size+2 := by
        unfold P
        simp only [Circuit.size,List.length_map]
        unfold C
        simp only [List.length_append]
        change H'.size + S.size + H'.size = S.size + 2
        omega
      rw [H]
      let B := A.size+2*q+a+1
      have hB : 1 ≤ B := by dsimp [B]; omega
      have hD : A.size+12*(q+a+1)+1 ≤ 13*B := by dsimp [B]; omega
      have H' := Nat.mul_le_mul (show 2*m+1 ≤ 2*(m+1) by omega) hD
      have H'' : 1 ≤ (m+1)*B := Nat.mul_le_mul (show 1 ≤ m+1 by omega) hB
      exact (Nat.add_le_add_right hS _).trans (by nlinarith)
    exact_mod_cast hSz
  · intro k _ hPos
    let u : EuclideanSpace ℂ (Qubits q) := ((‖qhtGoodSamples A k‖:ℂ)⁻¹) • qhtGoodSamples A k
    let z := entryTag q a (natToBits q k)
    let v : EuclideanSpace ℂ (Qubits N) :=
      WithLp.toLp 2 (plusRead (X *ᵥ plusVec (fun i => if i=z then 1 else 0)))
    have hcolumn (x : Qubits q) :
        act P.unitary (qhtTagInput q a' k)
          (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a' => false))) =
          v (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false))) := by
      unfold P qhtTagInput
      rw [embed_full_apply]
      have h1 : Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a' => false)) ∘ finCongr he =
          cleanWord (a := W) (Fin.snoc (α := fun _ => Bool)
            (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false))) false) := by
        rw [tagged_word,signal_clean_word]
        rfl
      have h2 : Fin.append (natToBits q k) (fun _ : Fin (q+a') => false) ∘ finCongr he =
          cleanWord (a := W) (Fin.snoc (α := fun _ => Bool) z false) := by
        unfold z
        have hz : entryTag q a (natToBits q k) =
            Fin.append (natToBits q k) (Fin.append (fun _ : Fin q => false) (fun _ : Fin a => false)) :=
          (tagged_zero_word q a _).trans (tagged_word q a _ _).symm
        rw [tagged_zero_word, hz, signal_clean_word]
        rfl
      rw [h1,h2,clean_signal_col C X hCcl]
    have hx : ⟪act P.unitary (qhtTagInput q a' k),qhtTagOutput q a' k u⟫_ℂ =
        ⟪v,qhtTagOutput q a k u⟫_ℂ := by
      rw [tag_inner,tag_inner]
      simp_rw [hcolumn]
    have Hbase := hΦ k hPos
    have hv : (fun i => if i=z then (1:ℂ) else 0) = (qhtTagInput q a k).ofLp := by
      funext i
      unfold qhtTagInput
      change (if i=z then 1 else 0) = (Pi.single z 1 : Qubits N → ℂ) i
      simp [Pi.single_apply]
    have heq : ⟪qhtTagOutput q a k u,v⟫_ℂ = ((p.eval ‖qhtGoodSamples A k‖:ℝ):ℂ) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply']
      change (star (qhtTagOutput q a k u).ofLp ⬝ᵥ v.ofLp) = _
      unfold v
      rw [hv]
      exact Hbase
    change (⟪act P.unitary (qhtTagInput q a' k),qhtTagOutput q a' k u⟫_ℂ).re = _
    rw [hx]
    have hr := inner_re_symm (𝕜 := ℂ) v (qhtTagOutput q a k u)
    change (⟪v,qhtTagOutput q a k u⟫_ℂ).re = (⟪qhtTagOutput q a k u,v⟫_ℂ).re at hr
    rw [hr,heq,Complex.ofReal_re]
