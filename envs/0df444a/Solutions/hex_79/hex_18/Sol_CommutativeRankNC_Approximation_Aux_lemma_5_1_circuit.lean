-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.lemma_5_1_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:46:26.748119+00:00
-- url     : https://prove2.me/submissions/28593a1d-840c-4f85-b8a6-9f64579151a5

import Definitions.hex_8b.hex_c0.Def_CommutativeRankNC_Approximation_UC_PrintB
import Definitions.hex_20.hex_9a.Def_CommutativeRankNC_Approximation_ConstC
import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open KarpLiptonOM
theorem decls_get (P : Prog) (b : ℕ) (hb : b < P.decls.length) : P.decls[b]? = some (declAt P b) := by
  rw [declAt_eq P b hb, List.getElem?_eq_getElem hb]
theorem resolve_arr (P : Prog) (N a cur : ℕ) (σ : List ℕ) (b : ℕ) (es : List E)
    (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) (es.map (E.eval N σ)) ((declAt P b).dimsN N))
    (hord : b < a ∨ (b = a ∧ lin ((declAt P b).dimsN N) (es.map (E.eval N σ)) < cur)) :
    (Ref.arr b es).resolve P N a cur σ =
      some (offN P N b + lin ((declAt P b).dimsN N) (es.map (E.eval N σ))) := by
  simp only [Ref.resolve, decls_get P b hb]
  rw [if_pos ⟨hidx, hord⟩]
theorem resolve_inp (P : Prog) (N a cur : ℕ) (σ : List ℕ) (e : E) (he : e.eval N σ < N) :
    (Ref.inp e).resolve P N a cur σ = some (e.eval N σ) := by
  simp [Ref.resolve, he]
theorem wv_arr (P : Prog) (x : List Bool) (b : ℕ) (idx : List ℕ) (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P b).dimsN x.length)) :
    (wires P x).getD (offN P x.length b + lin ((declAt P b).dimsN x.length) idx) false =
      val P x b idx := wires_arr_proof P x b idx hb hidx
theorem wv_inp (P : Prog) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (wires P x).getD w false = x.getD w false := wires_input_proof P x w hw
theorem refDep_arr_le (P : Prog) (N a cur : ℕ) (σ : List ℕ) (b : ℕ) (es : List E)
    (hb : b < P.decls.length) :
    refDep P N a cur σ (.arr b es) ≤ dep P N b (es.map (E.eval N σ)) := by
  unfold refDep
  cases h : (Ref.arr b es).resolve P N a cur σ with
  | none => exact Nat.zero_le _
  | some w =>
    simp only [Ref.resolve, decls_get P b hb] at h
    split_ifs at h with hc
    injection h with h
    subst h
    dsimp only
    rw [depths_arr_proof P N b _ hb hc.1]
theorem refDep_inp (P : Prog) (N a cur : ℕ) (σ : List ℕ) (e : E) :
    refDep P N a cur σ (.inp e) = 0 := by
  unfold refDep
  cases h : (Ref.inp e).resolve P N a cur σ with
  | none => rfl
  | some w =>
    simp only [Ref.resolve] at h
    split_ifs at h with hc
    injection h with h
    subst h
    dsimp only
    exact depths_input_proof P N _ hc
theorem lin_single (d j : ℕ) : lin [d] [j] = j := by simp [lin]
theorem forall2_single (j d : ℕ) : List.Forall₂ (· < ·) [j] [d] ↔ j < d := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact List.Forall₂.cons h List.Forall₂.nil
def constProg (lenE bE : E) : Prog :=
  ⟨[⟨[lenE], .ite (.c 0) bE (.const true) (.const false)⟩], 0⟩
theorem constProg_outSize (lenE bE : E) (N : ℕ) :
    outSize (constProg lenE bE) N = lenE.eval N [] := by
  simp [outSize, constProg, Decl.sizeN, Decl.dimsN]
theorem constProg_eval (lenE bE : E) (x : List Bool) :
    booleanEval (circuitOf (constProg lenE bE) x.length) x =
      (List.range (lenE.eval x.length [])).map (fun j => decide (0 < bE.eval x.length [j])) := by
  rw [booleanEval_circuitOf_proof, constProg_outSize]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hd : (declAt (constProg lenE bE) 0).dimsN x.length = [lenE.eval x.length []] := by
    simp [declAt, constProg, Decl.dimsN]
  have h0 : (constProg lenE bE).out = 0 := rfl
  have hoff : offN (constProg lenE bE) x.length 0 = x.length := by simp [offN]
  have := wv_arr (constProg lenE bE) x 0 [j] (by simp [constProg]) (by rw [hd, forall2_single]; exact hj)
  rw [hd, lin_single, hoff] at this
  rw [h0, hoff, this, val_unfold_proof _ _ 0 [j] (by simp [constProg])
    (by rw [hd, indices_mem_iff, forall2_single]; exact hj)]
  have hb : (declAt (constProg lenE bE) 0).body = .ite (.c 0) bE (.const true) (.const false) := by
    simp [declAt, constProg]
  rw [hb]
  simp only [bodyVal, E.eval]
  split_ifs with h <;> simp [h]
theorem constProg_depth (lenE bE : E) (N : ℕ) :
    circuitDepth (circuitOf (constProg lenE bE) N) ≤ 1 := by
  have := circuitDepth_circuitOf_le_proof (constProg lenE bE) N 0 ?_
  · simpa using this
  intro j hj
  rw [constProg_outSize] at hj
  have hd : (declAt (constProg lenE bE) 0).dimsN N = [lenE.eval N []] := by
    simp [declAt, constProg, Decl.dimsN]
  have h0 : (constProg lenE bE).out = 0 := rfl
  have e1 := depths_arr_proof (constProg lenE bE) N 0 [j] (by simp [constProg])
    (by rw [hd, forall2_single]; exact hj)
  rw [hd, lin_single] at e1
  rw [h0, e1]
  have := dep_unfold_le_proof (constProg lenE bE) N 0 [j] (by simp [constProg])
    (by rw [hd, indices_mem_iff, forall2_single]; exact hj)
  have hb : (declAt (constProg lenE bE) 0).body = .ite (.c 0) bE (.const true) (.const false) := by
    simp [declAt, constProg]
  rw [hb] at this
  simp only [bodyDep] at this
  split_ifs at this <;> omega
theorem constProg_bounded (lenE bE : E) (N B : ℕ)
    (h1 : N + lenE.eval N [] + 2 < B) (h2 : lenE.maxv N [] < B)
    (h3 : ∀ j < lenE.eval N [], bE.maxv N [j] < B) :
    BoundedBy (constProg lenE bE) N B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gatesN_length]; simpa [constProg, Decl.sizeN, Decl.dimsN] using h1
  · intro d hd e he
    simp [constProg] at hd; subst hd
    simp at he; subst he; exact h2
  · intro d hd k
    simp [constProg] at hd; subst hd
    rcases k with _ | k
    · simp [Decl.dimsN]; have := le_trans (CE.eval_le_maxv N lenE []) h2.le; omega
    · simp [Decl.dimsN]; omega
  · intro d hd idx hidx e he
    simp [constProg] at hd; subst hd
    simp [Decl.dimsN] at hidx
    rw [indices_mem_iff] at hidx
    cases hidx with
    | cons h1' h2' =>
      cases h2'
      simp [Body.exprs] at he
      rcases he with rfl | rfl
      · simp [E.maxv]; omega
      · exact h3 _ h1'
theorem logBound_pos (N : ℕ) : 1 ≤ logBound N := by unfold logBound; omega
theorem constProg_nc (lenE bE : E) (c : ℕ)
    (h1 : ∀ N, N + lenE.eval N [] + 2 < (N + 2) ^ c) (h2 : ∀ N, lenE.maxv N [] < (N + 2) ^ c)
    (h3 : ∀ N, ∀ j < lenE.eval N [], bE.maxv N [j] < (N + 2) ^ c) :
    BooleanNC 2 (circuitOf (constProg lenE bE)) := by
  apply PR.adl_nc_gen _ 2 c 1 one_pos (fun N => constProg_bounded _ _ _ _ (h1 N) (h2 N) (h3 N))
  intro N
  have := constProg_depth lenE bE N
  have h := logBound_pos N
  have : 1 ≤ logBound N ^ 2 := Nat.one_le_pow _ _ h
  omega
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
theorem flatMap_uniform {β : Type} (n m : ℕ) (g : ℕ → ℕ → β) :
    (List.range n).flatMap (fun a => (List.range m).map (g a)) =
      (List.range (n * m)).map (fun j => g (j / m) (j % m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi]; simp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
theorem finRange_map_eq {β : Type} (m : ℕ) (f : Fin m → β) (d : β) :
    (List.finRange m).map f = (List.range m).map (fun i => if h : i < m then f ⟨i, h⟩ else d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]
def sgLenE (t : ℕ) : E := .mul (.pow2 (.mul (rE .N) (.c t))) .N
def sgBitE (t : ℕ) : E := signSeedE .N (.c t) (.div (.v 0) .N) (.mod (.v 0) .N)
theorem sgLenE_eval (t N : ℕ) (σ : List ℕ) : (sgLenE t).eval N σ = seedCard N t * N := by
  simp only [sgLenE, E.eval, eval_rE]
  rw [seedCard, CN.fieldCard_pow]
theorem signTableCode_eq (m t : ℕ) :
    signTableCode m t = (List.range ((sgLenE t).eval m [])).map
      (fun j => decide (0 < (sgBitE t).eval m [j])) := by
  rw [sgLenE_eval, signTableCode, signList, List.flatMap_map]
  have : (fun a => (List.finRange m).map (signSeed m t a)) =
      fun a => (List.range m).map (fun i => if h : i < m then signSeed m t a ⟨i, h⟩ else false) :=
    funext fun a => finRange_map_eq m _ false
  rw [this, flatMap_uniform]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hj
    · exact h
  have hjm : j % m < m := Nat.mod_lt _ hm
  rw [dif_pos hjm]
  have := eval_signSeedE' m [j] (.N) (.c t) (.div (.v 0) .N) (.mod (.v 0) .N) (by simpa [E.eval] using hjm)
  simp only [sgBitE, this]
  simp only [E.eval, List.getD_cons_zero]
  split_ifs <;> simp_all
theorem pow_ge (N a : ℕ) : a < (N + 2) ^ a := by
  calc a < 2 ^ a := Nat.lt_two_pow_self
    _ ≤ (N + 2) ^ a := Nat.pow_le_pow_left (by omega) a
theorem seedCard_le (N t : ℕ) : seedCard N t ≤ (N + 2) ^ (2 * t) :=
  fieldCard_pow_le_poly N N t (by omega)
theorem sg_bounds (t N : ℕ) :
    N + (sgLenE t).eval N [] + 2 < (N + 2) ^ (2 * t + 10) ∧
    (sgLenE t).maxv N [] < (N + 2) ^ (2 * t + 10) ∧
    ∀ j < (sgLenE t).eval N [], (sgBitE t).maxv N [j] < (N + 2) ^ (2 * t + 10) := by
  set K := (N + 2) ^ (2 * t + 8) with hK
  have hS := seedCard_le N t
  have hK1 : (N + 2) ^ (2 * t) * (N + 2) ≤ K := by
    rw [← pow_succ]; exact poly_mono N (by omega)
  have hK2 : K * (N + 2) ^ 2 = (N + 2) ^ (2 * t + 10) := by rw [← pow_add]
  have hN2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
  have hKpos : 0 < K := by positivity
  have hKlt : K < (N + 2) ^ (2 * t + 10) := by rw [← hK2]; nlinarith
  have hSN : seedCard N t * N ≤ K := le_trans (Nat.mul_le_mul hS (by omega)) hK1
  have htK : t ≤ K := le_trans (pow_ge N t).le (poly_mono N (by omega))
  have hNK : N + 2 ≤ K := by
    calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
      _ ≤ K := poly_mono N (by omega)
  have hq := fieldCard_lt_poly N N (by omega)
  have hq4 := four_fieldCard_sq_le N N (2 * t + 8) (by omega) (by omega)
  have hrt : fieldDegree N * t ≤ K := by
    have h1 : fieldDegree N * t < 2 ^ (fieldDegree N * t) := Nat.lt_two_pow_self
    rw [← CN.fieldCard_pow] at h1
    have h2 : fieldCard N ^ t ≤ K := le_trans hS (poly_mono N (by omega))
    omega
  have hSK : fieldCard N ^ t ≤ K := le_trans hS (poly_mono N (by omega))
  have h2K : 2 * K < (N + 2) ^ (2 * t + 10) := by rw [← hK2]; nlinarith
  have hq2 := two_le_fieldCard N
  have hqK : 2 * fieldCard N + 2 ≤ K := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sgLenE_eval]; omega
  · simp only [sgLenE, E.maxv, E.eval, eval_rE]
    rw [← CN.fieldCard_pow]
    have hr := maxv_rE N [] (.N) K (by simp [E.maxv]; omega) (by simp [E.eval]; omega)
    have : fieldCard N ^ t * N ≤ K := by rw [seedCard] at hSN; exact hSN
    simp only [max_lt_iff]
    refine ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [sgLenE_eval] at hj
    have hjK : j ≤ K := by omega
    have := maxv_signSeedE N [j] (.N) (.c t) (.div (.v 0) .N) (.mod (.v 0) .N) K
      (by simp [E.maxv]; omega) (by simp [E.maxv]; omega)
      (by simp [E.maxv]; omega) (by simp [E.maxv]; omega) (by simpa [E.eval] using le_trans hq4 le_rfl)
      (by simpa [E.eval] using hSK)
    simp only [sgBitE]; omega
theorem tab_cor25 (t : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = signTableCode m t := by
  refine ⟨circuitOf (constProg (sgLenE t) (sgBitE t)),
    constProg_nc _ _ (2 * t + 10) (fun N => (sg_bounds t N).1) (fun N => (sg_bounds t N).2.1)
      (fun N => (sg_bounds t N).2.2), fun m => ?_⟩
  have := constProg_eval (sgLenE t) (sgBitE t) (List.replicate m true)
  rw [List.length_replicate] at this
  rw [this, signTableCode_eq]
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
def catBody (EL : E) (EB : E) : E :=
  .add (.mul (.c 2) (.add (.div (.v 0) (.c 2)) EL))
    (.lt (.v 2) (.div (.v 0) (.c 2)) (.mod (.v 0) (.c 2)) EB)
def catBit (ME EL EB : E) : E := .mod (.iter ME (catBody EL EB) (.c 0)) (.c 2)
def catLen (ME EL : E) : E := .iter ME (.add (.v 0) EL) (.c 0)
def pre (code : ℕ → List Bool) (e : ℕ) : List Bool := (List.range e).flatMap code
theorem pre_succ (code : ℕ → List Bool) (e : ℕ) : pre code (e + 1) = pre code e ++ code e := by
  simp [pre, List.range_succ, List.flatMap_append]
theorem pre_length_le (code : ℕ → List Bool) (M L : ℕ) (h : ∀ e < M, (code e).length ≤ L) :
    (pre code M).length ≤ M * L := by
  induction M with
  | zero => simp [pre]
  | succ M ih =>
    rw [pre_succ, List.length_append, Nat.succ_mul]
    have := ih (fun e he => h e (by omega))
    have := h M (by omega)
    omega
theorem pre_mono (code : ℕ → List Bool) {e e' : ℕ} (h : e ≤ e') :
    (pre code e).length ≤ (pre code e').length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [pre_succ, List.length_append]; omega
section
variable (N M : ℕ) (code : ℕ → List Bool) (EL EB : E)
  (hL : ∀ σ, σ.getD 1 0 < M → EL.eval N σ = (code (σ.getD 1 0)).length)
  (hB : ∀ σ, σ.getD 1 0 < M → EB.eval N σ =
    if (code (σ.getD 1 0)).getD (σ.getD 2 0 - σ.getD 0 0 / 2) false then 1 else 0)
include hL
theorem catLen_fold (σ : List ℕ) (e : ℕ) (he : e ≤ M) :
    (List.range e).foldl (fun acc i => (E.add (.v 0) EL).eval N (acc :: i :: σ)) 0 =
      (pre code e).length := by
  induction e with
  | zero => simp [pre]
  | succ e ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), pre_succ]
    have h1 := hL ((pre code e).length :: e :: σ) (by simpa using (show e < M by omega))
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    simp [E.eval, h1]
theorem catLen_eval (ME : E) (σ : List ℕ) (hM : ME.eval N σ = M) :
    (catLen ME EL).eval N σ = (pre code M).length := by
  rw [catLen, eval_iter, hM]
  simp only [E.eval]
  exact catLen_fold N M code EL hL σ M le_rfl
theorem catLen_maxv (ME : E) (σ0 : List ℕ) (K : ℕ) (hM : ME.eval N σ0 = M) (hME : ME.maxv N σ0 ≤ K)
    (hT : (pre code M).length ≤ K)
    (hLm : ∀ σ, σ.getD 1 0 < M → EL.maxv N σ ≤ K) :
    (catLen ME EL).maxv N σ0 ≤ K := by
  refine maxv_iter_inv N σ0 _ _ _ K (fun e acc => acc = (pre code e).length)
    (by simp [E.eval, pre]) ?_ hME (by simp only [E.maxv]; omega) ?_
  · intro e acc he hacc
    rw [hM] at he
    have h1 := hL ((pre code e).length :: e :: σ0) (by simpa using he)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    rw [hacc, pre_succ]; simp [E.eval, h1]
  · intro e acc he hacc
    rw [hM] at he
    have hle := pre_mono code (show e + 1 ≤ M by omega)
    rw [pre_succ, List.length_append] at hle
    have hLm' := hLm (acc :: e :: σ0) (by simpa using he)
    have hLe := hL (acc :: e :: σ0) (by simpa using he)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hLe
    simp only [E.maxv, E.eval, List.getD_cons_zero, hLe, max_le_iff]
    and_intros
    all_goals first | omega | exact hLm'
include hB
theorem cat_fold (j : ℕ) (e : ℕ) (he : e ≤ M) :
    (List.range e).foldl (fun acc i => (catBody EL EB).eval N (acc :: i :: [j])) 0 =
      2 * (pre code e).length + (if (pre code e).getD j false then 1 else 0) := by
  induction e with
  | zero => simp [pre]
  | succ e ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), pre_succ]
    have h1 := hL ((2 * (pre code e).length + (if (pre code e).getD j false then 1 else 0)) :: e :: [j])
      (by simpa using (show e < M by omega))
    have h2 := hB ((2 * (pre code e).length + (if (pre code e).getD j false then 1 else 0)) :: e :: [j])
      (by simpa using (show e < M by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2
    simp only [List.foldl_cons, List.foldl_nil, catBody, E.eval, h1, h2, List.getD_cons_zero,
      List.getD_cons_succ]
    set L := (pre code e).length
    set b := if (pre code e).getD j false then 1 else 0 with hb
    have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
    have h1 : (2 * L + b) / 2 = L := by omega
    have h2 : (2 * L + b) % 2 = b := by omega
    rw [h1, h2, List.length_append]
    by_cases hj : j < L
    · rw [if_pos hj, List.getD_append _ _ _ _ hj]
    · rw [if_neg hj, List.getD_append_right _ _ _ _ (by omega)]
theorem catBit_eval (ME : E) (j : ℕ) (hM : ME.eval N [j] = M) :
    (catBit ME EL EB).eval N [j] =
      if (pre code M).getD j false then 1 else 0 := by
  show (E.iter ME (catBody EL EB) (.c 0)).eval N [j] % 2 = _
  rw [eval_iter, hM]
  simp only [E.eval]
  rw [cat_fold N M code EL EB hL hB j M le_rfl]
  split_ifs <;> omega
theorem cat_list (ME : E) (T : ℕ) (hT : (pre code M).length = T)
    (hME : ∀ j, ME.eval N [j] = M) :
    (List.range T).map (fun j => decide (0 < (catBit ME EL EB).eval N [j])) =
      pre code M := by
  apply List.ext_getElem
  · simp [hT]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [catBit_eval N M code EL EB hL hB ME j (hME j), List.getD_eq_getElem _ _ h2]
    split_ifs with h <;> simp [h]
theorem catBit_maxv (ME : E) (j K : ℕ) (hM : ME.eval N [j] = M)
    (hME : ME.maxv N [j] ≤ K)
    (hT : 2 * (pre code M).length + 2 ≤ K) (hj : j ≤ K)
    (hLm : ∀ σ, σ.getD 1 0 < M → EL.maxv N σ ≤ K)
    (hBm : ∀ acc e, e < M → acc ≤ 2 * (pre code M).length + 1 → EB.maxv N (acc :: e :: [j]) ≤ K) :
    (catBit ME EL EB).maxv N [j] ≤ K := by
  set T := (pre code M).length
  have hmono : ∀ e ≤ M, (pre code e).length ≤ T := fun e he => pre_mono code he
  show max ((E.iter ME (catBody EL EB) (.c 0)).maxv N [j]) ((E.c 2).maxv N [j]) ≤ K
  refine max_le ?_ (by show 2 ≤ K; omega)
  · refine maxv_iter_inv N [j] _ _ _ K
      (fun e acc => acc = 2 * (pre code e).length + (if (pre code e).getD j false then 1 else 0))
      (by simp [E.eval, pre]) ?_ hME (by simp only [E.maxv]; omega) ?_
    · intro e acc he hacc
      rw [hM] at he
      rw [hacc, ← cat_fold N M code EL EB hL hB j e (by omega),
        ← cat_fold N M code EL EB hL hB j (e + 1) (by omega), List.range_succ, List.foldl_append]
      rfl
    · intro e acc he hacc
      rw [hM] at he
      have hle := hmono (e + 1) (by omega)
      rw [pre_succ, List.length_append] at hle
      set L := (pre code e).length
      set b := if (pre code e).getD j false then 1 else 0 with hb
      have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
      have h1 : acc / 2 = L := by omega
      have h2 : acc % 2 ≤ 1 := by omega
      have hLm' := hLm (acc :: e :: [j]) (by simpa using he)
      have hBm' := hBm acc e he (by omega)
      have hLe := hL (acc :: e :: [j]) (by simpa using he)
      have hBe := hB (acc :: e :: [j]) (by simpa using he)
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hLe hBe
      have hBe1 : EB.eval N (acc :: e :: [j]) ≤ 1 := by rw [hBe]; split_ifs <;> omega
      have hLmono := hmono e (by omega)
      simp only [catBody, E.maxv, E.eval, List.getD_cons_succ, List.getD_cons_zero, hLe, h1,
        max_le_iff]
      and_intros
      all_goals first | omega | exact hBm' | exact hLm' | (split_ifs <;> omega)
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open QAlgorithms.LocalHamiltonian
noncomputable section
theorem flatMap_uniform2 {β : Type} (n m : ℕ) (h : ℕ → ℕ → List β) :
    (List.range n).flatMap (fun a => (List.range m).flatMap (h a)) =
      (List.range (n * m)).flatMap (fun j => h (j / m) (j % m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi]; simp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
theorem finRange_flatMap_eq {β : Type} (m : ℕ) (f : Fin m → List β) :
    (List.finRange m).flatMap f =
      (List.range m).flatMap (fun i => if h : i < m then f ⟨i, h⟩ else []) := by
  rw [List.flatMap_def, List.flatMap_def, finRange_map_eq m f []]
def btT (k m tuple subset i : ℕ) : ℤ :=
  if h : i < m + 1 then subsetSignSum k (m + 1) tuple subset ⟨i, h⟩ else 0
def entryQ (k m e : ℕ) : ℚ :=
  if btT k m (e / m / 2 ^ k) (e / m % 2 ^ k) 0 = 0 then
    (btT k m (e / m / 2 ^ k) (e / m % 2 ^ k) (e % m + 1) : ℚ)
  else (btT k m (e / m / 2 ^ k) (e / m % 2 ^ k) (e % m + 1) : ℚ) /
    (btT k m (e / m / 2 ^ k) (e / m % 2 ^ k) 0 : ℚ)
def dirCount (k m : ℕ) : ℕ := seedCard (m + 1) 4 ^ k * 2 ^ k
theorem dirCode_eq (k m : ℕ) :
    directionTableCode k m =
      (List.range (dirCount k m * m)).flatMap (fun e => encRat (entryQ k m e)) := by
  rw [directionTableCode, directionList]
  have h1 : (List.range (seedCard (m + 1) 4 ^ k)).flatMap (fun tuple =>
      (List.range (2 ^ k)).map fun subset =>
        directionFromSum (subsetSignSum k (m + 1) tuple subset)) =
      (List.range (dirCount k m)).map (fun c =>
        directionFromSum (subsetSignSum k (m + 1) (c / 2 ^ k) (c % 2 ^ k))) :=
    flatMap_uniform _ _ (fun tuple subset => directionFromSum (subsetSignSum k (m + 1) tuple subset))
  rw [h1, List.flatMap_map]
  simp only [finRange_flatMap_eq]
  rw [flatMap_uniform2]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at he
    · exact h
  have hem : e % m < m := Nat.mod_lt _ hm
  rw [dif_pos hem]
  simp only [directionFromSum, entryQ, btT, dif_pos (show 0 < m + 1 by omega),
    dif_pos (show e % m + 1 < m + 1 by omega)]
  rfl
def aAbs (k A : ℕ) : ℕ := if A < k then k - A else A - k
def dP (k B : ℕ) : ℕ := if B = k then 1 else aAbs k B
def nAbs (k A B : ℕ) : ℕ := aAbs k A / Nat.gcd (aAbs k A) (dP k B)
def dn (k A B : ℕ) : ℕ := dP k B / Nat.gcd (aAbs k A) (dP k B)
def nNeg (k A B : ℕ) : Bool := decide ((A < k) ≠ (B < k) ∧ aAbs k A ≠ 0)
theorem aAbs_eq (k A : ℕ) (a : ℤ) (h : (A : ℤ) = a + k) : aAbs k A = a.natAbs := by
  unfold aAbs; split_ifs <;> omega
theorem num_den_div (a d : ℤ) (hd : d ≠ 0) :
    ((a : ℚ) / d).num = a * d.sign / (Nat.gcd a.natAbs d.natAbs : ℤ) ∧
    ((a : ℚ) / d).den = d.natAbs / Nat.gcd a.natAbs d.natAbs ∧
    ((a : ℚ) / d).num.natAbs = a.natAbs / Nat.gcd a.natAbs d.natAbs ∧
    (((a : ℚ) / d).num < 0 ↔ a * d.sign < 0) := by
  set g := Nat.gcd a.natAbs d.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hd)
  have hga : (g : ℤ) ∣ a * d.sign := by
    have : (g : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    exact Dvd.dvd.mul_right this _
  have hgd : g ∣ d.natAbs := Nat.gcd_dvd_right _ _
  set n' : ℤ := a * d.sign / g with hn'
  set dd : ℕ := d.natAbs / g with hdd
  have hddpos : 0 < dd := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hgd) hgpos
  have hmul : n' * g = a * d.sign := Int.ediv_mul_cancel hga
  have hddg : dd * g = d.natAbs := Nat.div_mul_cancel hgd
  have hn'abs : n'.natAbs = a.natAbs / g := by
    have h2 : n'.natAbs * g = a.natAbs := by
      have := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hd] at this
      simpa using this
    rw [← h2, Nat.mul_div_cancel _ hgpos]
  have hcop : Nat.Coprime n'.natAbs (dd : ℤ).natAbs := by
    rw [hn'abs, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hz : a * (dd : ℤ) = n' * d := by
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    apply mul_right_cancel₀ hg0
    have e2 : (dd : ℤ) * g = (d.natAbs : ℤ) := by exact_mod_cast hddg
    calc a * (dd : ℤ) * g = a * ((dd : ℤ) * g) := by ring
      _ = a * (d.sign * d) := by rw [e2, Int.sign_mul_self]
      _ = (n' * g) * d := by rw [hmul]; ring
      _ = n' * d * g := by ring
  have hq : (a : ℚ) / d = (n' : ℚ) / ((dd : ℤ) : ℚ) := by
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hddq : ((dd : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hddpos.ne'
    rw [div_eq_div_iff hdq hddq]
    exact_mod_cast hz
  have hddz : (0 : ℤ) < dd := by exact_mod_cast hddpos
  have hnum : ((a : ℚ) / d).num = n' := by rw [hq, Rat.num_div_eq_of_coprime hddz hcop]
  refine ⟨hnum, ?_, ?_, ?_⟩
  · have := Rat.den_div_eq_of_coprime hddz hcop
    rw [hq]; exact_mod_cast this
  · rw [hnum, hn'abs]
  · rw [hnum]
    have hg0 : (0 : ℤ) < g := by exact_mod_cast hgpos
    constructor
    · intro h; rw [← hmul]; exact Int.mul_neg_of_neg_of_pos h hg0
    · intro h
      by_contra h'
      have := mul_nonneg (not_lt.mp h') hg0.le
      rw [hmul] at this; omega
theorem sign_neg_iff (a d : ℤ) (hd : d ≠ 0) : a * d.sign < 0 ↔ ((a < 0) ≠ (d < 0) ∧ a ≠ 0) := by
  rcases lt_trichotomy d 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; constructor
    · intro h1; refine ⟨?_, ?_⟩ <;> simp_all <;> omega
    · rintro ⟨h1, h2⟩; simp at h1; omega
  · exact absurd h hd
  · rw [Int.sign_eq_one_of_pos h]; constructor
    · intro h1; refine ⟨?_, ?_⟩ <;> simp_all <;> omega
    · rintro ⟨h1, h2⟩; simp at h1; omega
theorem encRat_entry (k A B : ℕ) (a d : ℤ) (hA : (A : ℤ) = a + k) (hB : (B : ℤ) = d + k) :
    encRat (if d = 0 then (a : ℚ) else (a : ℚ) / d) =
      [nNeg k A B] ++ encBin (nAbs k A B) ++ encBin (dn k A B) := by
  have haA := aAbs_eq k A a hA
  split_ifs with hd
  · have hBk : B = k := by omega
    have hdP : dP k B = 1 := by simp [dP, hBk]
    simp only [encRat, encInt, nNeg, nAbs, dn, hdP, Nat.gcd_one_right, Nat.div_one, Rat.num_intCast,
      Rat.den_intCast, haA]
    have h1 : (decide ((A < k) ≠ (B < k) ∧ a.natAbs ≠ 0)) = decide (a < 0) := by
      rw [hBk]; simp only [lt_irrefl, ne_eq, decide_eq_decide]
      constructor
      · rintro ⟨h1, -⟩; simp at h1; omega
      · intro h; refine ⟨?_, ?_⟩ <;> simp <;> omega
    rw [h1]
    simp only [List.cons_append, List.nil_append, List.singleton_append]
    split_ifs with hh <;> simp [hh]
  · have hBk : B ≠ k := by omega
    have hdP : dP k B = d.natAbs := by simp [dP, hBk, aAbs_eq k B d hB]
    obtain ⟨-, hden, habs, hneg⟩ := num_den_div a d hd
    simp only [encRat, encInt, nNeg, nAbs, dn, hdP, haA, hden, habs]
    have h1 : decide ((A < k) ≠ (B < k) ∧ a.natAbs ≠ 0) =
        decide (((a : ℚ) / d).num < 0) := by
      rw [decide_eq_decide, hneg, sign_neg_iff a d hd]
      have e1 : (A < k) ↔ a < 0 := by omega
      have e2 : (B < k) ↔ d < 0 := by omega
      simp only [ne_eq, e1, e2, Int.natAbs_eq_zero]
    rw [h1]
    simp only [List.cons_append, List.nil_append, List.singleton_append]
    split_ifs with hh <;> simp [hh]
theorem flat_pairs_getD (L : List Bool) (o : ℕ) :
    (L.flatMap (fun β => [true, β])).getD o false =
      (decide (o < 2 * L.length) && (decide (o % 2 = 0) || L.getD (o / 2) false)) := by
  induction L generalizing o with
  | nil => simp
  | cons β L ih =>
    rcases o with _ | _ | o
    · simp
    · simp; omega
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
      rw [ih o]
      have e1 : (o + 2) / 2 = o / 2 + 1 := by omega
      have e2 : (o + 2) % 2 = o % 2 := by omega
      rw [e1, e2, List.getD_cons_succ, List.length_cons]
      congr 1
      simp only [decide_eq_decide]; omega
theorem encBin_getD (x o : ℕ) :
    (encBin x).getD o false =
      (decide (o < 2 * Nat.size x) && (decide (o % 2 = 0) || x.testBit (o / 2))) := by
  unfold encBin
  have hlen : (x.bits.flatMap (fun β => [true, β])).length = 2 * x.bits.length := by
    induction x.bits with
    | nil => simp
    | cons b l ih => simp [List.flatMap_cons, ih]; ring
  rw [← Nat.size_eq_bits_len]
  by_cases ho : o < 2 * x.bits.length
  · rw [List.getD_append _ _ _ _ (by omega), flat_pairs_getD, Nat.testBit_eq_inth]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have : ([false, false] : List Bool).getD (o - (x.bits.flatMap (fun β => [true, β])).length) false
        = false := by
      generalize o - _ = t
      rcases t with _ | _ | t <;> simp
    rw [this]; simp [ho]
theorem size_eq_clog (x : ℕ) : Nat.size x = Nat.clog 2 (x + 1) := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (x + 1)
    omega
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self x
    omega
theorem size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
def gcdIt (K x y : ℕ) : ℕ :=
  (List.range K).foldl (fun acc j =>
    if x % (j + 1) < 1 then (if y % (j + 1) < 1 then j + 1 else acc) else acc) 1
theorem gcdIt_inv (x y : ℕ) (J : ℕ) :
    let a := gcdIt J x y
    1 ≤ a ∧ a ∣ x ∧ a ∣ y ∧ a ≤ max J 1 ∧ ∀ d, 1 ≤ d → d ≤ J → d ∣ x → d ∣ y → d ≤ a := by
  induction J with
  | zero => simp [gcdIt]; intro d h1 h2; omega
  | succ J ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [gcdIt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    set a := (List.range J).foldl (fun acc j =>
      if x % (j + 1) < 1 then (if y % (j + 1) < 1 then j + 1 else acc) else acc) 1
    by_cases hx : x % (J + 1) < 1 <;> by_cases hy : y % (J + 1) < 1 <;> simp only [hx, hy, if_true, if_false]
    · refine ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega), by omega, ?_⟩
      intro d hd1 hd2 _ _; omega
    all_goals
      refine ⟨h1, h2, h3, by omega, ?_⟩
      intro d hd1 hd2 hdx hdy
      rcases Nat.lt_or_ge d (J + 1) with hlt | hge
      · exact h5 d hd1 (by omega) hdx hdy
      · have hdJ : d = J + 1 := by omega
        subst hdJ
        have := Nat.mod_eq_zero_of_dvd hdx
        have := Nat.mod_eq_zero_of_dvd hdy
        omega
theorem gcdIt_eq (K x y : ℕ) (hy1 : 1 ≤ y) (hyK : y ≤ K) : gcdIt K x y = Nat.gcd x y := by
  obtain ⟨h1, h2, h3, -, h5⟩ := gcdIt_inv x y K
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right _ (by omega)
  apply le_antisymm
  · exact Nat.le_of_dvd hg (Nat.dvd_gcd h2 h3)
  · apply h5 _ hg (le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x y)) hyK)
      (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
theorem subsetSignSum_abs_le (k s tuple subset : ℕ) (i : Fin s) :
    |subsetSignSum k s tuple subset i| ≤ k := by
  unfold subsetSignSum
  calc |∑ j ∈ Finset.range k, _| ≤ ∑ j ∈ Finset.range k, |(if subset.testBit j then
        (if signSeed s 4 ((tuple / seedCard s 4 ^ j) % seedCard s 4) i then (-1 : ℤ) else 1)
        else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, (1 : ℤ) := by
        apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
    _ = k := by simp
theorem btT_abs_le (k m tuple subset i : ℕ) : |btT k m tuple subset i| ≤ k := by
  unfold btT; split_ifs
  · exact subsetSignSum_abs_le _ _ _ _ _
  · simp
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE QAlgorithms.LocalHamiltonian
def absE (k : ℕ) (X : E) : E := .lt X (.c k) (.sub (.c k) X) (.sub X (.c k))
def dpE (k : ℕ) (X : E) : E := eqE X (.c k) (.c 1) (absE k X)
def gcdE (k : ℕ) (X Y : E) : E :=
  .iter (.c (k + 2)) (.lt (.mod (sh X) (.add (.v 1) (.c 1))) (.c 1)
    (.lt (.mod (sh Y) (.add (.v 1) (.c 1))) (.c 1) (.add (.v 1) (.c 1)) (.v 0)) (.v 0)) (.c 1)
def nAbsE (k : ℕ) (A B : E) : E := .div (absE k A) (gcdE k (absE k A) (dpE k B))
def dnE (k : ℕ) (A B : E) : E := .div (dpE k B) (gcdE k (absE k A) (dpE k B))
def posE (X : E) : E := .lt (.c 0) X (.c 1) (.c 0)
def nNegE (k : ℕ) (A B : E) : E :=
  .lt A (.c k) (.lt B (.c k) (.c 0) (posE (absE k A))) (.lt B (.c k) (posE (absE k A)) (.c 0))
def sizeE (X : E) : E := clogE (.add X (.c 1))
def ebbE (k : ℕ) (X O : E) : E :=
  .lt O (.mul (.c 2) (sizeE X)) (.lt (.mod O (.c 2)) (.c 1) (.c 1)
    (bitE X (.lt (.div O (.c 2)) (.c (k + 2)) (.div O (.c 2)) (.c (k + 2))))) (.c 0)
def l1E (k : ℕ) (A B : E) : E := .add (.mul (.c 2) (sizeE (nAbsE k A B))) (.c 2)
def entLenE (k : ℕ) (A B : E) : E :=
  .add (.c 1) (.add (l1E k A B) (.add (.mul (.c 2) (sizeE (dnE k A B))) (.c 2)))
def entBitE (k : ℕ) (A B O : E) : E :=
  .lt O (.c 1) (nNegE k A B) (.lt (.sub O (.c 1)) (l1E k A B) (ebbE k (nAbsE k A B) (.sub O (.c 1)))
    (ebbE k (dnE k A B) (.sub (.sub O (.c 1)) (l1E k A B))))
section
variable (N : ℕ) (σ : List ℕ) (k : ℕ)
@[simp] theorem eval_absE (X : E) : (absE k X).eval N σ = aAbs k (X.eval N σ) := by
  unfold absE aAbs; simp only [E.eval]; split_ifs with h <;> simp [h]
@[simp] theorem eval_dpE (X : E) : (dpE k X).eval N σ = dP k (X.eval N σ) := by
  simp [dpE, dP, E.eval]
@[simp] theorem eval_gcdE (X Y : E) :
    (gcdE k X Y).eval N σ = gcdIt (k + 2) (X.eval N σ) (Y.eval N σ) := by
  rw [gcdE, eval_iter]
  simp only [E.eval, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
  rfl
theorem dP_pos (B : ℕ) : 1 ≤ dP k B := by unfold dP aAbs; split_ifs <;> omega
theorem dP_le (B : ℕ) (hB : B ≤ 2 * k) : dP k B ≤ k + 1 := by unfold dP aAbs; split_ifs <;> omega
theorem aAbs_le (A : ℕ) (hA : A ≤ 2 * k) : aAbs k A ≤ k := by unfold aAbs; split_ifs <;> omega
theorem eval_nAbsE (A B : E) (hB : B.eval N σ ≤ 2 * k) :
    (nAbsE k A B).eval N σ = nAbs k (A.eval N σ) (B.eval N σ) := by
  simp only [nAbsE, E.eval, eval_absE, eval_gcdE, eval_dpE, nAbs]
  rw [gcdIt_eq _ _ _ (dP_pos k _) (by have := dP_le k _ hB; omega)]
theorem eval_dnE (A B : E) (hB : B.eval N σ ≤ 2 * k) :
    (dnE k A B).eval N σ = dn k (A.eval N σ) (B.eval N σ) := by
  simp only [dnE, E.eval, eval_absE, eval_gcdE, eval_dpE, dn]
  rw [gcdIt_eq _ _ _ (dP_pos k _) (by have := dP_le k _ hB; omega)]
theorem eval_nNegE (A B : E) :
    (nNegE k A B).eval N σ = if nNeg k (A.eval N σ) (B.eval N σ) then 1 else 0 := by
  simp only [nNegE, posE, E.eval, eval_absE, nNeg]
  by_cases h1 : A.eval N σ < k <;> by_cases h2 : B.eval N σ < k <;>
    by_cases h3 : aAbs k (A.eval N σ) = 0 <;> simp [h1, h2, h3] <;> omega
@[simp] theorem eval_sizeE (X : E) : (sizeE X).eval N σ = Nat.size (X.eval N σ) := by
  simp [sizeE, E.eval, size_eq_clog]
theorem eval_ebbE (X O : E) (hx : X.eval N σ ≤ k + 1) :
    (ebbE k X O).eval N σ = if (encBin (X.eval N σ)).getD (O.eval N σ) false then 1 else 0 := by
  simp only [ebbE, E.eval, eval_sizeE, eval_bitE, encBin_getD]
  have hs := size_le_self (X.eval N σ)
  by_cases ho : O.eval N σ < 2 * Nat.size (X.eval N σ)
  · have h2 : O.eval N σ / 2 < k + 2 := by omega
    simp only [ho, h2, if_true, decide_true, Bool.true_and]
    by_cases hm : O.eval N σ % 2 < 1
    · have hm' : O.eval N σ % 2 = 0 := by omega
      simp [hm, hm']
    · have hm' : O.eval N σ % 2 ≠ 0 := by omega
      simp only [hm, if_false, hm', decide_false, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq]
      have hb2 : X.eval N σ / 2 ^ (O.eval N σ / 2) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases hb : X.eval N σ / 2 ^ (O.eval N σ / 2) % 2 = 1
      · simp [hb]
      · have : X.eval N σ / 2 ^ (O.eval N σ / 2) % 2 = 0 := by omega
        simp [this]
  · simp [ho]
theorem encBin_length (x : ℕ) : (encBin x).length = 2 * Nat.size x + 2 := by
  unfold encBin
  rw [List.length_append, ← Nat.size_eq_bits_len]
  induction x.bits with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons]; omega
def entList (k a b : ℕ) : List Bool := [nNeg k a b] ++ encBin (nAbs k a b) ++ encBin (dn k a b)
theorem nAbs_le (a b : ℕ) (ha : a ≤ 2 * k) : nAbs k a b ≤ k + 1 := by
  have := aAbs_le k a ha; have := Nat.div_le_self (aAbs k a) (Nat.gcd (aAbs k a) (dP k b))
  unfold nAbs; omega
theorem dn_le (a b : ℕ) (hb : b ≤ 2 * k) : dn k a b ≤ k + 1 := by
  have := dP_le k b hb; have := Nat.div_le_self (dP k b) (Nat.gcd (aAbs k a) (dP k b))
  unfold dn; omega
theorem eval_entLenE (A B : E) (hB : B.eval N σ ≤ 2 * k) :
    (entLenE k A B).eval N σ = (entList k (A.eval N σ) (B.eval N σ)).length := by
  simp only [entLenE, l1E, E.eval, eval_sizeE, eval_nAbsE N σ k A B hB, eval_dnE N σ k A B hB,
    entList, List.length_append, encBin_length, List.length_singleton]
  omega
theorem getD_single_append (b : Bool) (l : List Bool) (o : ℕ) (ho : 1 ≤ o) :
    ([b] ++ l).getD o false = l.getD (o - 1) false := by
  obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
  simp
theorem eval_entBitE (A B O : E) (hA : A.eval N σ ≤ 2 * k) (hB : B.eval N σ ≤ 2 * k) :
    (entBitE k A B O).eval N σ =
      if (entList k (A.eval N σ) (B.eval N σ)).getD (O.eval N σ) false then 1 else 0 := by
  simp only [entBitE, l1E, E.eval]
  have hn := nAbs_le k _ (B.eval N σ) hA
  have hd := dn_le k (A.eval N σ) _ hB
  by_cases h0 : O.eval N σ < 1
  · have : O.eval N σ = 0 := by omega
    simp only [h0, if_true, eval_nNegE]; simp [entList, this]
  · simp only [h0, if_false, eval_sizeE, eval_nAbsE N σ k A B hB]
    unfold entList
    rw [List.append_assoc, getD_single_append _ _ _ (by omega)]
    have hl1 := encBin_length (nAbs k (A.eval N σ) (B.eval N σ))
    by_cases h1 : O.eval N σ - 1 < 2 * Nat.size (nAbs k (A.eval N σ) (B.eval N σ)) + 2
    · simp only [h1, if_true]
      rw [List.getD_append _ _ _ _ (by omega)]
      rw [eval_ebbE N σ k _ _ (by rw [eval_nAbsE N σ k A B hB]; exact hn), eval_nAbsE N σ k A B hB]
      simp [E.eval]
    · simp only [h1, if_false]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [eval_ebbE N σ k _ _ (by rw [eval_dnE N σ k A B hB]; exact hd), eval_dnE N σ k A B hB]
      simp only [E.eval, eval_sizeE, eval_nAbsE N σ k A B hB, hl1]
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE QAlgorithms.LocalHamiltonian
section
variable (N : ℕ) (σ : List ℕ) (k K : ℕ) (hK : 2 ^ (k + 5) ≤ K)
include hK
theorem kK : k + 8 ≤ K ∧ 2 ^ (k + 2) ≤ K ∧ 4 * k + 16 ≤ K := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
  have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  omega
theorem maxv_absE (X : E) (hX : X.maxv N σ ≤ K) : (absE k X).maxv N σ ≤ K := by
  have := kK k K hK
  simp only [absE, E.maxv, max_le_iff]; omega
theorem maxv_dpE (X : E) (hX : X.maxv N σ ≤ K) : (dpE k X).maxv N σ ≤ K := by
  have := kK k K hK
  have := maxv_absE N σ k K hK X hX
  simp only [dpE, eqE, E.maxv, max_le_iff]; omega
theorem maxv_gcdE (X Y : E) (hX : X.maxv N σ ≤ K) (hY : Y.maxv N σ ≤ K) :
    (gcdE k X Y).maxv N σ ≤ K := by
  have := kK k K hK
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc ≤ k + 2) (by simp [E.eval]) ?_
    (by simp only [E.maxv]; omega) (by simp only [E.maxv]; omega) ?_
  · intro j acc hj hacc
    simp only [E.eval] at hj
    simp only [E.eval, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> omega
  · intro j acc hj hacc
    simp only [E.eval] at hj
    simp only [E.maxv, E.eval, maxv_sh, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
    and_intros
    all_goals first | omega | exact hX | exact hY
omit hK in
theorem gcdIt_le (K' x y : ℕ) : gcdIt K' x y ≤ max K' 1 := (gcdIt_inv x y K').2.2.2.1
theorem maxv_nAbsE (A B : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K) :
    (nAbsE k A B).maxv N σ ≤ K := by
  have := maxv_absE N σ k K hK A hA
  have := maxv_gcdE N σ k K hK _ _ this (maxv_dpE N σ k K hK B hB)
  simp only [nAbsE, E.maxv, max_le_iff]; omega
theorem maxv_dnE (A B : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K) :
    (dnE k A B).maxv N σ ≤ K := by
  have := maxv_absE N σ k K hK A hA
  have := maxv_gcdE N σ k K hK _ _ this (maxv_dpE N σ k K hK B hB)
  have := maxv_dpE N σ k K hK B hB
  simp only [dnE, E.maxv, max_le_iff]; omega
theorem maxv_nNegE (A B : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K) :
    (nNegE k A B).maxv N σ ≤ K := by
  have := kK k K hK
  have := maxv_absE N σ k K hK A hA
  simp only [nNegE, posE, E.maxv, max_le_iff]; omega
theorem maxv_sizeE (X : E) (hX : X.maxv N σ ≤ K) (hx : X.eval N σ ≤ k + 1) :
    (sizeE X).maxv N σ ≤ K := by
  have := kK k K hK
  apply maxv_clogE
  · simp only [E.maxv, E.eval, max_le_iff]; omega
  · simp only [E.eval]; omega
theorem maxv_ebbE (X O : E) (hX : X.maxv N σ ≤ K) (hx : X.eval N σ ≤ k + 1)
    (hO : O.maxv N σ ≤ K) : (ebbE k X O).maxv N σ ≤ K := by
  have hk := kK k K hK
  have hs := maxv_sizeE N σ k K hK X hX hx
  have hse : (sizeE X).eval N σ ≤ k + 1 := by
    rw [eval_sizeE]; exact le_trans (size_le_self _) hx
  have hb : (if O.eval N σ / 2 < k + 2 then O.eval N σ / 2 else k + 2) ≤ k + 2 := by
    split_ifs <;> omega
  have hp : 2 ^ (if O.eval N σ / 2 < k + 2 then O.eval N σ / 2 else k + 2) ≤ 2 ^ (k + 2) :=
    Nat.pow_le_pow_right (by norm_num) hb
  have hp' := le_trans hp hk.2.1
  simp only [ebbE, bitE, E.maxv, E.eval, max_le_iff]
  and_intros
  all_goals first | omega | exact hX | exact hO | exact hs | exact hp' | (split_ifs <;> omega)
theorem maxv_l1E (A B : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K)
    (hAe : A.eval N σ ≤ 2 * k) (hBe : B.eval N σ ≤ 2 * k) : (l1E k A B).maxv N σ ≤ K := by
  have hk := kK k K hK
  have hn := nAbs_le k _ (B.eval N σ) hAe
  have hs := maxv_sizeE N σ k K hK _ (maxv_nAbsE N σ k K hK A B hA hB)
    (by rw [eval_nAbsE N σ k A B hBe]; exact hn)
  have hse : Nat.size (nAbs k (A.eval N σ) (B.eval N σ)) ≤ k + 1 := le_trans (size_le_self _) hn
  simp only [l1E, E.maxv, E.eval, eval_sizeE, eval_nAbsE N σ k A B hBe, max_le_iff]
  and_intros
  all_goals first | omega | exact hs
omit hK in
theorem l1E_eval_le (A B : E) (hAe : A.eval N σ ≤ 2 * k) (hBe : B.eval N σ ≤ 2 * k) :
    (l1E k A B).eval N σ ≤ 2 * k + 4 := by
  have hn := nAbs_le k _ (B.eval N σ) hAe
  have hse : Nat.size (nAbs k (A.eval N σ) (B.eval N σ)) ≤ k + 1 := le_trans (size_le_self _) hn
  simp only [l1E, E.eval, eval_sizeE, eval_nAbsE N σ k A B hBe]; omega
theorem maxv_entLenE (A B : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K)
    (hAe : A.eval N σ ≤ 2 * k) (hBe : B.eval N σ ≤ 2 * k) : (entLenE k A B).maxv N σ ≤ K := by
  have hk := kK k K hK
  have h1 := maxv_l1E N σ k K hK A B hA hB hAe hBe
  have h1e := l1E_eval_le N σ k A B hAe hBe
  have hd := dn_le k (A.eval N σ) _ hBe
  have hs := maxv_sizeE N σ k K hK _ (maxv_dnE N σ k K hK A B hA hB)
    (by rw [eval_dnE N σ k A B hBe]; exact hd)
  have hse : Nat.size (dn k (A.eval N σ) (B.eval N σ)) ≤ k + 1 := le_trans (size_le_self _) hd
  simp only [entLenE, E.maxv, E.eval, eval_sizeE, eval_dnE N σ k A B hBe, max_le_iff]
  and_intros
  all_goals first | omega | exact hs | exact h1
theorem maxv_entBitE (A B O : E) (hA : A.maxv N σ ≤ K) (hB : B.maxv N σ ≤ K)
    (hAe : A.eval N σ ≤ 2 * k) (hBe : B.eval N σ ≤ 2 * k) (hO : O.maxv N σ ≤ K) :
    (entBitE k A B O).maxv N σ ≤ K := by
  have hk := kK k K hK
  have h1 := maxv_l1E N σ k K hK A B hA hB hAe hBe
  have hn := nAbs_le k _ (B.eval N σ) hAe
  have hd := dn_le k (A.eval N σ) _ hBe
  have hO' : (E.sub O (.c 1)).maxv N σ ≤ K := by simp only [E.maxv, max_le_iff]; omega
  have e1 := maxv_ebbE N σ k K hK _ _ (maxv_nAbsE N σ k K hK A B hA hB)
    (by rw [eval_nAbsE N σ k A B hBe]; exact hn) hO'
  have e2 := maxv_ebbE N σ k K hK _ (E.sub (E.sub O (.c 1)) (l1E k A B))
    (maxv_dnE N σ k K hK A B hA hB) (by rw [eval_dnE N σ k A B hBe]; exact hd)
    (by simp only [E.maxv, max_le_iff] at hO' h1 ⊢; omega)
  have e3 := maxv_nNegE N σ k K hK A B hA hB
  simp only [entBitE, E.maxv, max_le_iff]
  and_intros
  all_goals first | omega | exact e1 | exact e2 | exact e3 | exact h1
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE QAlgorithms.LocalHamiltonian
noncomputable section
def sE : E := .add .N (.c 1)
def dME (k : ℕ) : E :=
  .mul (.mul (.pow2 (.mul (.mul (.c 4) (rE sE)) (.c k))) (.pow2 (.c k))) .N
def tupE (k : ℕ) (ex : E) : E := .div (.div ex .N) (.pow2 (.c k))
def subE (k : ℕ) (ex : E) : E := .mod (.div ex .N) (.pow2 (.c k))
def iE (ex : E) : E := .add (.mod ex .N) (.c 1)
def AE (k : ℕ) (ex : E) : E := subsetSignSumOffE k sE (tupE k ex) (subE k ex) (iE ex)
def BE (k : ℕ) (ex : E) : E := subsetSignSumOffE k sE (tupE k ex) (subE k ex) (.c 0)
def dEL (k : ℕ) : E := entLenE k (AE k (.v 1)) (BE k (.v 1))
def dOE : E := .sub (.v 2) (.div (.v 0) (.c 2))
def dEB (k : ℕ) : E := entBitE k (AE k (.v 1)) (BE k (.v 1)) dOE
def dcode (k N : ℕ) (e : ℕ) : List Bool := encRat (entryQ k N e)
theorem dME_eval (k N : ℕ) (σ : List ℕ) : (dME k).eval N σ = dirCount k N * N := by
  simp only [dME, sE, E.eval, eval_rE, dirCount]
  rw [CN.seedCard_pow]
theorem AB_eval (k N : ℕ) (σ : List ℕ) (ex : E) (hN : 0 < N) :
    ((AE k ex).eval N σ : ℤ) = btT k N (ex.eval N σ / N / 2 ^ k) (ex.eval N σ / N % 2 ^ k)
        (ex.eval N σ % N + 1) + k ∧
    ((BE k ex).eval N σ : ℤ) = btT k N (ex.eval N σ / N / 2 ^ k) (ex.eval N σ / N % 2 ^ k) 0 + k := by
  have hi : (iE ex).eval N σ < sE.eval N σ := by
    simp only [iE, sE, E.eval]; have := Nat.mod_lt (ex.eval N σ) hN; omega
  have hi0 : (E.c 0).eval N σ < sE.eval N σ := by simp [sE, E.eval]
  constructor
  · rw [AE, eval_subsetSignSumOffE N σ k _ _ _ _ hi]
    simp only [btT, sE, tupE, subE, iE, E.eval]
    rw [dif_pos (by have := Nat.mod_lt (ex.eval N σ) hN; omega)]
  · rw [BE, eval_subsetSignSumOffE N σ k _ _ _ _ hi0]
    simp only [btT, sE, tupE, subE, E.eval]
    rw [dif_pos (by omega)]
theorem AB_le (k N : ℕ) (σ : List ℕ) (ex : E) (hN : 0 < N) :
    (AE k ex).eval N σ ≤ 2 * k ∧ (BE k ex).eval N σ ≤ 2 * k := by
  obtain ⟨h1, h2⟩ := AB_eval k N σ ex hN
  have a1 := btT_abs_le k N (ex.eval N σ / N / 2 ^ k) (ex.eval N σ / N % 2 ^ k) (ex.eval N σ % N + 1)
  have a2 := btT_abs_le k N (ex.eval N σ / N / 2 ^ k) (ex.eval N σ / N % 2 ^ k) 0
  rw [abs_le] at a1 a2
  constructor <;> omega
theorem dcode_eq (k N : ℕ) (σ : List ℕ) (ex : E) (hN : 0 < N) :
    dcode k N (ex.eval N σ) = entList k ((AE k ex).eval N σ) ((BE k ex).eval N σ) := by
  obtain ⟨h1, h2⟩ := AB_eval k N σ ex hN
  rw [dcode, entList, ← encRat_entry k _ _ _ _ h1 h2, entryQ]
theorem dEL_eval (k N : ℕ) (σ : List ℕ) (h : σ.getD 1 0 < dirCount k N * N) :
    (dEL k).eval N σ = (dcode k N (σ.getD 1 0)).length := by
  have hN : 0 < N := by rcases Nat.eq_zero_or_pos N with h0 | h0 <;> simp_all
  have := dcode_eq k N σ (.v 1) hN
  simp only [E.eval] at this
  rw [this, dEL, eval_entLenE N σ k _ _ (AB_le k N σ _ hN).2]
theorem dEB_eval (k N : ℕ) (σ : List ℕ) (h : σ.getD 1 0 < dirCount k N * N) :
    (dEB k).eval N σ = if (dcode k N (σ.getD 1 0)).getD (σ.getD 2 0 - σ.getD 0 0 / 2) false
      then 1 else 0 := by
  have hN : 0 < N := by rcases Nat.eq_zero_or_pos N with h0 | h0 <;> simp_all
  have := dcode_eq k N σ (.v 1) hN
  simp only [E.eval] at this
  rw [this, dEB, eval_entBitE N σ k _ _ _ (AB_le k N σ _ hN).1 (AB_le k N σ _ hN).2]
  simp [dOE, E.eval]
theorem dcode_len_le (k N e : ℕ) (hN : 0 < N) : (dcode k N e).length ≤ 4 * k + 9 := by
  have := dcode_eq k N [e] (.v 0) hN
  simp only [E.eval, List.getD_cons_zero] at this
  rw [this, entList]
  obtain ⟨hA, hB⟩ := AB_le k N [e] (.v 0) hN
  have hn := nAbs_le k _ ((BE k (.v 0)).eval N [e]) hA
  have hd := dn_le k ((AE k (.v 0)).eval N [e]) _ hB
  have s1 := size_le_self (nAbs k ((AE k (.v 0)).eval N [e]) ((BE k (.v 0)).eval N [e]))
  have s2 := size_le_self (dn k ((AE k (.v 0)).eval N [e]) ((BE k (.v 0)).eval N [e]))
  simp only [List.length_append, encBin_length, List.length_singleton]
  omega
def dirProg (k : ℕ) : Prog := constProg (catLen (dME k) (dEL k)) (catBit (dME k) (dEL k) (dEB k))
theorem dirProg_eval (k m : ℕ) :
    booleanEval (circuitOf (dirProg k) m) (List.replicate m true) = directionTableCode k m := by
  have := constProg_eval (catLen (dME k) (dEL k)) (catBit (dME k) (dEL k) (dEB k))
    (List.replicate m true)
  rw [List.length_replicate] at this
  rw [dirProg, this, dirCode_eq]
  have hL := fun σ h => dEL_eval k m σ h
  have hB := fun σ h => dEB_eval k m σ h
  rw [catLen_eval m _ (dcode k m) (dEL k) hL (dME k) [] (dME_eval k m [])]
  rw [cat_list m _ (dcode k m) (dEL k) (dEB k) hL hB (dME k) _ rfl (fun j => dME_eval k m [j])]
  rfl
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE QAlgorithms.LocalHamiltonian
theorem pow_lt_poly (N a : ℕ) : a < (N + 2) ^ a := pow_ge N a
theorem dir_facts (k N : ℕ) :
    let K := (N + 2) ^ (14 * k + 20)
    let M := dirCount k N * N
    M ≤ (N + 2) ^ (9 * k + 1) ∧ 2 * (pre (dcode k N) M).length + 2 + (N + 2) ≤ K ∧
    2 ^ (k + 5) ≤ K ∧ (∀ σ, (dME k).maxv N σ ≤ K) ∧
    N + 2 ≤ K ∧ (2 * k + 4 ≤ K) ∧ 2 ^ k ≤ K ∧ fieldCard (N + 1) ^ (4 * k) ≤ K ∧
    fieldCard (N + 1) ^ 4 ≤ K ∧ 4 * fieldCard (N + 1) ^ 2 ≤ K ∧ 2 * fieldCard (N + 1) + 2 ≤ K := by
  intro K M
  have hq := fieldCard_pow_le_poly N (N + 1) (4 * k) (by omega)
  have hq4 := fieldCard_pow_le_poly N (N + 1) 4 (by omega)
  have h4q := four_fieldCard_sq_le N (N + 1) (14 * k + 20) (by omega) (by omega)
  have hq2 := two_le_fieldCard (N + 1)
  have h2k : 2 ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hdc : dirCount k N = fieldCard (N + 1) ^ (4 * k) * 2 ^ k := by
    rw [dirCount, CN.seedCard_pow, CN.fieldCard_pow]; ring_nf
  have hM : M ≤ (N + 2) ^ (9 * k + 1) := by
    show dirCount k N * N ≤ _
    rw [hdc]
    calc fieldCard (N + 1) ^ (4 * k) * 2 ^ k * N ≤ (N + 2) ^ (2 * (4 * k)) * (N + 2) ^ k * (N + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hq h2k) (by omega)
      _ = (N + 2) ^ (9 * k + 1) := by rw [← pow_add, ← pow_succ]; congr 1; omega
  have hT : (pre (dcode k N) M).length ≤ M * (4 * k + 9) := by
    apply pre_length_le
    intro e he
    have hN : 0 < N := by rcases Nat.eq_zero_or_pos N with h0 | h0 <;> simp_all [M]
    exact dcode_len_le k N e hN
  have h49 : 4 * k + 9 ≤ (N + 2) ^ (4 * k + 9) := (pow_lt_poly N _).le
  have hT2 : (pre (dcode k N) M).length ≤ (N + 2) ^ (13 * k + 10) := by
    calc _ ≤ M * (4 * k + 9) := hT
      _ ≤ (N + 2) ^ (9 * k + 1) * (N + 2) ^ (4 * k + 9) := Nat.mul_le_mul hM h49
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hN2 : 2 ≤ N + 2 := by omega
  have e1 : (N + 2) ^ (13 * k + 10) * (N + 2) ^ 2 = (N + 2) ^ (13 * k + 12) := by rw [← pow_add]
  have e2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
  have e3 : (N + 2) ^ (13 * k + 12) * (N + 2) = (N + 2) ^ (13 * k + 13) := by rw [← pow_succ]
  have hK1 : (N + 2) ^ (13 * k + 13) ≤ K := poly_mono N (by omega)
  have hNK : N + 2 ≤ (N + 2) ^ (13 * k + 12) := by
    calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := poly_mono N (by omega)
  have hpos : 0 < (N + 2) ^ (13 * k + 10) := Nat.pow_pos (by omega)
  have hA : 2 * (pre (dcode k N) M).length + 2 + (N + 2) ≤ K := by
    have : 2 * (pre (dcode k N) M).length + 2 ≤ (N + 2) ^ (13 * k + 12) := by
      rw [← e1]
      generalize (N + 2) ^ (13 * k + 10) = P at *
      generalize (N + 2) ^ 2 = Q at *
      generalize (pre (dcode k N) M).length = T at *
      nlinarith
    rw [← e3] at hK1
    generalize (N + 2) ^ (13 * k + 12) = P at *
    generalize (pre (dcode k N) M).length = T at *
    nlinarith
  have hk5 : 2 ^ (k + 5) ≤ K :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (poly_mono N (by omega))
  have hqK : fieldCard (N + 1) ^ (4 * k) ≤ K := le_trans hq (poly_mono N (by omega))
  have hq4K : fieldCard (N + 1) ^ 4 ≤ K := le_trans hq4 (poly_mono N (by omega))
  have h2kK : 2 ^ k ≤ K := le_trans h2k (poly_mono N (by omega))
  have hkK : 2 * k + 4 ≤ K := by
    have := pow_lt_poly N (2 * k + 4)
    exact le_trans this.le (poly_mono N (by omega))
  have hMK : M ≤ K := le_trans hM (poly_mono N (by omega))
  have hqq : 2 * fieldCard (N + 1) + 2 ≤ K := by
    have : 2 * fieldCard (N + 1) + 2 ≤ 4 * fieldCard (N + 1) ^ 2 := by
      generalize fieldCard (N + 1) = q at *; nlinarith
    omega
  have hqk2 : fieldCard (N + 1) ^ (4 * k) * 2 ^ k ≤ K := by
    calc fieldCard (N + 1) ^ (4 * k) * 2 ^ k ≤ (N + 2) ^ (2 * (4 * k)) * (N + 2) ^ k :=
          Nat.mul_le_mul hq h2k
      _ = (N + 2) ^ (9 * k) := by rw [← pow_add]; congr 1; omega
      _ ≤ K := poly_mono N (by omega)
  have hME : ∀ σ, (dME k).maxv N σ ≤ K := by
    intro σ
    have hr := maxv_rE N σ sE K (by simp only [sE, E.maxv, E.eval, max_le_iff]; omega)
      (by simp only [sE, E.eval]; exact hqq)
    have hre : (rE sE).eval N σ = fieldDegree (N + 1) := by simp [sE, E.eval]
    have hrq : fieldDegree (N + 1) < fieldCard (N + 1) := fieldDegree_lt _
    have hpow : 2 ^ (4 * fieldDegree (N + 1) * k) = fieldCard (N + 1) ^ (4 * k) := by
      rw [CN.fieldCard_pow]; ring_nf
    have hx : 4 * fieldDegree (N + 1) * k < 2 ^ (4 * fieldDegree (N + 1) * k) := Nat.lt_two_pow_self
    have hMe : fieldCard (N + 1) ^ (4 * k) * 2 ^ k * N = M := by
      show _ = dirCount k N * N; rw [hdc]
    have h4r : 4 * fieldDegree (N + 1) ≤ K := by
      have : fieldCard (N + 1) ≤ fieldCard (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    simp only [dME, E.maxv, E.eval, hre, hpow, max_le_iff]
    and_intros
    all_goals first | omega | (with_reducible exact hr)
  exact ⟨hM, hA, hk5, hME, by omega, hkK, h2kK, hqK, hq4K, h4q, hqq⟩
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE QAlgorithms.LocalHamiltonian
theorem AB_maxv (k N K : ℕ) (σ : List ℕ) (ex : E) (hex : ex.maxv N σ ≤ K) (hexe : ex.eval N σ < K)
    (hN : N + 2 ≤ K) (hk : 2 * k + 4 ≤ K) (h2k : 2 ^ k ≤ K)
    (hqk : fieldCard (N + 1) ^ (4 * k) ≤ K) (hq4 : fieldCard (N + 1) ^ 4 ≤ K)
    (h4q : 4 * fieldCard (N + 1) ^ 2 ≤ K) :
    (AE k ex).maxv N σ ≤ K ∧ (BE k ex).maxv N σ ≤ K := by
  have hs : sE.maxv N σ ≤ K := by simp only [sE, E.maxv, E.eval, max_le_iff]; omega
  have hse : sE.eval N σ = N + 1 := by simp [sE, E.eval]
  have hmod : ex.eval N σ % N ≤ ex.eval N σ := Nat.mod_le _ _
  have htu : (tupE k ex).maxv N σ ≤ K := by
    have : k ≤ K := by omega
    simp only [tupE, E.maxv, E.eval, max_le_iff]; omega
  have hsu : (subE k ex).maxv N σ ≤ K := by
    have : k ≤ K := by omega
    simp only [subE, E.maxv, E.eval, max_le_iff]; omega
  have hi : (iE ex).maxv N σ ≤ K := by
    simp only [iE, E.maxv, E.eval, max_le_iff]; omega
  constructor
  · exact maxv_subsetSignSumOffE N σ k _ _ _ _ K hs htu hsu hi (by rw [hse]; exact h4q)
      (by rw [hse]; exact hq4) (by rw [hse]; exact hqk) hk h2k
  · exact maxv_subsetSignSumOffE N σ k _ _ _ _ K hs htu hsu (by simp only [E.maxv]; omega)
      (by rw [hse]; exact h4q) (by rw [hse]; exact hq4) (by rw [hse]; exact hqk) hk h2k
theorem dir_bounds (k N : ℕ) :
    N + (catLen (dME k) (dEL k)).eval N [] + 2 < (N + 2) ^ (14 * k + 21) ∧
    (catLen (dME k) (dEL k)).maxv N [] < (N + 2) ^ (14 * k + 21) ∧
    ∀ j < (catLen (dME k) (dEL k)).eval N [],
      (catBit (dME k) (dEL k) (dEB k)).maxv N [j] < (N + 2) ^ (14 * k + 21) := by
  obtain ⟨hM, hA, hk5, hME, hNK, hkK, h2kK, hqK, hq4K, h4q, hqq⟩ := dir_facts k N
  set K := (N + 2) ^ (14 * k + 20) with hKdef
  set M := dirCount k N * N with hMdef
  have hKlt : K < (N + 2) ^ (14 * k + 21) := by
    have e : (N + 2) ^ (14 * k + 21) = K * (N + 2) := by rw [hKdef, ← pow_succ]
    have : 0 < K := Nat.pow_pos (by omega)
    rw [e]; nlinarith
  have hL := fun σ h => dEL_eval k N σ h
  have hB := fun σ h => dEB_eval k N σ h
  have hlen : (catLen (dME k) (dEL k)).eval N [] = (pre (dcode k N) M).length :=
    catLen_eval N M (dcode k N) (dEL k) hL (dME k) [] (dME_eval k N [])
  have hMK : M ≤ K := le_trans hM (poly_mono N (by omega))
  have hLm : ∀ σ, σ.getD 1 0 < M → (dEL k).maxv N σ ≤ K := by
    intro σ hσ
    have hNp : 0 < N := by rcases Nat.eq_zero_or_pos N with h0 | h0 <;> simp_all [M]
    obtain ⟨a1, a2⟩ := AB_maxv k N K σ (.v 1) (by simp only [E.maxv]; omega)
      (by simp only [E.eval]; omega) hNK hkK h2kK hqK hq4K h4q
    obtain ⟨b1, b2⟩ := AB_le k N σ (.v 1) hNp
    exact maxv_entLenE N σ k K hk5 _ _ a1 a2 b1 b2
  refine ⟨by omega, ?_, ?_⟩
  · have := catLen_maxv N M (dcode k N) (dEL k) hL (dME k) [] K (dME_eval k N []) (hME [])
      (by omega) hLm
    omega
  · intro j hj
    rw [hlen] at hj
    have := catBit_maxv N M (dcode k N) (dEL k) (dEB k) hL hB (dME k) j K (dME_eval k N [j])
      (hME [j]) (by omega) (by omega) hLm ?_
    · omega
    intro acc e he hacc
    have hNp : 0 < N := by rcases Nat.eq_zero_or_pos N with h0 | h0 <;> simp_all [M]
    obtain ⟨a1, a2⟩ := AB_maxv k N K (acc :: e :: [j]) (.v 1)
      (by simp only [E.maxv, List.getD_cons_succ, List.getD_cons_zero]; omega)
      (by simp only [E.eval, List.getD_cons_succ, List.getD_cons_zero]; omega) hNK hkK h2kK hqK hq4K h4q
    obtain ⟨b1, b2⟩ := AB_le k N (acc :: e :: [j]) (.v 1) hNp
    exact maxv_entBitE N _ k K hk5 _ _ _ a1 a2 b1 b2
      (by simp only [dOE, E.maxv, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]; omega)
theorem tab_l51 (k : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = directionTableCode k m :=
  ⟨circuitOf (dirProg k),
    constProg_nc _ _ (14 * k + 21) (fun N => (dir_bounds k N).1) (fun N => (dir_bounds k N).2.1)
      (fun N => (dir_bounds k N).2.2),
    dirProg_eval k⟩
end TAB
end UC
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (k : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = directionTableCode k m :=
  UC.TAB.tab_l51 k
