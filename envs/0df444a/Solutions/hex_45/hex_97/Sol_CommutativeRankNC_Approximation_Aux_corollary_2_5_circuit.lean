-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.corollary_2_5_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:46:26.581051+00:00
-- url     : https://prove2.me/submissions/9371ab35-6d8a-4a8d-9f36-60bbf9e29fcb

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
open CommutativeRankNC.Approximation in
theorem solution (t : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = signTableCode m t :=
  UC.TAB.tab_cor25 t
