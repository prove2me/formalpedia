-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.lemma_2_1_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:46:26.731399+00:00
-- url     : https://prove2.me/submissions/cb3388f6-feda-4c89-9a68-786c89b0e942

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
def mE : E := findE (.add .N (.c 1))
  (eqE (.add (.add (.v 1) (.c 1)) (.mul (.c 2) (rE (.v 1)))) .N (.c 1) (.c 0))
def rr : E := rE mE
def qq : E := qE mE
def Q2 : E := .mul qq qq
def r2 : E := .mul (.c 2) rr
def r4 : E := .mul (.c 4) rr
def tbE : E := .lt (.v 1) rr (bitE (.div (.v 0) qq) (.v 1)) (bitE (.mod (.v 0) qq) (.sub (.v 1) rr))
def XR : Ref := .inp (.add (.add mE (.c 1)) (.v 1))
def dEQ : Decl := ⟨[Q2, r2], .ite (.c 0) tbE (.or XR XR) (.not XR)⟩
def dCH : Decl := ⟨[Q2, r2], .ite (.v 1) (.c 1) (.or (.arr 0 [.v 0, .v 1]) (.arr 0 [.v 0, .v 1]))
  (.and (.arr 1 [.v 0, .sub (.v 1) (.c 1)]) (.arr 0 [.v 0, .v 1]))⟩
def aE : E := .div (.v 1) qq
def bE : E := .mod (.v 1) qq
def valE : E := .lt (.div (.v 0) rr) (.c 1) (fieldPolynomialCodeE mE)
  (.lt (.div (.v 0) rr) (.c 2) (fieldAddE mE aE bE)
    (.lt (.div (.v 0) rr) (.c 3) (fieldMulE mE aE bE) (fieldInvE mE aE)))
def fbE : E := bitE valE (.mod (.v 0) rr)
def CR : Ref := .arr 1 [.v 1, .sub r2 (.c 1)]
def dSEL : Decl := ⟨[r4, Q2], .ite (.c 0) fbE (.or CR CR) (.const false)⟩
def dT : Decl := ⟨[.add r2 (.c 1), r4, Q2],
  .ite (.v 0) (.c 1) (.or (.arr 2 [.v 1, .v 2]) (.arr 2 [.v 1, .v 2]))
    (.ite (.add (.mul (.c 2) (.v 2)) (.c 1)) Q2
      (.or (.arr 3 [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)])
           (.arr 3 [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)]))
      (.const false))⟩
def dOUT : Decl := ⟨[r4], .or (.arr 3 [r2, .v 0, .c 0]) (.arr 3 [r2, .v 0, .c 0])⟩
def fldProg : Prog := ⟨[dEQ, dCH, dSEL, dT, dOUT], 4⟩
def gN (j : ℕ) : ℕ := j + 1 + 2 * fieldDegree j
theorem fieldDegree_mono {a b : ℕ} (h : a ≤ b) : fieldDegree a ≤ fieldDegree b :=
  Nat.clog_mono_right 2 (max_le_max le_rfl h)
theorem gN_strict {a b : ℕ} (h : a < b) : gN a < gN b := by
  have := fieldDegree_mono h.le; unfold gN; omega
theorem mE_eval_gen (N : ℕ) (σ : List ℕ) :
    mE.eval N σ = ((List.range (N + 1)).find? (fun j => decide (0 < (if gN j = N then 1 else 0)))).getD 0 := by
  rw [mE, eval_findE N σ _ _ (fun j => if gN j = N then 1 else 0)]
  · simp [E.eval]
  · intro a j
    simp only [eval_eqE, E.eval, eval_rE, List.getD_cons_succ, List.getD_cons_zero, gN]
    by_cases h : j + 1 + 2 * fieldDegree j = N <;> simp [h]
theorem mE_le (N : ℕ) (σ : List ℕ) : mE.eval N σ ≤ N := by
  rw [mE_eval_gen]
  cases h : (List.range (N + 1)).find? (fun j => decide (0 < (if gN j = N then 1 else 0))) with
  | none => simp
  | some i =>
    rw [List.find?_range_eq_some] at h
    simp only [Option.getD_some]
    have := List.mem_range.mp h.2.1; omega
theorem mE_eval (m : ℕ) (σ : List ℕ) : mE.eval (gN m) σ = m := by
  rw [mE_eval_gen]
  have : (List.range (gN m + 1)).find? (fun j => decide (0 < (if gN j = gN m then 1 else 0))) =
      some m := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.mpr (by unfold gN; omega), ?_⟩
    intro j hj
    have := gN_strict hj
    simp [show gN j ≠ gN m by omega]
  rw [this]; rfl
theorem fieldInputCode_length (m a b : ℕ) : (fieldInputCode m a b).length = gN m := by
  simp [fieldInputCode, fixedBits, gN]; omega
theorem fieldInputCode_get (m a b l : ℕ) (hl : l < 2 * fieldDegree m) :
    (fieldInputCode m a b).getD (m + 1 + l) false =
      if l < fieldDegree m then a.testBit l else b.testBit (l - fieldDegree m) := by
  unfold fieldInputCode fixedBits
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  rw [show m + 1 + l - (m + 1) = l by omega]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simp; omega)]; simp [h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, show l - fieldDegree m < fieldDegree m by omega]
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
section
variable (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ)
theorem bv_ite_pos (e₁ e₂ : E) (t f : Body) (h : e₁.eval x.length σ < e₂.eval x.length σ) :
    bodyVal P x a cur σ (.ite e₁ e₂ t f) = bodyVal P x a cur σ t := by
  simp only [bodyVal]; rw [if_pos h]
theorem bv_ite_neg (e₁ e₂ : E) (t f : Body) (h : ¬ e₁.eval x.length σ < e₂.eval x.length σ) :
    bodyVal P x a cur σ (.ite e₁ e₂ t f) = bodyVal P x a cur σ f := by
  simp only [bodyVal]; rw [if_neg h]
theorem bv_or_arr (b b' : ℕ) (es es' : List E) (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) (es.map (E.eval x.length σ)) ((declAt P b).dimsN x.length))
    (hord : b < a ∨ (b = a ∧ lin ((declAt P b).dimsN x.length) (es.map (E.eval x.length σ)) < cur))
    (hb' : b' < P.decls.length)
    (hidx' : List.Forall₂ (· < ·) (es'.map (E.eval x.length σ)) ((declAt P b').dimsN x.length))
    (hord' : b' < a ∨ (b' = a ∧ lin ((declAt P b').dimsN x.length) (es'.map (E.eval x.length σ)) < cur)) :
    bodyVal P x a cur σ (.or (.arr b es) (.arr b' es')) =
      (val P x b (es.map (E.eval x.length σ)) || val P x b' (es'.map (E.eval x.length σ))) := by
  simp only [bodyVal, resolve_arr P x.length a cur σ b es hb hidx hord,
    resolve_arr P x.length a cur σ b' es' hb' hidx' hord']
  rw [wv_arr P x b _ hb hidx, wv_arr P x b' _ hb' hidx']
theorem bv_and_arr (b b' : ℕ) (es es' : List E) (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) (es.map (E.eval x.length σ)) ((declAt P b).dimsN x.length))
    (hord : b < a ∨ (b = a ∧ lin ((declAt P b).dimsN x.length) (es.map (E.eval x.length σ)) < cur))
    (hb' : b' < P.decls.length)
    (hidx' : List.Forall₂ (· < ·) (es'.map (E.eval x.length σ)) ((declAt P b').dimsN x.length))
    (hord' : b' < a ∨ (b' = a ∧ lin ((declAt P b').dimsN x.length) (es'.map (E.eval x.length σ)) < cur)) :
    bodyVal P x a cur σ (.and (.arr b es) (.arr b' es')) =
      (val P x b (es.map (E.eval x.length σ)) && val P x b' (es'.map (E.eval x.length σ))) := by
  simp only [bodyVal, resolve_arr P x.length a cur σ b es hb hidx hord,
    resolve_arr P x.length a cur σ b' es' hb' hidx' hord']
  rw [wv_arr P x b _ hb hidx, wv_arr P x b' _ hb' hidx']
theorem bv_or_inp (e : E) (he : e.eval x.length σ < x.length) :
    bodyVal P x a cur σ (.or (.inp e) (.inp e)) = x.getD (e.eval x.length σ) false := by
  simp only [bodyVal, resolve_inp P x.length a cur σ e he]
  rw [wv_inp P x _ he]; simp
theorem bv_not_inp (e : E) (he : e.eval x.length σ < x.length) :
    bodyVal P x a cur σ (.not (.inp e)) = !x.getD (e.eval x.length σ) false := by
  simp only [bodyVal, resolve_inp P x.length a cur σ e he]
  rw [wv_inp P x _ he]
end
theorem f2_iff (a b c d : ℕ) : List.Forall₂ (· < ·) [a, b] [c, d] ↔ a < c ∧ b < d := by
  constructor
  · intro h; cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact .cons h1 (.cons h2 .nil)
theorem f3_iff (a b c d e f : ℕ) :
    List.Forall₂ (· < ·) [a, b, c] [d, e, f] ↔ a < d ∧ b < e ∧ c < f := by
  constructor
  · intro h; cases h with | cons h1 h2 => cases h2 with | cons h3 h4 =>
      cases h4 with | cons h5 h6 => exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h2, h3⟩; exact .cons h1 (.cons h2 (.cons h3 .nil))
theorem lin2 (c d i j : ℕ) : lin [c, d] [i, j] = i * d + j := by simp [lin]
theorem lin3 (c d e i j k : ℕ) : lin [c, d, e] [i, j, k] = i * (d * e) + j * e + k := by
  simp [lin]; ring
section
variable (m a b : ℕ)
theorem rr_eval (σ : List ℕ) : rr.eval (gN m) σ = fieldDegree m := by simp [rr, mE_eval]
theorem qq_eval (σ : List ℕ) : qq.eval (gN m) σ = fieldCard m := by simp [qq, mE_eval]
theorem dims_fld (N : ℕ) :
    (declAt fldProg 0).dimsN N = [Q2.eval N [], r2.eval N []] ∧
    (declAt fldProg 1).dimsN N = [Q2.eval N [], r2.eval N []] ∧
    (declAt fldProg 2).dimsN N = [r4.eval N [], Q2.eval N []] ∧
    (declAt fldProg 3).dimsN N = [(E.add r2 (.c 1)).eval N [], r4.eval N [], Q2.eval N []] ∧
    (declAt fldProg 4).dimsN N = [r4.eval N []] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem body_fld :
    (declAt fldProg 0).body = dEQ.body ∧ (declAt fldProg 1).body = dCH.body ∧
    (declAt fldProg 2).body = dSEL.body ∧ (declAt fldProg 3).body = dT.body ∧
    (declAt fldProg 4).body = dOUT.body := ⟨rfl, rfl, rfl, rfl, rfl⟩
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
def tbit (m p l : ℕ) : Bool :=
  if l < fieldDegree m then (p / fieldCard m).testBit l else (p % fieldCard m).testBit (l - fieldDegree m)
def ibit (m a b l : ℕ) : Bool :=
  if l < fieldDegree m then a.testBit l else b.testBit (l - fieldDegree m)
theorem pos_mod_two_iff (y i : ℕ) : 0 < y / 2 ^ i % 2 ↔ y.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
theorem tbE_pos (m p l : ℕ) : 0 < tbE.eval (gN m) [p, l] ↔ tbit m p l = true := by
  simp only [tbE, E.eval, CE.eval_bitE, rr_eval, qq_eval, List.getD_cons_zero, List.getD_cons_succ, tbit]
  split_ifs <;> exact pos_mod_two_iff _ _
theorem fieldDegree_pos (m : ℕ) : 1 ≤ fieldDegree m := by
  unfold fieldDegree
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
theorem fieldCard_eq (m : ℕ) : fieldCard m = 2 ^ fieldDegree m := rfl
section
variable (m a b : ℕ)
theorem xlen : (fieldInputCode m a b).length = gN m := fieldInputCode_length m a b
theorem Q2_eval (σ : List ℕ) : Q2.eval (gN m) σ = fieldCard m * fieldCard m := by
  simp [Q2, E.eval, qq_eval]
theorem r2_eval (σ : List ℕ) : r2.eval (gN m) σ = 2 * fieldDegree m := by
  simp [r2, E.eval, rr_eval]
theorem r4_eval (σ : List ℕ) : r4.eval (gN m) σ = 4 * fieldDegree m := by
  simp [r4, E.eval, rr_eval]
theorem dims0 : (declAt fldProg 0).dimsN (gN m) = [fieldCard m * fieldCard m, 2 * fieldDegree m] := by
  rw [(dims_fld _).1, Q2_eval, r2_eval]
theorem dims1 : (declAt fldProg 1).dimsN (gN m) = [fieldCard m * fieldCard m, 2 * fieldDegree m] := by
  rw [(dims_fld _).2.1, Q2_eval, r2_eval]
theorem dims2 : (declAt fldProg 2).dimsN (gN m) = [4 * fieldDegree m, fieldCard m * fieldCard m] := by
  rw [(dims_fld _).2.2.1, Q2_eval, r4_eval]
theorem dims3 : (declAt fldProg 3).dimsN (gN m) =
    [2 * fieldDegree m + 1, 4 * fieldDegree m, fieldCard m * fieldCard m] := by
  rw [(dims_fld _).2.2.2.1, Q2_eval, r4_eval]; simp [E.eval, r2_eval]
theorem dims4 : (declAt fldProg 4).dimsN (gN m) = [4 * fieldDegree m] := by
  rw [(dims_fld _).2.2.2.2, r4_eval]
theorem vEQ (p l : ℕ) (hp : p < fieldCard m * fieldCard m) (hl : l < 2 * fieldDegree m) :
    val fldProg (fieldInputCode m a b) 0 [p, l] = decide (tbit m p l = ibit m a b l) := by
  have hN := xlen m a b
  rw [val_unfold_proof fldProg _ 0 [p, l] (by decide)
    (by rw [indices_mem_iff, hN, dims0, f2_iff]; exact ⟨hp, hl⟩)]
  rw [(body_fld).1]
  have hxr : (E.add (.add mE (.c 1)) (.v 1)).eval (fieldInputCode m a b).length [p, l] = m + 1 + l := by
    rw [hN]; simp [E.eval, mE_eval]
  have hlt : m + 1 + l < (fieldInputCode m a b).length := by rw [hN]; unfold gN; omega
  have hget := fieldInputCode_get m a b l hl
  show bodyVal fldProg _ 0 _ [p, l] (.ite (.c 0) tbE (.or XR XR) (.not XR)) = _
  by_cases ht : tbit m p l = true
  · rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by rw [hN]; simp only [E.eval]; exact (tbE_pos m p l).mpr ht)]
    rw [XR, bv_or_inp _ _ _ _ _ _ (by rw [hxr]; exact hlt), hxr, hget, ht]
    unfold ibit; split_ifs <;> simp
  · rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by rw [hN]; simp only [E.eval]; exact fun h => ht ((tbE_pos m p l).mp h))]
    rw [XR, bv_not_inp _ _ _ _ _ _ (by rw [hxr]; exact hlt), hxr, hget]
    simp only [Bool.not_eq_true] at ht
    rw [ht]; unfold ibit; split_ifs <;> simp
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
section
variable (m a b : ℕ)
theorem vCH (p l : ℕ) (hp : p < fieldCard m * fieldCard m) (hl : l < 2 * fieldDegree m) :
    val fldProg (fieldInputCode m a b) 1 [p, l] =
      decide (∀ l' ≤ l, tbit m p l' = ibit m a b l') := by
  have hN := xlen m a b
  induction l with
  | zero =>
    rw [val_unfold_proof fldProg _ 1 [p, 0] (by decide)
      (by rw [indices_mem_iff, hN, dims1, f2_iff]; exact ⟨hp, hl⟩)]
    rw [(body_fld).2.1]
    show bodyVal fldProg _ 1 _ [p, 0] (.ite (.v 1) (.c 1) (.or (.arr 0 [.v 0, .v 1]) (.arr 0 [.v 0, .v 1]))
      (.and (.arr 1 [.v 0, .sub (.v 1) (.c 1)]) (.arr 0 [.v 0, .v 1]))) = _
    rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by simp [E.eval])]
    rw [bv_or_arr _ _ _ _ _ 0 0 _ _ (by decide) (by rw [hN, dims0]; simp [E.eval]; omega) (Or.inl (by decide))
      (by decide) (by rw [hN, dims0]; simp [E.eval]; omega) (Or.inl (by decide))]
    simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_self]
    rw [vEQ m a b p 0 hp hl]
    apply decide_eq_decide.mpr
    constructor
    · intro h l' hl'; rw [Nat.le_zero.mp hl']; exact h
    · intro h; exact h 0 le_rfl
  | succ l ih =>
    rw [val_unfold_proof fldProg _ 1 [p, l + 1] (by decide)
      (by rw [indices_mem_iff, hN, dims1, f2_iff]; exact ⟨hp, hl⟩)]
    rw [(body_fld).2.1]
    show bodyVal fldProg _ 1 _ [p, l + 1] (.ite (.v 1) (.c 1) (.or (.arr 0 [.v 0, .v 1]) (.arr 0 [.v 0, .v 1]))
      (.and (.arr 1 [.v 0, .sub (.v 1) (.c 1)]) (.arr 0 [.v 0, .v 1]))) = _
    rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by simp [E.eval])]
    rw [bv_and_arr _ _ _ _ _ 1 0 _ _ (by decide) (by rw [hN, dims1]; simp [E.eval]; omega)
      (Or.inr ⟨rfl, by rw [hN, dims1]; simp [E.eval, lin2]⟩)
      (by decide) (by rw [hN, dims0]; simp [E.eval]; omega) (Or.inl (by decide))]
    simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_sub_cancel]
    rw [ih (by omega), vEQ m a b p (l + 1) hp hl, ← Bool.decide_and]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨h1, h2⟩ l' hl'
      rcases Nat.lt_or_eq_of_le hl' with h | h
      · exact h1 l' (by omega)
      · rw [h]; exact h2
    · intro h; exact ⟨fun l' hl' => h l' (by omega), h _ le_rfl⟩
theorem testBit_ext_lt (r u v : ℕ) (hu : u < 2 ^ r) (hv : v < 2 ^ r)
    (h : ∀ i < r, u.testBit i = v.testBit i) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < r
  · exact h i hi
  · have h2 : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
theorem CH_full (p : ℕ) (hp : p < fieldCard m * fieldCard m) (ha : a < fieldCard m) (hb : b < fieldCard m) :
    (∀ l' ≤ 2 * fieldDegree m - 1, tbit m p l' = ibit m a b l') ↔ p = a * fieldCard m + b := by
  have hr := fieldDegree_pos m
  have hq : 0 < fieldCard m := Nat.pow_pos (by norm_num)
  constructor
  · intro h
    have h1 : p / fieldCard m = a := by
      apply testBit_ext_lt (fieldDegree m) _ _ (by rw [← fieldCard_eq]; exact Nat.div_lt_of_lt_mul hp)
        (by rw [← fieldCard_eq]; exact ha)
      intro i hi
      have := h i (by omega)
      simpa [tbit, ibit, hi] using this
    have h2 : p % fieldCard m = b := by
      apply testBit_ext_lt (fieldDegree m) _ _ (by rw [← fieldCard_eq]; exact Nat.mod_lt _ hq)
        (by rw [← fieldCard_eq]; exact hb)
      intro i hi
      have := h (fieldDegree m + i) (by omega)
      simpa [tbit, ibit] using this
    rw [← h1, ← h2, Nat.mul_comm, Nat.div_add_mod]
  · rintro rfl l' _
    have e1 : (a * fieldCard m + b) / fieldCard m = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, Nat.zero_add]
    have e2 : (a * fieldCard m + b) % fieldCard m = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    simp [tbit, ibit, e1, e2]
def fbit (j : ℕ) : Bool := decide (0 < fbE.eval (gN m) [j, a * fieldCard m + b])
theorem vSEL (j p : ℕ) (hj : j < 4 * fieldDegree m) (hp : p < fieldCard m * fieldCard m)
    (ha : a < fieldCard m) (hb : b < fieldCard m) :
    val fldProg (fieldInputCode m a b) 2 [j, p] = (decide (p = a * fieldCard m + b) && fbit m a b j) := by
  have hN := xlen m a b
  have hr := fieldDegree_pos m
  rw [val_unfold_proof fldProg _ 2 [j, p] (by decide)
    (by rw [indices_mem_iff, hN, dims2, f2_iff]; exact ⟨hj, hp⟩)]
  rw [(body_fld).2.2.1]
  show bodyVal fldProg _ 2 _ [j, p] (.ite (.c 0) fbE (.or CR CR) (.const false)) = _
  by_cases hp0 : p = a * fieldCard m + b
  · subst hp0
    by_cases hf : fbit m a b j = true
    · rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval, fbit] using hf)]
      rw [CR, bv_or_arr _ _ _ _ _ 1 1 _ _ (by decide)
        (by rw [hN, dims1]; simp [E.eval, r2_eval]; omega) (Or.inl (by decide))
        (by decide) (by rw [hN, dims1]; simp [E.eval, r2_eval]; omega) (Or.inl (by decide))]
      simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_self]
      rw [hN, r2_eval, vCH m a b _ _ hp (by omega), hf]
      simp only [decide_true, Bool.and_true]
      exact decide_eq_true ((CH_full m a b _ hp ha hb).mpr rfl)
    · rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval, fbit] using hf)]
      simp only [bodyVal]; simp only [Bool.not_eq_true] at hf; simp [hf]
  · by_cases hf : 0 < fbE.eval (gN m) [j, p]
    · rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval] using hf)]
      rw [CR, bv_or_arr _ _ _ _ _ 1 1 _ _ (by decide)
        (by rw [hN, dims1]; simp [E.eval, r2_eval]; omega) (Or.inl (by decide))
        (by decide) (by rw [hN, dims1]; simp [E.eval, r2_eval]; omega) (Or.inl (by decide))]
      simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_self]
      rw [hN, r2_eval, vCH m a b _ _ hp (by omega)]
      simp only [hp0, decide_false, Bool.false_and]
      exact decide_eq_false (fun h => hp0 ((CH_full m a b _ hp ha hb).mp h))
    · rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval] using hf)]
      simp [bodyVal, hp0]
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE
section
variable (m a b : ℕ)
theorem Q2_even : fieldCard m * fieldCard m % 2 = 0 := by
  have hr := fieldDegree_pos m
  rw [fieldCard_eq, ← pow_add, show fieldDegree m + fieldDegree m = (2 * fieldDegree m - 1) + 1 by omega,
    pow_succ]; simp
theorem vT (l j p : ℕ) (hl : l ≤ 2 * fieldDegree m) (hj : j < 4 * fieldDegree m)
    (hp : p < fieldCard m * fieldCard m) (ha : a < fieldCard m) (hb : b < fieldCard m) :
    val fldProg (fieldInputCode m a b) 3 [l, j, p] =
      (decide (p = (a * fieldCard m + b) / 2 ^ l) && fbit m a b j) := by
  have hN := xlen m a b
  have hr := fieldDegree_pos m
  induction l generalizing p with
  | zero =>
    rw [val_unfold_proof fldProg _ 3 [0, j, p] (by decide)
      (by rw [indices_mem_iff, hN, dims3, f3_iff]; exact ⟨by omega, hj, hp⟩)]
    rw [(body_fld).2.2.2.1]
    show bodyVal fldProg _ 3 _ [0, j, p] (.ite (.v 0) (.c 1) (.or (.arr 2 [.v 1, .v 2]) (.arr 2 [.v 1, .v 2]))
      (.ite (.add (.mul (.c 2) (.v 2)) (.c 1)) Q2
        (.or (.arr 3 [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)])
             (.arr 3 [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)]))
        (.const false))) = _
    rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by simp [E.eval])]
    rw [bv_or_arr _ _ _ _ _ 2 2 _ _ (by decide) (by rw [hN, dims2]; simp [E.eval]; omega) (Or.inl (by decide))
      (by decide) (by rw [hN, dims2]; simp [E.eval]; omega) (Or.inl (by decide))]
    simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_self]
    rw [vSEL m a b j p hj hp ha hb]; simp
  | succ l ih =>
    rw [val_unfold_proof fldProg _ 3 [l + 1, j, p] (by decide)
      (by rw [indices_mem_iff, hN, dims3, f3_iff]; exact ⟨by omega, hj, hp⟩)]
    rw [(body_fld).2.2.2.1]
    show bodyVal fldProg _ 3 _ [l + 1, j, p] (.ite (.v 0) (.c 1) (.or (.arr 2 [.v 1, .v 2]) (.arr 2 [.v 1, .v 2]))
      (.ite (.add (.mul (.c 2) (.v 2)) (.c 1)) Q2
        (.or (.arr 3 [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)])
             (.arr 3 [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)]))
        (.const false))) = _
    rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by simp [E.eval])]
    have hdiv : (a * fieldCard m + b) / 2 ^ (l + 1) = (a * fieldCard m + b) / 2 ^ l / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hle : (a * fieldCard m + b) / 2 ^ l ≤ a * fieldCard m + b := Nat.div_le_self _ _
    have hp0 : a * fieldCard m + b < fieldCard m * fieldCard m := by nlinarith
    have hev := Q2_even m
    by_cases h2 : 2 * p + 1 < fieldCard m * fieldCard m
    · rw [bv_ite_pos _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval, Q2_eval] using h2)]
      have hD : p + 1 < 4 * fieldDegree m * (fieldCard m * fieldCard m) := by nlinarith
      rw [bv_or_arr _ _ _ _ _ 3 3 _ _ (by decide)
        (by rw [hN, dims3]; simp [E.eval]; omega)
        (Or.inr ⟨rfl, by rw [hN, dims3]; simp only [List.map, E.eval, List.getD_cons_zero,
          List.getD_cons_succ, lin3, Nat.add_sub_cancel]; nlinarith⟩)
        (by decide) (by rw [hN, dims3]; simp [E.eval]; omega)
        (Or.inr ⟨rfl, by rw [hN, dims3]; simp only [List.map, E.eval, List.getD_cons_zero,
          List.getD_cons_succ, lin3, Nat.add_sub_cancel]; nlinarith⟩)]
      simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.add_sub_cancel]
      rw [ih (2 * p) (by omega) (by omega), ih (2 * p + 1) (by omega) (by omega), hdiv]
      cases fbit m a b j
      · simp
      · simp only [Bool.and_true, ← Bool.decide_or]
        apply decide_eq_decide.mpr; omega
    · rw [bv_ite_neg _ _ _ _ _ _ _ _ _ (by rw [hN]; simpa [E.eval, Q2_eval] using h2)]
      simp only [bodyVal]
      have : p ≠ (a * fieldCard m + b) / 2 ^ (l + 1) := by
        rw [hdiv]; intro h; omega
      simp [this]
theorem vOUT (j : ℕ) (hj : j < 4 * fieldDegree m) (ha : a < fieldCard m) (hb : b < fieldCard m) :
    val fldProg (fieldInputCode m a b) 4 [j] = fbit m a b j := by
  have hN := xlen m a b
  have hr := fieldDegree_pos m
  have hq : 0 < fieldCard m := Nat.pow_pos (by norm_num)
  rw [val_unfold_proof fldProg _ 4 [j] (by decide)
    (by rw [indices_mem_iff, hN, dims4, forall2_single]; exact hj)]
  rw [(body_fld).2.2.2.2]
  show bodyVal fldProg _ 4 _ [j] (.or (.arr 3 [r2, .v 0, .c 0]) (.arr 3 [r2, .v 0, .c 0])) = _
  rw [bv_or_arr _ _ _ _ _ 3 3 _ _ (by decide)
    (by rw [hN, dims3]; simp [E.eval, r2_eval]; exact ⟨hj, hq.ne'⟩) (Or.inl (by decide))
    (by decide) (by rw [hN, dims3]; simp [E.eval, r2_eval]; exact ⟨hj, hq.ne'⟩) (Or.inl (by decide))]
  simp only [List.map, E.eval, List.getD_cons_zero, List.getD_cons_succ, Bool.or_self]
  rw [hN, r2_eval, vT m a b _ _ _ le_rfl hj (Nat.mul_pos hq hq) ha hb]
  have hp0 : a * fieldCard m + b < fieldCard m * fieldCard m := by nlinarith
  have : (a * fieldCard m + b) / 2 ^ (2 * fieldDegree m) = 0 := by
    apply Nat.div_eq_of_lt
    rw [two_mul, pow_add, ← fieldCard_eq]; exact hp0
  rw [this]; simp
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE KarpLiptonOM
noncomputable def blk (m a b i : ℕ) : ℕ :=
  if i < 1 then fieldPolynomialCode m else if i < 2 then fieldAdd m a b
  else if i < 3 then fieldMul m a b else fieldInv m a
theorem dec_bit (y i : ℕ) : decide (0 < y / 2 ^ i % 2) = y.testBit i := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, pos_mod_two_iff]
section
variable (m a b : ℕ)
theorem fbit_eq (j : ℕ) (ha : a < fieldCard m) (hb : b < fieldCard m) :
    fbit m a b j = (blk m a b (j / fieldDegree m)).testBit (j % fieldDegree m) := by
  have hq : 0 < fieldCard m := Nat.pow_pos (by norm_num)
  have e1 : (a * fieldCard m + b) / fieldCard m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (a * fieldCard m + b) % fieldCard m = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hv : valE.eval (gN m) [j, a * fieldCard m + b] = blk m a b (j / fieldDegree m) := by
    simp only [valE, aE, bE, E.eval, CE.eval_fieldPolynomialCodeE, CE.eval_fieldAddE, CE.eval_fieldMulE,
      CE.eval_fieldInvE, mE_eval, rr_eval, qq_eval, List.getD_cons_zero, List.getD_cons_succ, e1, e2, blk]
  unfold fbit fbE
  simp only [CE.eval_bitE, hv, E.eval, rr_eval, List.getD_cons_zero]
  exact dec_bit _ _
theorem divmod_aux (r x y k : ℕ) (hx : x < r) (hy : y = k * r + x) : y / r = k ∧ y % r = x := by
  subst hy
  have hr : 0 < r := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
theorem outcode_eq : fieldOutputCode m a b =
    (List.range (4 * fieldDegree m)).map
      (fun j => (blk m a b (j / fieldDegree m)).testBit (j % fieldDegree m)) := by
  set r := fieldDegree m with hrdef
  rw [show 4 * r = r + r + r + r by ring, List.range_add, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map]
  unfold fieldOutputCode fixedBits
  rw [← hrdef]
  congr 1; congr 1; congr 1
  · apply List.map_congr_left; intro x hx; rw [List.mem_range] at hx
    obtain ⟨h1, h2⟩ := divmod_aux r x x 0 hx (by ring)
    rw [h1, h2]; simp [blk]
  · apply List.map_congr_left; intro x hx; rw [List.mem_range] at hx
    obtain ⟨h1, h2⟩ := divmod_aux r x (r + x) 1 hx (by ring)
    simp only [Function.comp, h1, h2]; simp [blk]
  · apply List.map_congr_left; intro x hx; rw [List.mem_range] at hx
    obtain ⟨h1, h2⟩ := divmod_aux r x (r + r + x) 2 hx (by ring)
    simp only [Function.comp, h1, h2]; simp [blk]
  · apply List.map_congr_left; intro x hx; rw [List.mem_range] at hx
    obtain ⟨h1, h2⟩ := divmod_aux r x (r + r + r + x) 3 hx (by ring)
    simp only [Function.comp, h1, h2]; simp [blk]
theorem fld_outSize : outSize fldProg (gN m) = 4 * fieldDegree m := by
  show (dOUT).sizeN (gN m) = _
  simp [Decl.sizeN, Decl.dimsN, dOUT, r4_eval]
theorem fldProg_eval (ha : a < fieldCard m) (hb : b < fieldCard m) :
    booleanEval (circuitOf fldProg (fieldInputCode m a b).length) (fieldInputCode m a b) =
      fieldOutputCode m a b := by
  have hN := xlen m a b
  rw [booleanEval_circuitOf_proof, hN, fld_outSize, outcode_eq]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have := wv_arr fldProg (fieldInputCode m a b) 4 [j] (by decide)
    (by rw [hN, dims4, forall2_single]; exact hj)
  rw [hN, dims4, lin_single] at this
  rw [show fldProg.out = 4 from rfl, this, vOUT m a b j hj ha hb, fbit_eq m a b j ha hb]
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE KarpLiptonOM
theorem refDep_arr_le' (P : Prog) (N a cur : ℕ) (σ : List ℕ) (b : ℕ) (es : List E)
    (hb : b < P.decls.length) (D : ℕ)
    (h : List.Forall₂ (· < ·) (es.map (E.eval N σ)) ((declAt P b).dimsN N) →
      dep P N b (es.map (E.eval N σ)) ≤ D) :
    refDep P N a cur σ (.arr b es) ≤ D := by
  unfold refDep
  cases hr : (Ref.arr b es).resolve P N a cur σ with
  | none => exact Nat.zero_le _
  | some w =>
    simp only [Ref.resolve, decls_get P b hb] at hr
    split_ifs at hr with hc
    injection hr with hr
    subst hr
    dsimp only
    rw [depths_arr_proof P N b _ hb hc.1]
    exact h hc.1
theorem mE_indep (N : ℕ) (σ : List ℕ) : mE.eval N σ = mE.eval N [] := by
  rw [mE_eval_gen, mE_eval_gen]
section
variable (N : ℕ)
theorem rrG (σ : List ℕ) : rr.eval N σ = fieldDegree (mE.eval N []) := by
  simp [rr, mE_indep N σ]
theorem Q2G (σ : List ℕ) : Q2.eval N σ = fieldCard (mE.eval N []) * fieldCard (mE.eval N []) := by
  simp [Q2, qq, E.eval, mE_indep N σ]
theorem r2G (σ : List ℕ) : r2.eval N σ = 2 * fieldDegree (mE.eval N []) := by
  simp [r2, E.eval, rrG]
theorem r4G (σ : List ℕ) : r4.eval N σ = 4 * fieldDegree (mE.eval N []) := by
  simp [r4, E.eval, rrG]
theorem dimsG1 : (declAt fldProg 1).dimsN N =
    [fieldCard (mE.eval N []) * fieldCard (mE.eval N []), 2 * fieldDegree (mE.eval N [])] := by
  rw [(dims_fld _).2.1, Q2G, r2G]
theorem dimsG2 : (declAt fldProg 2).dimsN N =
    [4 * fieldDegree (mE.eval N []), fieldCard (mE.eval N []) * fieldCard (mE.eval N [])] := by
  rw [(dims_fld _).2.2.1, Q2G, r4G]
theorem dimsG3 : (declAt fldProg 3).dimsN N =
    [2 * fieldDegree (mE.eval N []) + 1, 4 * fieldDegree (mE.eval N []),
      fieldCard (mE.eval N []) * fieldCard (mE.eval N [])] := by
  rw [(dims_fld _).2.2.2.1, Q2G, r4G]; simp [E.eval, r2G]
theorem dimsG4 : (declAt fldProg 4).dimsN N = [4 * fieldDegree (mE.eval N [])] := by
  rw [(dims_fld _).2.2.2.2, r4G]
theorem dEQ_dep (idx : List ℕ) (h : idx ∈ indices ((declAt fldProg 0).dimsN N)) :
    dep fldProg N 0 idx ≤ 1 := by
  refine le_trans (dep_unfold_le_proof fldProg N 0 idx (by decide) h) ?_
  rw [(body_fld).1]
  show bodyDep fldProg N 0 _ idx (.ite (.c 0) tbE (.or XR XR) (.not XR)) ≤ 1
  simp only [bodyDep, XR, refDep_inp]
  split_ifs <;> simp
theorem dCH_dep (p l : ℕ) (h : List.Forall₂ (· < ·) [p, l] ((declAt fldProg 1).dimsN N)) :
    dep fldProg N 1 [p, l] ≤ l + 2 := by
  induction l with
  | zero =>
    refine le_trans (dep_unfold_le_proof fldProg N 1 _ (by decide) ((indices_mem_iff _ _).mpr h)) ?_
    rw [(body_fld).2.1]
    show bodyDep fldProg N 1 _ [p, 0] (.ite (.v 1) (.c 1) (.or (.arr 0 [.v 0, .v 1]) (.arr 0 [.v 0, .v 1]))
      (.and (.arr 1 [.v 0, .sub (.v 1) (.c 1)]) (.arr 0 [.v 0, .v 1]))) ≤ _
    simp only [bodyDep, E.eval, List.getD_cons_succ, List.getD_cons_zero, show (0:ℕ) < 1 from one_pos, if_true]
    have := refDep_arr_le' fldProg N 1 (lin ((declAt fldProg 1).dimsN N) [p, 0]) [p, 0] 0 [.v 0, .v 1]
      (by decide) 1 (fun hf => dEQ_dep N _ ((indices_mem_iff _ _).mpr hf))
    omega
  | succ l ih =>
    refine le_trans (dep_unfold_le_proof fldProg N 1 _ (by decide) ((indices_mem_iff _ _).mpr h)) ?_
    rw [(body_fld).2.1]
    show bodyDep fldProg N 1 _ [p, l + 1] (.ite (.v 1) (.c 1) (.or (.arr 0 [.v 0, .v 1]) (.arr 0 [.v 0, .v 1]))
      (.and (.arr 1 [.v 0, .sub (.v 1) (.c 1)]) (.arr 0 [.v 0, .v 1]))) ≤ _
    simp only [bodyDep, E.eval, List.getD_cons_succ, List.getD_cons_zero,
      show ¬ (l + 1 < 1) by omega, if_false]
    have h1 := refDep_arr_le' fldProg N 1 (lin ((declAt fldProg 1).dimsN N) [p, l + 1]) [p, l + 1] 1
      [.v 0, .sub (.v 1) (.c 1)] (by decide) (l + 2) (fun hf => by
        simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel] at hf ⊢
        exact ih hf)
    have h2 := refDep_arr_le' fldProg N 1 (lin ((declAt fldProg 1).dimsN N) [p, l + 1]) [p, l + 1] 0
      [.v 0, .v 1] (by decide) 1 (fun hf => dEQ_dep N _ ((indices_mem_iff _ _).mpr hf))
    omega
theorem dSEL_dep (j p : ℕ) (h : List.Forall₂ (· < ·) [j, p] ((declAt fldProg 2).dimsN N)) :
    dep fldProg N 2 [j, p] ≤ 2 * fieldDegree (mE.eval N []) + 2 := by
  have hr := fieldDegree_pos (mE.eval N [])
  refine le_trans (dep_unfold_le_proof fldProg N 2 _ (by decide) ((indices_mem_iff _ _).mpr h)) ?_
  rw [(body_fld).2.2.1]
  show bodyDep fldProg N 2 _ [j, p] (.ite (.c 0) fbE (.or CR CR) (.const false)) ≤ _
  simp only [bodyDep]
  split_ifs
  · have := refDep_arr_le' fldProg N 2 (lin ((declAt fldProg 2).dimsN N) [j, p]) [j, p] 1
      [.v 1, .sub r2 (.c 1)] (by decide) (2 * fieldDegree (mE.eval N []) + 1) (fun hf => by
        simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero, r2G] at hf ⊢
        have := dCH_dep N _ _ hf; omega)
    simp only [CR]; omega
  · omega
theorem dT_dep (l j p : ℕ) (h : List.Forall₂ (· < ·) [l, j, p] ((declAt fldProg 3).dimsN N)) :
    dep fldProg N 3 [l, j, p] ≤ 2 * fieldDegree (mE.eval N []) + 3 + l := by
  induction l generalizing p with
  | zero =>
    refine le_trans (dep_unfold_le_proof fldProg N 3 _ (by decide) ((indices_mem_iff _ _).mpr h)) ?_
    rw [(body_fld).2.2.2.1]
    show bodyDep fldProg N 3 _ [0, j, p] (.ite (.v 0) (.c 1) (.or (.arr 2 [.v 1, .v 2]) (.arr 2 [.v 1, .v 2]))
      (.ite (.add (.mul (.c 2) (.v 2)) (.c 1)) Q2
        (.or (.arr 3 [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)])
             (.arr 3 [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)]))
        (.const false))) ≤ _
    simp only [bodyDep, E.eval, List.getD_cons_succ, List.getD_cons_zero, show (0:ℕ) < 1 from one_pos, if_true]
    have := refDep_arr_le' fldProg N 3 (lin ((declAt fldProg 3).dimsN N) [0, j, p]) [0, j, p] 2
      [.v 1, .v 2] (by decide) (2 * fieldDegree (mE.eval N []) + 2) (fun hf => by
        simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero] at hf ⊢
        exact dSEL_dep N _ _ hf)
    omega
  | succ l ih =>
    refine le_trans (dep_unfold_le_proof fldProg N 3 _ (by decide) ((indices_mem_iff _ _).mpr h)) ?_
    rw [(body_fld).2.2.2.1]
    show bodyDep fldProg N 3 _ [l + 1, j, p] (.ite (.v 0) (.c 1) (.or (.arr 2 [.v 1, .v 2]) (.arr 2 [.v 1, .v 2]))
      (.ite (.add (.mul (.c 2) (.v 2)) (.c 1)) Q2
        (.or (.arr 3 [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)])
             (.arr 3 [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)]))
        (.const false))) ≤ _
    simp only [bodyDep, E.eval, List.getD_cons_succ, List.getD_cons_zero,
      show ¬ (l + 1 < 1) by omega, if_false]
    split_ifs
    · have h1 := refDep_arr_le' fldProg N 3 (lin ((declAt fldProg 3).dimsN N) [l + 1, j, p]) [l + 1, j, p] 3
        [.sub (.v 0) (.c 1), .v 1, .mul (.c 2) (.v 2)] (by decide) (2 * fieldDegree (mE.eval N []) + 3 + l)
        (fun hf => by
          simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel] at hf ⊢
          exact ih _ hf)
      have h2 := refDep_arr_le' fldProg N 3 (lin ((declAt fldProg 3).dimsN N) [l + 1, j, p]) [l + 1, j, p] 3
        [.sub (.v 0) (.c 1), .v 1, .add (.mul (.c 2) (.v 2)) (.c 1)] (by decide)
        (2 * fieldDegree (mE.eval N []) + 3 + l)
        (fun hf => by
          simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel] at hf ⊢
          exact ih _ hf)
      omega
    · simp
theorem dOUT_dep (j : ℕ) (hj : j < 4 * fieldDegree (mE.eval N [])) :
    dep fldProg N 4 [j] ≤ 4 * fieldDegree (mE.eval N []) + 4 := by
  have hq : 0 < fieldCard (mE.eval N []) := Nat.pow_pos (by norm_num)
  refine le_trans (dep_unfold_le_proof fldProg N 4 _ (by decide)
    ((indices_mem_iff _ _).mpr (by rw [dimsG4, forall2_single]; exact hj))) ?_
  rw [(body_fld).2.2.2.2]
  show bodyDep fldProg N 4 _ [j] (.or (.arr 3 [r2, .v 0, .c 0]) (.arr 3 [r2, .v 0, .c 0])) ≤ _
  simp only [bodyDep]
  have := refDep_arr_le' fldProg N 4 (lin ((declAt fldProg 4).dimsN N) [j]) [j] 3
      [r2, .v 0, .c 0] (by decide) (4 * fieldDegree (mE.eval N []) + 3) (fun hf => by
        simp only [List.map, E.eval, List.getD_cons_succ, List.getD_cons_zero, r2G] at hf ⊢
        have := dT_dep N _ _ _ hf; omega)
  omega
theorem fld_outSizeG : outSize fldProg N = 4 * fieldDegree (mE.eval N []) := by
  show (dOUT).sizeN N = _
  simp [Decl.sizeN, Decl.dimsN, dOUT, r4G]
theorem fld_depth : circuitDepth (circuitOf fldProg N) ≤ 4 * fieldDegree (mE.eval N []) + 5 := by
  have := circuitDepth_circuitOf_le_proof fldProg N (4 * fieldDegree (mE.eval N []) + 4) ?_
  · omega
  intro j hj
  rw [fld_outSizeG] at hj
  have e1 := depths_arr_proof fldProg N 4 [j] (by decide) (by rw [dimsG4, forall2_single]; exact hj)
  rw [dimsG4, lin_single] at e1
  rw [show fldProg.out = 4 from rfl, e1]
  exact dOUT_dep N j hj
theorem two_pow_logBound' : N + 2 ≤ 2 ^ logBound N := by
  unfold logBound
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
theorem fieldDegree_le_logBound : fieldDegree (mE.eval N []) ≤ logBound N := by
  unfold fieldDegree
  apply Nat.clog_le_of_le_pow
  have := mE_le N []
  have := two_pow_logBound' N
  omega
theorem fld_depth_log : circuitDepth (circuitOf fldProg N) ≤ 9 * logBound N ^ 2 := by
  have h1 := fld_depth N
  have h2 := fieldDegree_le_logBound N
  have h3 := logBound_pos N
  have : logBound N ≤ logBound N ^ 2 := by nlinarith
  omega
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE KarpLiptonOM
theorem f1_inv (idx : List ℕ) (c : ℕ) (h : List.Forall₂ (· < ·) idx [c]) :
    ∃ j, idx = [j] ∧ j < c := by
  cases h with | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
theorem f2_inv (idx : List ℕ) (c d : ℕ) (h : List.Forall₂ (· < ·) idx [c, d]) :
    ∃ i j, idx = [i, j] ∧ i < c ∧ j < d := by
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4; exact ⟨_, _, rfl, h1, h3⟩
theorem f3_inv (idx : List ℕ) (c d e : ℕ) (h : List.Forall₂ (· < ·) idx [c, d, e]) :
    ∃ i j k, idx = [i, j, k] ∧ i < c ∧ j < d ∧ k < e := by
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4 with | cons h5 h6 =>
    cases h6; exact ⟨_, _, _, rfl, h1, h3, h5⟩
section
variable (N : ℕ)
theorem X_mul (k : ℕ) : 2 ^ k * (N + 2) ≤ (N + 2) ^ (k + 1) := by
  rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
theorem X8 : 8 * (N + 2) ≤ (N + 2) ^ 8 :=
  le_trans (X_mul N 3) (poly_mono N (by omega))
theorem mE_maxv (σ : List ℕ) : mE.maxv N σ ≤ (N + 2) ^ 8 := by
  have hNK : N + 2 ≤ (N + 2) ^ 8 := by
    calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
      _ ≤ (N + 2) ^ 8 := poly_mono N (by omega)
  apply maxv_findE N σ _ _ _ (by simp [E.maxv, E.eval]; omega) (by simp [E.eval]; omega)
  intro acc j hacc hj
  simp only [E.eval] at hj hacc
  have h4 := four_fieldCard_sq_le N j 8 (by omega) (by omega)
  have hq2 := two_le_fieldCard j
  have hql := fieldCard_lt_poly N j (by omega)
  have hX := X8 N
  have hrq : fieldDegree j < fieldCard j := Nat.lt_two_pow_self
  have hqq : 2 * fieldCard j + 2 ≤ (N + 2) ^ 8 := by nlinarith
  have hr := maxv_rE N (acc :: j :: σ) (.v 1) ((N + 2) ^ 8) (by simp [E.maxv]; omega) (by simpa [E.eval] using hqq)
  simp only [eqE, E.maxv, E.eval, eval_rE, List.getD_cons_succ, List.getD_cons_zero, max_le_iff] at hr ⊢
  and_intros <;> omega
end
theorem prod_le_pow' (L : List ℕ) (K : ℕ) (h : ∀ x ∈ L, x ≤ K) : L.prod ≤ K ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    rw [Nat.mul_comm (K ^ L.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
section
variable (N : ℕ)
theorem K256 : 256 ≤ (N + 2) ^ 8 := by
  calc (256 : ℕ) = 2 ^ 8 := by norm_num
    _ ≤ (N + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
theorem qqG (σ : List ℕ) : qq.eval N σ = fieldCard (mE.eval N []) := by
  simp [qq, mE_indep N σ]
theorem fK (σ : List ℕ) : 4 * (fieldCard (mE.eval N σ) * fieldCard (mE.eval N σ)) ≤ (N + 2) ^ 8 := by
  have := four_fieldCard_sq_le N (mE.eval N σ) 8 (by have := mE_le N σ; omega) (by omega)
  rw [sq] at this; exact this
theorem rr_maxv (σ : List ℕ) : rr.maxv N σ ≤ (N + 2) ^ 8 := by
  have h := fK N σ
  have := two_le_fieldCard (mE.eval N σ)
  exact maxv_rE N σ mE _ (mE_maxv N σ) (by nlinarith)
theorem qq_maxv (σ : List ℕ) : qq.maxv N σ ≤ (N + 2) ^ 8 := by
  have h := fK N σ
  have := two_le_fieldCard (mE.eval N σ)
  exact maxv_qE N σ mE _ (mE_maxv N σ) (by nlinarith)
theorem basic_facts : 4 * (fieldCard (mE.eval N []) * fieldCard (mE.eval N [])) ≤ (N + 2) ^ 8 ∧
    2 ≤ fieldCard (mE.eval N []) ∧ fieldDegree (mE.eval N []) < fieldCard (mE.eval N []) ∧
    1 ≤ fieldDegree (mE.eval N []) ∧ 8 * (N + 2) ≤ (N + 2) ^ 8 ∧ mE.eval N [] ≤ N ∧
    fieldCard (mE.eval N []) < 2 * (N + 2) :=
  ⟨fK N [], two_le_fieldCard _, Nat.lt_two_pow_self, fieldDegree_pos _, X8 N, mE_le N [],
    fieldCard_lt_poly N _ (by have := mE_le N []; omega)⟩
theorem Q2_maxv (σ : List ℕ) : Q2.maxv N σ ≤ (N + 2) ^ 8 := by
  obtain ⟨h4, -⟩ := basic_facts N
  have := qq_maxv N σ
  simp only [Q2, E.maxv, qqG, max_le_iff]; and_intros <;> omega
theorem r2_maxv (σ : List ℕ) : (E.add r2 (.c 1)).maxv N σ ≤ (N + 2) ^ 8 ∧ r2.maxv N σ ≤ (N + 2) ^ 8 ∧
    r4.maxv N σ ≤ (N + 2) ^ 8 := by
  obtain ⟨h4, hq2, hRq, -⟩ := basic_facts N
  have := rr_maxv N σ
  have : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [r2, r4, E.maxv, E.eval, rrG, max_le_iff]; and_intros <;> omega
theorem tbE_maxv (p l : ℕ) (hp : p < fieldCard (mE.eval N []) * fieldCard (mE.eval N []))
    (hl : l < 2 * fieldDegree (mE.eval N [])) : tbE.maxv N [p, l] ≤ (N + 2) ^ 8 := by
  obtain ⟨h4, hq2, hRq, -⟩ := basic_facts N
  have h1 := rr_maxv N [p, l]
  have h2 := qq_maxv N [p, l]
  have hpow : 2 ^ l ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) := by
    rw [fieldCard_eq, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow' : 2 ^ (l - fieldDegree (mE.eval N [])) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [tbE, bitE, E.maxv, E.eval, rrG, qqG, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]
  and_intros <;> omega
theorem XR_maxv (p l : ℕ) (hl : l < 2 * fieldDegree (mE.eval N [])) :
    (E.add (.add mE (.c 1)) (.v 1)).maxv N [p, l] ≤ (N + 2) ^ 8 := by
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have := mE_maxv N [p, l]
  have := mE_indep N [p, l]
  simp only [E.maxv, E.eval, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]
  and_intros <;> omega
theorem fbE_maxv (j p : ℕ) (hj : j < 4 * fieldDegree (mE.eval N []))
    (hp : p < fieldCard (mE.eval N []) * fieldCard (mE.eval N [])) :
    fbE.maxv N [j, p] ≤ (N + 2) ^ 8 := by
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have h1 := rr_maxv N [j, p]
  have h2 := qq_maxv N [j, p]
  have hm0 : mE.eval N [j, p] ≤ N + 1 := by have := mE_le N [j, p]; omega
  have hmv := mE_maxv N [j, p]
  have ha : aE.maxv N [j, p] ≤ (N + 2) ^ 8 := by
    simp only [aE, E.maxv, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; omega
  have hb : bE.maxv N [j, p] ≤ (N + 2) ^ 8 := by
    simp only [bE, E.maxv, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; omega
  have hP := maxv_fieldPolynomialCodeE_poly N [j, p] mE 8 (by omega) hm0 hmv
  have hA := maxv_fieldAddE_poly N [j, p] mE aE bE 8 (by omega) hm0 hmv ha hb
  have hMu := maxv_fieldMulE_poly N [j, p] mE aE bE 8 (by omega) hm0 hmv ha hb
  have hI := maxv_fieldInvE_poly N [j, p] mE aE 8 (by omega) hm0 hmv ha
  have hpow : 2 ^ (j % fieldDegree (mE.eval N [])) ≤ fieldCard (mE.eval N []) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mod_lt _ (by omega)).le
  have : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [fbE, valE, bitE, E.maxv, E.eval, rrG, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]
  and_intros <;> omega
end
end TAB
end UC
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace UC
namespace TAB
open CE KarpLiptonOM
section
variable (N : ℕ)
theorem pow32 : (N + 2) ^ 32 = (N + 2) ^ 8 * (N + 2) ^ 8 * (N + 2) ^ 8 * (N + 2) ^ 8 := by
  rw [← pow_add, ← pow_add, ← pow_add]
theorem bEQ (idx : List ℕ) (hidx : List.Forall₂ (· < ·) idx (dEQ.dimsN N)) :
    ∀ e ∈ dEQ.body.exprs, e.maxv N idx ≤ (N + 2) ^ 8 := by
  intro e he
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  simp only [Decl.dimsN, dEQ, List.map, Q2G, r2G] at hidx
  obtain ⟨p, l, rfl, hp, hl⟩ := f2_inv _ _ _ hidx
  simp only [dEQ, Body.exprs, Ref.exprs, XR, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_assoc, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (with_reducible exact tbE_maxv N p l hp hl)
    | (with_reducible exact XR_maxv N p l hl)
    | (simp only [E.maxv]; omega)
theorem bCH (idx : List ℕ) (hidx : List.Forall₂ (· < ·) idx (dCH.dimsN N)) :
    ∀ e ∈ dCH.body.exprs, e.maxv N idx ≤ (N + 2) ^ 8 := by
  intro e he
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have hQ : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [Decl.dimsN, dCH, List.map, Q2G, r2G] at hidx
  obtain ⟨p, l, rfl, hp, hl⟩ := f2_inv _ _ _ hidx
  simp only [dCH, Body.exprs, Ref.exprs, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_assoc, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [E.maxv, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; and_intros <;> omega)
theorem bSEL (idx : List ℕ) (hidx : List.Forall₂ (· < ·) idx (dSEL.dimsN N)) :
    ∀ e ∈ dSEL.body.exprs, e.maxv N idx ≤ (N + 2) ^ 8 := by
  intro e he
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have hQ : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [Decl.dimsN, dSEL, List.map, Q2G, r4G] at hidx
  obtain ⟨j, p, rfl, hj, hp⟩ := f2_inv _ _ _ hidx
  simp only [dSEL, Body.exprs, Ref.exprs, CR, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_assoc, or_false] at he
  have := (r2_maxv N [j, p]).2.1
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (with_reducible exact fbE_maxv N j p hj hp)
    | (simp only [E.maxv, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; and_intros <;> omega)
theorem bT (idx : List ℕ) (hidx : List.Forall₂ (· < ·) idx (dT.dimsN N)) :
    ∀ e ∈ dT.body.exprs, e.maxv N idx ≤ (N + 2) ^ 8 := by
  intro e he
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have hQ : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [Decl.dimsN, dT, List.map, Q2G, r4G, E.eval, r2G] at hidx
  obtain ⟨l, j, p, rfl, hl, hj, hp⟩ := f3_inv _ _ _ _ hidx
  simp only [dT, Body.exprs, Ref.exprs, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_assoc, or_false] at he
  have := Q2_maxv N [l, j, p]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | omega | (simp only [E.maxv, E.eval, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; and_intros <;> omega)
theorem bOUT (idx : List ℕ) (hidx : List.Forall₂ (· < ·) idx (dOUT.dimsN N)) :
    ∀ e ∈ dOUT.body.exprs, e.maxv N idx ≤ (N + 2) ^ 8 := by
  intro e he
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  simp only [Decl.dimsN, dOUT, List.map, r4G] at hidx
  obtain ⟨j, rfl, hj⟩ := f1_inv _ _ hidx
  simp only [dOUT, Body.exprs, Ref.exprs, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_assoc, or_false] at he
  have := (r2_maxv N [j]).2.1
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | omega | (simp only [E.maxv, E.eval, List.getD_cons_succ, List.getD_cons_zero, max_le_iff]; and_intros <;> omega)
theorem fld_bounded : BoundedBy fldProg N ((N + 2) ^ 32) := by
  obtain ⟨h4, hq2, hRq, hR1, hX, hM, hqN⟩ := basic_facts N
  have hK := K256 N
  rw [pow32]
  generalize hKd : (N + 2) ^ 8 = K at *
  have hQ : fieldCard (mE.eval N []) ≤ fieldCard (mE.eval N []) * fieldCard (mE.eval N []) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have c1 : 256 * K ≤ K * K := Nat.mul_le_mul_right K hK
  have c2 : 256 * (K * K) ≤ K * K * K := by rw [Nat.mul_comm 256]; exact Nat.mul_le_mul_left _ hK
  have c3 : 256 * (K * K * K) ≤ K * K * K * K := by rw [Nat.mul_comm 256]; exact Nat.mul_le_mul_left _ hK
  have hdims : ∀ d ∈ fldProg.decls, ∀ x ∈ d.dimsN N, x ≤ K := by
    intro d hd x hx
    simp only [fldProg, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      simp [Decl.dimsN, dEQ, dCH, dSEL, dT, dOUT, Q2G, r2G, r4G, E.eval] at hx <;>
      rcases hx with rfl | rfl | rfl <;> omega
  have hlen : ∀ d ∈ fldProg.decls, (d.dimsN N).length ≤ 3 := by
    intro d hd
    simp only [fldProg, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [Decl.dimsN, dEQ, dCH, dSEL, dT, dOUT]
  have hprod : ∀ d ∈ fldProg.decls, ∀ k, ((d.dimsN N).drop k).prod ≤ K * K * K := by
    intro d hd k
    refine le_trans (prod_le_pow' _ K (fun x hx => hdims d hd x (List.mem_of_mem_drop hx))) ?_
    have : ((d.dimsN N).drop k).length ≤ 3 := by rw [List.length_drop]; have := hlen d hd; omega
    calc K ^ ((d.dimsN N).drop k).length ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) this
      _ = K * K * K := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gatesN_length]
    have hs : (fldProg.decls.map (Decl.sizeN · N)).sum ≤ 5 * (K * K * K) := by
      have : ∀ d ∈ fldProg.decls, d.sizeN N ≤ K * K * K := fun d hd => by
        have := hprod d hd 0; simpa [Decl.sizeN] using this
      have hl : fldProg.decls.length = 5 := rfl
      calc (fldProg.decls.map (Decl.sizeN · N)).sum ≤ fldProg.decls.length * (K * K * K) :=
            List.sum_le_card_nsmul _ _ (by simpa using this)
        _ = 5 * (K * K * K) := by rw [hl]
    omega
  · intro d hd e he
    simp only [fldProg, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hr := r2_maxv N []
    have hq := Q2_maxv N []
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      simp [dEQ, dCH, dSEL, dT, dOUT] at he <;> rcases he with rfl | rfl | rfl <;> omega
  · intro d hd k
    have := hprod d hd k; omega
  · intro d hd idx hidx e he
    rw [indices_mem_iff] at hidx
    simp only [fldProg, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hKlt : K < K * K * K * K := by omega
    suffices hs : e.maxv N idx ≤ K by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [← hKd]; exact bEQ N idx hidx e he
    · rw [← hKd]; exact bCH N idx hidx e he
    · rw [← hKd]; exact bSEL N idx hidx e he
    · rw [← hKd]; exact bT N idx hidx e he
    · rw [← hKd]; exact bOUT N idx hidx e he
theorem fld_nc : BooleanNC 2 (circuitOf fldProg) :=
  PR.adl_nc_gen fldProg 2 32 9 (by norm_num) fld_bounded fld_depth_log
end
theorem tab_l21 : ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, 2 ≤ m → ∀ a < fieldCard m, ∀ b < fieldCard m,
        booleanEval (F (fieldInputCode m a b).length) (fieldInputCode m a b) =
          fieldOutputCode m a b :=
  ⟨circuitOf fldProg, fld_nc, fun m _ a ha b hb => fldProg_eval m a b ha hb⟩
end TAB
end UC
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, 2 ≤ m → ∀ a < fieldCard m, ∀ b < fieldCard m,
        booleanEval (F (fieldInputCode m a b).length) (fieldInputCode m a b) =
          fieldOutputCode m a b :=
  UC.TAB.tab_l21
