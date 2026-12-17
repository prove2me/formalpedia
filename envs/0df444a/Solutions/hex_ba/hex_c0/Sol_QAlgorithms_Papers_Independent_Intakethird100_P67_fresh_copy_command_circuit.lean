-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.fresh_copy_command_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T18:09:29.474261+00:00
-- url     : https://prove2.me/submissions/6a65f245-2841-43fb-b3e5-bd5a8ab30cd9

import Theorems.hex_03.hex_27.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_basis_wire_processor
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "op" => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I))
open scoped ComplexOrder
private lemma iso_norm (R : Matrix I I ℂ) (hr : Rᴴ * R = 1) (x : EuclideanSpace ℂ I) :
    ‖op R x‖ = ‖x‖ := by
  have h := ContinuousLinearMap.adjoint_inner_left (op R) x (op R x)
  change ⟪(star (op R) * op R) x, x⟫_ℂ = _ at h
  rw [← map_star, ← map_mul, star_eq_conjTranspose, hr, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h.symm)
omit [DecidableEq I] in
private lemma pure_tr (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (pureDensity v).trace = 1 := by
  change v.ofLp ⬝ᵥ star v.ofLp = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  simp [show ‖v‖ = 1 from hv]


open scoped MatrixOrder
private lemma minus_trace (T : ℕ) : (pureDensity (minusRegister T)).trace = 1 := by
  let f := fun b : Bool => if b then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : (∑ b, f b * conj (f b)) = 1 := by
    simp [f,h]
    ring
  change (∑ z : Fin T → Bool, (∏ j, f (z j)) * conj (∏ j, f (z j))) = 1
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin T) b => f b * conj (f b))]
  simp only [hu, Finset.prod_const_one]
omit [DecidableEq I] in
private lemma act_eq (v : EuclideanSpace ℂ I) (U : Matrix I I ℂ) :
    densityConjugation U (pureDensity v) = pureDensity (act U v) := by
  ext i j
  simp [densityConjugation,Matrix.mul_apply,pureDensity,act,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
namespace Tape
variable {D X : Type*} [Fintype D] [DecidableEq D] [Fintype X]
variable {L : ℕ}
abbrev M (Y : Type*) := Matrix Y Y ℂ
abbrev Word (I : Type*) (n : ℕ) := Fin n → I
def amp (v : Fin L → EuclideanSpace ℂ I) {i : ℕ} (d : Word I i) (t : Word I L) :=
  ∏ j : Fin L, if h : j.val < i then
    (if t j = d ⟨i-1-j.val, by omega⟩ then (1:ℂ) else 0) else v j (t j)
def comb {i : ℕ} (v : Fin L → EuclideanSpace ℂ I)
    (A : Word I L → Matrix X D ℂ) (d : Word I i) :=
  ∑ t, amp v d t • A t
omit [Fintype I] in
lemma amp_step (v : Fin L → EuclideanSpace ℂ I) (i : Fin L)
    (d : Word I i.val) (t : Word I L) (b : I) :
    amp v d t = amp v (Fin.cons b d) (Function.update t i b) * v i (t i) := by
  unfold amp
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin L => if h : j.val < i.val+1 then
        (if Function.update t i b j = Fin.cons (α:=fun _ => I) b d ⟨i.val+1-1-j.val,by omega⟩
          then (1:ℂ) else 0) else v j (Function.update t i b j)) (Finset.mem_univ i)]
  simp only [lt_self_iff_false,lt_add_one,dif_pos,Function.update_self,
    Nat.add_sub_cancel,Nat.sub_self,Fin.mk_zero,Fin.cons_zero,if_true,one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hn := (Finset.mem_erase.mp hj).1
  have ne := Fin.val_ne_of_ne hn
  rw [Function.update_of_ne hn]
  by_cases h : j.val < i.val
  · rw [dif_pos h,dif_pos (by omega : j.val < i.val+1)]
    have hx : (⟨i.val-j.val,by omega⟩ : Fin (i.val+1)) =
        (⟨i.val-1-j.val,by omega⟩ : Fin i.val).succ := by ext; simp; omega
    rw [hx,Fin.cons_succ]
  rw [dif_neg h,dif_neg (by omega : ¬ j.val < i.val+1)]

def exch (i : Fin L) : Word I L × I ≃ I × Word I L where
  toFun p := (p.1 i,Function.update p.1 i p.2)
  invFun p := (Function.update p.2 i p.1,p.2 i)
  left_inv := by rintro ⟨t,b⟩; simp
  right_inv := by rintro ⟨b,t⟩; simp

def block (V : M (D × I)) (a b : I) := V.submatrix (fun x => (x,a)) (fun x => (x,b))
def insert (v : EuclideanSpace ℂ I) : Matrix (D × I) D ℂ :=
  Matrix.of fun x y => if x.1 = y then v x.2 else 0
omit [DecidableEq I] in
lemma split (V : M (D × I)) (v : EuclideanSpace ℂ I) (b : I) :
    (V * insert (D:=D) v : Matrix (D × I) D ℂ).submatrix (fun x => (x,b)) id =
      ∑ a, v a • block V b a := by
  ext i j
  simp [Matrix.mul_apply,Matrix.sum_apply,insert,block,Fintype.sum_prod_type,mul_comm]
lemma evolve (v : Fin L → EuclideanSpace ℂ I) (i : Fin L) (d : Word I i.val)
    (A B : Word I L → Matrix X D ℂ) (G : M X) (V : M (D × I))
    (he : ∀ t, G * A t = ∑ b, B (Function.update t i b) * block V b (t i)) :
    G * comb v A d = ∑ b, comb v B (Fin.cons b d) *
      (V * insert (D:=D) (v i) : Matrix (D × I) D ℂ).submatrix (fun x => (x,b)) id := by
  unfold comb
  simp only [Matrix.mul_sum,Matrix.mul_smul,he,Finset.smul_sum,split,Matrix.sum_mul,
    Matrix.smul_mul]
  have hh (b : I) (t : Word I L) (h : b ≠ t i) : amp v (Fin.cons b d) t = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Ne.symm h]
  have collapse (f : I → Word I L → I → Matrix X D ℂ)
      (hf : ∀ b t, b ≠ t i → ∀ a, f b t a = 0) :
      (∑ b, ∑ t, ∑ a, f b t a) = ∑ a, ∑ t, f (t i) t a := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    exact Finset.sum_eq_single (t i) (fun b _ hb => by simp [hf b t hb]) (by simp)
  conv_rhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [collapse (fun b t a => v i a • amp v (Fin.cons b d) t • (B t * block V b a))
    (fun b t h a => by simp [hh b t h])]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (exch i)
  rintro ⟨t,b⟩
  simp only [exch,Equiv.coe_fn_mk,Function.update_self,amp_step v i d t b,smul_smul]
  rw [mul_comm]
omit [Fintype D] [DecidableEq D] [Fintype X] in
lemma finish (v : Fin L → EuclideanSpace ℂ I) (A : Word I L → Matrix X D ℂ)
    (d : Word I L) : comb v A d = A (d ∘ Fin.rev) := by
  unfold comb
  rw [Finset.sum_eq_single (d ∘ Fin.rev)]
  · have h : amp v d (d ∘ Fin.rev) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [dif_pos j.isLt]
      simp [Fin.rev,show L-1-j.val = L-(j.val+1) by omega]
    rw [h,one_smul]
  · intro t _ ht
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
    have h : amp v d t = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [dif_pos j.isLt,if_neg]
      simpa [Fin.rev,show L-1-j.val = L-(j.val+1) by omega] using hj
    rw [h,zero_smul]
  simp

def thin (f : X → D) (a : X → ℂ) : Matrix X D ℂ :=
  Matrix.of fun x y => if f x = y then a x else 0
omit [Fintype X] in
lemma thin_entry (f : X → D) (a : X → ℂ) (M : M D) (x y : X) :
    (thin f a * M * (thin f a)ᴴ) x y = a x * M (f x) (f y) * conj (a y) := by
  simp [thin,Matrix.mul_apply,apply_ite (starRingEnd ℂ)]
variable {T r : ℕ}
def work (w : Qubits T × I ≃ Qubits r) (η : M I) :=
  (pureDensity (minusRegister T) ⊗ₖ η).submatrix w.symm w.symm
def minus (w : Qubits T × I ≃ Qubits r) : Matrix (I × Qubits r) (I × I) ℂ :=
  thin (fun x => (x.1,(w.symm x.2).2)) (fun x => minusRegister T (w.symm x.2).1)
omit [DecidableEq I] in
lemma work_ok (w : Qubits T × I ≃ Qubits r) (v : EuclideanSpace ℂ I) (hv : IsState v) :
    IsDensityMatrix (work w (pureDensity v)) ∧
    (work w (pureDensity v)).submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity v := by
  constructor
  · refine ⟨((pureDensity_posSemidef _).kronecker (pureDensity_posSemidef _)).submatrix _,?_⟩
    unfold work
    have ht (B : M (Qubits T × I)) : (B.submatrix w.symm w.symm).trace = B.trace := w.symm.sum_comp (fun x => B x x)
    rw [ht,trace_kronecker,minus_trace,pure_tr _ hv,one_mul]
  ext; simp [work]
lemma minus_eq (w : Qubits T × I ≃ Qubits r) (ρ η : M I) :
    minus w * (ρ ⊗ₖ η) * (minus w)ᴴ = ρ ⊗ₖ work w η := by
  ext x y
  unfold minus
  rw [thin_entry]
  simp [work,pureDensity]
  ring
lemma prepare (w : Qubits T × I ≃ Qubits r) (ρ η : M I)
    (v : Fin L → EuclideanSpace ℂ I) (Z : Word I L → Matrix X (I × I) ℂ)
    (A : Word I L → Matrix X (I × Qubits r) ℂ) (P : M X)
    (h : ∀ t, P * Z t = A t * minus w) (d : Word I 0) :
    densityConjugation P (comb v Z d * (ρ ⊗ₖ η) * (comb v Z d)ᴴ) =
      comb v A d * (ρ ⊗ₖ work w η) * (comb v A d)ᴴ := by
  have he : P * comb v Z d = comb v A d * minus w := by
    simp only [comb,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,h]
  unfold densityConjugation
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (comb v Z d)ᴴ,← conjTranspose_mul,he,conjTranspose_mul,← minus_eq w ρ η]
  simp only [Matrix.mul_assoc]

variable {n k N : ℕ}
abbrev Ports (n L : ℕ) := Fin n ⊕ (Fin (L+1) × Fin n)
abbrev Layout (n T L : ℕ) := Ports n L ⊕ (Fin T ⊕ Bool)
abbrev Cmd (T k : ℕ) := Option (Fin T × Bool × Fin k × Bool)
def port (q : Layout n T L ≃ Fin N) : Ports n L ↪ Fin N :=
  ⟨fun p => q (.inl p),fun _ _ h => Sum.inl.inj (q.injective h)⟩
abbrev circuit (q : Layout n T L ≃ Fin N) (a : Fin k) (m : ℕ) (lb : ℕ → Bool × Fin k) :
    SampleCircuit n (Fin k) :=
  ⟨N,L+1,port q,Fin.cons (true,a) (fun i : Fin L => lb (i.val/m)),fun _ => true,[]⟩
def pair (p : Ports n L ↪ Fin N) (x : Qubits N) : Qubits n × Qubits n :=
  (fun j => x (p (.inl j)),fun j => x (p (.inr (0,j))))
def read (p : Ports n L ↪ Fin N) (x : Qubits N) : Word (Qubits n) L :=
  fun i j => x (p (.inr (i.succ,j)))
def good (p : Ports n L ↪ Fin N) (x : Qubits N) :=
  ∀ i, i ∉ Set.range p → x i = true
open Classical in
def raw (p : Ports n L ↪ Fin N) (t : Word (Qubits n) L) : Matrix (Qubits N) (Qubits n × Qubits n) ℂ :=
  Matrix.of fun x y => if (∀ i, i ∉ Set.range p → x i = true) ∧ read p x = t ∧ pair p x = y then 1 else 0
open Classical in
lemma combine (p : Ports n L ↪ Fin N) (v : Fin L → EuclideanSpace ℂ (Qubits n))
    (d : Word (Qubits n) 0) :
    comb v (raw p) d = thin (pair p) (fun x => if good p x then ∏ j, v j (read p x j) else 0) := by
  ext x y
  unfold comb
  rw [Matrix.sum_apply,Finset.sum_eq_single (read p x)]
  · unfold good
    by_cases e : pair p x = y <;> simp [thin,amp,raw,e]
  · intro t _ ht
    simp [raw,Ne.symm ht]
  simp

lemma initial (q : Layout n T L ≃ Fin N) (a : Fin k) (m : ℕ) (lb : ℕ → Bool × Fin k)
    (φ : Fin k → EuclideanSpace ℂ (Qubits n)) (U ρ : M (Qubits n)) (d : Word (Qubits n) 0) :
    let val := fun b : Bool × Fin k => if b.1 then act U (φ b.2) else φ b.2
    let v := fun i : Fin L => val (lb (i.val/m))
    let Z := comb v (raw (port q)) d
    (circuit q a m lb).initial (inputOutputRecords φ U) ρ =
      Z * (ρ ⊗ₖ pureDensity (act U (φ a))) * Zᴴ := by
  classical
  intro val v Z
  have eq (b : Bool × Fin k) : inputOutputRecords φ U b = pureDensity (val b) := by
    cases b with | mk b j => cases b <;> simp [inputOutputRecords,val,act_eq]
  ext x y
  unfold Z
  rw [combine,thin_entry]
  let p := port q
  have aux : (∀ i, i ∉ Set.range p → x i = true ∧ y i = true) ↔ good p x ∧ good p y := by
    simp [good,forall_and]
  unfold p at aux
  simp only [SampleCircuit.initial,circuit,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,eq,
    Matrix.kroneckerMap_apply,pureDensity,aux,apply_ite (starRingEnd ℂ),map_prod,map_zero]
  by_cases hx : good (port q) x <;> by_cases hy : good (port q) y <;>
    simp only [hx,hy,and_true,and_false,if_true,if_false,
      zero_mul,mul_zero,mul_one,Matrix.of_apply,Finset.prod_mul_distrib,pair,v]
  change ρ _ _ * ((act U (φ a) _ * conj (act U (φ a) _)) * _) = _
  ring_nf
  rfl

def label (a : Fin k) : Cmd T k → Bool × Fin k
  | none => (false,a)
  | some (_,b,l,_) => (b,l)
def strip : Cmd T k → Option (Fin T × Bool)
  | none => none
  | some (i,_,_,t) => some (i,t)
abbrev family (n k : ℕ) (a : Fin k) (T m : ℕ) (cmds : List (Cmd T k)) :=
  circuit (Fintype.equivFin (Layout n T (cmds.length*m))) a m
    (fun j => label a (cmds[j]?.getD none))
omit [Fintype I] [DecidableEq I] in
lemma rev_inj : Function.Injective (fun d : Word I L => d ∘ Fin.rev) := by
  intro d f h
  funext i
  simpa using congrFun h (Fin.rev i)
end Tape
open Tape
theorem solution :
    ∃ F : ∀ (n k : ℕ), Fin k → (T m : ℕ) →
      List (Option (Fin T × Bool × Fin k × Bool)) → SampleCircuit n (Fin k),
    ∀ (n k : ℕ) (a : Fin k) (T m : ℕ), 1 ≤ m →
    ∀ cmds : List (Option (Fin T × Bool × Fin k × Bool)),
      let cmd := fun j : ℕ => cmds[j]?.getD none
      let L := cmds.length*m
      let C := F n k a T m cmds
      let Op := ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ
      ∃ (start : List Op) (steps : ℕ → List Op),
      let plan := start ++ (List.range L).flatMap steps
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate C.N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin C.N)
          (p : Qubits C.N → Qubits C.N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      C.copies = L+1 ∧ start.length ≤ T+1 ∧ (∀ i < L, (steps i).length ≤ 5) ∧
      (n = 0 → plan = []) ∧
      let prep := (start.map Prod.snd).foldl (fun V g => g * V) 1
      let G := fun i => ((steps i).map Prod.snd).foldl (fun V g => g * V) 1
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool) (v : ℕ → EuclideanSpace ℂ (Qubits n)),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let Ins := fun j => Matrix.of fun (x : D × Qubits n) (y : D) =>
        if x.1 = y then v j x.2 else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let J := fun i => (((B0 i) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))) * Ins (i/m)
      IsDensityMatrix σ ∧
      (∀ j, post j ∈ unitary _ ∧ IsState (v j)) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      (∀ j, match cmd j with
        | none => (∀ y, c j y = false) ∧
            (post j).submatrix f f = (1 : Matrix ((Qubits n × Qubits T) × Qubits n)
              ((Qubits n × Qubits T) × Qubits n) ℂ).submatrix flip id
        | some (i,b,l,t) =>
            (∀ x y, c j (w (x,y)) = x i) ∧
            v j = (if b then act u (phi l) else phi l) ∧
            (post j).submatrix f f = (if t then
              onAncilla (Id ⊗ₖ QAlgorithms.hadamard) i ⊗ₖ Id else 1)) ∧
      (∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
        densityConjugation prep (C.initial (inputOutputRecords phi u) rho) =
          E 0 default * (rho ⊗ₖ σ) * (E 0 default)ᴴ) ∧
      (∀ i < L, ∀ d, G i * E i d =
        ∑ b : Qubits n, E (i+1) (Fin.cons b d) * (J i).submatrix (fun x => (x,b)) id) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (E L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by
  classical
  refine ⟨family,?_⟩
  intro n k a T m hm cmds cmd L C Op
  let q := Fintype.equivFin (Layout n T L)
  let lb := fun j => label a (cmd j)
  obtain ⟨start,steps,hg,hstart,hsteps,hz,r,post,c,hu,w,A,s,e,R,hcmd,hprep,hstep,hport,hoff,hr,he⟩ :=
    basis_wire_processor n T L m _ hm q (fun j => strip (cmd j))
  refine ⟨start,steps,?_⟩
  intro plan
  refine ⟨hg,rfl,hstart,hsteps,hz,?_⟩
  intro prep G phi hphi U u
  let val := fun b : Bool × Fin k => if b.1 then act u (phi b.2) else phi b.2
  have hv (l) : IsState (act u (phi l)) := (iso_norm u U.property.1 _).trans (hphi l)
  let v := fun j => val (lb j)
  let vec := fun i : Fin L => v (i.val/m)
  let η := pureDensity (act u (phi a))
  obtain ⟨hσ,hw⟩ := work_ok w _ (hv a)
  refine ⟨r,?_⟩
  intro D
  refine ⟨work w η,post,c,v,?_⟩
  intro θ F0 Swap Ins B0 J
  refine ⟨hσ,fun j => ⟨hu j,?_⟩,w,fun i => comb vec (A i),s,e,fun d => R (d ∘ Fin.rev),?_⟩
  · unfold v val
    split
    · exact hv _
    exact hphi _
  intro p f flip Id
  refine ⟨hw,?_,?_,?_,hport,hoff,?_,?_⟩
  · intro j
    have hj := hcmd j
    unfold v lb
    cases eq : cmd j with
    | none => rw [eq] at hj; exact hj
    | some x =>
      rcases x with ⟨i,b,l,t⟩
      rw [eq] at hj
      obtain ⟨h1,h2⟩ := hj
      exact ⟨h1,rfl,h2⟩
  · intro rho _
    change densityConjugation prep ((circuit q a m lb).initial (inputOutputRecords phi u) rho) = _
    rw [initial q a m lb phi u rho default]
    exact prepare w rho η vec (raw (port q)) (A 0) prep hprep default
  · intro i hi d
    exact evolve vec ⟨i,hi⟩ d (A i) (A (i+1)) (G i)
      ((B0 i ⊗ₖ (1 : M (Qubits n))) * ((Real.cos θ : ℂ) • 1 +
        (Complex.I * Real.sin θ) • Swap (i/m))) (hstep ⟨i,hi⟩)
  · intro d b
    rw [hr]
    simp only [rev_inj.eq_iff]
  intro d x
  dsimp only
  rw [finish vec (A L) d]
  exact he _ x
