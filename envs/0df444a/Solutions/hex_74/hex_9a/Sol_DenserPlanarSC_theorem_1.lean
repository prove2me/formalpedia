-- Prove2me | solution 1 for DenserPlanarSC.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:55:14.735475+00:00
-- url     : https://prove2.me/submissions/d1242d43-6516-4706-ba55-8f20c1eb2a21

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates
import Definitions.hex_2d.hex_5b.Def_DenserPlanarSC_PauliMajorana
import Definitions.hex_ef.hex_70.Def_DenserPlanarSC_BlockEncoding
import Definitions.hex_cc.hex_85.Def_DenserPlanarSC_CommProtocol

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

noncomputable section

open Matrix

open DenserPlanarSC

namespace W3T1

/-- A unitary with a prescribed column. -/
lemma exists_unitary_col {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (a : ι → ℂ)
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) :
    ∃ U : Matrix.unitaryGroup ι ℂ, ∀ i, (U : Matrix ι ι ℂ) i i0 = a i := by
  let v : ι → EuclideanSpace ℂ ι := fun _ => WithLp.toLp 2 a
  have hnorm : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ha]
  have hv : Orthonormal ℂ (({i0} : Set ι).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp only [if_true]
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ : ℝ) : ℂ) ^ 2 = 1
    rw [hnorm]
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro i
  show (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b i i0 = a i
  rw [Module.Basis.toMatrix_apply, hb i0 rfl]
  simp [v]

variable {m n : ℕ}

lemma foldl_mul (l : List (ProtocolStep m n)) (A : Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ) :
    l.foldl (fun acc st => st.toMatrix * acc) A =
      l.foldl (fun acc st => st.toMatrix * acc) 1 * A := by
  induction l generalizing A with
  | nil => simp
  | cons st l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (st.toMatrix * 1)]
    simp [Matrix.mul_assoc]

lemma unitary_append (l1 l2 : Protocol m n) :
    Protocol.unitary (l1 ++ l2) = Protocol.unitary l2 * Protocol.unitary l1 := by
  unfold Protocol.unitary
  rw [List.foldl_append, foldl_mul]

lemma unitary_cons (st : ProtocolStep m n) (l : Protocol m n) :
    Protocol.unitary (st :: l) = Protocol.unitary l * st.toMatrix := by
  unfold Protocol.unitary
  rw [List.foldl_cons, foldl_mul]
  simp

lemma unitary_nil : Protocol.unitary ([] : Protocol m n) = 1 := rfl

lemma commCost_append (l1 l2 : Protocol m n) :
    Protocol.commCost (l1 ++ l2) = Protocol.commCost l1 + Protocol.commCost l2 := by
  unfold Protocol.commCost
  simp

/-- The SWAP gate on (compute bit, storage bit). -/
def swapMat : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun x y => if x = (y.2, y.1) then 1 else 0

lemma swapMat_mem : swapMat ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapMat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Finset.sum_singleton, Prod.mk.injEq]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

def swapU : Matrix.unitaryGroup (Bool × Bool) ℂ := ⟨swapMat, swapMat_mem⟩

/-- The involution of basis states performed by a SWAP of compute qubit `w` and storage qubit `q`. -/
def swp (w : Fin m) (q : Fin n) (x : QBasis m × QBasis n) : QBasis m × QBasis n :=
  (Function.update x.1 w (x.2 q), Function.update x.2 q (x.1 w))

lemma swp_swp (w : Fin m) (q : Fin n) (x : QBasis m × QBasis n) : swp w q (swp w q x) = x := by
  obtain ⟨c, s⟩ := x
  simp only [swp, Function.update_self, Prod.mk.injEq]
  constructor
  · funext k
    by_cases hk : k = w
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · funext k
    by_cases hk : k = q
    · subst hk; simp
    · simp [Function.update_of_ne hk]

lemma swp_eq_iff (w : Fin m) (q : Fin n) (c : QBasis m) (s : QBasis n) (c' : QBasis m)
    (s' : QBasis n) : ((c, s) = swp w q (c', s')) ↔
      ((∀ k, k ≠ w → c k = c' k) ∧ (∀ k, k ≠ q → s k = s' k)) ∧ (c w, s q) = (s' q, c' w) := by
  simp only [swp, Prod.mk.injEq, Function.eq_update_iff]
  tauto

lemma swap_toMatrix (w : Fin m) (q : Fin n) (x y : QBasis m × QBasis n) :
    (ProtocolStep.comm w q swapU).toMatrix x y = if x = swp w q y then 1 else 0 := by
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := y
  have key := swp_eq_iff w q c s c' s'
  simp only [ProtocolStep.toMatrix, swapU, swapMat, Matrix.of_apply]
  by_cases hA : (∀ k, k ≠ w → c k = c' k) ∧ (∀ k, k ≠ q → s k = s' k)
  · rw [if_pos hA]
    by_cases hB : (c w, s q) = (s' q, c' w)
    · rw [if_pos hB, if_pos (key.2 ⟨hA, hB⟩)]
    · rw [if_neg hB, if_neg (fun h => hB (key.1 h).2)]
  · rw [if_neg hA, if_neg (fun h => hA (key.1 h).1)]

lemma mul_perm_left (π : QBasis m × QBasis n → QBasis m × QBasis n) (hπ : ∀ x, π (π x) = x)
    (S M : Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ)
    (hS : ∀ x y, S x y = if x = π y then 1 else 0) (x y : QBasis m × QBasis n) :
    (S * M) x y = M (π x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π x)]
  · rw [hS, hπ]; simp
  · intro z _ hz
    rw [hS]
    have : x ≠ π z := by
      intro h; apply hz; rw [h, hπ]
    simp [this]
  · simp

lemma mul_perm_right (π : QBasis m × QBasis n → QBasis m × QBasis n)
    (S M : Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ)
    (hS : ∀ x y, S x y = if x = π y then 1 else 0) (x y : QBasis m × QBasis n) :
    (M * S) x y = M x (π y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π y)]
  · rw [hS]; simp
  · intro z _ hz
    rw [hS]
    simp [hz]
  · simp

/-- Sum over basis strings that agree with `c` off coordinate `w`. -/
lemma sum_off {k : ℕ} (w : Fin k) (c : QBasis k) (F : QBasis k → ℂ)
    (hF : ∀ d : QBasis k, (∃ r, r ≠ w ∧ d r ≠ c r) → F d = 0) :
    ∑ d, F d = ∑ b : Bool, F (Function.update c w b) := by
  have hinj : Function.Injective (fun b : Bool => Function.update c w b) := by
    intro b b' h
    have := congrFun h w
    simpa using this
  rw [← Finset.sum_image (s := Finset.univ) (g := fun b : Bool => Function.update c w b)
    (fun b _ b' _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ hd
  apply hF
  by_contra hcon
  push Not at hcon
  apply hd
  rw [Finset.mem_image]
  refine ⟨d w, Finset.mem_univ _, ?_⟩
  funext r
  by_cases hr : r = w
  · subst hr; simp
  · rw [Function.update_of_ne hr]; exact (hcon r hr).symm


/-- Controlled single-qubit operator on the compute register: `G c` acts on qubit `w`. -/
def ctrlMat {k : ℕ} (w : Fin k) (G : QBasis k → Matrix Bool Bool ℂ) : Matrix (QBasis k) (QBasis k) ℂ :=
  Matrix.of fun c c' => if (∀ r, r ≠ w → c r = c' r) then G c (c w) (c' w) else 0

lemma ctrlMat_mem {k : ℕ} (w : Fin k) (G : QBasis k → Matrix Bool Bool ℂ)
    (hG : ∀ c b, G (Function.update c w b) = G c) (hU : ∀ c, G c ∈ unitaryGroup Bool ℂ) :
    ctrlMat w G ∈ unitaryGroup (QBasis k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext c c'
  rw [Matrix.mul_apply]
  have hz : ∀ d : QBasis k, (∃ r, r ≠ w ∧ d r ≠ c r) →
      (star (ctrlMat w G)) c d * ctrlMat w G d c' = 0 := by
    rintro d ⟨r, hr, hdr⟩
    simp only [Matrix.star_apply, ctrlMat, Matrix.of_apply]
    rw [if_neg (fun h => hdr (h r hr))]
    simp
  rw [sum_off w c _ hz]
  have hUc := hU c
  rw [Matrix.mem_unitaryGroup_iff'] at hUc
  have e1 : ∀ b : Bool, (star (ctrlMat w G)) c (Function.update c w b) *
      ctrlMat w G (Function.update c w b) c' =
      if (∀ r, r ≠ w → c r = c' r) then star (G c b (c w)) * G c b (c' w) else 0 := by
    intro b
    simp only [Matrix.star_apply, ctrlMat, Matrix.of_apply, hG, Function.update_self]
    have h1 : ∀ r, r ≠ w → Function.update c w b r = c r := fun r hr => Function.update_of_ne hr _ _
    rw [if_pos h1]
    by_cases h2 : ∀ r, r ≠ w → c r = c' r
    · rw [if_pos h2, if_pos]
      intro r hr; rw [Function.update_of_ne hr]; exact h2 r hr
    · rw [if_neg h2, if_neg]
      · simp
      · intro h; apply h2; intro r hr; have := h r hr; rwa [Function.update_of_ne hr] at this
  simp only [e1]
  by_cases h2 : ∀ r, r ≠ w → c r = c' r
  · simp only [if_pos h2]
    have := congrFun (congrFun hUc (c w)) (c' w)
    rw [Matrix.mul_apply] at this
    simp only [Matrix.star_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h3 : c w = c' w
    · rw [if_pos h3, if_pos]
      funext r; by_cases hr : r = w
      · subst hr; exact h3
      · exact h2 r hr
    · rw [if_neg h3, if_neg]
      intro h; exact h3 (congrFun h w)
  · simp only [if_neg h2, Finset.sum_const_zero]
    rw [Matrix.one_apply, if_neg]
    intro h; apply h2; intro r _; rw [h]

def ctrlU {k : ℕ} (w : Fin k) (G : QBasis k → Matrix Bool Bool ℂ)
    (hG : ∀ c b, G (Function.update c w b) = G c) (hU : ∀ c, G c ∈ unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (QBasis k) ℂ := ⟨ctrlMat w G, ctrlMat_mem w G hG hU⟩

lemma cq_apply (w : Fin m) (q : Fin n) (G : QBasis m → Matrix Bool Bool ℂ)
    (hG : ∀ c b, G (Function.update c w b) = G c) (hU : ∀ c, G c ∈ unitaryGroup Bool ℂ)
    (x y : QBasis m × QBasis n) :
    ((ProtocolStep.comm w q swapU).toMatrix *
      (ProtocolStep.computeLocal (ctrlU w G hG hU) : ProtocolStep m n).toMatrix *
      (ProtocolStep.comm w q swapU).toMatrix) x y =
      if x.1 = y.1 ∧ (∀ r, r ≠ q → x.2 r = y.2 r) then G x.1 (x.2 q) (y.2 q) else 0 := by
  rw [mul_perm_right (swp w q) _ _ (swap_toMatrix w q),
    mul_perm_left (swp w q) (swp_swp w q) _ _ (swap_toMatrix w q)]
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := y
  simp only [ProtocolStep.toMatrix, ctrlU, ctrlMat, Matrix.of_apply, swp, Function.update_self, hG]
  by_cases hA : c = c' ∧ (∀ r, r ≠ q → s r = s' r)
  · rw [if_pos hA]
    obtain ⟨rfl, h2⟩ := hA
    rw [if_pos, if_pos]
    · intro r hr; rw [Function.update_of_ne hr, Function.update_of_ne hr]
    · funext r; by_cases hr : r = q
      · subst hr; simp
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]; exact h2 r hr
  · rw [if_neg hA]
    by_cases hB : Function.update s q (c w) = Function.update s' q (c' w)
    · rw [if_pos hB, if_neg]
      intro h
      apply hA
      refine ⟨?_, ?_⟩
      · funext r; by_cases hr : r = w
        · subst hr; simpa using congrFun hB q
        · have := h r hr; rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
      · intro r hr; have := congrFun hB r; rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    · rw [if_neg hB]

lemma pauli_mat_mem (p : Pauli) : p.mat ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases p <;> cases i <;> cases j <;>
    simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]

/-- The SELECT steps: for each storage qubit `q` of the list, swap it into compute qubit `w`,
apply the controlled Pauli `G q`, and swap back. -/
def selSteps (w : Fin m) (G : Fin n → QBasis m → Matrix Bool Bool ℂ)
    (hG : ∀ q c b, G q (Function.update c w b) = G q c)
    (hU : ∀ q c, G q c ∈ unitaryGroup Bool ℂ) : List (Fin n) → Protocol m n
  | [] => []
  | q :: qs => [ProtocolStep.comm w q swapU, ProtocolStep.computeLocal (ctrlU w (G q) (hG q) (hU q)),
      ProtocolStep.comm w q swapU] ++ selSteps w G hG hU qs

lemma selSteps_cost (w : Fin m) (G : Fin n → QBasis m → Matrix Bool Bool ℂ)
    (hG : ∀ q c b, G q (Function.update c w b) = G q c)
    (hU : ∀ q c, G q c ∈ unitaryGroup Bool ℂ) (qs : List (Fin n)) :
    Protocol.commCost (selSteps w G hG hU qs) = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [selSteps]
    rw [commCost_append, ih]
    simp [Protocol.commCost, ProtocolStep.cost]
    ring

lemma unitary_three (a b c : ProtocolStep m n) :
    Protocol.unitary [a, b, c] = c.toMatrix * b.toMatrix * a.toMatrix := by
  simp [unitary_cons, unitary_nil]

lemma selSteps_apply (w : Fin m) (G : Fin n → QBasis m → Matrix Bool Bool ℂ)
    (hG : ∀ q c b, G q (Function.update c w b) = G q c)
    (hU : ∀ q c, G q c ∈ unitaryGroup Bool ℂ) (qs : List (Fin n)) (hqs : qs.Nodup)
    (c c' : QBasis m) (s s' : QBasis n) :
    Protocol.unitary (selSteps w G hG hU qs) (c, s) (c', s') =
      if c = c' ∧ (∀ r, r ∉ qs → s r = s' r) then (qs.map (fun q => G q c (s q) (s' q))).prod
      else 0 := by
  induction qs generalizing s' with
  | nil =>
    simp only [selSteps, unitary_nil, List.not_mem_nil, not_false_eq_true, forall_const,
      List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : c = c' ∧ s = s'
    · rw [if_pos h, if_pos ⟨h.1, fun r => congrFun h.2 r⟩]
    · rw [if_neg h, if_neg]
      intro h'; exact h ⟨h'.1, funext h'.2⟩
  | cons q qs ih =>
    have hq : q ∉ qs := (List.nodup_cons.1 hqs).1
    have hqs' : qs.Nodup := (List.nodup_cons.1 hqs).2
    simp only [selSteps]
    rw [unitary_append, unitary_three, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c']
    · -- sum over the storage string
      have hz : ∀ d : QBasis n, (∃ r, r ≠ q ∧ d r ≠ s' r) →
          Protocol.unitary (selSteps w G hG hU qs) (c, s) (c', d) *
          ((ProtocolStep.comm w q swapU).toMatrix *
            (ProtocolStep.computeLocal (ctrlU w (G q) (hG q) (hU q)) : ProtocolStep m n).toMatrix *
            (ProtocolStep.comm w q swapU).toMatrix) (c', d) (c', s') = 0 := by
        rintro d ⟨r, hr, hdr⟩
        rw [cq_apply]
        rw [if_neg (fun h => hdr (h.2 r hr))]
        simp
      rw [sum_off q s' _ hz, Fintype.sum_bool, cq_apply, cq_apply]
      have hc2 : ∀ b : Bool, (c', Function.update s' q b).1 = (c', s').1 ∧
          (∀ r, r ≠ q → (c', Function.update s' q b).2 r = (c', s').2 r) :=
        fun b => ⟨rfl, fun r hr => Function.update_of_ne hr _ _⟩
      rw [if_pos (hc2 true), if_pos (hc2 false)]
      simp only [Function.update_self]
      erw [ih hqs' (Function.update s' q true), ih hqs' (Function.update s' q false)]
      have hmap : ∀ b : Bool, (qs.map (fun r => G r c (s r) (Function.update s' q b r))).prod =
          (qs.map (fun r => G r c (s r) (s' r))).prod := by
        intro b
        congr 1
        apply List.map_congr_left
        intro r hr
        have : r ≠ q := fun h => hq (h ▸ hr)
        rw [Function.update_of_ne this]
      simp only [hmap]
      by_cases hcc : c = c'
      · subst hcc
        by_cases hrest : ∀ r, r ∉ q :: qs → s r = s' r
        · rw [if_pos (show c = c ∧ ∀ r, r ∉ q :: qs → s r = s' r from ⟨rfl, hrest⟩)]
          have hcond : ∀ b : Bool, (∀ r, r ∉ qs → s r = Function.update s' q b r) ↔ s q = b := by
            intro b
            constructor
            · intro h; simpa using h q hq
            · intro h r hr
              by_cases hrq : r = q
              · subst hrq; simp [h]
              · rw [Function.update_of_ne hrq]
                exact hrest r (by simp [hrq, hr])
          simp only [true_and, hcond, List.map_cons, List.prod_cons]
          cases hsq : s q <;> simp [mul_comm]
        · rw [if_neg (show ¬ (c = c ∧ ∀ r, r ∉ q :: qs → s r = s' r) from fun h => hrest h.2)]
          have hcond : ∀ b : Bool, ¬ (∀ r, r ∉ qs → s r = Function.update s' q b r) := by
            intro b h
            apply hrest
            intro r hr
            have hrq : r ≠ q := fun e => hr (e ▸ List.mem_cons_self)
            have hr' : r ∉ qs := fun e => hr (List.mem_cons_of_mem _ e)
            have := h r hr'
            rwa [Function.update_of_ne hrq] at this
          simp [hcond]
      · simp [hcc]
    · intro c'' _ hc''
      apply Finset.sum_eq_zero
      intro d _
      rw [cq_apply]
      rw [if_neg (fun h => hc'' h.1)]
      simp
    · simp


lemma unitary_single (x : ProtocolStep m n) : Protocol.unitary [x] = x.toMatrix := by
  simp [unitary_cons, unitary_nil]

/-- The generic LCU protocol: PREPARE (`VR`), SELECT by swapping each storage qubit into the
compute register, UNPREPARE (`VL⁻¹`). -/
theorem generic_protocol (w : Fin m) (g : QBasis m → Fin n → Pauli)
    (hg : ∀ c b, g (Function.update c w b) = g c) (a b : QBasis m → ℂ)
    (ha : ∑ c, ‖a c‖ ^ 2 = 1) (hb : ∑ c, ‖b c‖ ^ 2 = 1) :
    ∃ P : Protocol m n, P.commCost = 2 * n ∧
      ∀ s s', P.unitary (zeroString m, s) (zeroString m, s') =
        ∑ c, star (a c) * b c * pauliString (g c) s s' := by
  obtain ⟨VL, hVL⟩ := exists_unitary_col (zeroString m) a ha
  obtain ⟨VR, hVR⟩ := exists_unitary_col (zeroString m) b hb
  let G : Fin n → QBasis m → Matrix Bool Bool ℂ := fun q c => (g c q).mat
  have hG : ∀ q c bb, G q (Function.update c w bb) = G q c := by
    intro q c bb; simp only [G, hg]
  have hU : ∀ q c, G q c ∈ unitaryGroup Bool ℂ := fun q c => pauli_mat_mem _
  refine ⟨[ProtocolStep.computeLocal VR] ++ selSteps w G hG hU (List.finRange n) ++
    [ProtocolStep.computeLocal (star VL)], ?_, ?_⟩
  · rw [commCost_append, commCost_append, selSteps_cost]
    simp [Protocol.commCost, ProtocolStep.cost]
  · intro s s'
    have hsel : ∀ c c' t t', Protocol.unitary (selSteps w G hG hU (List.finRange n)) (c, t) (c', t') =
        if c = c' then pauliString (g c) t t' else 0 := by
      intro c c' t t'
      rw [selSteps_apply w G hG hU _ (List.nodup_finRange n)]
      have hiff : (c = c' ∧ ∀ r, r ∉ List.finRange n → t r = t' r) ↔ c = c' := by
        simp [List.mem_finRange]
      rw [if_congr hiff rfl rfl]
      split_ifs
      · simp [pauliString, tensorProd, G, Fin.prod_univ_def]
      · rfl
    rw [unitary_append, unitary_append, unitary_single, unitary_single]
    set S := Protocol.unitary (selSteps w G hG hU (List.finRange n)) with hS
    have hSB : ∀ c t, (S * (ProtocolStep.computeLocal VR : ProtocolStep m n).toMatrix) (c, t)
        (zeroString m, s') = pauliString (g c) t s' * b c := by
      intro c t
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single s']
        · rw [hsel]; simp [ProtocolStep.toMatrix, hVR]
        · intro t' _ ht'; simp [ProtocolStep.toMatrix, ht']
        · simp
      · intro c' _ hc'
        apply Finset.sum_eq_zero
        intro t' _
        rw [hsel, if_neg (fun h => hc' h.symm)]
        simp
      · simp
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single s]
    · rw [hSB]
      simp only [ProtocolStep.toMatrix, Matrix.of_apply, if_true, Unitary.coe_star]
      rw [Matrix.star_apply, hVL]
      ring
    · intro t _ ht
      simp [ProtocolStep.toMatrix, Ne.symm ht]
    · simp


lemma sum_of_inj {Y Z M : Type} [Fintype Y] [Fintype Z] [AddCommMonoid M] (F : Y → Z)
    (hF : Function.Injective F) (h : Z → M) (h0 : ∀ z, (∀ y, F y ≠ z) → h z = 0) :
    ∑ z, h z = ∑ y, h (F y) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := F) (fun y _ y' _ e => hF e)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  apply h0
  intro y hy
  apply hz
  rw [Finset.mem_image]
  exact ⟨y, Finset.mem_univ _, hy⟩

lemma norm_sqrt_sq (t : ℝ) (ht : 0 ≤ t) : ‖((Real.sqrt t : ℝ) : ℂ)‖ ^ 2 = t := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

/-- The generic LCU block-encoding with a coded index register of `k + 1` qubits. -/
theorem generic_lcu {X : Type} [Fintype X] (D : X → Fin n → Pauli) (k : ℕ)
    (hk : Fintype.card X + 2 ≤ 2 ^ k) {L : ℕ} (α : Fin L → ℂ) (u : Fin L → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (code : Fin L → X) (hα : 0 < coeffOneNorm α) :
    ∃ P : Protocol (k + 1) n, P.commCost = 2 * n ∧
      IsBlockEncoding P.unitary
        (((coeffOneNorm α : ℂ))⁻¹ • lcHamiltonian α (fun j => u j • pauliString (D (code j)))) := by
  classical
  set lam := coeffOneNorm α with hlam
  have hcard : Fintype.card (Option (Option X)) ≤ Fintype.card (QBasis k) := by
    simp only [Fintype.card_option, QBasis, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F : Option (Option X) → QBasis (k + 1) := fun y => Fin.snoc (E y) false
  have hF : Function.Injective F := by
    intro y y' h
    apply E.injective
    have := congrArg Fin.init h
    simpa [F, Fin.init_snoc] using this
  let dec : QBasis k → Option (Option X) := Function.invFun E
  have hdec : ∀ y, dec (E y) = y := Function.leftInverse_invFun E.injective
  let D' : Option (Option X) → Fin n → Pauli := fun y => match y with
    | some (some x) => D x
    | _ => fun _ => Pauli.I
  let g : QBasis (k + 1) → Fin n → Pauli := fun c => D' (dec (Fin.init c))
  have hg : ∀ c b, g (Function.update c (Fin.last k) b) = g c := by
    intro c b; simp only [g, Fin.init_update_last]
  have hgF : ∀ y, g (F y) = D' y := by
    intro y; simp only [g, F, Fin.init_snoc, hdec]
  let Bc : X → ℂ := fun x =>
    ∑ j ∈ Finset.univ.filter (fun j => code j = x), ((lam : ℂ))⁻¹ * (α j * u j)
  let r : X → ℝ := fun x => ‖Bc x‖
  have hr0 : ∀ x, 0 ≤ r x := fun x => norm_nonneg _
  have hr_sum : ∑ x, r x ≤ 1 := by
    calc ∑ x, r x ≤ ∑ x, ∑ j ∈ Finset.univ.filter (fun j => code j = x),
          ‖((lam : ℂ))⁻¹ * (α j * u j)‖ := by
          apply Finset.sum_le_sum; intro x _; exact norm_sum_le _ _
      _ = ∑ j, ‖((lam : ℂ))⁻¹ * (α j * u j)‖ := Finset.sum_fiberwise _ _ _
      _ = ∑ j, lam⁻¹ * ‖α j‖ := by
          apply Finset.sum_congr rfl; intro j _
          rw [norm_mul, norm_mul, hu j, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hα]
      _ = 1 := by
          rw [← Finset.mul_sum]
          change lam⁻¹ * coeffOneNorm α = 1
          rw [← hlam]; exact inv_mul_cancel₀ (ne_of_gt hα)
  set sl : ℝ := 1 - ∑ x, r x with hsl_def
  have hsl : 0 ≤ sl := by linarith
  let A : Option (Option X) → ℂ := fun y => match y with
    | none => ((Real.sqrt sl : ℝ) : ℂ)
    | some none => 0
    | some (some x) => ((Real.sqrt (r x) : ℝ) : ℂ)
  let B : Option (Option X) → ℂ := fun y => match y with
    | none => 0
    | some none => ((Real.sqrt sl : ℝ) : ℂ)
    | some (some x) => Bc x / ((Real.sqrt (r x) : ℝ) : ℂ)
  let a : QBasis (k + 1) → ℂ := Function.extend F A 0
  let b : QBasis (k + 1) → ℂ := Function.extend F B 0
  have haF : ∀ y, a (F y) = A y := fun y => hF.extend_apply A 0 y
  have hbF : ∀ y, b (F y) = B y := fun y => hF.extend_apply B 0 y
  have ha0 : ∀ z, (∀ y, F y ≠ z) → a z = 0 := by
    intro z hz
    simp only [a]
    rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ => hz y hy)]
    rfl
  have hb0 : ∀ z, (∀ y, F y ≠ z) → b z = 0 := by
    intro z hz
    simp only [b]
    rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ => hz y hy)]
    rfl
  have hBx : ∀ x, ‖Bc x / ((Real.sqrt (r x) : ℝ) : ℂ)‖ ^ 2 = r x := by
    intro x
    by_cases hx : r x = 0
    · have : Bc x = 0 := norm_eq_zero.1 hx
      rw [this, hx]; simp
    · have hpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hx)
      rw [norm_div, div_pow, norm_sqrt_sq _ (hr0 x)]
      change r x ^ 2 / r x = r x
      field_simp
  have hA : ∑ c, ‖a c‖ ^ 2 = 1 := by
    rw [sum_of_inj F hF (fun c => ‖a c‖ ^ 2) (fun z hz => by simp [ha0 z hz])]
    simp only [haF]
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [A, norm_sqrt_sq _ hsl, norm_sqrt_sq _ (hr0 _), norm_zero]
    rw [hsl_def]; ring
  have hB : ∑ c, ‖b c‖ ^ 2 = 1 := by
    rw [sum_of_inj F hF (fun c => ‖b c‖ ^ 2) (fun z hz => by simp [hb0 z hz])]
    simp only [hbF]
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [B, norm_sqrt_sq _ hsl, hBx, norm_zero]
    rw [hsl_def]; ring
  obtain ⟨P, hPc, hPu⟩ := generic_protocol (Fin.last k) g hg a b hA hB
  refine ⟨P, hPc, ?_⟩
  intro s s'
  rw [hPu s s']
  rw [sum_of_inj F hF _ (fun z hz => by simp [ha0 z hz])]
  simp only [haF, hbF, hgF]
  rw [Fintype.sum_option, Fintype.sum_option]
  have hkey : ∀ x, star (((Real.sqrt (r x) : ℝ) : ℂ)) * (Bc x / ((Real.sqrt (r x) : ℝ) : ℂ)) = Bc x := by
    intro x
    by_cases hx : r x = 0
    · have : Bc x = 0 := norm_eq_zero.1 hx
      rw [this]; simp
    · have hpos : 0 < Real.sqrt (r x) := Real.sqrt_pos.2 (lt_of_le_of_ne (hr0 x) (Ne.symm hx))
      have hne : ((Real.sqrt (r x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Complex.star_def, Complex.conj_ofReal]
      field_simp
  simp only [A, B, hkey, star_zero, zero_mul, mul_zero, zero_add]
  simp only [Matrix.smul_apply, lcHamiltonian, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ code]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Bc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjx : code j = x := (Finset.mem_filter.1 hj).2
  rw [hjx]
  ring


instance instFintypePauli : Fintype Pauli :=
  ⟨{Pauli.I, Pauli.X, Pauli.Y, Pauli.Z}, fun p => by cases p <;> simp⟩

lemma card_pauli : Fintype.card Pauli = 4 := rfl

variable {l : ℕ}

/-- Decoding of a slot code `(positions, labels)` into a Pauli string. -/
def decP (x : (Fin l → Fin n) × (Fin l → Pauli)) : Fin n → Pauli := fun q =>
  if h : ∃ i, x.1 i = q then x.2 (Classical.choose h) else Pauli.I

lemma exists_cover (hn : 1 ≤ n) (S : Finset (Fin n)) (hS : S.card ≤ l) :
    ∃ p : Fin l → Fin n, ∀ q ∈ S, ∃ i, p i = q := by
  classical
  let e := S.equivFin
  refine ⟨fun i => if h : (i : ℕ) < S.card then (e.symm ⟨i, h⟩ : Fin n) else ⟨0, hn⟩, ?_⟩
  intro q hq
  refine ⟨Fin.castLE hS (e ⟨q, hq⟩), ?_⟩
  have h1 : ((Fin.castLE hS (e ⟨q, hq⟩) : Fin l) : ℕ) < S.card := (e ⟨q, hq⟩).2
  simp only [dif_pos h1]
  have : (⟨((Fin.castLE hS (e ⟨q, hq⟩) : Fin l) : ℕ), h1⟩ : Fin S.card) = e ⟨q, hq⟩ := by
    ext; simp
  rw [this, Equiv.symm_apply_apply]

lemma decP_surj (hn : 1 ≤ n) (σ : Fin n → Pauli) (hσ : IsLocalPauli l σ) :
    ∃ x : (Fin l → Fin n) × (Fin l → Pauli), decP x = σ := by
  classical
  obtain ⟨p, hp⟩ := exists_cover hn (Finset.univ.filter fun q => σ q ≠ Pauli.I) hσ
  refine ⟨(p, fun i => σ (p i)), ?_⟩
  funext q
  simp only [decP]
  by_cases h : ∃ i, p i = q
  · rw [dif_pos h]
    show σ (p (Classical.choose h)) = σ q
    rw [Classical.choose_spec h]
  · rw [dif_neg h]
    by_contra hne
    exact h (hp q (by simp [Ne.symm hne]))

/-- Single-qubit Pauli products are phases times Paulis. -/
lemma pauli_mul (a b : Pauli) : ∃ (u : ℂ) (c : Pauli), ‖u‖ = 1 ∧ a.mat * b.mat = u • c.mat := by
  cases a <;> cases b
  · refine ⟨1, Pauli.I, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.X, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.Y, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.Z, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.X, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.I, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨Complex.I, Pauli.Z, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨-Complex.I, Pauli.Y, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.Y, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨-Complex.I, Pauli.Z, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.I, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨Complex.I, Pauli.X, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.Z, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨Complex.I, Pauli.Y, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨-Complex.I, Pauli.X, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨1, Pauli.I, by simp, ?_⟩
    ext i j; cases i <;> cases j <;>
      simp [Pauli.mat, gateI, gateX, gateY, gateZ, Matrix.mul_apply, Matrix.one_apply]

lemma tensorProd_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun q => A q * B q) := by
  ext s s'
  simp only [tensorProd, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.prod_mul_distrib]

lemma tensorProd_smul (u : Fin n → ℂ) (M : Fin n → Matrix Bool Bool ℂ) :
    tensorProd (fun q => u q • M q) = (∏ q, u q) • tensorProd M := by
  ext s s'
  simp only [tensorProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

lemma pauliString_mul (σ σ' : Fin n → Pauli) :
    ∃ (u : ℂ) (τ : Fin n → Pauli), ‖u‖ = 1 ∧ pauliString σ * pauliString σ' = u • pauliString τ := by
  choose U C hU hUC using pauli_mul
  refine ⟨∏ q, U (σ q) (σ' q), fun q => C (σ q) (σ' q), ?_, ?_⟩
  · rw [norm_prod]; simp [hU]
  · unfold pauliString
    rw [tensorProd_mul]
    simp only [hUC]
    rw [tensorProd_smul]

lemma pauliString_id : pauliString (fun _ : Fin n => Pauli.I) = 1 := by
  ext s s'
  simp only [pauliString, tensorProd, Pauli.mat, gateI, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s = s'
  · subst h; simp
  · rw [if_neg h]
    have : ∃ q, s q ≠ s' q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma majorana_pauli (L : List (Fin n × Bool)) :
    ∃ (u : ℂ) (τ : Fin n → Pauli), ‖u‖ = 1 ∧ majoranaProduct L = u • pauliString τ := by
  induction L with
  | nil => exact ⟨1, fun _ => Pauli.I, by simp, by simp [majoranaProduct, pauliString_id]⟩
  | cons qx L ih =>
    obtain ⟨u, τ, hu, hL⟩ := ih
    obtain ⟨u', τ', hu', h'⟩ := pauliString_mul (fun r =>
      if r < qx.1 then Pauli.I else if r = qx.1 then (if qx.2 then Pauli.Y else Pauli.X)
      else Pauli.Z) τ
    refine ⟨u * u', τ', by rw [norm_mul, hu, hu', one_mul], ?_⟩
    have : majoranaProduct (qx :: L) = majoranaJW qx.1 qx.2 * majoranaProduct L := by
      simp [majoranaProduct]
    rw [this, hL, Matrix.mul_smul]
    unfold majoranaJW
    rw [h', smul_smul]


/-- Decoding a (length, slots) code into a list of Majorana labels. -/
def decL (x : Fin (l + 1) × (Fin l → Fin n × Bool)) : List (Fin n × Bool) :=
  (List.ofFn x.2).take x.1

def codeL (d : Fin n × Bool) (γ : List (Fin n × Bool)) (hγ : γ.length ≤ l) :
    Fin (l + 1) × (Fin l → Fin n × Bool) :=
  (⟨γ.length, Nat.lt_succ_of_le hγ⟩, fun i => γ.getD i d)

lemma decL_codeL (d : Fin n × Bool) (γ : List (Fin n × Bool)) (hγ : γ.length ≤ l) :
    decL (codeL d γ hγ) = γ := by
  apply List.ext_getElem
  · simp [decL, codeL, hγ]
  · intro i h1 h2
    simp only [decL, codeL, List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2]
    rfl

lemma card_bound (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) (C : ℕ) (hC : C ≤ (4 * n) ^ l) :
    C + 2 ≤ 2 ^ (l * (Nat.log 2 n + 3) + 1) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 4 * n ≤ 2 ^ (Nat.log 2 n + 3) := by
    have : 2 ^ (Nat.log 2 n + 3) = 4 * 2 ^ (Nat.log 2 n + 1) := by
      rw [show Nat.log 2 n + 3 = (Nat.log 2 n + 1) + 2 by ring, pow_add]; ring
    rw [this]; omega
  have h3 : (4 * n) ^ l ≤ (2 ^ (Nat.log 2 n + 3)) ^ l := Nat.pow_le_pow_left h2 l
  have h4 : 2 ≤ (2 ^ (Nat.log 2 n + 3)) ^ l := by
    have : 2 ≤ 2 ^ (Nat.log 2 n + 3) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log 2 n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ≤ 2 ^ (Nat.log 2 n + 3) := this
      _ = (2 ^ (Nat.log 2 n + 3)) ^ 1 := by ring
      _ ≤ (2 ^ (Nat.log 2 n + 3)) ^ l := Nat.pow_le_pow_right (by positivity) hl
  have h5 : 2 ^ (l * (Nat.log 2 n + 3) + 1) = 2 * (2 ^ (Nat.log 2 n + 3)) ^ l := by
    rw [pow_succ, ← pow_mul, mul_comm (Nat.log 2 n + 3) l]; ring
  rw [h5]; omega

lemma card_codeP (n l : ℕ) : Fintype.card ((Fin l → Fin n) × (Fin l → Pauli)) = (4 * n) ^ l := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_pauli, mul_pow, mul_comm]

lemma card_codeM_le (n l : ℕ) : Fintype.card (Fin (l + 1) × (Fin l → Fin n × Bool)) ≤ (4 * n) ^ l := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  have h1 : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  calc (l + 1) * (n * 2) ^ l ≤ 2 ^ l * (n * 2) ^ l := Nat.mul_le_mul_right _ h1
    _ = (4 * n) ^ l := by rw [← mul_pow]; ring_nf

lemma m_bound (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ((l * (Nat.log 2 n + 3) + 1 + 1 : ℕ) : ℝ) ≤ 5 * l * (1 + Real.logb 2 n) := by
  have h := Real.natLog_le_logb n 2
  push_cast at h ⊢
  have hlog0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hb0 : (0 : ℝ) ≤ Real.logb 2 n := le_trans hlog0 h
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ l),
    mul_nonneg (by linarith : (0 : ℝ) ≤ l) hb0]

lemma comm_bound (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ((2 * n : ℕ) : ℝ) ≤ 5 * l * n := by
  push_cast
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end W3T1

open W3T1 in
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n l L : ℕ), 1 ≤ n → 1 ≤ l → ∀ (α : Fin L → ℂ) (σ : Fin L → Fin n → Pauli),
        0 < coeffOneNorm α → (∀ j, IsLocalPauli l (σ j)) →
        ∃ (m : ℕ) (P : Protocol m n),
          (m : ℝ) ≤ c * l * (1 + Real.logb 2 n) ∧
          (P.commCost : ℝ) ≤ c * l * n ∧
          IsBlockEncoding P.unitary
            (((coeffOneNorm α : ℂ))⁻¹ • lcHamiltonian α (fun j => pauliString (σ j)))) ∧
      (∀ (n l L : ℕ), 1 ≤ n → 1 ≤ l → ∀ (α : Fin L → ℂ) (γ : Fin L → List (Fin n × Bool)),
        0 < coeffOneNorm α → (∀ j, (γ j).length ≤ l) →
        ∃ (m : ℕ) (P : Protocol m n),
          (m : ℝ) ≤ c * l * (1 + Real.logb 2 n) ∧
          (P.commCost : ℝ) ≤ c * l * n ∧
          IsBlockEncoding P.unitary
            (((coeffOneNorm α : ℂ))⁻¹ • lcHamiltonian α (fun j => majoranaProduct (γ j)))) := by
  refine ⟨5, by norm_num, ?_, ?_⟩
  · intro n l L hn hl α σ hα hloc
    choose code hcode using fun j => decP_surj (l := l) hn (σ j) (hloc j)
    obtain ⟨P, hPc, hPb⟩ := generic_lcu (decP (l := l) (n := n)) (l * (Nat.log 2 n + 3) + 1)
      (card_bound n l hn hl _ (le_of_eq (card_codeP n l))) α (fun _ => 1) (fun _ => by simp)
      code hα
    refine ⟨_, P, m_bound n l hn hl, ?_, ?_⟩
    · rw [hPc]; exact comm_bound n l hn hl
    · have hfun : (fun j => (1 : ℂ) • pauliString (decP (code j))) = (fun j => pauliString (σ j)) := by
        funext j; rw [one_smul, hcode j]
      rw [← hfun]; exact hPb
  · intro n l L hn hl α γ hα hlen
    let d : Fin n × Bool := (⟨0, hn⟩, false)
    choose U T hU hUT using fun (L' : List (Fin n × Bool)) => majorana_pauli L'
    let D : Fin (l + 1) × (Fin l → Fin n × Bool) → Fin n → Pauli := fun x => T (decL x)
    let code : Fin L → Fin (l + 1) × (Fin l → Fin n × Bool) := fun j => codeL d (γ j) (hlen j)
    obtain ⟨P, hPc, hPb⟩ := generic_lcu D (l * (Nat.log 2 n + 3) + 1)
      (card_bound n l hn hl _ (card_codeM_le n l)) α (fun j => U (γ j)) (fun j => hU _) code hα
    refine ⟨_, P, m_bound n l hn hl, ?_, ?_⟩
    · rw [hPc]; exact comm_bound n l hn hl
    · have hfun : (fun j => U (γ j) • pauliString (D (code j))) =
          (fun j => majoranaProduct (γ j)) := by
        funext j
        simp only [D, code, decL_codeL]
        rw [hUT]
      rw [← hfun]; exact hPb
