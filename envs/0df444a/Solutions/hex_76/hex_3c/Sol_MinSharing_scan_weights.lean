-- Prove2me | solution 1 for MinSharing.scan_weights
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:26:21.68823+00:00
-- url     : https://prove2.me/submissions/f646318e-8da8-40ff-a16b-808bff30ef00

import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate
import Theorems.hex_da.hex_14.Thm_MinSharing_scan_linear_solver

set_option autoImplicit false
open MinSharing MinSharing.Scan
namespace WelfareScan
noncomputable section

variable {X L : Type} {S : Source X L} {T : X → ℕ} {n : ℕ}

private theorem pick {a b c d : X → ℝ} (ha : Can S T a) (hb : Can S T b)
    (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x ≤ b x then c x else d x) := by
  simpa only [sub_nonpos] using Can.branch (Can.sub ha hb) hc hd

private theorem addMany {I : Type} [Fintype I] {g : X → I → ℝ}
    (hg : ∀ i, Can S T (fun x => g x i)) : Can S T (fun x => ∑ i, g x i) := by
  classical
  suffices h : ∀ s : Finset I, Can S T (fun x => ∑ i ∈ s, g x i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Can.const 0 : Can S T _)
  | @insert i s his ih => simpa only [Finset.sum_insert his] using Can.add (hg i) ih

private theorem allPass {I : Type} [Fintype I] {g h : X → I → ℝ}
    (hg : ∀ i, Can S T (fun x => g x i))
    (hh : ∀ i, Can S T (fun x => h x i)) :
    Can S T (fun x => if ∀ i, g x i ≤ h x i then 1 else 0) := by
  classical
  suffices hs : ∀ s : Finset I, Can S T (fun x => if ∀ i ∈ s, g x i ≤ h x i then 1 else 0) by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Can.const 1 : Can S T _)
  | @insert i s his ih =>
    simpa only [Finset.forall_mem_insert, ite_and] using pick (hg i) (hh i) ih (Can.const 0)

private def cap (a b : ℝ) :=
  if a+b ≤ 0 then
    if 0 ≤ a+b then
      if 0 ≤ a then (1:ℝ) else 0
    else 1
  else a/(a+b)

private theorem cap_can {a b : X → ℝ} (ha : Can S T a) (hb : Can S T b) :
    Can S T (fun x => cap (a x) (b x)) :=
  pick (ha.add hb) (.const 0)
    (pick (.const 0) (ha.add hb) (pick (.const 0) ha (.const 1) (.const 0)) (.const 1))
    (ha.div (ha.add hb))

private theorem cap_spec (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    v / (u+v) ≤ cap a b ↔ (0 ≤ a+b → v*b ≤ u*a) := by
  have h : 0 < u+v := by positivity
  have h1 : v/(u+v) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  unfold cap
  split
  next hn =>
    split
    next hp =>
      rw [imp_iff_right hp]
      have he : b = -a := by linarith
      split
      next ha =>
        exact iff_of_true h1 (by rw [he]; nlinarith [mul_nonneg hu.le ha,mul_nonneg hv.le ha])
      next ha =>
        exact iff_of_false (not_le_of_gt (div_pos hv h))
          (by rw [he]; nlinarith [mul_neg_of_pos_of_neg hu (lt_of_not_ge ha),
            mul_neg_of_pos_of_neg hv (lt_of_not_ge ha)])
    next hp => exact iff_of_true h1 (fun he => (hp he).elim)
  next hn =>
    have hp : 0 < a+b := lt_of_not_ge hn
    rw [imp_iff_right hp.le,div_le_div_iff₀ h hp]
    constructor <;> intro he <;> linarith

private def bound (a b e : ℝ) (flip : Bool) :=
  if e ≤ 0 then 1 else if flip then cap (-b) (-a) else cap a b

private theorem bound_can {a b e : X → ℝ} (ha : Can S T a) (hb : Can S T b) (he : Can S T e)
    (flip : Bool) : Can S T (fun x => bound (a x) (b x) (e x) flip) := by
  have hna : Can S T (fun x => -a x) := by simpa using (Can.const 0).sub ha
  have hnb : Can S T (fun x => -b x) := by simpa using (Can.const 0).sub hb
  cases flip
  · exact pick he (.const 0) (.const 1) (cap_can ha hb)
  · exact pick he (.const 0) (.const 1) (cap_can hnb hna)

private def running (d : Candidate n) (i l : Fin n) (flip : Bool) : ℕ → ℝ
  | 0 => 1
  | r+1 => if h : r < d.m then
      min (running d i l flip r)
        (bound (d.v i ⟨r,h⟩) (d.v l ⟨r,h⟩) (d.edge i ⟨r,h⟩) flip)
    else running d i l flip r

private theorem running_can {D : X → Candidate n} (h : Candidate.Readable S T D)
    (i l : Fin n) (flip : Bool) :
    Can S T (fun x => running (D x) i l flip (D x).m) := by
  let u := fun (x : X) (r : ℕ) (_ : Unit) => running (D x) i l flip r
  apply h.fold u (fun _ => Can.const 1) _ ()
  intro Y K Q U f j _ hcur hv he _ _
  have hb := bound_can (hv i) (hv l) (he i) flip
  simp only [u,running,dif_pos (j _).isLt]
  simpa only [u, min_def] using pick (hcur ()) hb (hcur ()) hb

private theorem running_spec (d : Candidate n) (i l : Fin n) (flip : Bool) (v : ℝ)
    (h : v ≤ 1) (r : ℕ) (hr : r ≤ d.m) :
    v ≤ running d i l flip r ↔ ∀ j : Fin d.m, j.val < r →
      v ≤ bound (d.v i j) (d.v l j) (d.edge i j) flip := by
  induction r with
  | zero => simp [running,h]
  | succ r ih =>
    have hlt : r < d.m := hr
    rw [running, dif_pos hlt, le_min_iff, ih hlt.le]
    constructor
    · rintro ⟨hh,hs⟩ j hj
      by_cases he : j.val = r
      · have e : j = ⟨r,hlt⟩ := Fin.ext he
        rw [e]
        exact hs
      · exact hh _ (by omega)
    · intro hh
      exact ⟨fun j hj => hh j (by omega), hh ⟨r,hlt⟩ (Nat.lt_succ_self _)⟩

private theorem double_spec (d : Candidate n) (i l : Fin n) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) :
    (v / (u+v) ≤ running d i l false d.m ∧ u / (v+u) ≤ running d i l true d.m) ↔
    (∀ j, d.G i j → v * d.v l j ≤ u * d.v i j) := by
  have h1 : v/(u+v) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : u/(v+u) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [running_spec _ _ _ _ _ h1 _ le_rfl, running_spec _ _ _ _ _ h2 _ le_rfl,
    ← forall_and]
  apply forall_congr'
  intro j
  by_cases hj : d.G i j
  · simp only [j.isLt, forall_true_left,bound,Candidate.edge,one_pos.not_ge,
      if_false, Bool.false_eq_true, if_true, cap_spec _ _ _ _ hu hv, cap_spec _ _ _ _ hv hu,hj]
    constructor
    · rintro ⟨h,h'⟩
      rcases le_total 0 (d.v i j + d.v l j) with h0|h0
      · exact h h0
      · have e := h' (by linarith)
        linarith
    · intro h
      exact ⟨fun _ => h, fun _ => by linarith [h]⟩
  · simp [j.isLt,bound,Candidate.edge,hj,h1,h2]

private abbrev Rows (n : ℕ) := Fin n ⊕ (Fin n × Fin n × Bool)

private def row (i l : Fin n) (c : ℝ) (j : Fin n) : ℝ :=
  (if l = j then 1 else 0) - c * ((if i = j then 1 else 0) + (if l = j then 1 else 0))

private theorem row_eval (i l : Fin n) (c : ℝ) (w : Fin n → ℝ) :
    (∑ j, row i l c j * w j) = w l - c * (w i + w l) := by
  simp only [row,sub_mul,mul_assoc,add_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

private def coeff (d : Candidate n) : Rows n → Fin n → ℝ
  | .inl i => fun j => if i = j then -1 else 0
  | .inr (i,l,false) => row i l (running d i l false d.m)
  | .inr (i,l,true) => row l i (running d i l true d.m)

private def rhs : Rows n → ℝ
  | .inl _ => -1
  | .inr _ => 0

private theorem coeff_can {D : X → Candidate n} (h : Candidate.Readable S T D)
    (r : Rows n) (j : Fin n) : Can S T (fun x => coeff (D x) r j) := by
  rcases r with i|⟨i,l,b⟩
  · exact .const (if i = j then -1 else 0)
  · cases b
    · exact .sub (.const (if l = j then 1 else 0)) (.mul (running_can h i l false)
        (.const ((if i = j then 1 else 0) + (if l = j then 1 else 0))))
    · exact .sub (.const (if i = j then 1 else 0)) (.mul (running_can h i l true)
        (.const ((if l = j then 1 else 0) + (if i = j then 1 else 0))))

private theorem coeff_iff (d : Candidate n) (w : Fin n → ℝ) :
    (∀ r, ∑ j, coeff d r j * w j ≤ rhs r) ↔
    (∀ i, 1 ≤ w i) ∧ ∀ i l j, d.G i j → w l * d.v l j ≤ w i * d.v i j := by
  have left (i : Fin n) : (∑ j, coeff d (.inl i) j * w j ≤ rhs (.inl i)) ↔ 1 ≤ w i := by
    simp [coeff,rhs,ite_mul]
  have right (i l : Fin n) (hi : 0 < w i) (hl : 0 < w l) :
      ((∑ j, coeff d (.inr (i,l,false)) j * w j ≤ rhs (.inr (i,l,false))) ∧
       (∑ j, coeff d (.inr (i,l,true)) j * w j ≤ rhs (.inr (i,l,true)))) ↔
        (∀ j, d.G i j → w l * d.v l j ≤ w i * d.v i j) := by
    simp only [coeff,rhs,row_eval,sub_nonpos]
    rw [← div_le_iff₀ (add_pos hi hl), ← div_le_iff₀ (add_pos hl hi)]
    exact double_spec _ _ _ _ _ hi hl
  constructor
  · intro h
    have hw := fun i => (left i).mp (h _)
    exact ⟨hw,fun i l => (right i l (one_pos.trans_le (hw i))
      (one_pos.trans_le (hw l))).mp ⟨h _,h _⟩⟩
  · rintro ⟨hw,h⟩ r
    rcases r with i|⟨i,l,b⟩
    · exact (left i).mpr (hw i)
    · have hh := (right i l (one_pos.trans_le (hw i))
        (one_pos.trans_le (hw l))).mpr (h i l)
      cases b
      · exact hh.1
      · exact hh.2

private theorem feasible (hn : 2 ≤ n) (d : Candidate n) :
    d.weights ↔ ∃ w : Fin n → ℝ, ∀ r, ∑ j, coeff d r j * w j ≤ rhs r := by
  constructor
  · rintro ⟨w,hw,h⟩
    let : NeZero n := ⟨by omega⟩
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    refine ⟨fun i => w i / w k, (coeff_iff _ _).mpr ⟨?_,?_⟩⟩
    · exact fun i => (one_le_div (hw k)).mpr (hk i (Finset.mem_univ _))
    · intro i l j hj
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h i l j hj) (hw k).le
  · rintro ⟨w,hw⟩
    obtain ⟨h1,h2⟩ := (coeff_iff d w).mp hw
    exact ⟨w, fun i => one_pos.trans_le (h1 i), h2⟩

private theorem solveWeights (n : ℕ) (hn : 2 ≤ n) :
    ∃ ok : Candidate n → ℝ, (∀ d, 0 < ok d ↔ d.weights) ∧
    ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (D : X → Candidate n),
      Candidate.Readable S T D → Can S T (fun x => ok (D x)) := by
  classical
  obtain ⟨solve,hs,hcan⟩ := scan_linear_solver (Rows n) (Fin n)
  let cost := fun (d : Candidate n) r => ∑ j, coeff d r j * solve (coeff d) rhs j
  refine ⟨fun d => if ∀ r, cost d r ≤ rhs r then 1 else 0, ?_, ?_⟩
  · intro d
    rw [feasible hn d]
    dsimp only
    split
    next h => exact iff_of_true one_pos ⟨solve (coeff d) rhs,h⟩
    next h => exact iff_of_false (lt_irrefl _) (fun he => h (hs (coeff d) rhs he))
  · intro X L S T D h
    have hc := coeff_can h
    have hb : ∀ i, Can S T (fun _ => @rhs n i) := fun i => Can.const _
    have hy := hcan S T (fun x => coeff (D x)) (fun _ => rhs) hc hb
    apply allPass (g := fun x => cost (D x)) (h := fun _ => rhs) _ hb
    intro i
    exact addMany (g := fun x j => coeff (D x) i j * solve (coeff (D x)) rhs j)
      (fun j => Can.mul (hc i j) (hy j))

end
end WelfareScan

theorem solution : ∀ n : ℕ, 2 ≤ n → ∃ ok : Candidate n → ℝ,
    (∀ d, 0 < ok d ↔ d.weights) ∧
    ∀ {X L : Type} (S : Scan.Source X L) (T : X → ℕ) (D : X → Candidate n),
      Candidate.Readable S T D → Scan.Can S T (fun x => ok (D x)) := by
  exact WelfareScan.solveWeights
