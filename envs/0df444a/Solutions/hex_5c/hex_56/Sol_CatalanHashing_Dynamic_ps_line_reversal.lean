-- Prove2me | solution 1 for CatalanHashing.Dynamic.ps_line_reversal
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:41:00.482321+00:00
-- url     : https://prove2.me/submissions/1f42e274-72c4-4cd9-859c-84033abc8a1b

import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine

open MeasureTheory Matrix
open scoped Classical ENNReal
namespace CatalanHashing.Dynamic.ProcessorSharingLine
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear part of the simultaneous rescaling of all other active jobs'
predicted completion times about the event time. -/
private def matrix (others : Finset ι) (j : ι) (r : ℝ) : Matrix ι ι ℝ := fun i k =>
  if i ∈ others then (if k = i then r else 0) + (if k = j then 1-r else 0)
  else if k = i then 1 else 0

private theorem determinant (s : Finset ι) (j : ι) (hj : j ∉ s) (r : ℝ) :
    (matrix s j r).det = r ^ s.card := by
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [map_one,one_smul,Equiv.Perm.one_apply]
    have diag (i : ι) : matrix s j r i i = if i ∈ s then r else 1 := by
      by_cases h : i ∈ s
      · have hij : i ≠ j := fun e => hj (e ▸ h)
        simp [matrix,h,hij]
      · simp [matrix,h]
    simp [diag,← Finset.prod_filter]
  · intro σ _ hσ
    obtain ⟨i,hi,hij⟩ : ∃ i, σ i ≠ i ∧ i ≠ j := by
      by_contra! h
      have eqj : σ j = j := by
        by_contra hn
        exact hn (h (σ j) (fun hh => hn (σ.injective hh)))
      exact hσ (Equiv.ext fun i => by by_cases he : i = j; subst i; exact eqj; exact Classical.byContradiction (fun hn => he (h i hn)))
    rw [Finset.prod_eq_zero (f := fun a => matrix s j r (σ a) a) (Finset.mem_univ i) (by simp [matrix,hij,Ne.symm hi] : matrix s j r (σ i) i = 0), smul_zero]
  · simp



private theorem event_linear (s : Finset ι) (j : ι) (hj : j ∉ s) (r offset : ℝ) (v : ι → ℝ) :
    event s j r offset v = Matrix.toLin' (matrix s j r) v + Pi.single j offset := by
  funext i
  change _ = (∑ k, matrix s j r i k * v k) + (Pi.single j offset : ι → ℝ) i
  by_cases hij : i = j
  · subst i; simp [matrix,event,hj,ite_mul,Pi.single_apply]
  · by_cases hi : i ∈ s
    · simp [matrix,event,hi,hij,Ne.symm hij,Pi.single_apply,ite_mul,add_mul,Finset.sum_add_distrib]
      ring
    · simp [matrix,event,hi,hij,Ne.symm hij,Pi.single_apply,ite_mul]

private theorem event_measure (s : Finset ι) (j : ι) (hj : j ∉ s) (r offset : ℝ) (hr : 0 < r) :
    Measure.map (event s j r offset) volume =
      ENNReal.ofReal ((r^s.card)⁻¹) • (volume : Measure (ι → ℝ)) := by
  let A := Matrix.toLin' (matrix s j r)
  have hm : Measurable A := (LinearMap.continuous_on_pi A).measurable
  have he : event s j r offset = (fun v : ι → ℝ => v + Pi.single j offset) ∘ A :=
    funext (event_linear s j hj r offset)
  have ht : Measurable (fun v : ι → ℝ => v + Pi.single j offset) := measurable_id.add_const _
  rw [he,← Measure.map_map ht hm,
    show Measure.map A volume = _ from Real.map_matrix_volume_pi_eq_smul_volume_pi (M := matrix s j r) (by rw [determinant s j hj]; positivity),
    determinant _ _ hj,abs_of_pos (inv_pos.mpr (pow_pos hr _)),Measure.map_smul,
    (measurePreserving_add_right volume _).map_eq]


private noncomputable def potential : ℕ → ℝ
  | 0 => 1
  | k+1 => potential k * (up k)^k

private theorem up_pos (k : ℕ) : 0 < up k := by
  unfold up; split_ifs with h
  · norm_num
  · have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

private theorem potential_pos (k : ℕ) : 0 < potential k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih (pow_pos (up_pos k) _)





private theorem event_m (s : Finset ι) (j : ι) (r d : ℝ) : Measurable (event s j r d) := by
  apply measurable_pi_lambda
  intro i
  unfold event
  split_ifs <;> fun_prop

private theorem transition_m (size : ι → ℝ) (s : Finset ι) (j : ι) :
    Measurable (transition size s j) := by
  unfold transition; split_ifs <;> apply event_m

private theorem transition_balance (size : ι → ℝ) (s : Finset ι) (j : ι) :
    Measure.map (transition size s j) volume =
      ENNReal.ofReal (potential s.card / potential (toggle s j).card) • (volume : Measure (ι → ℝ)) := by
  by_cases h : j ∈ s
  · rw [transition,if_pos h,event_measure _ _ (Finset.notMem_erase j s) _ _ (inv_pos.mpr (up_pos _))]
    simp only [toggle,if_pos h,inv_pow,inv_inv]
    have eq : s.card = (s.erase j).card + 1 := (Finset.card_erase_add_one h).symm
    congr 2
    conv_rhs => lhs; rw [eq,potential]
    field_simp [(potential_pos _).ne']
  · rw [transition,if_neg h,event_measure _ _ h _ _ (up_pos _)]
    simp only [toggle,if_neg h,Finset.card_insert_of_notMem h,potential]
    congr 2
    field_simp [(potential_pos _).ne',(up_pos _).ne']



private def finalActive : List ι → Finset ι → Finset ι
  | [],s => s
  | j::js,s => finalActive js (toggle s j)

private theorem runPath_m (size : ι → ℝ) (js : List ι) (s : Finset ι) :
    Measurable (runPath size js s) := by
  induction js generalizing s with
  | nil => exact measurable_id
  | cons j js ih => exact (ih _).comp (transition_m ..)

private theorem runPath_balance (size : ι → ℝ) (js : List ι) (s : Finset ι) :
    Measure.map (runPath size js s) volume =
      ENNReal.ofReal (potential s.card / potential (finalActive js s).card) • (volume : Measure (ι → ℝ)) := by
  induction js generalizing s with
  | nil => simp [runPath,finalActive,div_self (potential_pos _).ne']
  | cons j js ih =>
    rw [runPath,← Measure.map_map (runPath_m ..) (transition_m ..),transition_balance,
      Measure.map_smul,ih,smul_smul,← ENNReal.ofReal_mul (div_nonneg (potential_pos _).le (potential_pos _).le)]
    congr 2
    change _ = potential s.card / potential (finalActive js (toggle s j)).card
    field_simp [(potential_pos _).ne']

private theorem path_preserves (size : ι → ℝ) (js : List ι) (closed : finalActive js ∅ = ∅) :
    MeasurePreserving (runPath size js ∅) volume volume := by
  refine ⟨runPath_m ..,?_⟩
  simp [runPath_balance,closed,potential]

/-- Dual forecasts at a fixed time in the reversed processor-sharing schedule. -/
private def dual (size : ι → ℝ) (s : Finset ι) (v : ι → ℝ) (i : ι) : ℝ :=
  (if i ∈ s then (s.card:ℝ) * size i else 0) - v i

private theorem dual_event (size : ι → ℝ) (s : Finset ι) (j : ι) (v : ι → ℝ) :
    transition size (toggle s j) j (dual size (toggle s j) (transition size s j v)) = dual size s v := by
  funext i
  by_cases hj : j ∈ s
  · have hcard := Finset.card_erase_add_one hj
    have hnot := Finset.notMem_erase j s
    have eqn : insert j (s.erase j) = s := Finset.insert_erase hj
    by_cases he : i = j
    · subst i; simp only [toggle,if_pos hj,transition,if_neg hnot,event,if_true,dual,add_zero,sub_zero,zero_sub,Nat.cast_add,Nat.cast_one]; rw [←hcard]; push_cast; ring
    · by_cases hi : i ∈ s
      · have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨he,hi⟩
        have hn : (s.erase j).card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi'⟩
        simp only [toggle,if_pos hj,transition,if_neg hnot,event,if_neg he,if_pos hi,if_pos hi',dual,if_true,add_zero,sub_zero,zero_sub,up,if_neg hn]
        rw [← hcard]; push_cast; have hnR : ((s.erase j).card : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp [hnR]; ring
      · simp [toggle,hj,transition,event,dual,he,hi,hnot]
  · have hcard := Finset.card_insert_of_notMem hj
    have heq : (insert j s).erase j = s := Finset.erase_insert hj
    by_cases he : i = j
    · subst i; simp [toggle,hj,transition,event,dual,hcard,heq]
    · by_cases hi : i ∈ s
      · have hn := Finset.card_ne_zero.mpr (show s.Nonempty from ⟨i,hi⟩)
        simp [toggle,hj,transition,event,dual,he,hi,hcard,heq,up,hn]
        field_simp; ring
      · simp [toggle,hj,transition,event,dual,he,hi,heq]
private theorem toggle_twice (s : Finset ι) (j : ι) : toggle (toggle s j) j = s := by
  by_cases h : j ∈ s <;> simp [toggle,h]

private theorem final_append (as bs : List ι) (s : Finset ι) :
    finalActive (as++bs) s = finalActive bs (finalActive as s) := by
  induction as generalizing s with
  | nil => rfl
  | cons j js ih => exact ih _

private theorem path_append (size : ι → ℝ) (as bs : List ι) (s : Finset ι) (v : ι → ℝ) :
    runPath size (as++bs) s v = runPath size bs (finalActive as s) (runPath size as s v) := by
  induction as generalizing s v with
  | nil => rfl
  | cons j js ih => exact ih _ _

private theorem final_reverse (js : List ι) (s : Finset ι) :
    finalActive js.reverse (finalActive js s) = s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp [List.reverse_cons,final_append,finalActive,ih,toggle_twice]

private theorem reverse_path (size : ι → ℝ) (js : List ι) (s : Finset ι) (v : ι → ℝ) :
    runPath size js.reverse (finalActive js s) (dual size (finalActive js s) (runPath size js s v)) =
      dual size s v := by
  induction js generalizing s v with
  | nil => rfl
  | cons j js ih =>
    rw [List.reverse_cons,path_append]
    simp only [finalActive,runPath,Function.comp_apply,id_eq,final_reverse,ih,dual_event]



private theorem chosen {s : Finset ι} {v : ι → ℝ} {j : ι} (h : chooseEvent s v = some j) :
    j ∈ s ∧ ∀ i ∈ s, v j ≤ v i := by
  exact ⟨Finset.mem_toList.mp (List.mem_of_find?_eq_some h),by simpa using List.find?_some h⟩

private theorem exists_chosen {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) :
    ∃ j, chooseEvent s v = some j := by
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image v hs
  cases h : chooseEvent s v with
  | some i => exact ⟨i,rfl⟩
  | none => exact False.elim ((List.find?_eq_none.mp h j (Finset.mem_toList.mpr hj)) (by simpa using hmin))

private theorem choose_unique {s : Finset ι} {v : ι → ℝ} {j : ι} (hj : j ∈ s)
    (hmin : ∀ i ∈ s, v j ≤ v i) (hinj : Function.Injective v) : chooseEvent s v = some j := by
  obtain ⟨a,ha⟩ := exists_chosen (v := v) ⟨_,hj⟩
  obtain ⟨ham,hal⟩ := chosen ha
  exact (hinj ((hal j hj).antisymm (hmin a ham))) ▸ ha




private def admissible (size : ι → ℝ) : List ι → Finset ι → Finset ι → (ι → ℝ) → Prop
  | [],s,p,_ => s = ∅ ∧ p = ∅
  | j::js,s,p,v => j ∈ s ∪ p ∧ (∀ i ∈ s ∪ p, v j ≤ v i) ∧
    admissible size js (toggle s j) (p.erase j) (transition size s j v)

private theorem toggle_disjoint {s p : Finset ι} (hd : Disjoint s p) (j : ι) :
    Disjoint (toggle s j) (p.erase j) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro i hi hp
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
  by_cases hj : j ∈ s
  · exact hd (Finset.mem_of_mem_erase (by simpa [toggle,hj] using hi)) hm
  · have his : i ∈ s := by simpa [toggle,hj,hne] using hi
    exact hd his hm

private theorem trace_ok (size : ι → ℝ) (n : ℕ) (s p : Finset ι) (v : ι → ℝ)
    (hd : Disjoint s p) (hn : s.card + 2*p.card ≤ n) :
    admissible size (trace size n s p v) s p v := by
  induction n generalizing s p v with
  | zero =>
    have es : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have ep : p = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨es,ep⟩
  | succ n ih =>
    rw [trace]
    split
    next he =>
      have hem : ¬ (s∪p).Nonempty := by
        intro h
        obtain ⟨i,hi⟩ := exists_chosen (v := v) h
        simp [hi] at he
      simpa [admissible] using Finset.not_nonempty_iff_eq_empty.mp hem
    next j he =>
      obtain ⟨hmem,hmin⟩ := chosen he
      refine ⟨hmem,hmin,ih _ _ _ (toggle_disjoint hd _) ?_⟩
      by_cases h : j ∈ s
      · have hnot := Finset.disjoint_left.mp hd h
        simp only [toggle,if_pos h,Finset.erase_eq_of_notMem hnot,Finset.card_erase_of_mem h]
        have := Finset.card_pos.mpr (show s.Nonempty from ⟨j,h⟩)
        omega
      · have hp := (Finset.mem_union.mp hmem).resolve_left h
        simp [toggle,h,Finset.card_erase_of_mem hp,Finset.card_insert_of_notMem h]
        have hnz := Finset.card_pos.mpr (show p.Nonempty from ⟨j,hp⟩)
        omega
private def futureR (s p : Finset ι) : Finset ι := (s ∪ p)ᶜ

private inductive Walk (size : ι → ℝ) : Finset ι → Finset ι → (ι → ℝ) → List ι →
    Finset ι → Finset ι → (ι → ℝ) → Prop
  | nil (s p v) : Walk size s p v [] s p v
  | cons {s p v j js s' p' v'} (mem : j ∈ s ∪ p)
      (least : ∀ i ∈ s ∪ p, v j ≤ v i)
      (rest : Walk size (toggle s j) (p.erase j) (transition size s j v) js s' p' v') :
      Walk size s p v (j::js) s' p' v'

private theorem Walk.append {size : ι → ℝ} {s p w s' p' w' s'' p'' w'' l l'}
    (f : Walk size s p w l s' p' w') (g : Walk size s' p' w' l' s'' p'' w'') :
    Walk size s p w (l++l') s'' p'' w'' := by
  induction f with
  | nil => exact g
  | cons m l _ ih => exact .cons m l (ih g)

private def Bounds (size : ι → ℝ) (s p : Finset ι) (v : ι → ℝ) (t : ℝ) :=
  (∀ i ∈ s ∪ p, t ≤ v i) ∧ (∀ i ∈ futureR s p, v i ≤ t) ∧
  ∀ i ∈ s, v i ≤ t + (s.card:ℝ) * size i

private theorem forward_bounds {size : ι → ℝ} (hpos : ∀ i, 0 < size i) {s p : Finset ι}
    {v : ι → ℝ} {t : ℝ} {j : ι} (hd : Disjoint s p) (ht : Bounds size s p v t)
    (mem : j ∈ s ∪ p) (least : ∀ i ∈ s ∪ p, v j ≤ v i) :
    Bounds size (toggle s j) (p.erase j) (transition size s j v) (v j) := by
  have htime := ht.1 j mem
  have upper {i : ι} (hi : i ∈ s) : v i - v j ≤ (s.card:ℝ)*size i := by
    linarith [ht.2.2 i hi]
  by_cases hj : j ∈ s
  · have hnot := Finset.disjoint_left.mp hd hj
    let S := s.erase j
    have hc : s.card = S.card+1 := (Finset.card_erase_add_one hj).symm
    have coeff : 0 < (up S.card)⁻¹ := inv_pos.mpr (up_pos _)
    rw [toggle,if_pos hj,Finset.erase_eq_of_notMem hnot,transition,if_pos hj]
    change Bounds size S p (event S j (up S.card)⁻¹ 0 v) (v j)
    constructor
    · intro i hi
      have he : i ≠ j := by
        rcases Finset.mem_union.mp hi with h | h
        · exact (Finset.mem_erase.mp h).1
        · exact fun e => hnot (e ▸ h)
      by_cases h : i ∈ S
      · have hv := least i (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
        simp only [event,if_neg he,if_pos h]; linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
      · have hp := (Finset.mem_union.mp hi).resolve_left h
        simpa [event,he,h] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]
      · have h' : i ∉ S ∧ i ∉ p := by simpa [futureR] using hi
        have old : i ∈ futureR s p := by simp [futureR]; exact ⟨fun h => h'.1 (Finset.mem_erase.mpr ⟨he,h⟩),h'.2⟩
        simpa [event,he,h'.1] using (ht.2.1 i old).trans htime
    · intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi⟩
      have hv := mul_le_mul_of_nonneg_left (upper hi'.2) coeff.le
      have cancel : (up S.card)⁻¹ * s.card = (S.card:ℝ) := by
        rw [hc,up,if_neg hn]; push_cast; field_simp
      simp only [event,if_neg hi'.1,if_pos hi]
      rw [←mul_assoc,cancel] at hv
      linarith
  · have hjp := (Finset.mem_union.mp mem).resolve_left hj
    have hc := Finset.card_insert_of_notMem hj
    have coeff := up_pos s.card
    rw [toggle,if_neg hj,transition,if_neg hj]
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]; exact mul_nonneg (by positivity) (hpos _).le
      · by_cases his : i ∈ s
        · have hv := least i (Finset.mem_union_left _ his)
          simp only [event,if_neg he,if_pos his]
          linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
        · have hp : i ∈ p := by simpa [he,his] using hi
          simpa [event,he,his] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      have h' : i ≠ j ∧ i ∉ s ∧ i ∉ p := by simp [futureR] at hi; tauto
      have old : i ∈ futureR s p := by simp [futureR,h'.2.1,h'.2.2]
      simpa [event,h'.1,h'.2.1] using (ht.2.1 i old).trans htime
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [event,hc]
      · have he : i ≠ j := fun e => hj (e ▸ his)
        have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,his⟩
        have hv := mul_le_mul_of_nonneg_left (upper his) coeff.le
        have cancel : up s.card * s.card = (s.card:ℝ)+1 := by rw [up,if_neg hn]; field_simp
        rw [←mul_assoc,cancel] at hv
        simp only [event,if_neg he,if_pos his,hc,Nat.cast_add,Nat.cast_one]
        linarith

private theorem reverse_step {size : ι → ℝ} (hpos : ∀ i, 0 < size i) {s p : Finset ι}
    {v : ι → ℝ} {t : ℝ} {j : ι} (hd : Disjoint s p) (ht : Bounds size s p v t)
    (mem : j ∈ s ∪ p) (least : ∀ i ∈ s ∪ p, v j ≤ v i) :
    let s' := toggle s j
    let p' := p.erase j
    let v' := transition size s j v
    Walk size s' (futureR s' p') (dual size s' v') [j] s (futureR s p) (dual size s v) := by
  intro s' p' v'
  have hb := forward_bounds hpos hd ht mem least
  have hm : j ∈ s' ∪ futureR s' p' := by
    by_cases hj : j ∈ s <;> simp [s',p',toggle,hj,futureR]
  have eq : dual size s' v' j = -v j := by
    by_cases hj : j ∈ s <;> simp [s',v',transition,toggle,hj,event,dual]
  have hl (i : ι) (hi : i ∈ s' ∪ futureR s' p') : dual size s' v' j ≤ dual size s' v' i := by
    rw [eq]
    by_cases hs : i ∈ s'
    · simp only [dual,if_pos hs]
      linarith [hb.2.2 i hs]
    · have old := (Finset.mem_union.mp hi).resolve_left hs
      simp only [dual,if_neg hs,zero_sub]
      exact neg_le_neg (hb.2.1 _ old)
  have hp : (futureR s' p').erase j = futureR s p := by
    ext i
    by_cases he : i = j
    · subst i; simp [futureR]; exact fun h => (Finset.mem_union.mp mem).resolve_left h
    · by_cases hj : j ∈ s <;> simp [futureR,s',p',toggle,hj,he]
  apply Walk.cons hm hl
  rw [show toggle s' j = s from toggle_twice .., hp, show transition size s' j (dual size s' v') = _ from dual_event ..]
  exact Walk.nil .. 

private theorem Walk.reverse {size : ι → ℝ} (hpos : ∀ i, 0 < size i)
    {s p v js s' p' v'} (hw : Walk size s p v js s' p' v') (hd : Disjoint s p)
    {t : ℝ} (ht : Bounds size s p v t) :
    Walk size s' (futureR s' p') (dual size s' v') js.reverse s (futureR s p) (dual size s v) := by
  induction hw generalizing t with
  | nil => exact .nil ..
  | cons mem least rest ih =>
    simpa only [List.reverse_cons] using (ih (toggle_disjoint hd _) (forward_bounds hpos hd ht mem least)).append
      (reverse_step hpos hd ht mem least)
private theorem Walk.path_result {size : ι → ℝ} {s p v js s' p' v'}
    (h : Walk size s p v js s' p' v') :
    finalActive js s = s' ∧ runPath size js s v = v' := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ ih => exact ih

private theorem walk_of_admissible {size : ι → ℝ} {s p v js} (h : admissible size js s p v) :
    Walk size s p v js ∅ ∅ (runPath size js s v) := by
  induction js generalizing s p v with
  | nil => obtain ⟨rfl,rfl⟩ := h; exact .nil ..
  | cons j js ih => exact .cons h.1 h.2.1 (ih h.2.2)

private theorem Walk.steps {size : ι → ℝ} {s p v js s' p' v'} (h : Walk size s p v js s' p' v')
    (hd : Disjoint s p) :
    js.length + s'.card + 2*p'.card = s.card + 2*p.card := by
  induction h with
  | nil => simp
  | @cons s p v j js se pe ve mem least rest ih =>
    have h := ih (toggle_disjoint hd j)
    rw [List.length_cons]
    by_cases hj : j ∈ s
    · have hn := Finset.disjoint_left.mp hd hj
      simp only [toggle,if_pos hj,Finset.erase_eq_of_notMem hn] at h
      have := Finset.card_erase_add_one hj
      omega
    · have hp := (Finset.mem_union.mp mem).resolve_left hj
      simp only [toggle,if_neg hj,Finset.card_insert_of_notMem hj] at h
      have := Finset.card_erase_add_one hp
      omega

private def Regular (size : ι → ℝ) (s : Finset ι) (v : ι → ℝ) :=
  ∀ js : List ι, Function.Injective (runPath size js s v)

private theorem next_regular {size : ι → ℝ} {s : Finset ι} {v : ι → ℝ} (hv : Regular size s v) (j : ι) :
    Regular size (toggle s j) (transition size s j v) := fun js => hv (j::js)

private theorem Walk.trace_eq {size : ι → ℝ} {s p v js s' p' v'} (h : Walk size s p v js s' p' v')
    (hv : Regular size s v) : trace size js.length s p v = js := by
  induction h with
  | nil => rfl
  | cons mem least rest ih =>
    simp only [List.length_cons,trace,choose_unique mem least (hv []),ih (next_regular hv _)]

private theorem injective_ae : ∀ᵐ v : ι → ℝ, Function.Injective v := by
  have diff (i j : ι) (hij : i ≠ j) : ∀ᵐ v : ι → ℝ, v i ≠ v j := by
    let K : Submodule ℝ (ι → ℝ) := LinearMap.ker ((LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j)
    have ne : K ≠ ⊤ := by
      intro h
      have hm : (Pi.single i 1 : ι → ℝ) ∈ K := h ▸ (by simp)
      simpa [K,sub_eq_zero,hij,Ne.symm hij] using hm
    exact (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume K ne)).mono
      (fun v hv eq => hv (show v ∈ K by change v i - v j = 0; exact sub_eq_zero.mpr eq))
  have all (i j : ι) : ∀ᵐ v : ι → ℝ, i ≠ j → v i ≠ v j := by
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using diff _ _ hij
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (all i)] with v h
  exact fun {i j} eq => by_contra fun hn => h i j hn eq

private theorem regular_ae (size : ι → ℝ) (s : Finset ι) : ∀ᵐ v, Regular size s v := by
  apply ae_all_iff.mpr
  intro js
  apply ae_of_ae_map (runPath_m size js s).aemeasurable
  rw [runPath_balance]
  exact Measure.ae_smul_measure injective_ae _





private theorem full_walk (size v : ι → ℝ) :
    Walk size ∅ Finset.univ v (lineOrder size v) ∅ ∅ (lineDepartures size v) :=
  walk_of_admissible (trace_ok size _ _ _ _ (by simp) (by simp))

private theorem reverse_unique (size : ι → ℝ) (hs : ∀ i, 0 < size i) (v : ι → ℝ)
    (hr : Regular size ∅ (lineReverse size v)) :
    lineOrder size (lineReverse size v) = (lineOrder size v).reverse ∧
    lineReverse size (lineReverse size v) = v := by
  have wf := full_walk size v
  let t := (-∑ i, |v i| : ℝ)
  have b : Bounds size ∅ Finset.univ v t := by
    refine ⟨fun i _ => ?_,by simp [futureR],by simp⟩
    have hb := Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [t]; linarith [neg_abs_le (v i)]
  have rev : Walk size ∅ Finset.univ (lineReverse size v) (lineOrder size v).reverse ∅ ∅ (-v) := by
    have ed (w : ι → ℝ) : dual size ∅ w = -w := by funext i; simp [dual]
    simpa only [futureR,Finset.empty_union,Finset.compl_univ,Finset.union_empty,Finset.compl_empty,ed,lineReverse] using wf.reverse hs (by simp) b
  have hl : (lineOrder size v).reverse.length = 2*Fintype.card ι := by simpa using rev.steps (by simp)
  have eq := rev.trace_eq hr
  rw [hl] at eq
  change lineOrder size (lineReverse size v) = _ at eq
  refine ⟨eq,?_⟩
  change -(runPath size (lineOrder size (lineReverse size v)) ∅ (lineReverse size v)) = _
  rw [eq,rev.path_result.2,neg_neg]
private theorem choose_fiber (s : Finset ι) (j : Option ι) :
    MeasurableSet {v : ι → ℝ | chooseEvent s v = j} := by
  let B := ι → ι → Bool
  let cmp (v : ι → ℝ) : B := fun a b => decide (v a ≤ v b)
  have hm : Measurable cmp := by
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [cmp,e] using (measurable_const (a := true)).ite
      (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b)) (measurable_const (a := false))
  let pred (c : B) := s.toList.find? (fun j => decide (∀ i ∈ s, c j i = true)) = j
  have hu := measurableSet_setOfPred.mpr ((measurable_of_finite pred).comp hm)
  simpa [pred,cmp,chooseEvent,Function.comp_def] using hu

private theorem trace_fiber (size : ι → ℝ) (n : ℕ) (s p : Finset ι) (js : List ι) :
    MeasurableSet {v : ι → ℝ | trace size n s p v = js} := by
  induction n generalizing s p js with
  | zero => exact MeasurableSet.const ([] = js)
  | succ n ih =>
    cases js with
    | nil =>
      convert choose_fiber (s∪p) none using 1
      ext v; simp only [Set.mem_setOf_eq,trace]; cases chooseEvent (s∪p) v <;> simp
    | cons j js =>
      have hm := (choose_fiber (s∪p) (some j)).inter ((transition_m size s j)
        (ih (toggle s j) (p.erase j) js))
      convert hm using 1
      ext v; simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,trace]
      cases e : chooseEvent (s∪p) v with
      | none => simp
      | some i => by_cases h : i = j <;> simp [h]

private def cell (size : ι → ℝ) (js : List ι) : Set (ι → ℝ) := {v | lineOrder size v = js}
private noncomputable def branch (size : ι → ℝ) (js : List ι) (v : ι → ℝ) := -runPath size js ∅ v

private theorem cell_m (size : ι → ℝ) (js : List ι) : MeasurableSet (cell size js) := trace_fiber .. 
private theorem branch_m (size : ι → ℝ) (js : List ι) : Measurable (branch size js) := (runPath_m ..).neg

private theorem cell_disjoint (size : ι → ℝ) {l l' : List ι} (hn : l ≠ l') :
    Disjoint (cell size l) (cell size l') := Set.disjoint_left.mpr (fun _ h1 h2 => hn (h1.symm.trans h2))

private theorem reverse_m (size : ι → ℝ) : Measurable (lineReverse size) := by
  intro B hB
  have eq : lineReverse size ⁻¹' B = ⋃ js : List ι, cell size js ∩ branch size js ⁻¹' B := by
    ext v
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
    constructor
    · intro hv; exact ⟨lineOrder size v,rfl,hv⟩
    · rintro ⟨l,he,hv⟩; obtain rfl : lineOrder size v = l := he; exact hv
  rw [eq]
  exact MeasurableSet.iUnion fun js => (cell_m ..).inter (branch_m _ _ hB)

private theorem branch_mp (size : ι → ℝ) {js : List ι} (hc : (cell size js).Nonempty) :
    MeasurePreserving (branch size js) volume volume := by
  obtain ⟨v,eq⟩ := hc
  have he : lineOrder size v = js := eq
  exact (Measure.measurePreserving_neg volume).comp (path_preserves size js (he ▸ (full_walk size v).path_result.1))

private theorem output_regular (size : ι → ℝ) : ∀ᵐ v, Regular size ∅ (lineReverse size v) := by
  have all (js : List ι) : ∀ᵐ v, v ∈ cell size js → Regular size ∅ (branch size js v) := by
    by_cases hc : (cell size js).Nonempty
    · have mp := branch_mp size hc
      have ha := regular_ae size (∅ : Finset ι)
      rw [← mp.map_eq] at ha
      filter_upwards [ae_of_ae_map mp.measurable.aemeasurable ha] with v hv
      exact fun _ => hv
    · exact Filter.Eventually.of_forall (fun v hv => False.elim (hc ⟨v,hv⟩))
  filter_upwards [ae_all_iff.mpr all] with v hv
  exact hv (lineOrder size v) rfl

private theorem line_preserves (size : ι → ℝ) (hs : ∀ i, 0 < size i) :
    MeasurePreserving (lineReverse size) volume volume := by
  let μ : Measure (ι → ℝ) := volume
  let f := lineReverse size
  have hm := reverse_m size
  have hrev : ∀ᵐ v ∂μ, lineOrder size (f v) = (lineOrder size v).reverse ∧ f (f v) = v :=
    (output_regular size).mono fun _ hv => reverse_unique size hs _ hv
  have dom : μ.map f ≤ μ := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.map_apply hm hB]
    let X (l : List ι) := cell size l ∩ f ⁻¹' B
    let Y (l : List ι) := cell size l.reverse ∩ B
    have hcover : (⋃ l, X l) = f ⁻¹' B := by
      ext v; simp only [X,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · rintro ⟨_,_,h⟩; exact h
      · intro h; exact ⟨lineOrder size v,rfl,h⟩
    have hpart (l : List ι) : μ (X l) ≤ μ (Y l) := by
      by_cases hc : (cell size l).Nonempty
      · have mp := branch_mp size hc
        rw [← mp.measure_preimage ((cell_m ..).inter hB).nullMeasurableSet]
        apply measure_mono_ae
        filter_upwards [hrev] with v hv hmem
        obtain ⟨hl,hBv⟩ := hmem
        obtain rfl : lineOrder size v = l := hl
        exact ⟨hv.1,hBv⟩
      · simp [X,Set.not_nonempty_iff_eq_empty.mp hc]
    have hd : Pairwise (Function.onFun Disjoint Y) := by
      intro l l' hn
      exact (cell_disjoint size (fun he => hn (List.reverse_inj.mp he))).mono
        Set.inter_subset_left Set.inter_subset_left
    calc
      _ = μ (⋃ l, X l) := congrArg μ hcover.symm
      _ ≤ ∑' l, μ (X l) := measure_iUnion_le _
      _ ≤ ∑' l, μ (Y l) := ENNReal.tsum_le_tsum hpart
      _ = μ (⋃ l, Y l) := (measure_iUnion hd (fun l => (cell_m ..).inter hB)).symm
      _ ≤ μ B := measure_mono (Set.iUnion_subset (fun _ => Set.inter_subset_right))
  refine ⟨hm,dom.antisymm ?_⟩
  have double : (μ.map f).map f = μ := by
    rw [Measure.map_map hm hm,show Measure.map (f ∘ f) μ = Measure.map id μ from
      Measure.map_congr (hrev.mono fun _ hv => hv.2),Measure.map_id]
  have step := Measure.map_mono dom hm
  rwa [double] at step
end CatalanHashing.Dynamic.ProcessorSharingLine

open MeasureTheory CatalanHashing.Dynamic.ProcessorSharingLine

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (size : ι → ℝ) (hsize : ∀ i, 0 < size i) :
    MeasurePreserving (lineReverse size) volume volume :=
  CatalanHashing.Dynamic.ProcessorSharingLine.line_preserves size hsize
