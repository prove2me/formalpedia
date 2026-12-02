-- Prove2me | solution 1 for SparseSDP.TwoSided.alg7_round_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:07:35.538891+00:00
-- url     : https://prove2.me/submissions/4b35a800-5ed7-413b-bda1-19a1b0bc6340

import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
import Definitions.hex_88.hex_74.Def_SparseSDP_TwoSided_RowAccess
import Definitions.hex_c4.hex_27.Def_SparseSDP_TwoSided_alg7
import Definitions.hex_42.hex_5d.Def_SparseSDP_TwoSided_lanczosProg
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
import Theorems.hex_37.hex_a7.Thm_SparseSDP_TwoSided_lanczosProg_implementation
import Theorems.hex_a1.hex_67.Thm_SparseSDP_TwoSided_drawSphere_correct
open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl
end SparseSDP.TwoSided


open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma measurable_sphereNormalize (d : ℕ) : Measurable (@sphereNormalize d) := by
  unfold sphereNormalize l2
  fun_prop

instance sphereLaw_isProbability (d : ℕ) : IsProbabilityMeasure (sphereLaw d) := by
  unfold sphereLaw
  exact Measure.isProbabilityMeasure_map (measurable_sphereNormalize d).aemeasurable

lemma l2_eq_zero_iff {d : ℕ} (v : Vec d) : l2 v=0 ↔ v=0 := by
  unfold l2
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  constructor
  · intro h
    ext j
    have hj := Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ j)
    rw [h] at hj
    have hz : ‖v j‖=0 := by nlinarith [norm_nonneg (v j)]
    simpa only [norm_eq_zero,Pi.zero_apply] using hz
  · intro h
    simp [h]

lemma l2_smul {d : ℕ} (a : ℝ) (v : Vec d) : l2 (a • v)=|a| *l2 v := by
  unfold l2
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  simp

lemma l2_sphereNormalize {d : ℕ} (v : Vec d) (hv : v≠0) : l2 (sphereNormalize v)=1 := by
  have hn : 0<l2 v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (mt (l2_eq_zero_iff v).mp hv))
  rw [sphereNormalize,l2_smul,abs_of_pos (one_div_pos.mpr hn),one_div_mul_cancel (ne_of_gt hn)]
instance tapeLaw_isProbability : IsProbabilityMeasure tapeLaw := by
  unfold tapeLaw
  infer_instance

lemma measurable_l2 (d : ℕ) : Measurable (@l2 ℝ _ (Fin d) _) := by
  unfold l2
  fun_prop

lemma sphereLaw_unit (d : ℕ) [NeZero d] : sphereLaw d {v | l2 v≠1}=0 := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hzero : (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) {(0 : Vec d)}=0 := by
    simp [Measure.pi_singleton,NeZero.ne d]
  have hs : MeasurableSet {v : Vec d | l2 v≠1} :=
    (measurableSet_eq_fun (measurable_l2 d) measurable_const).compl
  rw [sphereLaw,Measure.map_apply (measurable_sphereNormalize d) hs]
  apply measure_mono_null _ hzero
  intro v hv
  change v=0
  by_contra hn
  exact hv (l2_sphereNormalize v hn)

def gaussianBlock (d cur : ℕ) (tape : Tape) : Vec d := fun i => (tape (cur+i.val)).1

lemma measurable_gaussianBlock (d cur : ℕ) : Measurable (gaussianBlock d cur) := by
  unfold gaussianBlock
  fun_prop

lemma gaussianBlock_map (d cur : ℕ) :
    tapeLaw.map (gaussianBlock d cur) = Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  have hi : Function.Injective (fun i : Fin d => cur+i.val) := by
    intro i j hij
    apply Fin.ext
    change cur+i.val=cur+j.val at hij
    omega
  have hh := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => (gaussianReal 0 1).prod (volume : Measure unitInterval)) hi
  unfold gaussianBlock tapeLaw
  change (Measure.infinitePi (fun _ : ℕ => (gaussianReal 0 1).prod (volume : Measure unitInterval))).map
    ((fun b : Fin d → ℝ × unitInterval => fun i => (b i).1) ∘
      (fun tape : Tape => fun i : Fin d => tape (cur+i.val))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),hh,
    Measure.infinitePi_map_pi
      (fun _ : Fin d => (gaussianReal 0 1).prod (volume : Measure unitInterval))
      (fun _ => measurable_fst)]
  simp [Measure.infinitePi_eq_pi]

lemma normalized_gaussianBlock_map (d cur : ℕ) :
    tapeLaw.map (fun tape => sphereNormalize (gaussianBlock d cur tape)) = sphereLaw d := by
  change tapeLaw.map (sphereNormalize ∘ gaussianBlock d cur) = _
  rw [← Measure.map_map (measurable_sphereNormalize d) (measurable_gaussianBlock d cur),gaussianBlock_map]
  rfl

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma exec_drawGauss (tape : Tape) (cur cnt : ℕ) :
    drawGauss.exec tape cur cnt = (((tape cur).1,cur+1),cnt+1) := rfl

noncomputable def gaussStep {d : ℕ} (i : Fin d) (g : Vec d) : Prog (ForInStep (Vec d)) := do
  tick 1
  let x ← drawGauss
  let g ← op 1 (Function.update g i x)
  pure (.yield g)

lemma exec_gaussStep {d : ℕ} (i : Fin d) (g : Vec d) (tape : Tape) (cur cnt : ℕ) :
    (gaussStep i g).exec tape cur cnt =
      ((.yield (Function.update g i (tape cur).1),cur+1),cnt+3) := by
  unfold gaussStep
  rw [exec_bind,exec_tick]
  dsimp only
  rw [exec_bind,exec_drawGauss]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_pure]

noncomputable def collectGauss {d : ℕ} : List (Fin d) → Vec d → Tape → ℕ → Vec d
  | [],g,_,_ => g
  | i::xs,g,tape,cur => collectGauss xs (Function.update g i (tape cur).1) tape (cur+1)

lemma exec_collectGauss {d : ℕ} (xs : List (Fin d)) (g : Vec d) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs g gaussStep).exec tape cur cnt =
      ((collectGauss xs g tape cur,cur+xs.length),cnt+3*xs.length) := by
  induction xs generalizing g cur cnt with
  | nil => simp [List.forIn_nil,exec_pure,collectGauss]
  | cons i xs ih =>
    rw [List.forIn_cons,exec_bind,exec_gaussStep]
    dsimp only
    rw [ih]
    simp [collectGauss,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma collectGauss_slice {d : ℕ} (n : ℕ) (a : ℕ) (h : a+n ≤ d)
    (g : Vec d) (tape : Tape) (base : ℕ) :
    collectGauss (List.ofFn (fun i : Fin n => (⟨a+i.val,by omega⟩ : Fin d))) g tape (base+a) =
      fun i => if a ≤ i.val ∧ i.val < a+n then (tape (base+i.val)).1 else g i := by
  induction n generalizing a g with
  | zero =>
    ext i
    simp [collectGauss,show ¬(a ≤ i.val ∧ i.val < a+0) by omega]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,collectGauss]
    have he : (fun i : Fin n => (⟨a+i.succ.val,by omega⟩ : Fin d)) =
        (fun i : Fin n => (⟨(a+1)+i.val,by omega⟩ : Fin d)) := by
      funext i
      apply Fin.ext
      simp
      omega
    rw [he]
    rw [show base+a+1=base+(a+1) by omega,ih (a+1) (by omega)]
    ext i
    by_cases hi : i.val=a
    · have hii : i=(⟨a,by omega⟩ : Fin d) := Fin.ext hi
      rw [hii]
      simp [show ¬(a+1 ≤ a ∧ a < a+1+n) by omega,show a ≤ a ∧ a < a+(n+1) by omega]
    · have hii : i≠(⟨a,by omega⟩ : Fin d) := by intro he; exact hi (congrArg Fin.val he)
      have heq : (a+1 ≤ i.val ∧ i.val < a+1+n) ↔ (a ≤ i.val ∧ i.val < a+(n+1)) := by omega
      rw [Function.update_of_ne hii]
      exact if_congr heq rfl rfl

lemma collectGauss_finRange (d : ℕ) (g : Vec d) (tape : Tape) (cur : ℕ) :
    collectGauss (List.finRange d) g tape cur=gaussianBlock d cur tape := by
  have hh := collectGauss_slice d 0 (by omega) g tape cur
  have hf : (fun i : Fin d => (⟨0+i.val,by omega⟩ : Fin d))=id := by
    funext i
    apply Fin.ext
    simp
  rw [hf,List.ofFn_id] at hh
  ext i
  have hi := congrFun hh i
  simpa [gaussianBlock,i.isLt] using hi

lemma exec_drawSphere (d : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (drawSphere d).exec tape cur cnt =
      ((sphereNormalize (gaussianBlock d cur tape),cur+d),cnt+5*d+2) := by
  unfold drawSphere
  rw [exec_bind]
  have hh := exec_collectGauss (List.finRange d) (0 : Vec d) tape cur cnt
  unfold gaussStep at hh
  rw [hh]
  simp only [List.length_finRange,collectGauss_finRange]
  simp only [nrm,scale,exec_bind,exec_op,exec_pure]
  change ((sphereNormalize (gaussianBlock d cur tape),cur+d),cnt+3*d+(d+1)+1+d)=_
  congr 1
  omega

lemma runVal_drawSphere (d : ℕ) (tape : Tape) :
    runVal (drawSphere d) tape=sphereNormalize (gaussianBlock d 0 tape) := by
  rw [runVal,exec_drawSphere]

lemma drawSphere_law (d : ℕ) : tapeLaw.map (runVal (drawSphere d))=sphereLaw d := by
  have he : runVal (drawSphere d)=(fun tape => sphereNormalize (gaussianBlock d 0 tape)) := by
    funext tape
    exact runVal_drawSphere d tape
  rw [he]
  exact normalized_gaussianBlock_map d 0

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
noncomputable def catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) : Prog (ForInStep (ℝ × Fin k)) := do
  tick 1
  let cum ← op 1 (st.1+w i)
  tick 1
  if rr < cum then pure (.done (cum,i)) else pure (.yield (cum,st.2))

noncomputable def catScan {k : ℕ} (w : Vec k) (rr : ℝ) :
    List (Fin k) → ℝ × Fin k → (ℝ × Fin k) × ℕ
  | [],st => (st,0)
  | i::xs,st =>
    if rr < st.1+w i then ((st.1+w i,i),1)
    else let out := catScan w rr xs (st.1+w i,st.2); (out.1,out.2+1)

lemma exec_catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (catStep w rr i st).exec tape cur cnt =
      ((if rr < st.1+w i then .done (st.1+w i,i) else .yield (st.1+w i,st.2),cur),cnt+3) := by
  unfold catStep
  simp only [exec_bind,exec_tick,exec_op]
  by_cases h : rr < st.1+w i <;> simp [h,exec_pure,Nat.add_assoc]

lemma exec_catScan {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs st (catStep w rr)).exec tape cur cnt =
      (((catScan w rr xs st).1,cur),cnt+3*(catScan w rr xs st).2) := by
  induction xs generalizing st cnt with
  | nil => simp [List.forIn_nil,exec_pure,catScan]
  | cons i xs ih =>
    rw [List.forIn_cons,exec_bind,exec_catStep]
    by_cases h : rr < st.1+w i
    · simp [h,exec_pure,catScan]
    · simp only [h,ite_false]
      rw [ih]
      simp [catScan,h,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma catScan_steps_le {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k)) (st : ℝ × Fin k) :
    (catScan w rr xs st).2 ≤ xs.length := by
  induction xs generalizing st with
  | nil => simp [catScan]
  | cons i xs ih =>
    simp only [catScan,List.length_cons]
    split
    · omega
    · exact Nat.add_le_add_right (ih _) 1

lemma exec_sampleCat {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    (sampleCat w).exec tape cur cnt =
      ((((catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).1.2,cur+1),
        cnt+k+2+3*(catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).2)) := by
  unfold sampleCat
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  change (do let rr ← op 1 ((tape cur).2.val * ∑ i,w i); _).exec tape (cur+1) (cnt+k+1) = _
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  have hh := exec_catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0) tape (cur+1) (cnt+k+1+1)
  unfold catStep at hh
  rw [hh]
  rw [exec_pure]

lemma catScan_mem {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (hlo : st.1 ≤ rr) (hr : rr < st.1+(xs.map w).sum) :
    (catScan w rr xs st).1.2 ∈ xs := by
  induction xs generalizing st with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at hr
    exact False.elim ((not_lt_of_ge hlo) hr)
  | cons i xs ih =>
    by_cases h : rr < st.1+w i
    · simp [catScan,h]
    · simp only [catScan,h,ite_false]
      apply List.mem_cons_of_mem
      apply ih _ (le_of_not_gt h)
      simpa only [List.map_cons,List.sum_cons,add_assoc] using hr

noncomputable def beforeWeight {k : ℕ} (w : Vec k) (xs : List (Fin k)) (j : Fin k) : ℝ :=
  ((xs.takeWhile (fun i => i≠j)).map w).sum

lemma beforeWeight_nonneg {k : ℕ} (w : Vec k) (hw : ∀ i, 0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) : 0 ≤ beforeWeight w xs j := by
  unfold beforeWeight
  exact List.sum_nonneg (by intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact hw i)

lemma catScan_hit_iff {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i) (rr : ℝ)
    (xs : List (Fin k)) (hn : xs.Nodup) (st : ℝ × Fin k)
    (hlo : st.1 ≤ rr) (hhi : rr < st.1+(xs.map w).sum) (j : Fin k) (hj : j∈xs) :
    (catScan w rr xs st).1.2=j ↔
      st.1+beforeWeight w xs j ≤ rr ∧ rr < st.1+beforeWeight w xs j+w j := by
  induction xs generalizing st with
  | nil => simp at hj
  | cons i xs ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hnod := (List.nodup_cons.mp hn).2
    by_cases hij : i=j
    · subst j
      have hb : beforeWeight w (i::xs) i=0 := by simp [beforeWeight]
      rw [hb]
      simp only [add_zero]
      by_cases h : rr < st.1+w i
      · simp [catScan,h,hlo]
      · have hm := catScan_mem w rr xs (st.1+w i,st.2) (le_of_not_gt h) (by
          simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi)
        have hne : (catScan w rr xs (st.1+w i,st.2)).1.2≠i := by
          intro he
          exact hnot (he ▸ hm)
        simp [catScan,h,hne]
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by
        simp [beforeWeight,hij]
      rw [hb]
      by_cases h : rr < st.1+w i
      · have hge : st.1+w i ≤ st.1+(w i+beforeWeight w xs j) := by
          linarith [beforeWeight_nonneg w hw xs j]
        have hfalse : ¬ st.1+(w i+beforeWeight w xs j) ≤ rr := by linarith
        simp [catScan,h,hij,hfalse]
      · simp only [catScan,h,ite_false]
        have hh := ih hnod (st.1+w i,st.2) (le_of_not_gt h)
          (by simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi) hmem
        simpa only [add_assoc] using hh

lemma beforeWeight_add_le {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) (hj : j∈xs) :
    beforeWeight w xs j+w j ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    by_cases hij : i=j
    · subst j
      simp only [beforeWeight,List.takeWhile_cons,List.map_cons,List.sum_cons]
      simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,List.map_nil,List.sum_nil,zero_add]
      have hs : 0 ≤ (xs.map w).sum := List.sum_nonneg (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact hw i)
      linarith
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by simp [beforeWeight,hij]
      rw [hb,List.map_cons,List.sum_cons]
      linarith [ih hmem]

lemma measurable_catScan {k : ℕ} (w : Vec k) (xs : List (Fin k)) (st : ℝ × Fin k) :
    Measurable (fun rr => (catScan w rr xs st).1.2) := by
  induction xs generalizing st with
  | nil => simpa [catScan] using (measurable_const : Measurable (fun _ : ℝ => st.2))
  | cons i xs ih =>
    have he : (fun rr => (catScan w rr (i::xs) st).1.2) =
        (fun rr => if rr < st.1+w i then i else (catScan w rr xs (st.1+w i,st.2)).1.2) := by
      funext rr
      by_cases h : rr < st.1+w i <;> simp [catScan,h]
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const (ih _)

noncomputable def catChoice {k : ℕ} [NeZero k] (w : Vec k) (v : unitInterval) : Fin k :=
  (catScan w (v.val * ∑ i,w i) (List.finRange k) (0,0)).1.2

lemma measurable_catChoice {k : ℕ} [NeZero k] (w : Vec k) : Measurable (catChoice w) := by
  exact (measurable_catScan w (List.finRange k) (0,0)).comp (by fun_prop)

lemma catChoice_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) :
    (volume : Measure unitInterval) {v | catChoice w v=j}=ENNReal.ofReal (w j / ∑ i,w i) := by
  let W := ∑ i,w i
  let a := beforeWeight w (List.finRange k) j
  have ha : 0 ≤ a := beforeWeight_nonneg w hw _ j
  have hab : a+w j ≤ W := by
    simpa only [← List.ofFn_eq_map,List.sum_ofFn] using
      beforeWeight_add_le w hw (List.finRange k) j (List.mem_finRange j)
  have haW : a ≤ W := by linarith [hw j]
  let lo : unitInterval := ⟨a/W,⟨div_nonneg ha hW.le,(div_le_one hW).mpr haW⟩⟩
  let hi : unitInterval := ⟨(a+w j)/W,⟨div_nonneg (by linarith [hw j]) hW.le,(div_le_one hW).mpr hab⟩⟩
  have he : {v : unitInterval | catChoice w v=j} =ᵐ[volume] Set.Ico lo hi := by
    have hnull : ∀ᵐ v : unitInterval ∂volume, v≠1 := Measure.ae_ne volume 1
    filter_upwards [hnull] with v hv
    have hv1 : v.val < 1 := lt_of_le_of_ne v.property.2 (by
      intro he
      apply hv
      apply Subtype.ext
      exact he)
    have hh := catScan_hit_iff w hw (v.val*W) (List.finRange k)
      (List.nodup_finRange k) (0,0) (mul_nonneg v.property.1 hW.le)
      (by simpa only [← List.ofFn_eq_map,List.sum_ofFn,zero_add] using (mul_lt_of_lt_one_left hW hv1))
      j (List.mem_finRange j)
    apply propext
    change (catChoice w v=j) ↔ lo ≤ v ∧ v < hi
    simp only [catChoice,zero_add] at hh
    change _ ↔ a/W ≤ v.val ∧ v.val < (a+w j)/W
    rw [div_le_iff₀ hW,lt_div_iff₀ hW]
    exact hh
  rw [measure_congr he,unitInterval.volume_Ico]
  congr 1
  change (a+w j)/W-a/W=w j/W
  ring

lemma uniformSlot_map (cur : ℕ) :
    tapeLaw.map (fun tape => (tape cur).2)=(volume : Measure unitInterval) := by
  change tapeLaw.map (Prod.snd ∘ (fun tape : Tape => tape cur))=_
  rw [← Measure.map_map measurable_snd (measurable_pi_apply cur)]
  unfold tapeLaw
  rw [Measure.infinitePi_map_eval]
  simp

lemma sampleCat_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) (cur cnt : ℕ) :
    tapeLaw {tape | ((sampleCat w).exec tape cur cnt).1.1=j}=
      ENNReal.ofReal (w j / ∑ i,w i) := by
  simp_rw [exec_sampleCat]
  have hm := Measure.map_apply (μ := tapeLaw) (by fun_prop : Measurable (fun tape : Tape => (tape cur).2))
    ((measurable_catChoice w) (measurableSet_singleton j))
  rw [uniformSlot_map] at hm
  exact hm.symm.trans (catChoice_law w hw hW j)

lemma sampleCat_cursor_cost {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    ((sampleCat w).exec tape cur cnt).1.2=cur+1 ∧
    ((sampleCat w).exec tape cur cnt).2 ≤ cnt+4*k+2 := by
  rw [exec_sampleCat]
  constructor
  · rfl
  · have hh := catScan_steps_le w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)
    simp only [List.length_finRange] at hh
    dsimp only
    omega

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
/-- A program with a fixed value and no random-tape consumption. -/
def ExecDet {α : Type} (p : Prog α) (v : α) : Prop :=
  ∀ tape cur cnt, (p.exec tape cur cnt).1=(v,cur)

lemma ExecDet.pure {α : Type} (v : α) : ExecDet (pure v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.op {α : Type} (k : ℕ) (v : α) : ExecDet (op k v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.tick (k : ℕ) : ExecDet (tick k) () := by
  intro tape cur cnt; rfl
lemma ExecDet.bind {α β : Type} {p : Prog α} {v : α} {q : α → Prog β} {w : β}
    (hp : ExecDet p v) (hq : ExecDet (q v) w) : ExecDet (p >>= q) w := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hp tape cur cnt
  have hr := hq tape cur (p.exec tape cur cnt).2
  simpa only [hh] using hr

lemma ExecDet.forIn {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : σ → α → σ) (hs : ∀ a st, ExecDet (step a st) (.yield (f st a))) (st : σ) :
    ExecDet (forIn xs st step) (xs.foldl f st) := by
  induction xs generalizing st with
  | nil => simpa using ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons,List.foldl_cons]
    apply ExecDet.bind (hs a st)
    exact ih _

lemma foldl_update_apply {α β : Type} [DecidableEq α] (xs : List α) (g f : α → β) (j : α) :
    (xs.foldl (fun v i => Function.update v i (f i)) g) j=if j∈xs then f j else g j := by
  induction xs generalizing g with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : j∈xs
    · simp [h]
    · by_cases hij : j=i
      · subst j; simp
      · simp [h,hij,Function.update_of_ne hij]

lemma foldl_update_finRange {d : ℕ} (g f : Vec d) :
    (List.finRange d).foldl (fun v i => Function.update v i (f i)) g=f := by
  funext j
  rw [foldl_update_apply]
  simp
def foldStop {α σ : Type} (f : α → σ → ForInStep σ) : List α → σ → σ
  | [],st => st
  | a::xs,st => match f a st with | .done st' => st' | .yield st' => foldStop f xs st'

lemma ExecDet.forInStop {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : α → σ → ForInStep σ) (hs : ∀ a st, ExecDet (step a st) (f a st)) (st : σ) :
    ExecDet (ForIn.forIn xs st step) (foldStop f xs st) := by
  induction xs generalizing st with
  | nil => exact ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply ExecDet.bind (hs a st)
    cases he : f a st with
    | done st' => simp only [foldStop,he]; exact ExecDet.pure _
    | yield st' => simp only [foldStop,he]; exact ih _

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
/-- An upper bound on the additional operation count, from every initial state. -/
def ExecCost {α : Type} (p : Prog α) (B : ℝ) : Prop :=
  ∀ tape cur cnt, ((p.exec tape cur cnt).2 : ℝ) ≤ cnt+B

lemma ExecCost.pure {α : Type} (v : α) : ExecCost (pure v) 0 := by
  intro tape cur cnt
  simp [exec_pure]
lemma ExecCost.op {α : Type} (k : ℕ) (v : α) : ExecCost (op k v) k := by
  intro tape cur cnt
  simp [exec_op]
lemma ExecCost.tick (k : ℕ) : ExecCost (tick k) k := by
  intro tape cur cnt
  simp [exec_tick]
lemma ExecCost.mono {α : Type} {p : Prog α} {A B : ℝ} (hp : ExecCost p A) (hab : A ≤ B) : ExecCost p B := by
  intro tape cur cnt
  linarith [hp tape cur cnt]
lemma ExecCost.bind {α β : Type} {p : Prog α} {q : α → Prog β} {A B : ℝ}
    (hp : ExecCost p A) (hq : ∀ v,ExecCost (q v) B) : ExecCost (p >>= q) (A+B) := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hq (p.exec tape cur cnt).1.1 tape (p.exec tape cur cnt).1.2 (p.exec tape cur cnt).2
  have hp' := hp tape cur cnt
  linarith

lemma ExecCost.forIn_const {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (C : ℝ) (hC : 0 ≤ C) (hs : ∀ a st,ExecCost (step a st) C) (st : σ) :
    ExecCost (ForIn.forIn xs st step) ((xs.length : ℝ)*C) := by
  intro tape cur cnt
  induction xs generalizing st cur cnt with
  | nil => simp [List.forIn_nil,exec_pure]
  | cons a xs ih =>
    rw [List.forIn_cons,exec_bind]
    generalize he : (step a st).exec tape cur cnt=out
    obtain ⟨⟨res,cur'⟩,cnt'⟩ := out
    have hh := hs a st tape cur cnt
    rw [he] at hh
    cases res with
    | done st' =>
      simp only [exec_pure,List.length_cons,Nat.cast_add,Nat.cast_one]
      dsimp only at hh
      have hp : 0 ≤ (xs.length : ℝ)*C := by positivity
      linarith
    | yield st' =>
      have hi := ih st' cur' cnt'
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      dsimp only at hh
      linarith
lemma ExecCost.bind_det {α β : Type} {p : Prog α} {q : α → Prog β} {v : α} {A B : ℝ}
    (hp : ExecCost p A) (hdet : ExecDet p v) (hq : ExecCost (q v) B) :
    ExecCost (p >>= q) (A+B) := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hdet tape cur cnt
  have hq' := hq tape cur (p.exec tape cur cnt).2
  simp only [hh]
  have hp' := hp tape cur cnt
  linarith

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma sparse_row_dot {d : ℕ} (row : SparseRow d) (v x : Vec d) (h : IsRow row v) :
    (row.map (fun p => p.2*x p.1)).sum=v ⬝ᵥ x := by
  have he : row.map (fun p => p.2*x p.1)=row.map (fun p => v p.1*x p.1) := by
    apply List.map_congr_left
    intro p hp
    rw [h.2.1 p hp]
  rw [he]
  change (row.map ((fun c => v c*x c) ∘ Prod.fst)).sum=_
  rw [← List.map_map,← List.sum_toFinset _ h.1]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c hc hnot
  have hz : v c=0 := by
    by_contra hn
    exact hnot (List.mem_toFinset.mpr (h.2.2 c hn))
  simp [hz]

lemma rowDot_correct {d : ℕ} (row : SparseRow d) (v x : Vec d) (h : IsRow row v)
    (tape : Tape) (cur cnt : ℕ) :
    (rowDot row x).exec tape cur cnt=((v ⬝ᵥ x,cur),cnt+2*row.length+1) := by
  rw [rowDot,exec_op,sparse_row_dot row v x h]
  congr 1

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def rowAccumStep {d k : ℕ} (acc : RowAccess d k) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (j : Fin k) (x : ℝ) : Prog (ForInStep ℝ) := do
  tick 1
  let row ← acc.read j i
  let y ← rowDot row v
  let z ← op 3 (x+a*rep.cnt j*y)
  pure (.yield z)

lemma rowAccumStep_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (j : Fin k) (x : ℝ) :
    ExecDet (rowAccumStep acc a rep v i j x) (.yield (x+a*rep.cnt j*(M j i ⬝ᵥ v))) := by
  intro tape cur cnt
  unfold rowAccumStep
  rw [exec_bind,exec_tick]
  dsimp only
  rw [exec_bind]
  have h := hspec j i tape cur (cnt+1)
  let out := (acc.read j i).exec tape cur (cnt+1)
  have hout : out.1.2=cur := h.2.2.1
  change ((do let y ← rowDot out.1.1 v; let z ← op 3 (x+a*rep.cnt j*y); pure (ForInStep.yield z)).exec tape out.1.2 out.2).1=_
  rw [hout,exec_bind,rowDot_correct out.1.1 (M j i) v h.1]
  simp only [exec_bind,exec_op,exec_pure]

lemma foldl_add_sum {α : Type} (xs : List α) (f : α → ℝ) (x : ℝ) :
    xs.foldl (fun z j => z+f j) x=x+(xs.map f).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons j xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];ring

lemma rowAccum_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) :
    ExecDet (forIn rep.S (0 : ℝ) (rowAccumStep acc a rep v i))
      ((rep.S.map (fun j => a*rep.cnt j*(M j i ⬝ᵥ v))).sum) := by
  have hh := ExecDet.forIn rep.S (rowAccumStep acc a rep v i)
    (fun x j => x+a*rep.cnt j*(M j i ⬝ᵥ v)) (rowAccumStep_det M acc s c hspec a rep v i) 0
  simpa only [foldl_add_sum,zero_add] using hh

noncomputable def applyHRowStep {d k : ℕ} (acc : RowAccess d k) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (out : Vec d) : Prog (ForInStep (Vec d)) := do
  tick 1
  let x ← forIn rep.S (0 : ℝ) (rowAccumStep acc a rep v i)
  let y ← op 1 (Function.update out i x)
  pure (.yield y)

lemma applyHRowStep_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (out : Vec d) :
    ExecDet (applyHRowStep acc a rep v i out) (.yield (Function.update out i
      ((rep.S.map (fun j => a*rep.cnt j*(M j i ⬝ᵥ v))).sum))) := by
  unfold applyHRowStep
  apply ExecDet.bind (ExecDet.tick 1)
  apply ExecDet.bind (rowAccum_det M acc s c hspec a rep v i)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.pure

lemma applyH_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) (v : Vec d) :
    ExecDet (applyH acc a rep v)
      ((match rep.dense with | some H => H | none => (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum) *ᵥ v) := by
  unfold applyH
  split
  · rename_i H hd
    rw [hd]
    exact ExecDet.op _ _
  · rename_i hd
    rw [hd]
    have hh := ExecDet.forIn (List.finRange d) (applyHRowStep acc a rep v)
      (fun out i => Function.update out i ((rep.S.map (fun j => a*rep.cnt j*(M j i ⬝ᵥ v))).sum))
      (applyHRowStep_det M acc s c hspec a rep v) 0
    rw [foldl_update_finRange] at hh
    unfold applyHRowStep rowAccumStep at hh
    apply ExecDet.bind hh
    have he : (fun i => (rep.S.map (fun j => a*rep.cnt j*(M j i ⬝ᵥ v))).sum)=
        (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum *ᵥ v := by
      induction rep.S with
      | nil => ext i; simp
      | cons j xs ih =>
        simp only [List.map_cons,List.sum_cons,Matrix.add_mulVec,Matrix.smul_mulVec]
        ext i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [← congrFun ih i]
        rfl
    rw [he]
    exact ExecDet.pure _
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma row_filter_value {d : ℕ} (row : SparseRow d) (v : Vec d) (hr : IsRow row v) (j : Fin d) :
    ((row.filter (fun p => p.1=j)).map Prod.snd).sum=v j := by
  have he : ((row.filter (fun p => p.1=j)).map Prod.snd).sum=
      (row.map (fun p => p.2*(Pi.single j 1 : Vec d) p.1)).sum := by
    clear hr
    induction row with
    | nil => simp
    | cons p row ih =>
      by_cases h : p.1=j
      · simp [h,ih]
      · simp [h,Ne.symm h,ih,Pi.single_apply]
  rw [he,sparse_row_dot row v (Pi.single j 1) hr]
  simp [dotProduct,Pi.single_apply]

lemma addRowTo_det {d : ℕ} (H : Mat d) (i : Fin d) (a : ℝ) (row : SparseRow d)
    (v : Vec d) (hr : IsRow row v) :
    ExecDet (addRowTo H i a row) (Function.update H i (H i+a • v)) := by
  unfold addRowTo
  have he : (fun x y => if x=i then H x y+a*((row.filter (fun p => p.1=y)).map Prod.snd).sum else H x y)=
      Function.update H i (H i+a • v) := by
    funext x y
    rw [row_filter_value row v hr y]
    by_cases h : x=i
    · subst x; simp [Function.update]
    · simp [Function.update,h]
  rw [he]
  exact ExecDet.op _ _

lemma foldl_increment_apply {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (xs : List α) (g f : α → β) (j : α) :
    (xs.foldl (fun v i => Function.update v i (v i+f i)) g) j=g j+xs.count j • f j := by
  induction xs generalizing g with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    by_cases hij : i=j
    · subst i
      simp [List.count_cons,add_nsmul,add_assoc,add_left_comm,add_comm]
    · simp [List.count_cons,hij,Ne.symm hij,Function.update_of_ne (Ne.symm hij)]

lemma foldl_increment_finRange {d : ℕ} (g f : Fin d → Vec d) :
    (List.finRange d).foldl (fun v i => Function.update v i (v i+f i)) g=g+f := by
  funext j
  rw [foldl_increment_apply,List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange j)]
  simp

noncomputable def addGainStep {d k : ℕ} (acc : RowAccess d k) (a : ℝ) (j : Fin k)
    (i : Fin d) (H : Mat d) : Prog (ForInStep (Mat d)) := do
  tick 1
  let row ← acc.read j i
  let H' ← addRowTo H i a row
  pure (.yield H')

lemma addGainStep_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (j : Fin k) (i : Fin d) (H : Mat d) :
    ExecDet (addGainStep acc a j i H) (.yield (Function.update H i (H i+a • M j i))) := by
  intro tape cur cnt
  unfold addGainStep
  rw [exec_bind,exec_tick]
  dsimp only
  rw [exec_bind]
  have h := hspec j i tape cur (cnt+1)
  let out := (acc.read j i).exec tape cur (cnt+1)
  have hout : out.1.2=cur := h.2.2.1
  change ((do let H' ← addRowTo H i a out.1.1; pure (ForInStep.yield H')).exec tape out.1.2 out.2).1=_
  rw [hout,exec_bind]
  have hh := addRowTo_det H i a out.1.1 (M j i) h.1 tape cur out.2
  simpa only [hh,exec_pure] using rfl

lemma addGain_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (j : Fin k) (H : Mat d) :
    ExecDet (addGain acc a j H) (H+a • M j) := by
  have hh := ExecDet.forIn (List.finRange d) (addGainStep acc a j)
    (fun H i => Function.update H i (H i+a • M j i)) (addGainStep_det M acc s c hspec a j) H
  have hf := foldl_increment_finRange H (fun i => a • M j i)
  change (List.finRange d).foldl (fun H i => Function.update H i (H i+a • M j i)) H=H+a • M j at hf
  have hh' : ExecDet (forIn (List.finRange d) H (addGainStep acc a j)) (H+a • M j) := by
    convert hh using 1
    exact hf.symm
  unfold addGainStep at hh
  unfold addGain
  apply ExecDet.bind hh'
  exact ExecDet.pure _
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma foldl_add_sum_general {α β : Type} [AddMonoid β] (xs : List α) (f : α → β) (x : β) :
    xs.foldl (fun z j => z+f j) x=x+(xs.map f).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons j xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]

noncomputable def densifyStep {d k : ℕ} (acc : RowAccess d k) (a : ℝ) (rep : HRep d k)
    (j : Fin k) (H : Mat d) : Prog (ForInStep (Mat d)) := do
  tick 1
  let w ← op 1 (a*rep.cnt j)
  let H' ← addGain acc w j H
  pure (.yield H')

lemma densifyStep_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) (j : Fin k) (H : Mat d) :
    ExecDet (densifyStep acc a rep j H) (.yield (H+(a*rep.cnt j) • M j)) := by
  unfold densifyStep
  apply ExecDet.bind (ExecDet.tick 1)
  apply ExecDet.bind (ExecDet.op 1 _)
  apply ExecDet.bind (addGain_det M acc s c hspec _ j H)
  exact ExecDet.pure _

lemma densify_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) :
    ExecDet (densify acc a rep) ((rep.S.map (fun j => (a*rep.cnt j) • M j)).sum) := by
  have hh := ExecDet.forIn rep.S (densifyStep acc a rep)
    (fun H j => H+(a*rep.cnt j) • M j) (densifyStep_det M acc s c hspec a rep) 0
  rw [foldl_add_sum_general,zero_add] at hh
  unfold densifyStep at hh
  unfold densify
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind hh
  exact ExecDet.pure _

lemma pushGain_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) (J : Fin k) :
    ExecDet (pushGain acc a rep J)
      ⟨Function.update rep.cnt J (rep.cnt J+1),if rep.cnt J=0 then J::rep.S else rep.S,
        rep.dense.map (fun H => H+a • M J)⟩ := by
  unfold pushGain
  apply ExecDet.bind (ExecDet.tick 3)
  cases hd : rep.dense with
  | none => exact ExecDet.pure _
  | some H =>
    apply ExecDet.bind (addGain_det M acc s c hspec a J H)
    exact ExecDet.pure _
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
structure RepOK {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k)) (rep : HRep d k) : Prop where
  nodup : rep.S.Nodup
  count : ∀ j, rep.cnt j=hist.count j
  support : ∀ j, j∈rep.S ↔ j∈hist
  dense : ∀ H, rep.dense=some H → H=(hist.map (fun j => a • M j)).sum

lemma count_weighted_matrix_sum {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k)) :
    (∑ j, (a*(hist.count j : ℝ)) • M j)=(hist.map (fun j => a • M j)).sum := by
  induction hist with
  | nil => simp
  | cons J hist ih =>
    have he : (fun j => (a*((J::hist).count j : ℝ)) • M j)=
        fun j => (a*(hist.count j : ℝ)) • M j+if j=J then a • M j else 0 := by
      funext j
      by_cases h : j=J
      · subst j
        simp only [List.count_cons_self,Nat.cast_add,Nat.cast_one]
        simp [add_smul,mul_add]
      · simp [List.count_cons,h,Ne.symm h]
    rw [he,Finset.sum_add_distrib,ih]
    simp [add_comm]

lemma repOK_sparse_sum {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (h : RepOK M a hist rep) :
    (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum=(hist.map (fun j => a • M j)).sum := by
  rw [← List.sum_toFinset _ h.nodup]
  rw [← count_weighted_matrix_sum M a hist]
  simp_rw [h.count]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj hnot
  have hn : j∉hist := by
    intro hjh
    exact hnot (List.mem_toFinset.mpr ((h.support j).mpr hjh))
  simp [List.count_eq_zero.mpr hn]

lemma repOK_support_length {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (h : RepOK M a hist rep) : rep.S.length ≤ min hist.length k := by
  rw [le_min_iff]
  have hcard : rep.S.toFinset.card=rep.S.length := List.toFinset_card_of_nodup h.nodup
  constructor
  · rw [← hcard]
    apply le_trans (Finset.card_le_card (show rep.S.toFinset ⊆ hist.toFinset from ?_))
      (List.toFinset_card_le _)
    intro j hj
    exact List.mem_toFinset.mpr ((h.support j).mp (List.mem_toFinset.mp hj))
  · rw [← hcard]
    simpa using Finset.card_le_univ rep.S.toFinset

lemma repOK_applyH {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (h : RepOK M a hist rep) (v : Vec d) :
    ExecDet (applyH acc a rep v) ((hist.map (fun j => a • M j)).sum *ᵥ v) := by
  have hh := applyH_det M acc s c hspec a rep v
  have he : (match rep.dense with | some H => H | none => (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum)=
      (hist.map (fun j => a • M j)).sum := by
    cases hd : rep.dense with
    | none => exact repOK_sparse_sum M a hist rep h
    | some H => exact h.dense H hd
  convert hh using 1
  exact congrArg (fun A => A *ᵥ v) he.symm
noncomputable def pushRepModel {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (rep : HRep d k) (J : Fin k) : HRep d k :=
  ⟨Function.update rep.cnt J (rep.cnt J+1),if rep.cnt J=0 then J::rep.S else rep.S,
    rep.dense.map (fun H => H+a • M J)⟩

lemma repOK_initial {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) :
    RepOK M a [] (⟨0,[],none⟩ : HRep d k) := by
  constructor <;> simp

lemma repOK_push {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (h : RepOK M a hist rep) (J : Fin k) :
    RepOK M a (hist++[J]) (pushRepModel M a rep J) := by
  have hzero : rep.cnt J=0 ↔ J∉hist := by rw [h.count];exact List.count_eq_zero
  constructor
  · change (if rep.cnt J=0 then J::rep.S else rep.S).Nodup
    by_cases hz : rep.cnt J=0
    · rw [if_pos hz,List.nodup_cons]
      exact ⟨fun hmem => hzero.mp hz ((h.support J).mp hmem),h.nodup⟩
    · rw [if_neg hz];exact h.nodup
  · intro j
    change Function.update rep.cnt J (rep.cnt J+1) j=(hist++[J]).count j
    by_cases hj : j=J
    · subst j
      simp [h.count,List.count_append]
    · simp [Function.update_of_ne hj,hj,Ne.symm hj,h.count,List.count_append]
  · intro j
    change j∈(if rep.cnt J=0 then J::rep.S else rep.S) ↔ j∈hist++[J]
    by_cases hz : rep.cnt J=0
    · simp only [hz,ite_true,List.mem_cons,List.mem_append,List.mem_singleton,h.support]
      tauto
    · have hm : J∈hist := by simpa only [hzero,not_not] using hz
      simp only [hz,ite_false,List.mem_append,List.mem_singleton,h.support]
      constructor
      · exact Or.inl
      · intro hh
        rcases hh with hh|rfl
        · exact hh
        · exact hm
  · intro H hH
    change rep.dense.map (fun H => H+a • M J)=some H at hH
    cases hd : rep.dense with
    | none => simp [hd] at hH
    | some Hd =>
      simp only [hd,Option.map_some,Option.some.injEq] at hH
      rw [← hH,h.dense Hd hd]
      simp

lemma pushGain_repModel {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) (J : Fin k) :
    ExecDet (pushGain acc a rep J) (pushRepModel M a rep J) := by
  exact pushGain_det M acc s c hspec a rep J

noncomputable def prepRepModel {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ)
    (rep : HRep d k) : HRep d k :=
  if rep.dense.isNone ∧ d ≤ s*min idx k then
    {rep with dense := some (rep.S.map (fun j => (a*rep.cnt j) • M j)).sum}
  else rep

noncomputable def prepRepProg {d k : ℕ} (acc : RowAccess d k) (a : ℝ) (s idx : ℕ)
    (rep : HRep d k) : Prog (HRep d k) := do
  if rep.dense.isNone ∧ d ≤ s*min idx k then
    let H ← densify acc a rep
    pure {rep with dense := some H}
  else pure rep

lemma prepRepProg_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (idx : ℕ) (rep : HRep d k) :
    ExecDet (prepRepProg acc a s idx rep) (prepRepModel M a s idx rep) := by
  unfold prepRepProg prepRepModel
  split
  · apply ExecDet.bind (densify_det M acc s c hspec a rep)
    exact ExecDet.pure _
  · exact ExecDet.pure _

lemma repOK_prep {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (h : RepOK M a hist rep) (s idx : ℕ) :
    RepOK M a hist (prepRepModel M a s idx rep) := by
  unfold prepRepModel
  split
  · constructor
    · exact h.nodup
    · exact h.count
    · exact h.support
    · intro H hH
      simp only [Option.some.injEq] at hH
      rw [← hH]
      exact repOK_sparse_sum M a hist rep h
  · exact h

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
/-- Dense storage before round `idx+1` occurs exactly after an earlier crossover. -/
def RepMode {d k : ℕ} (s idx : ℕ) (rep : HRep d k) : Prop :=
  rep.dense.isSome ↔ 0 < idx ∧ d ≤ s*min (idx-1) k

lemma pushRepModel_isSome {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (rep : HRep d k) (J : Fin k) :
    (pushRepModel M a rep J).dense.isSome=rep.dense.isSome := by
  cases hd : rep.dense <;> simp [pushRepModel,hd]

lemma prepRepModel_isSome {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ) (rep : HRep d k) :
    (prepRepModel M a s idx rep).dense.isSome ↔ rep.dense.isSome ∨ d ≤ s*min idx k := by
  cases hd : rep.dense with
  | none =>
    by_cases hc : d ≤ s*min idx k <;> simp [prepRepModel,hd,hc]
  | some H => simp [prepRepModel,hd]

lemma repMode_initial {d k : ℕ} (s : ℕ) : RepMode s 0 (⟨0,[],none⟩ : HRep d k) := by
  simp [RepMode]

lemma repMode_step {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ)
    (rep : HRep d k) (hm : RepMode s idx rep) (J : Fin k) :
    RepMode s (idx+1) (pushRepModel M a (prepRepModel M a s idx rep) J) := by
  rw [RepMode,pushRepModel_isSome,prepRepModel_isSome]
  simp only [Nat.zero_lt_succ,Nat.add_sub_cancel,true_and]
  constructor
  · intro hh
    rcases hh with hh|hh
    · have hprev := (hm.mp hh).2
      exact hprev.trans (Nat.mul_le_mul_left s (min_le_min_right k (Nat.sub_le idx 1)))
    · exact hh
  · exact Or.inr

lemma crossover_support_bound {d k s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d)
    (idx : ℕ) (rep : HRep d k) (hm : RepMode s idx rep) (hn : rep.dense.isNone)
    (hc : d ≤ s*min idx k) (hlen : rep.S.length ≤ min idx k) : s*rep.S.length ≤ 2*d := by
  have hi : 0 < idx := by
    by_contra hh
    have hz : idx=0 := by omega
    simp [hz] at hc
    omega
  have hp : s*min (idx-1) k < d := by
    by_contra hh
    have hm' := hm.mpr ⟨hi,by omega⟩
    cases he : rep.dense <;> simp_all
  have hmin : min idx k ≤ min (idx-1) k+1 := by omega
  have hmul := Nat.mul_le_mul_left s hmin
  have hmul' := Nat.mul_le_mul_left s hlen
  rw [Nat.mul_add,Nat.mul_one] at hmul
  omega
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def feedbackStep {d k : ℕ} (acc : RowAccess d k) (R B : ℝ) (ψ : Vec d)
    (I : Fin d) (j : Fin k) (cv : Vec k) : Prog (ForInStep (Vec k)) := do
  tick 1
  let row ← acc.read j I
  let y ← rowDot row ψ
  let z ← op 2 (R*(y/ψ I))
  let cj ← op 3 (clip B z)
  let out ← op 1 (Function.update cv j cj)
  pure (.yield out)

noncomputable def feedbackProg {d k : ℕ} (acc : RowAccess d k) (R B : ℝ) (ψ : Vec d) (I : Fin d) : Prog (Vec k) := do
  let cv ← forIn (List.finRange k) (0 : Vec k) (feedbackStep acc R B ψ I)
  pure cv

lemma feedbackStep_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (R B : ℝ) (ψ : Vec d)
    (I : Fin d) (j : Fin k) (cv : Vec k) :
    ExecDet (feedbackStep acc R B ψ I j cv)
      (.yield (Function.update cv j (clip B (R*((M j *ᵥ ψ) I/ψ I))))) := by
  intro tape cur cnt
  unfold feedbackStep
  rw [exec_bind,exec_tick]
  dsimp only
  rw [exec_bind]
  have h := hspec j I tape cur (cnt+1)
  let out := (acc.read j I).exec tape cur (cnt+1)
  have hout : out.1.2=cur := h.2.2.1
  change ((do
    let y ← rowDot out.1.1 ψ
    let z ← op 2 (R*(y/ψ I))
    let cj ← op 3 (clip B z)
    let v ← op 1 (Function.update cv j cj)
    pure (ForInStep.yield v) : Prog (ForInStep (Vec k))).exec tape out.1.2 out.2).1=_
  rw [hout,exec_bind,rowDot_correct out.1.1 (M j I) ψ h.1]
  simp only [exec_bind,exec_op,exec_pure]
  rfl

lemma feedbackProg_det {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (R B : ℝ) (ψ : Vec d) (I : Fin d) :
    ExecDet (feedbackProg acc R B ψ I) (fun j => clip B (R*((M j *ᵥ ψ) I/ψ I))) := by
  have hh := ExecDet.forIn (List.finRange k) (feedbackStep acc R B ψ I)
    (fun cv j => Function.update cv j (clip B (R*((M j *ᵥ ψ) I/ψ I))))
    (feedbackStep_det M acc s c hspec R B ψ I) 0
  rw [foldl_update_finRange] at hh
  unfold feedbackProg
  exact hh

lemma feedbackStep_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (R B : ℝ) (ψ : Vec d)
    (I : Fin d) (j : Fin k) (cv : Vec k) :
    ExecCost (feedbackStep acc R B ψ I j cv) (3*c*s+8) := by
  intro tape cur cnt
  have h := hspec j I tape cur (cnt+1)
  have hlen := h.2.1
  have hcost := h.2.2.2.2
  unfold feedbackStep rowDot
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  push_cast at *
  linarith

lemma feedbackProg_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s)
    (R B : ℝ) (ψ : Vec d) (I : Fin d) :
    ExecCost (feedbackProg acc R B ψ I) ((k : ℝ)*(3*c*s+8)) := by
  have hh := ExecCost.forIn_const (List.finRange k) (feedbackStep acc R B ψ I)
    (3*c*s+8) (by linarith) (feedbackStep_cost M acc s c hspec R B ψ I) 0
  simp only [List.length_finRange] at hh
  unfold feedbackProg
  exact hh
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
abbrev KrylovState (d : ℕ) := Vec d × Vec d × ℝ × List (Vec d) × List ℝ × List ℝ
noncomputable def lcPureStep {d : ℕ} (K : Mat d) (k j : ℕ) (st : KrylovState d) : ForInStep (KrylovState d) :=
  let w := (-st.2.2.1) • st.1+K *ᵥ st.2.1
  let a := st.2.1 ⬝ᵥ w
  let w' := (-a) • st.2.1+w
  let b := l2 w'
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  if b=0 then .done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)
  else if j+1<k then .yield (st.2.1,(1/b) • w',b,qs,als,st.2.2.2.2.2++[b])
  else .yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)

noncomputable def lcProgStep {d : ℕ} (mv : Vec d → Prog (Vec d)) (k j : ℕ)
    (st : KrylovState d) : Prog (ForInStep (KrylovState d)) := do
  tick 1
  let Kq ← mv st.2.1
  let w ← axpy (-st.2.2.1) st.1 Kq
  let a ← dotp st.2.1 w
  let w' ← axpy (-a) st.2.1 w
  let b ← nrm w'
  tick 2
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  tick 1
  if b=0 then pure (.done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))
  else do
    tick 1
    if j+1<k then do
      tick 1
      let binv ← op 1 (1/b)
      let qNext ← scale binv w'
      pure (.yield (st.2.1,qNext,b,qs,als,st.2.2.2.2.2++[b]))
    else pure (.yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))

lemma lcProgStep_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (k j : ℕ) (st : KrylovState d) :
    ExecDet (lcProgStep mv k j st) (lcPureStep K k j st) := by
  unfold lcProgStep
  apply ExecDet.bind (ExecDet.tick 1)
  apply ExecDet.bind (hmv _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.tick 2)
  apply ExecDet.bind (ExecDet.tick 1)
  unfold lcPureStep
  dsimp only
  split
  · rename_i hb
    try simp only [hb,↓reduceIte]
    exact ExecDet.pure _
  · rename_i hb
    try simp only [hb,↓reduceIte]
    apply ExecDet.bind (ExecDet.tick 1)
    split
    · rename_i hk
      try simp only [hk,↓reduceIte]
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _
    · rename_i hk
      try simp only [hk,↓reduceIte]
      exact ExecDet.pure _

noncomputable def lcCoreModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Krylov d :=
  let st := foldStop (lcPureStep K k) (List.range k) (0,sphereNormalize u,0,[],[],[])
  ⟨st.2.2.2.1,st.2.2.2.2.1,st.2.2.2.2.2⟩

lemma lanczosCore_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosCore mv u k) (lcCoreModel K u k) := by
  unfold lanczosCore
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forInStop (List.range k) (lcProgStep mv k) (lcPureStep K k)
    (lcProgStep_det K mv hmv k) (0,sphereNormalize u,0,[],[],[])
  unfold lcProgStep at hh
  apply ExecDet.bind hh
  exact ExecDet.pure _
noncomputable def lcExpModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Vec d :=
  let kr := lcCoreModel K u k
  let cs := NormedSpace.exp (tridiag kr.α kr.β) *ᵥ (fun i => if i.val=0 then 1 else 0)
  l2 u • (kr.q.zip (List.ofFn cs)).foldl (fun y p => p.2 • p.1+y) 0

lemma lanczosProg_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lcExpModel K u k) := by
  unfold lanczosProg
  apply ExecDet.bind (lanczosCore_det K mv hmv u k)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forIn
    ((lcCoreModel K u k).q.zip (List.ofFn
      (NormedSpace.exp (tridiag (lcCoreModel K u k).α (lcCoreModel K u k).β) *ᵥ
        (fun i => if i.val=0 then 1 else 0))))
    (fun p y => do tick 1; let z ← axpy p.2 p.1 y; pure (.yield z))
    (fun y p => p.2 • p.1+y) (by
      intro p y
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _) 0
  apply ExecDet.bind hh
  apply ExecDet.bind (ExecDet.op _ _)
  exact ExecDet.op _ _

lemma lanczosProg_value {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lanczosExp K u k) := by
  have hh := lanczosProg_det K (fun v => pure (K *ᵥ v)) (fun v => ExecDet.pure _) u k
  have he : lanczosExp K u k=lcExpModel K u k := by
    exact congrArg Prod.fst (hh (fun _ => (0,0)) 0 0)
  rw [he]
  exact lanczosProg_det K mv hmv u k

lemma foldStop_size {α σ : Type} (f : α → σ → ForInStep σ) (size : σ → ℕ)
    (hs : ∀ a st, match f a st with
      | .done st' => size st' ≤ size st+1
      | .yield st' => size st' ≤ size st+1) (xs : List α) (st : σ) :
    size (foldStop f xs st) ≤ size st+xs.length := by
  induction xs generalizing st with
  | nil => simp [foldStop]
  | cons a xs ih =>
    have hh := hs a st
    cases he : f a st with
    | done st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      omega
    | yield st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      have hi := ih st'
      omega

lemma lcCoreModel_lengths {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) :
    (lcCoreModel K u k).q.length ≤ k ∧ (lcCoreModel K u k).α.length ≤ k := by
  have hq := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  have ha := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  simpa [lcCoreModel] using And.intro hq ha

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
abbrev Alg7State (d k : ℕ) := Vec k × HRep d k × List (Round d k)
noncomputable def alg7Step {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) : Prog (ForInStep (Alg7State d k)) := do
  let mut ell := st.1
  let mut rep := st.2.1
  let mut rounds := st.2.2
  tick 1
  let t := idx + 1
  tick 3
  if rep.dense.isNone ∧ d ≤ s * min (t - 1) k then
    let Hd ← densify acc r rep
    rep := { rep with dense := some Hd }
  -- line 8
  let a ← scale (-ηy) ell
  let p ← softmaxP a
  let J ← sampleCat p
  -- line 10
  let u ← drawSphere d
  -- line 11
  let kt ← op 20 (kRound P d T r ω δ t)
  -- line 12
  let v ← lanczosProg
    (fun w => do
      let h ← applyH acc r rep w
      scale (ηX / 2) h) u kt
  -- line 13
  let nv ← nrm v
  let inv ← op 1 (1 / nv)
  let ψ ← scale inv v
  -- line 14
  let I ← sampleCoord ψ
  -- lines 15–16
  let mut c : Vec k := 0
  for j in List.finRange k do
    tick 1
    let row ← acc.read j I
    let y ← rowDot row ψ
    let z ← op 2 (R * (y / ψ I))
    let cj ← op 3 (clip B z)
    c ← op 1 (Function.update c j cj)
  -- line 17
  ell ← axpy 1 c ell
  rep ← pushGain acc r rep J
  tick 1
  rounds := rounds ++ [⟨p, J, u, kt, ψ, I, c⟩]
  pure (.yield (ell,rep,rounds))

lemma alg7Step_yield {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur cnt : ℕ) :
    ∃ st', ((alg7Step P acc s ω R r T δ ηX B ηy idx st).exec tape cur cnt).1.1 =
      ForInStep.yield st' ∧ st'.2.2.length = st.2.2.length+1 := by
  unfold alg7Step
  dsimp only
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  split <;> (
    simp only [exec_bind,exec_tick,exec_op,exec_pure]
    refine ⟨_, rfl, ?_⟩
    change (st.2.2 ++ [_]).length = _
    simp)

lemma forIn_length {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (size : σ → ℕ) (hstep : ∀ x st tape cur cnt, ∃ st',
      ((step x st).exec tape cur cnt).1.1 = ForInStep.yield st' ∧ size st'=size st+1)
    (st : σ) (tape : Tape) (cur cnt : ℕ) :
    size ((forIn xs st step).exec tape cur cnt).1.1 = size st+xs.length := by
  induction xs generalizing st cur cnt with
  | nil => rw [List.forIn_nil,exec_pure]; simp
  | cons x xs ih =>
    rw [List.forIn_cons,exec_bind]
    obtain ⟨st',hst,hsz⟩ := hstep x st tape cur cnt
    simp only [hst]
    rw [ih,hsz,List.length_cons]
    omega
lemma alg7_rounds_length {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ : ℝ)
    (tape : Tape) (cur cnt : ℕ) :
    (((alg7 P acc s ω R r T δ).exec tape cur cnt).1.1).rounds.length = T := by
  unfold alg7
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  simp only [exec_pure]
  let st0 : Alg7State d k := (0,⟨0,[],none⟩,[])
  have hh := forIn_length (List.range T)
    (alg7Step P acc s ω R r T δ (etaX d T r ω) (clipLevel P k d T R ω δ) (etaY P k d T R ω δ))
    (fun st : Alg7State d k => st.2.2.length)
    (fun x st tape cur cnt => alg7Step_yield P acc s ω R r T δ
      (etaX d T r ω) (clipLevel P k d T R ω δ) (etaY P k d T R ω δ) x st tape cur cnt)
    st0 tape cur (cnt+8+12+12)
  unfold alg7Step at hh
  simpa only [st0,List.length_nil,List.length_range,Nat.zero_add] using hh

lemma traj_length {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ : ℝ) (tape : Tape) :
    (traj P acc s ω R r T δ tape).length=T :=
  alg7_rounds_length P acc s ω R r T δ tape 0 0

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
/-- The value and tape cursor of a program, independently of the operation counter. -/
def ExecSem {α : Type} (p : Prog α) (f : Tape → ℕ → α × ℕ) : Prop :=
  ∀ tape cur cnt, (p.exec tape cur cnt).1=f tape cur

lemma ExecDet.toSem {α : Type} {p : Prog α} {v : α} (h : ExecDet p v) :
    ExecSem p (fun _ cur => (v,cur)) := h

lemma ExecSem.bind {α β : Type} {p : Prog α} {q : α → Prog β}
    {f : Tape → ℕ → α × ℕ} {g : α → Tape → ℕ → β × ℕ}
    (hp : ExecSem p f) (hq : ∀ v,ExecSem (q v) (g v)) :
    ExecSem (p >>= q) (fun tape cur => g (f tape cur).1 tape (f tape cur).2) := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hp tape cur cnt
  have hq' := hq (f tape cur).1 tape (f tape cur).2 (p.exec tape cur cnt).2
  simpa only [hh] using hq'

lemma ExecSem.bind_det {α β : Type} {p : Prog α} {q : α → Prog β} {v : α}
    {g : Tape → ℕ → β × ℕ} (hp : ExecDet p v) (hq : ExecSem (q v) g) :
    ExecSem (p >>= q) g := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hp tape cur cnt
  have hq' := hq tape cur (p.exec tape cur cnt).2
  simpa only [hh] using hq'

lemma sampleCat_sem {k : ℕ} [NeZero k] (w : Vec k) :
    ExecSem (sampleCat w) (fun tape cur => (catChoice w (tape cur).2,cur+1)) := by
  intro tape cur cnt
  rw [exec_sampleCat]
  rfl

lemma drawSphere_sem (d : ℕ) :
    ExecSem (drawSphere d) (fun tape cur => (sphereNormalize (gaussianBlock d cur tape),cur+d)) := by
  intro tape cur cnt
  rw [exec_drawSphere]

lemma sampleCoord_sem {d : ℕ} [NeZero d] (ψ : Vec d) :
    ExecSem (sampleCoord ψ) (fun tape cur => (catChoice (fun i => ψ i^2) (tape cur).2,cur+1)) := by
  unfold sampleCoord
  apply ExecSem.bind_det (ExecDet.op _ _)
  exact sampleCat_sem _
lemma exec_bind_sem {α β : Type} {p : Prog α} {q : α → Prog β} {f : Tape → ℕ → α × ℕ}
    (hp : ExecSem p f) (tape : Tape) (cur cnt : ℕ) :
    ((p >>= q).exec tape cur cnt).1=
      ((q (f tape cur).1).exec tape (f tape cur).2 (p.exec tape cur cnt).2).1 := by
  rw [exec_bind]
  simp only [hp tape cur cnt]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def roundModel {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ) : Alg7State d k :=
  let rep := prepRepModel M r s idx st.2.1
  let H := ((st.2.2.map (fun x => x.J)).map (fun j => r • M j)).sum
  let p := softmaxV (-ηy • st.1)
  let J := catChoice p (tape cur).2
  let u := sphereNormalize (gaussianBlock d (cur+1) tape)
  let kt := kRound P d T r ω δ (idx+1)
  let ψ := sphereNormalize (lanczosExp ((ηX/2) • H) u kt)
  let I := catChoice (fun i => ψ i^2) (tape (cur+1+d)).2
  let c := fun j => clip B (R*((M j *ᵥ ψ) I/ψ I))
  (c+st.1,pushRepModel M r rep J,st.2.2++[⟨p,J,u,kt,ψ,I,c⟩])

noncomputable def roundBodyProg {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (rep : HRep d k) : Prog (ForInStep (Alg7State d k)) := do
  let a ← scale (-ηy) st.1
  let p ← softmaxP a
  let J ← sampleCat p
  let u ← drawSphere d
  let kt ← op 20 (kRound P d T r ω δ (idx+1))
  let v ← lanczosProg (fun w => do let h ← applyH acc r rep w; scale (ηX/2) h) u kt
  let nv ← nrm v
  let inv ← op 1 (1/nv)
  let ψ ← scale inv v
  let I ← sampleCoord ψ
  let mut c : Vec k := 0
  for j in List.finRange k do
    tick 1
    let row ← acc.read j I
    let y ← rowDot row ψ
    let z ← op 2 (R*(y/ψ I))
    let cj ← op 3 (clip B z)
    c ← op 1 (Function.update c j cj)
  let ell ← axpy 1 c st.1
  let rep ← pushGain acc r rep J
  tick 1
  pure (.yield (ell,rep,st.2.2++[⟨p,J,u,kt,ψ,I,c⟩]))

lemma algorithmRound_factor {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (acc : RowAccess d k) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) :
    alg7Step P acc s ω R r T δ ηX B ηy idx st=(do
      tick 1
      tick 3
      let rep ← prepRepProg acc r s idx st.2.1
      roundBodyProg P acc s ω R r T δ ηX B ηy idx st rep) := by
  unfold alg7Step prepRepProg roundBodyProg
  dsimp only
  by_cases hc : st.2.1.dense.isNone ∧ d ≤ s*min idx k <;>
    simp only [Nat.add_sub_cancel,hc,true_and,↓reduceIte,bind_assoc,pure_bind]

lemma algorithmRound_sem {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ ηX B ηy : ℝ) (hspec : acc.Spec M s c) (idx : ℕ) (st : Alg7State d k)
    (hrep : RepOK M r (st.2.2.map (fun x => x.J)) st.2.1) :
    ExecSem (alg7Step P acc s ω R r T δ ηX B ηy idx st)
      (fun tape cur => (.yield (roundModel P M s ω R r T δ ηX B ηy idx st tape cur),cur+d+2)) := by
  let rep := prepRepModel M r s idx st.2.1
  let H := ((st.2.2.map (fun x => x.J)).map (fun j => r • M j)).sum
  have hpre := prepRepProg_det M acc s c hspec r idx st.2.1
  have hrep' := repOK_prep M r _ _ hrep s idx
  have hH : ∀ v, ExecDet (do let h ← applyH acc r rep v; scale (ηX/2) h) (((ηX/2) • H) *ᵥ v) := by
    intro v
    apply ExecDet.bind (repOK_applyH M acc s c hspec r _ rep hrep' v)
    rw [Matrix.smul_mulVec]
    exact ExecDet.op _ _
  intro tape cur cnt
  rw [algorithmRound_factor]
  rw [exec_bind_sem (ExecDet.tick 1).toSem]
  dsimp only
  rw [exec_bind_sem (ExecDet.tick 3).toSem]
  dsimp only
  rw [exec_bind_sem hpre.toSem]
  dsimp only
  unfold roundBodyProg
  dsimp only [scale,softmaxP,nrm,axpy]
  unfold scale at hH
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind_sem (sampleCat_sem _)]
  dsimp only
  rw [exec_bind_sem (drawSphere_sem d)]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind_sem (lanczosProg_value ((ηX/2) • H) _ hH _ _).toSem]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind_sem (sampleCoord_sem _)]
  dsimp only
  let ψ := sphereNormalize (lanczosExp ((ηX/2) • H)
    (sphereNormalize (gaussianBlock d (cur+1) tape)) (kRound P d T r ω δ (idx+1)))
  let I := catChoice (fun i => ψ i^2) (tape (cur+1+d)).2
  have hfb := feedbackProg_det M acc s c hspec R B ψ I
  change ((feedbackProg acc R B ψ I >>= _).exec _ _ _).1=_
  rw [exec_bind_sem hfb.toSem]
  dsimp only
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind_sem (pushGain_repModel M acc s c hspec r rep _).toSem]
  dsimp only
  rw [exec_bind,exec_tick]
  dsimp only
  rw [exec_pure]
  change (ForInStep.yield _,cur+1+d+1)=(ForInStep.yield _,cur+d+2)
  congr 1
  · unfold roundModel
    dsimp only [H,rep,ψ,I]
    simp only [one_smul]
    all_goals rfl
  · omega
lemma roundModel_length {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ) :
    (roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.2.length=st.2.2.length+1 := by
  simp [roundModel]

lemma roundModel_repOK {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ)
    (hrep : RepOK M r (st.2.2.map (fun x => x.J)) st.2.1) :
    RepOK M r ((roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.2.map (fun x => x.J))
      (roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.1 := by
  unfold roundModel
  dsimp only
  rw [List.map_append]
  exact repOK_push M r _ _ (repOK_prep M r _ _ hrep s idx) _

lemma roundModel_mode {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ) (hm : RepMode s idx st.2.1) :
    RepMode s (idx+1) (roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.1 := by
  unfold roundModel
  dsimp only
  exact repMode_step M r s idx st.2.1 hm _

lemma roundModel_feedback_sum {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ)
    (hell : st.1=(st.2.2.map (fun x => x.c)).sum) :
    (roundModel P M s ω R r T δ ηX B ηy idx st tape cur).1=
      ((roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.2.map (fun x => x.c)).sum := by
  unfold roundModel
  dsimp only
  rw [List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hell,add_comm]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
def ExecMono {α : Type} (p : Prog α) : Prop := ∀ tape cur cnt,cnt ≤ (p.exec tape cur cnt).2
lemma ExecMono.pure {α : Type} (v : α) : ExecMono (pure v) := by
  intro tape cur cnt
  exact le_rfl
lemma ExecMono.op {α : Type} (k : ℕ) (v : α) : ExecMono (op k v) := by
  intro tape cur cnt
  exact Nat.le_add_right cnt k
lemma ExecMono.tick (k : ℕ) : ExecMono (tick k) := by
  intro tape cur cnt
  exact Nat.le_add_right cnt k
lemma ExecMono.bind {α β : Type} {p : Prog α} {q : α → Prog β}
    (hp : ExecMono p) (hq : ∀ v,ExecMono (q v)) : ExecMono (p >>= q) := by
  intro tape cur cnt
  rw [exec_bind]
  exact (hp tape cur cnt).trans (hq _ tape _ _)
lemma ExecMono.forIn {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (hs : ∀ a st,ExecMono (step a st)) (st : σ) : ExecMono (ForIn.forIn xs st step) := by
  intro tape cur cnt
  induction xs generalizing st cur cnt with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [List.forIn_cons,exec_bind]
    generalize he : (step a st).exec tape cur cnt=out
    obtain ⟨⟨res,cur'⟩,cnt'⟩ := out
    have hh := hs a st tape cur cnt
    rw [he] at hh
    cases res with
    | done st' => exact hh
    | yield st' => exact hh.trans (ih st' cur' cnt')
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma rowAccumStep_mono {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (j : Fin k) (x : ℝ) : ExecMono (rowAccumStep acc a rep v i j x) := by
  unfold rowAccumStep
  apply ExecMono.bind (ExecMono.tick 1)
  intro _
  have hread : ExecMono (acc.read j i) := fun tape cur cnt => (hspec j i tape cur cnt).2.2.2.1
  apply ExecMono.bind hread
  intro row
  apply ExecMono.bind (ExecMono.op _ _)
  intro y
  apply ExecMono.bind (ExecMono.op _ _)
  intro z
  exact ExecMono.pure _

lemma applyHRowStep_mono {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (out : Vec d) : ExecMono (applyHRowStep acc a rep v i out) := by
  unfold applyHRowStep
  apply ExecMono.bind (ExecMono.tick 1)
  intro _
  apply ExecMono.bind (ExecMono.forIn rep.S (rowAccumStep acc a rep v i)
    (rowAccumStep_mono M acc s c hspec a rep v i) 0)
  intro x
  apply ExecMono.bind (ExecMono.op _ _)
  intro y
  exact ExecMono.pure _

lemma applyH_mono {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k) (v : Vec d) :
    ExecMono (applyH acc a rep v) := by
  unfold applyH
  split
  · exact ExecMono.op _ _
  · have hh := ExecMono.forIn (List.finRange d) (applyHRowStep acc a rep v)
      (applyHRowStep_mono M acc s c hspec a rep v) 0
    unfold applyHRowStep rowAccumStep at hh
    apply ExecMono.bind hh
    intro out
    exact ExecMono.pure _
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma rowAccumStep_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (j : Fin k) (x : ℝ) :
    ExecCost (rowAccumStep acc a rep v i j x) (3*c*s+5) := by
  intro tape cur cnt
  have h := hspec j i tape cur (cnt+1)
  have hlen := h.2.1
  have hcost := h.2.2.2.2
  unfold rowAccumStep rowDot
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  push_cast at *
  linarith

lemma rowAccum_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) :
    ExecCost (forIn rep.S (0 : ℝ) (rowAccumStep acc a rep v i))
      ((rep.S.length : ℝ)*(3*c*s+5)) := by
  apply ExecCost.forIn_const
  · linarith
  · intro j x
    exact rowAccumStep_cost M acc s c hspec a rep v i j x

lemma applyHRowStep_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s) (a : ℝ) (rep : HRep d k)
    (v : Vec d) (i : Fin d) (out : Vec d) :
    ExecCost (applyHRowStep acc a rep v i out) (2+(rep.S.length : ℝ)*(3*c*s+5)) := by
  have hh : ExecCost (applyHRowStep acc a rep v i out) (1+((rep.S.length : ℝ)*(3*c*s+5)+(1+0))) := by
    unfold applyHRowStep
    have htick : ExecCost (tick 1) (1 : ℝ) := by simpa using ExecCost.tick 1
    apply ExecCost.bind htick
    intro _
    apply ExecCost.bind (rowAccum_cost M acc s c hspec hcs a rep v i)
    intro x
    have hop : ExecCost (op 1 (Function.update out i x)) (1 : ℝ) := by simpa using ExecCost.op 1 _
    apply ExecCost.bind hop
    intro y
    exact ExecCost.pure _
  apply hh.mono
  linarith

lemma applyH_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s) (a : ℝ) (rep : HRep d k)
    (v : Vec d) :
    ExecCost (applyH acc a rep v)
      (match rep.dense with
        | some _ => (d : ℝ)^2
        | none => d*(2+(rep.S.length : ℝ)*(3*c*s+5))) := by
  unfold applyH
  split
  · rename_i H hd
    rw [hd]
    simpa only [Nat.cast_mul,pow_two] using ExecCost.op (d*d) (H *ᵥ v)
  · rename_i hd
    rw [hd]
    have hB : 0 ≤ 3*c*s+5 := by linarith
    have hh := ExecCost.forIn_const (List.finRange d) (applyHRowStep acc a rep v)
      (2+(rep.S.length : ℝ)*(3*c*s+5)) (by positivity)
      (applyHRowStep_cost M acc s c hspec hcs a rep v) 0
    simp only [List.length_finRange] at hh
    unfold applyHRowStep rowAccumStep at hh
    have hh' := ExecCost.bind hh (fun st => ExecCost.pure st)
    simpa only [add_zero] using hh'
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma addGainStep_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (a : ℝ) (j : Fin k) (i : Fin d) (H : Mat d) :
    ExecCost (addGainStep acc a j i H) (3*c*s+2) := by
  intro tape cur cnt
  have h := hspec j i tape cur (cnt+1)
  have hlen := h.2.1
  have hcost := h.2.2.2.2
  unfold addGainStep addRowTo
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  change ((((acc.read j i).exec tape cur (cnt+1)).2+
    (2*((acc.read j i).exec tape cur (cnt+1)).1.1.length+1) : ℕ) : ℝ) ≤ cnt+(3*c*s+2)
  push_cast at *
  linarith

lemma addGain_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s)
    (a : ℝ) (j : Fin k) (H : Mat d) :
    ExecCost (addGain acc a j H) ((d : ℝ)*(3*c*s+2)) := by
  have hh := ExecCost.forIn_const (List.finRange d) (addGainStep acc a j)
    (3*c*s+2) (by linarith) (addGainStep_cost M acc s c hspec a j) H
  simp only [List.length_finRange] at hh
  unfold addGainStep at hh
  unfold addGain
  have hh' := ExecCost.bind hh (fun H => ExecCost.pure H)
  simpa only [add_zero] using hh'

lemma densifyStep_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s)
    (a : ℝ) (rep : HRep d k) (j : Fin k) (H : Mat d) :
    ExecCost (densifyStep acc a rep j H) (2+(d : ℝ)*(3*c*s+2)) := by
  have hh : ExecCost (densifyStep acc a rep j H) (1+(1+((d : ℝ)*(3*c*s+2)+0))) := by
    unfold densifyStep
    have htick : ExecCost (tick 1) (1 : ℝ) := by simpa using ExecCost.tick 1
    apply ExecCost.bind htick
    intro _
    have hop : ExecCost (op 1 (a*rep.cnt j)) (1 : ℝ) := by simpa using ExecCost.op 1 _
    apply ExecCost.bind hop
    intro w
    apply ExecCost.bind (addGain_cost M acc s c hspec hcs w j H)
    intro H'
    exact ExecCost.pure _
  apply hh.mono
  linarith

lemma densify_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s) (a : ℝ) (rep : HRep d k) :
    ExecCost (densify acc a rep) ((d : ℝ)^2+(rep.S.length : ℝ)*(2+(d : ℝ)*(3*c*s+2))) := by
  have hB : 0 ≤ 3*c*s+2 := by linarith
  have hh := ExecCost.forIn_const rep.S (densifyStep acc a rep)
    (2+(d : ℝ)*(3*c*s+2)) (by positivity) (densifyStep_cost M acc s c hspec hcs a rep) 0
  unfold densifyStep at hh
  unfold densify
  have hop : ExecCost (op (d*d) (0 : Mat d)) ((d : ℝ)^2) := by
    simpa only [Nat.cast_mul,pow_two] using ExecCost.op (d*d) (0 : Mat d)
  apply ExecCost.bind hop
  intro H
  have hh' := ExecCost.forIn_const rep.S (densifyStep acc a rep)
    (2+(d : ℝ)*(3*c*s+2)) (by positivity) (densifyStep_cost M acc s c hspec hcs a rep) H
  unfold densifyStep at hh'
  have hh'' := ExecCost.bind hh' (fun H' => ExecCost.pure H')
  simpa only [add_zero] using hh''

lemma pushGain_cost {d k : ℕ} (M : Fin k → Mat d) (acc : RowAccess d k)
    (s : ℕ) (c : ℝ) (hspec : acc.Spec M s c) (hcs : 0 ≤ c*s) (a : ℝ) (rep : HRep d k) (J : Fin k) :
    ExecCost (pushGain acc a rep J) (3+match rep.dense with | none => 0 | some _ => (d : ℝ)*(3*c*s+2)) := by
  unfold pushGain
  have htick : ExecCost (tick 3) (3 : ℝ) := by simpa using ExecCost.tick 3
  apply ExecCost.bind htick
  intro _
  cases hd : rep.dense with
  | none => exact ExecCost.pure _
  | some H =>
    have hh := ExecCost.bind (addGain_cost M acc s c hspec hcs a J H) (fun H' => ExecCost.pure
      (⟨Function.update rep.cnt J (rep.cnt J+1),if rep.cnt J=0 then J::rep.S else rep.S,some H'⟩ : HRep d k))
    simpa only [add_zero] using hh
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def matrixWork (d k s T : ℕ) : ℝ :=
  (d : ℝ)*s*min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s))

lemma matrixWork_ge_dim (d k s T : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsd : s ≤ d) (hT : 1 ≤ T) : (d : ℝ) ≤ matrixWork d k s T := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hds : (1 : ℝ) ≤ (d : ℝ)/s := by rw [le_div_iff₀ hs0,one_mul];exact_mod_cast hsd
  have hm : (1 : ℝ) ≤ min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s)) := by
    exact le_min (by exact_mod_cast hT) (le_min (by exact_mod_cast hk) hds)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold matrixWork
  nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (d : ℝ)*s by positivity),
    mul_le_mul_of_nonneg_left hs1 (show 0 ≤ (d : ℝ) by positivity)]

lemma matrixWork_dense (d k s T idx : ℕ) (hs : 1 ≤ s) (hi : idx ≤ T)
    (hc : d ≤ s*min idx k) : matrixWork d k s T=(d : ℝ)^2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (d : ℝ)/s ≤ T := by
    rw [div_le_iff₀ hs0]
    have hh : d ≤ s*T := hc.trans (Nat.mul_le_mul_left s ((min_le_left idx k).trans hi))
    exact_mod_cast (show d ≤ T*s by simpa [Nat.mul_comm] using hh)
  have h2 : (d : ℝ)/s ≤ k := by
    rw [div_le_iff₀ hs0]
    have hh : d ≤ s*k := hc.trans (Nat.mul_le_mul_left s (min_le_right idx k))
    exact_mod_cast (show d ≤ k*s by simpa [Nat.mul_comm] using hh)
  unfold matrixWork
  rw [min_eq_right h2,min_eq_right h1]
  field_simp

lemma dense_init_scalar (d s len c : ℝ) (hd : 1 ≤ d) (hs : 1 ≤ s) (hl : 0 ≤ len)
    (hc : 0 ≤ c) (hb : s*len ≤ 2*d) :
    d^2+len*(2+d*(3*c*s+2)) ≤ 20*(c+1)*d^2 := by
  have hl' : len ≤ 2*d := by nlinarith only [mul_le_mul_of_nonneg_right hs hl,hb]
  have hdl : d*len ≤ 2*d^2 := by nlinarith only [mul_le_mul_of_nonneg_left hl' (show 0 ≤ d by linarith)]
  have hl2 : len ≤ 2*d^2 := by nlinarith only [hl',hd]
  have hc' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 3*c*d by positivity)
  nlinarith only [hdl,hl2,hc',mul_nonneg hc (sq_nonneg d),sq_nonneg d]

lemma crossover_densify_cost {d k s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (T idx : ℕ) (hi : idx ≤ T) (M : Fin k → Mat d) (acc : RowAccess d k)
    (c : ℝ) (hc : 0 ≤ c) (hspec : acc.Spec M s c) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (hrep : RepOK M a hist rep) (hidx : hist.length=idx)
    (hm : RepMode s idx rep) (hn : rep.dense.isNone) (hcross : d ≤ s*min idx k) :
    ExecCost (densify acc a rep) (20*(c+1)*matrixWork d k s T) := by
  have hlen : rep.S.length ≤ min idx k := by simpa only [hidx] using repOK_support_length M a hist rep hrep
  have hb := crossover_support_bound hd hsd idx rep hm hn hcross hlen
  apply (densify_cost M acc s c hspec (by positivity) a rep).mono
  rw [matrixWork_dense d k s T idx hs hi hcross]
  have hh := dense_init_scalar d s rep.S.length c (by exact_mod_cast hd) (by exact_mod_cast hs)
    (by positivity) hc (by exact_mod_cast hb)
  exact hh
lemma matrixWork_sparse_support (d k s T idx len : ℕ) (hs : 1 ≤ s) (hi : idx ≤ T)
    (hn : ¬ d ≤ s*min idx k) (hlen : len ≤ min idx k) :
    (len : ℝ) ≤ min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  apply le_min
  · exact_mod_cast hlen.trans ((min_le_left idx k).trans hi)
  · apply le_min
    · exact_mod_cast hlen.trans (min_le_right idx k)
    · rw [le_div_iff₀ hs0]
      have hh := Nat.mul_le_mul_left s hlen
      have hh' : len*s ≤ d := by
        simpa only [Nat.mul_comm] using hh.trans (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      exact_mod_cast hh' 

lemma prepRep_threshold {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ)
    (rep : HRep d k) (hm : RepMode s idx rep) :
    (prepRepModel M a s idx rep).dense.isSome ↔ d ≤ s*min idx k := by
  rw [prepRepModel_isSome]
  constructor
  · intro hh
    rcases hh with hh|hh
    · exact (hm.mp hh).2.trans (Nat.mul_le_mul_left s (min_le_min_right k (Nat.sub_le idx 1)))
    · exact hh
  · exact Or.inr

lemma prepared_applyH_cost {d k s : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsd : s ≤ d)
    (T idx : ℕ) (hT : 1 ≤ T) (hi : idx ≤ T) (M : Fin k → Mat d) (acc : RowAccess d k)
    (c : ℝ) (hc : 0 ≤ c) (hspec : acc.Spec M s c) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (hrep : RepOK M a hist rep) (hidx : hist.length=idx)
    (hm : RepMode s idx rep) (v : Vec d) :
    ExecCost (applyH acc a (prepRepModel M a s idx rep) v) (10*(c+1)*matrixWork d k s T) := by
  let rep' := prepRepModel M a s idx rep
  have hx := matrixWork_ge_dim d k s T hd hk hs hsd hT
  have hx0 : 0 ≤ matrixWork d k s T := (Nat.cast_nonneg d).trans hx
  have hth := prepRep_threshold M a s idx rep hm
  have hsum : rep'.S=rep.S := by unfold rep' prepRepModel;split <;>rfl
  have hlen : rep.S.length ≤ min idx k := by simpa only [hidx] using repOK_support_length M a hist rep hrep
  apply (applyH_cost M acc s c hspec (by positivity) a rep' v).mono
  cases he : rep'.dense with
  | some H =>
    have hc' : d ≤ s*min idx k := hth.mp (by change rep'.dense.isSome;rw [he];rfl)
    rw [matrixWork_dense d k s T idx hs hi hc']
    simp only [he]
    nlinarith only [hc,sq_nonneg (d : ℝ),mul_nonneg hc (sq_nonneg (d : ℝ))]
  | none =>
    have hn : ¬ d ≤ s*min idx k := by
      intro hh
      have hh' := hth.mpr hh
      change rep'.dense.isSome at hh'
      simp [he] at hh'
    have hl := matrixWork_sparse_support d k s T idx rep.S.length hs hi hn hlen
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hcoef : 3*c*s+5 ≤ (3*c+5)*s := by nlinarith only [hs1]
    have hcoef0 : 0 ≤ 3*c*s+5 := by positivity
    have hlen0 : 0 ≤ (rep.S.length : ℝ) := by positivity
    have hm0 : 0 ≤ min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s)) := by positivity
    have hp := mul_le_mul hl hcoef hcoef0 hm0
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (d : ℝ) by positivity)
    simp only [he,hsum]
    unfold matrixWork at hx hx0 ⊢
    nlinarith only [hp',hx,hx0,mul_nonneg hc hx0]

lemma prepared_pushGain_cost {d k s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (T idx : ℕ) (hi : idx ≤ T) (M : Fin k → Mat d) (acc : RowAccess d k)
    (c : ℝ) (hc : 0 ≤ c) (hspec : acc.Spec M s c) (a : ℝ)
    (rep : HRep d k) (hm : RepMode s idx rep) (J : Fin k) :
    ExecCost (pushGain acc a (prepRepModel M a s idx rep) J)
      (3+(3*c+2)*matrixWork d k s T) := by
  let rep' := prepRepModel M a s idx rep
  have hx0 : 0 ≤ matrixWork d k s T := by unfold matrixWork;positivity
  have hth := prepRep_threshold M a s idx rep hm
  apply (pushGain_cost M acc s c hspec (by positivity) a rep' J).mono
  cases he : rep'.dense with
  | none =>
    simp only [he]
    have hh : 0 ≤ (3*c+2)*matrixWork d k s T := by positivity
    linarith
  | some H =>
    have hcross : d ≤ s*min idx k := hth.mp (by change rep'.dense.isSome;rw [he];rfl)
    rw [matrixWork_dense d k s T idx hs hi hcross]
    simp only [he]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs' : (s : ℝ) ≤ d := by exact_mod_cast hsd
    have hd2 : (d : ℝ) ≤ (d : ℝ)^2 := by nlinarith only [hd']
    have hm' := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 3*c*d by positivity)
    nlinarith only [hd2,hm']

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma prepared_lanczos_cost {d k s : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hs : 1 ≤ s) (hsd : s ≤ d)
    (T idx : ℕ) (hT : 1 ≤ T) (hi : idx ≤ T) (M : Fin k → Mat d) (acc : RowAccess d k)
    (c : ℝ) (hc : 0 ≤ c) (hspec : acc.Spec M s c) (a η : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (hrep : RepOK M a hist rep) (hidx : hist.length=idx)
    (hm : RepMode s idx rep) (u : Vec d) (q : ℕ) (hq : 1 ≤ q) (hqd : q ≤ d)
    (Q : ℝ) (hqQ : (q : ℝ) ≤ Q) :
    ExecCost (lanczosProg (fun v => do
      let h ← applyH acc a (prepRepModel M a s idx rep) v
      scale η h) u q) (500*(c+1)*Q*matrixWork d k s T) := by
  let X := matrixWork d k s T
  let rep' := prepRepModel M a s idx rep
  let H := (hist.map (fun j => a • M j)).sum
  let K := η • H
  let mv := fun v => do let h ← applyH acc a rep' v; scale η h
  let TK := 10*(c+1)*X+d
  have hx := matrixWork_ge_dim d k s T hd hk hs hsd hT
  have hx0 : 0 ≤ X := (Nat.cast_nonneg d).trans hx
  have hTK : 0 ≤ TK := by dsimp only [TK];positivity
  have hp := repOK_prep M a hist rep hrep s idx
  have hval : ∀ v,ExecDet (mv v) (K *ᵥ v) := by
    intro v
    apply ExecDet.bind (repOK_applyH M acc s c hspec a hist rep' hp v)
    rw [Matrix.smul_mulVec]
    exact ExecDet.op _ _
  have hcost : ∀ v,ExecCost (mv v) TK := by
    intro v
    apply ExecCost.bind (prepared_applyH_cost hd hk hs hsd T idx hT hi M acc c hc hspec a hist rep hrep hidx hm v)
    intro h
    exact ExecCost.op d _
  have hmono : ∀ v,ExecMono (mv v) := by
    intro v
    apply ExecMono.bind (applyH_mono M acc s c hspec a rep' v)
    intro h
    exact ExecMono.op d _
  have himpl : Implements mv K TK := by
    intro v tape cur cnt
    have hh := hval v tape cur cnt
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh,hmono v tape cur cnt,hcost v tape cur cnt⟩
  have hcall : ExecCost (lanczosProg mv u q) (32*((q : ℝ)*(TK+d)+(q : ℝ)^2)) := by
    intro tape cur cnt
    exact (lanczosProg_implementation hd K mv TK hTK himpl u q hq tape cur cnt).2
  apply hcall.mono
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqd' : (q : ℝ) ≤ d := by exact_mod_cast hqd
  have hq2 : (q : ℝ)^2 ≤ q*d := by nlinarith only [mul_le_mul_of_nonneg_left hqd' hq0]
  have hcoef : 10*(c+1)*X+3*d ≤ 13*(c+1)*X := by nlinarith only [hx,mul_nonneg hc hx0]
  have hraw : (q : ℝ)*(TK+d)+(q : ℝ)^2 ≤ 13*(c+1)*q*X := by
    dsimp only [TK]
    nlinarith only [hq2,mul_le_mul_of_nonneg_left hcoef hq0]
  have hQ : 0 ≤ Q := hq0.trans hqQ
  have hprod : 0 ≤ (c+1)*Q*X := by positivity
  have hswap := mul_le_mul_of_nonneg_left hqQ (show 0 ≤ 13*(c+1)*X by positivity)
  change 32*((q : ℝ)*(TK+d)+(q : ℝ)^2) ≤ 500*(c+1)*Q*X
  nlinarith only [mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 32),hswap,hprod]
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma sampleCat_cost {k : ℕ} [NeZero k] (w : Vec k) : ExecCost (sampleCat w) (4*k+2) := by
  intro tape cur cnt
  have hh : (((sampleCat w).exec tape cur cnt).2 : ℝ) ≤ (cnt+4*k+2 : ℕ) := by
    exact_mod_cast (sampleCat_cursor_cost w tape cur cnt).2
  push_cast at hh
  linarith
lemma sampleCoord_cost {d : ℕ} [NeZero d] (v : Vec d) : ExecCost (sampleCoord v) (6*d+2) := by
  have hh : ExecCost (sampleCoord v) ((2*d : ℕ)+(4*d+2 : ℝ)) := by
    unfold sampleCoord
    apply ExecCost.bind (ExecCost.op _ _)
    intro w
    exact sampleCat_cost w
  apply hh.mono
  push_cast
  linarith
lemma drawSphere_cost (d : ℕ) : ExecCost (drawSphere d) (5*d+2) := by
  intro tape cur cnt
  rw [((drawSphere_correct d cur cnt).1 tape).2]
  push_cast
  linarith
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma lamL_pos (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < lamL d T δ := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : 1 ≤ √(d : ℝ) := by simpa using Real.sqrt_le_sqrt hd'
  have ht2 : (1 : ℝ) ≤ (T : ℝ)^2 := by nlinarith only [ht]
  have hmul : 1 ≤ (T : ℝ)^2*√(d : ℝ) := one_le_mul_of_one_le_of_one_le ht2 hsq
  unfold lamL
  apply Real.log_pos
  rw [lt_div_iff₀ (show 0 < δ/3 by linarith)]
  nlinarith only [hmul,hδ1]

lemma kRound_bounds (P : Consts) (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T)
    (r ω δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    1 ≤ kRound P d T r ω δ t ∧ kRound P d T r ω δ t ≤ d := by
  have hL := lamL_pos d T hd hT δ hδ hδ1
  have hm : 0 < max (etaX d T r ω*r*ω*t) (lamL d T δ) := hL.trans_le (le_max_right _ _)
  have hpos : 0 < P.CL*√(lamL d T δ*max (etaX d T r ω*r*ω*t) (lamL d T δ)) :=
    mul_pos P.CL_pos (Real.sqrt_pos.mpr (mul_pos hL hm))
  unfold kRound
  exact ⟨le_min hd (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'),min_le_left _ _⟩
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def roundBodyCost (d k s : ℕ) (c Q X : ℝ) : ℝ := (k : ℝ)+(((3*k : ℕ) : ℝ)+((4*k+2)+((5*d+2)+(20+((500*(c+1)*Q*X)+(((d+1 : ℕ) : ℝ)+(1+((d : ℝ)+((6*d+2)+(((k : ℝ)*(3*c*s+8))+((k : ℝ)+((3+(3*c+2)*X)+(1+(0))))))))))))))

lemma roundBody_cost_raw {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ ηX B ηy : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c)
    (hT : 1 ≤ T) (idx : ℕ) (hi : idx ≤ T) (st : Alg7State d k)
    (hrep : RepOK M r (st.2.2.map (fun x => x.J)) st.2.1) (hidx : st.2.2.length=idx)
    (hm : RepMode s idx st.2.1) (Q : ℝ) (hqQ : (kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ExecCost (roundBodyProg P acc s ω R r T δ ηX B ηy idx st (prepRepModel M r s idx st.2.1))
      (roundBodyCost d k s c Q (matrixWork d k s T)) := by
  have hd : 1 ≤ d := NeZero.one_le
  have hk : 1 ≤ k := NeZero.one_le
  have hlen : (st.2.2.map (fun x => x.J)).length=idx := by simpa using hidx
  have hq := kRound_bounds P d T hd hT r ω δ hyp.δ_pos hyp.δ_lt (idx+1)
  unfold roundBodyProg roundBodyCost
  dsimp only [scale,softmaxP,nrm,axpy]
  apply ExecCost.bind (ExecCost.op k _)
  intro av
  apply ExecCost.bind (ExecCost.op (3*k) _)
  intro pv
  apply ExecCost.bind (sampleCat_cost pv)
  intro J
  apply ExecCost.bind (drawSphere_cost d)
  intro u
  have hop : ExecCost (op 20 (kRound P d T r ω δ (idx+1))) (20 : ℝ) := by simpa using ExecCost.op 20 _
  apply ExecCost.bind_det hop (ExecDet.op 20 _)
  apply ExecCost.bind (prepared_lanczos_cost hd hk hyp.s_pos hyp.s_le T idx hT hi M acc c hc hyp.spec r (ηX/2)
    (st.2.2.map (fun x => x.J)) st.2.1 hrep hlen hm u _ hq.1 hq.2 Q hqQ)
  intro v
  apply ExecCost.bind (ExecCost.op (d+1) _)
  intro nv
  have hop1 : ExecCost (op 1 (1/nv)) (1 : ℝ) := by simpa using ExecCost.op 1 _
  apply ExecCost.bind hop1
  intro inv
  apply ExecCost.bind (ExecCost.op d _)
  intro ψ
  apply ExecCost.bind (sampleCoord_cost ψ)
  intro I
  apply ExecCost.bind (feedbackProg_cost M acc s c hyp.spec (by positivity) R B ψ I)
  intro cv
  apply ExecCost.bind (ExecCost.op k _)
  intro ell
  apply ExecCost.bind (prepared_pushGain_cost hd hyp.s_pos hyp.s_le T idx hi M acc c hc hyp.spec r st.2.1 hm J)
  intro rep
  have htick : ExecCost (tick 1) (1 : ℝ) := by simpa using ExecCost.tick 1
  apply ExecCost.bind htick
  intro _
  exact ExecCost.pure _
lemma roundBodyCost_bound (d k s : ℕ) (c Q X : ℝ) (hc : 0 ≤ c) (hQ : 1 ≤ Q)
    (hX : 1 ≤ X) (hdX : (d : ℝ) ≤ X) (hs : 1 ≤ s) :
    roundBodyCost d k s c Q X ≤ 1000*(c+1)*(Q*X+d+k*s) := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hks : (k : ℝ) ≤ k*s := by nlinarith only [mul_le_mul_of_nonneg_left hs1 hk0]
  have hx0 : 0 ≤ X := by linarith
  have hqx : X ≤ Q*X := by nlinarith only [mul_le_mul_of_nonneg_right hQ hx0]
  have hqx1 : 1 ≤ Q*X := hX.trans hqx
  have hcx := mul_le_mul_of_nonneg_left hqx hc
  have hcd : 0 ≤ c*d := by positivity
  have hcks : 0 ≤ c*k*s := by positivity
  have hcks' : c*k ≤ c*k*s := by nlinarith only [mul_le_mul_of_nonneg_left hks hc]
  have hcqx : 0 ≤ c*Q*X := by positivity
  have hks0 : 0 ≤ (k : ℝ)*s := by positivity
  unfold roundBodyCost
  push_cast
  nlinarith only [hqx,hqx1,hcx,hcd,hcks,hcks',hcqx,hks0,hks,hdX,hd0]

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
noncomputable def densePotential {d k : ℕ} (s T : ℕ) (c : ℝ) (rep : HRep d k) : ℝ :=
  if rep.dense.isNone then 20*(c+1)*matrixWork d k s T else 0

lemma densePotential_nonneg {d k : ℕ} (s T : ℕ) (c : ℝ) (hc : 0 ≤ c) (rep : HRep d k) :
    0 ≤ densePotential s T c rep := by
  unfold densePotential
  split
  · unfold matrixWork
    positivity
  · exact le_rfl

lemma pushRep_potential {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s T : ℕ)
    (c : ℝ) (rep : HRep d k) (J : Fin k) :
    densePotential s T c (pushRepModel M a rep J)=densePotential s T c rep := by
  cases hd : rep.dense <;> simp [densePotential,pushRepModel,hd]

lemma roundModel_potential {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (c ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ) :
    densePotential s T c (roundModel P M s ω R r T δ ηX B ηy idx st tape cur).2.1=
      densePotential s T c (prepRepModel M r s idx st.2.1) := by
  unfold roundModel
  dsimp only
  exact pushRep_potential M r s T c _ _

lemma prepRepProg_potential_cost {d k s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (T idx : ℕ) (hi : idx ≤ T) (M : Fin k → Mat d) (acc : RowAccess d k)
    (c : ℝ) (hc : 0 ≤ c) (hspec : acc.Spec M s c) (a : ℝ) (hist : List (Fin k))
    (rep : HRep d k) (hrep : RepOK M a hist rep) (hidx : hist.length=idx) (hm : RepMode s idx rep) :
    ExecCost (prepRepProg acc a s idx rep)
      (densePotential s T c rep-densePotential s T c (prepRepModel M a s idx rep)) := by
  by_cases hswitch : rep.dense.isNone ∧ d ≤ s*min idx k
  · have hn : rep.dense=none := Option.isNone_iff_eq_none.mp hswitch.1
    have hpot : densePotential s T c rep-densePotential s T c (prepRepModel M a s idx rep)=
        20*(c+1)*matrixWork d k s T := by
      unfold prepRepModel
      rw [if_pos hswitch]
      simp [densePotential,hn]
    rw [hpot]
    unfold prepRepProg
    rw [if_pos hswitch]
    have hh := ExecCost.bind (crossover_densify_cost hd hs hsd T idx hi M acc c hc hspec a hist rep hrep hidx hm hswitch.1 hswitch.2)
      (fun H => ExecCost.pure ({rep with dense := some H}))
    simpa only [add_zero] using hh
  · have hpot : densePotential s T c rep-densePotential s T c (prepRepModel M a s idx rep)=0 := by
      unfold prepRepModel
      rw [if_neg hswitch]
      exact sub_self _
    rw [hpot]
    unfold prepRepProg
    rw [if_neg hswitch]
    exact ExecCost.pure _
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
def AmortizedStep {σ : Type} (step : ℕ → σ → Prog (ForInStep σ))
    (Inv : ℕ → σ → Prop) (Φ : σ → ℝ) (A : ℝ) (i : ℕ) : Prop :=
  ∀ st,Inv i st → ∀ tape cur cnt,∃ st',
    ((step i st).exec tape cur cnt).1.1=.yield st' ∧ Inv (i+1) st' ∧
      (((step i st).exec tape cur cnt).2 : ℝ)+Φ st' ≤ cnt+Φ st+A

lemma forIn_amortized {σ : Type} (step : ℕ → σ → Prog (ForInStep σ))
    (Inv : ℕ → σ → Prop) (Φ : σ → ℝ) (A : ℝ) (T : ℕ)
    (hs : ∀ i<T,AmortizedStep step Inv Φ A i) (start len : ℕ) (hlen : start+len ≤ T)
    (st : σ) (hInv : Inv start st) (tape : Tape) (cur cnt : ℕ) :
    ∃ st',((forIn (List.range' start len) st step).exec tape cur cnt).1.1=st' ∧
      Inv (start+len) st' ∧
      (((forIn (List.range' start len) st step).exec tape cur cnt).2 : ℝ)+Φ st' ≤ cnt+Φ st+len*A := by
  induction len generalizing start st cur cnt with
  | zero =>
    refine ⟨st,?_,?_,?_⟩
    · simp [exec_pure]
    · simpa using hInv
    · simp [exec_pure]
  | succ len ih =>
    obtain ⟨st1,hst1,hi1,hc1⟩ := hs start (by omega) st hInv tape cur cnt
    let out := (step start st).exec tape cur cnt
    have hh := ih (start+1) (by omega) st1 hi1 out.1.2 out.2
    obtain ⟨st2,hst2,hi2,hc2⟩ := hh
    refine ⟨st2,?_,?_,?_⟩
    · rw [List.range'_succ,List.forIn_cons,exec_bind]
      change ((match out.1.1 with
        | .done st' => pure st'
        | .yield st' => forIn (List.range' (start+1) len) st' step).exec tape out.1.2 out.2).1.1=st2
      rw [hst1]
      exact hst2
    · convert hi2 using 1 <;> omega
    · rw [List.range'_succ,List.forIn_cons,exec_bind]
      change (((match out.1.1 with
        | .done st' => pure st'
        | .yield st' => forIn (List.range' (start+1) len) st' step).exec tape out.1.2 out.2).2 : ℝ)+Φ st2 ≤ _
      rw [hst1]
      simp only [Nat.cast_add,Nat.cast_one]
      dsimp only [out] at hc2
      linarith only [hc1,hc2]
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
structure RoundInv {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s idx : ℕ) (st : Alg7State d k) : Prop where
  rep : RepOK M a (st.2.2.map (fun x => x.J)) st.2.1
  mode : RepMode s idx st.2.1
  length : st.2.2.length=idx

lemma roundInv_initial {d k : ℕ} (M : Fin k → Mat d) (a : ℝ) (s : ℕ) :
    RoundInv M a s 0 (0,⟨0,[],none⟩,[]) := ⟨repOK_initial M a,repMode_initial s,rfl⟩

lemma roundInv_preserved {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (s : ℕ) (ω R r : ℝ) (T : ℕ) (δ ηX B ηy : ℝ)
    (idx : ℕ) (st : Alg7State d k) (tape : Tape) (cur : ℕ) (hInv : RoundInv M r s idx st) :
    RoundInv M r s (idx+1) (roundModel P M s ω R r T δ ηX B ηy idx st tape cur) := by
  constructor
  · exact roundModel_repOK P M s ω R r T δ ηX B ηy idx st tape cur hInv.rep
  · exact roundModel_mode P M s ω R r T δ ηX B ηy idx st tape cur hInv.mode
  · rw [roundModel_length,hInv.length]

lemma algorithmRound_cost {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ ηX B ηy : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (idx : ℕ) (hi : idx ≤ T) (st : Alg7State d k) (hInv : RoundInv M r s idx st)
    (Q : ℝ) (hqQ : (kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ExecCost (alg7Step P acc s ω R r T δ ηX B ηy idx st)
      (roundBodyCost d k s c Q (matrixWork d k s T)+4+densePotential s T c st.2.1-
        densePotential s T c (prepRepModel M r s idx st.2.1)) := by
  have hlen : (st.2.2.map (fun x => x.J)).length=idx := by simpa using hInv.length
  have hp := prepRepProg_potential_cost (NeZero.one_le : 1 ≤ d) hyp.s_pos hyp.s_le T idx hi M acc c hc hyp.spec r
    (st.2.2.map (fun x => x.J)) st.2.1 hInv.rep hlen hInv.mode
  have hb := roundBody_cost_raw P M acc s c ω R r T δ ηX B ηy hyp hc hT idx hi st hInv.rep hInv.length hInv.mode Q hqQ
  have hbody : ExecCost (alg7Step P acc s ω R r T δ ηX B ηy idx st)
      (1+(3+((densePotential s T c st.2.1-densePotential s T c (prepRepModel M r s idx st.2.1))+
        roundBodyCost d k s c Q (matrixWork d k s T)))) := by
    rw [algorithmRound_factor]
    have ht1 : ExecCost (tick 1) (1 : ℝ) := by simpa using ExecCost.tick 1
    have ht3 : ExecCost (tick 3) (3 : ℝ) := by simpa using ExecCost.tick 3
    apply ExecCost.bind ht1
    intro _
    apply ExecCost.bind ht3
    intro _
    apply ExecCost.bind_det hp (prepRepProg_det M acc s c hyp.spec r idx st.2.1)
    exact hb
  apply hbody.mono
  linarith

lemma algorithmRound_amortized {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ ηX B ηy : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (Q : ℝ) (hqQ : ∀ idx<T,(kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ∀ idx<T,AmortizedStep (alg7Step P acc s ω R r T δ ηX B ηy) (RoundInv M r s)
      (fun st => densePotential s T c st.2.1)
      (roundBodyCost d k s c Q (matrixWork d k s T)+4) idx := by
  intro idx hi st hInv tape cur cnt
  refine ⟨roundModel P M s ω R r T δ ηX B ηy idx st tape cur,?_,?_,?_⟩
  · exact congrArg Prod.fst (algorithmRound_sem P M acc s c ω R r T δ ηX B ηy hyp.spec idx st hInv.rep tape cur cnt)
  · exact roundInv_preserved P M s ω R r T δ ηX B ηy idx st tape cur hInv
  · have hh := algorithmRound_cost P M acc s c ω R r T δ ηX B ηy hyp hc hT idx hi.le st hInv Q (hqQ idx hi) tape cur cnt
    dsimp only
    rw [roundModel_potential]
    linarith only [hh]
end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma forIn_alg7_cost {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ ηX B ηy : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (Q : ℝ) (hqQ : ∀ idx<T,(kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ExecCost (forIn (List.range T) (0,⟨0,[],none⟩,[]) (alg7Step P acc s ω R r T δ ηX B ηy))
      ((T : ℝ)*(roundBodyCost d k s c Q (matrixWork d k s T)+4)+20*(c+1)*matrixWork d k s T) := by
  intro tape cur cnt
  have hh := forIn_amortized (alg7Step P acc s ω R r T δ ηX B ηy) (RoundInv M r s)
    (fun st => densePotential s T c st.2.1) (roundBodyCost d k s c Q (matrixWork d k s T)+4) T
    (algorithmRound_amortized P M acc s c ω R r T δ ηX B ηy hyp hc hT Q hqQ)
    0 T (by omega) (0,⟨0,[],none⟩,[]) (roundInv_initial M r s) tape cur cnt
  obtain ⟨st',hval,hInv,hcost⟩ := hh
  rw [← List.range_eq_range'] at hcost
  have hnonneg := densePotential_nonneg s T c hc st'.2.1
  have hzero : densePotential s T c (⟨0,[],none⟩ : HRep d k)=20*(c+1)*matrixWork d k s T := rfl
  rw [hzero] at hcost
  linarith only [hcost,hnonneg]

lemma alg7_cost_raw_expanded {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (Q : ℝ) (hqQ : ∀ idx<T,(kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ExecCost (alg7 P acc s ω R r T δ)
      (32+(T : ℝ)*(roundBodyCost d k s c Q (matrixWork d k s T)+4)+20*(c+1)*matrixWork d k s T) := by
  have hloop := forIn_alg7_cost P M acc s c ω R r T δ
  have hbody : ExecCost (alg7 P acc s ω R r T δ)
      (8+(12+(12+(((T : ℝ)*(roundBodyCost d k s c Q (matrixWork d k s T)+4)+
        20*(c+1)*matrixWork d k s T)+0)))) := by
    unfold alg7
    have h8 : ExecCost (op 8 (etaX d T r ω)) (8 : ℝ) := by simpa using ExecCost.op 8 _
    apply ExecCost.bind h8
    intro ηX
    have h12 : ExecCost (op 12 (clipLevel P k d T R ω δ)) (12 : ℝ) := by simpa using ExecCost.op 12 _
    apply ExecCost.bind h12
    intro B
    have h12' : ExecCost (op 12 (etaY P k d T R ω δ)) (12 : ℝ) := by simpa using ExecCost.op 12 _
    apply ExecCost.bind h12'
    intro ηy
    have hl := hloop ηX B ηy hyp hc hT Q hqQ
    unfold alg7Step at hl
    apply ExecCost.bind hl
    intro st
    exact ExecCost.pure _
  apply hbody.mono
  linarith

lemma raw_cost_scalar (T c Q X d z B : ℝ) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hQ : 1 ≤ Q) (hX : 1 ≤ X) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hB : B ≤ 1000*(c+1)*(Q*X+d+z)) :
    32+T*(B+4)+20*(c+1)*X ≤ 2000*(c+1)*T*(Q*X+d+z) := by
  have hA : 1 ≤ (c+1)*(Q*X+d+z) := by
    have hqx : 1 ≤ Q*X := one_le_mul_of_one_le_of_one_le hQ hX
    nlinarith only [hqx,hd,hz,mul_nonneg hc (show 0 ≤ Q*X+d+z by positivity)]
  have hXA : X ≤ (c+1)*(Q*X+d+z) := by
    have hqx := mul_le_mul_of_nonneg_right hQ (show 0 ≤ X by linarith)
    nlinarith only [hqx,hd,hz,mul_nonneg hc (show 0 ≤ Q*X+d+z by positivity)]
  have hTA : T ≤ T*((c+1)*(Q*X+d+z)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ T by linarith)]
  have hTX : X ≤ T*((c+1)*(Q*X+d+z)) := by
    have hh := mul_le_mul_of_nonneg_right hT (show 0 ≤ (c+1)*(Q*X+d+z) by positivity)
    linarith only [hXA,hh]
  have hTX' : (c+1)*X ≤ (c+1)*T*(Q*X+d+z) := by
    have hqx := mul_le_mul_of_nonneg_right hQ (show 0 ≤ X by linarith)
    have hbase : X ≤ T*(Q*X+d+z) := by
      have hh := mul_le_mul_of_nonneg_right hT (show 0 ≤ Q*X+d+z by positivity)
      nlinarith only [hqx,hd,hz,hh]
    nlinarith only [mul_le_mul_of_nonneg_left hbase (show 0 ≤ c+1 by positivity)]
  have hTB := mul_le_mul_of_nonneg_left hB (show 0 ≤ T by linarith)
  nlinarith only [hTA,hT,hTX',hTB]

lemma alg7_cost_raw {d k : ℕ} [NeZero d] [NeZero k]
    (P : Consts) (M : Fin k → Mat d) (acc : RowAccess d k) (s : ℕ) (c ω R r : ℝ)
    (T : ℕ) (δ : ℝ) (hyp : Alg7Hyp M acc s c ω R r δ) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (Q : ℝ) (hqQ : ∀ idx<T,(kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ExecCost (alg7 P acc s ω R r T δ)
      (2000*(c+1)*T*(Q*matrixWork d k s T+d+k*s)) := by
  have hQ : 1 ≤ Q := by
    have hh := kRound_bounds P d T NeZero.one_le hT r ω δ hyp.δ_pos hyp.δ_lt 1
    have hq1 : (1 : ℝ) ≤ kRound P d T r ω δ 1 := by exact_mod_cast hh.1
    exact hq1.trans (by simpa using hqQ 0 (by omega))
  have hx := matrixWork_ge_dim d k s T NeZero.one_le NeZero.one_le hyp.s_pos hyp.s_le hT
  have hx1 : 1 ≤ matrixWork d k s T := le_trans (by exact_mod_cast (NeZero.one_le : 1 ≤ d)) hx
  apply (alg7_cost_raw_expanded P M acc s c ω R r T δ hyp hc hT Q hqQ).mono
  apply raw_cost_scalar T c Q (matrixWork d k s T) d (k*s)
    (roundBodyCost d k s c Q (matrixWork d k s T)) (by exact_mod_cast hT) hc hQ hx1 (by positivity) (by positivity)
  exact roundBodyCost_bound d k s c Q _ hc hQ hx1 hx hyp.s_pos
end SparseSDP.TwoSided
theorem solution {d k : ℕ} [NeZero d] [NeZero k]
    (P : SparseSDP.TwoSided.Consts) (M : Fin k → SparseSDP.TwoSided.Mat d)
    (acc : SparseSDP.TwoSided.RowAccess d k) (s : ℕ) (c ω R r δ : ℝ) (T : ℕ)
    (hyp : SparseSDP.TwoSided.Alg7Hyp M acc s c ω R r δ) (hT : 1 ≤ T)
    (Q : ℝ) (hQ : ∀ idx<T, (SparseSDP.TwoSided.kRound P d T r ω δ (idx+1) : ℝ) ≤ Q) :
    ∀ (tape : SparseSDP.TwoSided.Tape) (cur cnt : ℕ),
      (((SparseSDP.TwoSided.alg7 P acc s ω R r T δ).exec tape cur cnt).2 : ℝ) ≤
        cnt+2000*(c+1)*T*(Q*((d : ℝ)*s*min (T : ℝ) (min (k : ℝ) ((d : ℝ)/s)))+d+k*s)  := by
  have hh := hyp.spec (0 : Fin k) (0 : Fin d) (fun _ => (0,0)) 0 0
  have hcs : 0 ≤ c*s := (Nat.cast_nonneg _).trans hh.2.1
  have hs : (0 : ℝ) < s := by exact_mod_cast hyp.s_pos
  have hc : 0 ≤ c := by
    by_contra hn
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hs
    linarith
  intro tape cur cnt
  simpa only [SparseSDP.TwoSided.matrixWork] using
    SparseSDP.TwoSided.alg7_cost_raw P M acc s c ω R r T δ hyp hc hT Q hQ tape cur cnt
