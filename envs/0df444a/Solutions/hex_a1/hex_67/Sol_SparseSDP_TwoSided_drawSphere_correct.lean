-- Prove2me | solution 1 for SparseSDP.TwoSided.drawSphere_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:49:50.838832+00:00
-- url     : https://prove2.me/submissions/479faaa3-9a2b-4831-b0eb-feb26fec456d

import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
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

open SparseSDP.TwoSided
theorem solution (d cur cnt : ℕ) :
    (∀ tape : SparseSDP.TwoSided.Tape,
      ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.2 = cur + d ∧
      ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).2 = cnt + 5 * d + 2) ∧
    SparseSDP.TwoSided.tapeLaw.map
      (fun tape => ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.1) =
      SparseSDP.TwoSided.sphereLaw d ∧
    (d ≠ 0 → SparseSDP.TwoSided.tapeLaw
      {tape | l2 (((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.1) ≠ 1} = 0)  := by
  constructor
  · intro tape
    rw [SparseSDP.TwoSided.exec_drawSphere]
    exact ⟨rfl, rfl⟩
  constructor
  · simp_rw [SparseSDP.TwoSided.exec_drawSphere]
    exact SparseSDP.TwoSided.normalized_gaussianBlock_map d cur
  · intro hd
    letI : NeZero d := ⟨hd⟩
    simp_rw [SparseSDP.TwoSided.exec_drawSphere]
    have hm := SparseSDP.TwoSided.normalized_gaussianBlock_map d cur
    have hs : MeasurableSet {v : SparseSDP.TwoSided.Vec d | l2 v ≠ 1} :=
      (measurableSet_eq_fun (SparseSDP.TwoSided.measurable_l2 d) measurable_const).compl
    have hu := SparseSDP.TwoSided.sphereLaw_unit d
    rw [← hm] at hu
    have hmap := Measure.map_apply (μ := SparseSDP.TwoSided.tapeLaw)
      ((SparseSDP.TwoSided.measurable_sphereNormalize d).comp
        (SparseSDP.TwoSided.measurable_gaussianBlock d cur)) hs
    change SparseSDP.TwoSided.tapeLaw.map
      (fun tape => SparseSDP.TwoSided.sphereNormalize (SparseSDP.TwoSided.gaussianBlock d cur tape))
      {v | l2 v ≠ 1} = _ at hmap
    rw [hmap] at hu
    exact hu
