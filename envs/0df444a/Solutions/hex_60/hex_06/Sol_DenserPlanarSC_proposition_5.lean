-- Prove2me | solution 1 for DenserPlanarSC.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:42:09.257209+00:00
-- url     : https://prove2.me/submissions/badd832b-990a-4492-9a07-8b83e95e524e

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates
import Definitions.hex_eb.hex_fd.Def_DenserPlanarSC_MANormalForm

set_option autoImplicit false

noncomputable section

open Matrix
open DenserPlanarSC
private abbrev M := Matrix Bool Bool ℂ
private abbrev Code := Bool × Bool × Bool × Bool
private def opt (b : Bool) (A : M) : M := if b then A else 1
private def tailM (v : Code) := v0Mat v.1 v.2.1 v.2.2.1 v.2.2.2

private lemma squareH : gateH * gateH = 1 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by intro e; rw [e] at h; norm_num at h
  ext i j
  cases i <;> cases j <;>
    simp [gateH,Matrix.mul_apply] <;>
    field_simp <;> ring_nf <;> norm_num [h]

private lemma squareS : gateS * gateS = gateZ := by
  ext i j
  cases i <;> cases j <;> simp [gateS,gateZ,Matrix.mul_apply]

private lemma squareX : gateX * gateX = 1 := by
  ext i j
  cases i <;> cases j <;> simp [gateX,Matrix.mul_apply]

private lemma squareZ : gateZ * gateZ = 1 := by
  ext i j
  cases i <;> cases j <;> simp [gateZ,Matrix.mul_apply]

private lemma zx : gateZ * gateX = (-1:ℂ) • (gateX * gateZ) := by
  ext i j
  cases i <;> cases j <;> simp [gateZ,gateX,Matrix.mul_apply]

private lemma zh : gateZ * gateH = gateH * gateX := by
  ext i j
  cases i <;> cases j <;> simp [gateZ,gateX,gateH,Matrix.mul_apply]

private lemma xs : gateX * gateS = (-Complex.I) • (gateS * (gateX * gateZ)) := by
  ext i j
  cases i <;> cases j <;> simp [gateZ,gateX,gateS,Matrix.mul_apply]

private def phase : ℂ := (1 - Complex.I) / Real.sqrt 2
private lemma unitPhase : ‖phase‖ = 1 := by
  have h : ‖(1:ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; norm_num
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_eq_one_iff_eq (by positivity : Real.sqrt 2 ≠ 0)).mpr
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2,
      norm_nonneg ((1:ℂ) - Complex.I)])

private lemma hsh : gateH * gateS * gateH =
    phase • (gateS * gateH * gateS * gateX) := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  ext i j
  cases i <;> cases j <;>
    simp [gateH,gateS,gateX,Matrix.mul_apply,phase] <;>
    field_simp <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

private def Pa (A : M) : Prop :=
  ∃ (z : ℂ) (d e : Bool), ‖z‖ = 1 ∧ A = z • (opt d gateX * opt e gateZ)
private def Suf (A : M) : Prop :=
  ∃ (c : Bool) (P : M), Pa P ∧ A = opt c gateS * P
private def HasForm (A : M) : Prop :=
  ∃ (a b : Bool) (D : M), Suf D ∧ A = opt a gateS * (opt b gateH * D)

private lemma paScale {A : M} {u : ℂ} (hu : ‖u‖ = 1) (h : Pa A) : Pa (u • A) := by
  obtain ⟨z,d,e,hz,rfl⟩ := h
  exact ⟨u*z,d,e,by rw [norm_mul,hu,hz,one_mul],by rw [smul_smul]⟩

private lemma paX {A : M} (h : Pa A) : Pa (gateX * A) := by
  obtain ⟨z,d,e,hz,rfl⟩ := h
  refine ⟨z,!d,e,hz,?_⟩
  cases d <;> simp [opt,← mul_assoc,squareX]

private lemma paZ {A : M} (h : Pa A) : Pa (gateZ * A) := by
  obtain ⟨z,d,e,hz,rfl⟩ := h
  rw [Matrix.mul_smul]
  apply paScale hz
  cases d
  · refine ⟨1,false,!e,norm_one,?_⟩
    cases e <;> simp [opt,squareZ]
  · simp only [opt,if_true]
    rw [← mul_assoc,zx,Matrix.smul_mul]
    apply paScale (by simp)
    refine ⟨1,true,!e,norm_one,?_⟩
    cases e <;> simp [opt,mul_assoc,squareZ]

private lemma sufScale {A : M} {u : ℂ} (hu : ‖u‖ = 1) (h : Suf A) : Suf (u • A) := by
  obtain ⟨c,P,hP,rfl⟩ := h
  exact ⟨c,u • P,paScale hu hP,(Matrix.mul_smul _ _ _).symm⟩

private lemma sufS {A : M} (h : Suf A) : Suf (gateS * A) := by
  obtain ⟨c,P,hP,rfl⟩ := h
  cases c
  · exact ⟨true,P,hP,by simp [opt]⟩
  · exact ⟨false,gateZ * P,paZ hP,by simp [opt,← mul_assoc,squareS]⟩

private lemma sufX {A : M} (h : Suf A) : Suf (gateX * A) := by
  obtain ⟨c,P,hP,rfl⟩ := h
  cases c
  · exact ⟨false,gateX * P,paX hP,by simp [opt]⟩
  · simp only [opt,if_true]
    rw [← mul_assoc,xs,Matrix.smul_mul,mul_assoc,mul_assoc]
    exact sufScale (by simp) ⟨true,_,paX (paZ hP),rfl⟩

private lemma normal (A : M) (h : A ∈ cliffordGroup) : HasForm A := by
  unfold cliffordGroup at h
  induction h using Submonoid.closure_induction_left with
  | one =>
    have p : Pa 1 := ⟨1,false,false,norm_one,by simp [opt]⟩
    exact ⟨false,false,1,⟨false,1,p,by simp [opt]⟩,by simp [opt]⟩
  | mul_left g hg y _ ih =>
    obtain ⟨a,b,D,hd,rfl⟩ := ih
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · cases a
      · exact ⟨false,!b,D,hd,by cases b <;> simp [opt,← mul_assoc,squareH]⟩
      · cases b
        · exact ⟨false,true,_,sufS hd,by simp [opt]⟩
        · refine ⟨true,true,_,sufScale unitPhase (sufS (sufX hd)),?_⟩
          simp only [opt,if_true,← mul_assoc,hsh,Matrix.mul_smul,Matrix.smul_mul]
    · cases a
      · exact ⟨true,b,D,hd,by simp [opt]⟩
      · cases b
        · exact ⟨false,false,_,sufS (sufS hd),by simp [opt]⟩
        · exact ⟨false,true,_,sufX hd,by simp [opt,← mul_assoc,squareS,zh]⟩

private lemma encode (A : M) : ∃ u : Bool × Code, A ∈ cliffordGroup →
    ∃ z : ℂ, ‖z‖ = 1 ∧ A = z • (opt u.1 gateS * tailM u.2) := by
  by_cases ha : A ∈ cliffordGroup
  · obtain ⟨a,b,D,⟨c,P,⟨z,d,e,hz,hp⟩,hd⟩,he⟩ := normal A ha
    refine ⟨(a,b,c,d,e),fun _ => ⟨z,hz,?_⟩⟩
    rw [he,hd,hp]
    simp only [Matrix.mul_smul,tailM,v0Mat,opt,mul_assoc]
  · exact ⟨(false,false,false,false,false),fun h => (ha h).elim⟩

private def frame (i : ℕ) : M := if i % 2 = 1 then 1 else gateH
private def blocks (g : ℕ → Bool) (k : ℕ) : M :=
  ((List.range k).reverse.map fun i => gLetterMat (i+1) (g (i+1))).prod

private lemma blocksSucc (g : ℕ → Bool) (i : ℕ) :
    blocks g (i+1) = gLetterMat (i+1) (g (i+1)) * blocks g i := by
  simp [blocks,List.range_succ]

private lemma frameStep (i : ℕ) (a : Bool) :
    gateT * midLetterMat a * frame i = frame (i+1) * gLetterMat (i+1) a := by
  by_cases hi : i % 2 = 1
  · have hn : (i+1)%2 ≠ 1 := by omega
    cases a <;> simp [frame,midLetterMat,gLetterMat,hi,hn,← mul_assoc,squareH]
  · have hn : (i+1)%2 = 1 := by omega
    cases a <;> simp [frame,midLetterMat,gLetterMat,hi,hn,mul_assoc,squareH]

private lemma topStep (k : ℕ) (a : Fin 3) :
    topLetterMat a * frame k = v1Mat k a := by
  unfold frame v1Mat
  split
  · rw [mul_one]; rfl
  · fin_cases a <;> simp [topLetterMat,gateI,mul_assoc,squareH]

private lemma through (F : MAForm) (u : Bool × Code) (z : ℂ)
    (h : F.W0 = z • (opt u.1 gateS * tailM u.2)) (g : ℕ → Bool)
    (hg : ∀ j, g j = if j = 1 then u.1 else F.midLetter (j-1))
    (i : ℕ) (hi : i < F.k) :
    gateT * F.partialValue i =
      z • (frame (i+1) * blocks g (i+1) * tailM u.2) := by
  induction i with
  | zero =>
    rw [MAForm.partialValue,MAForm.letter,if_pos rfl,h,blocksSucc,hg]
    cases hu : u.1 <;> simp [blocks,frame,gLetterMat,opt,mul_assoc]
  | succ i ih =>
    rw [MAForm.partialValue,MAForm.letter,if_neg (by omega),if_neg (by omega),
      mul_assoc (midLetterMat _) gateT,ih (by omega),Matrix.mul_smul,Matrix.mul_smul,
      blocksSucc g (i+1),hg,if_neg (by omega),Nat.add_sub_cancel]
    simp only [← mul_assoc,frameStep]
theorem solution :
    ∃ (topRule : Bool → Fin 3 → Fin 3) (midRule : Bool → Bool)
      (zeroRule : Matrix Bool Bool ℂ → Bool × (Bool × Bool × Bool × Bool))
      (cliffRule : Matrix Bool Bool ℂ → Fin 3 × (Bool × Bool × Bool × Bool)),
      ∀ F : MAForm, ∃ φ : ℝ,
        F.value = Complex.exp (Complex.I * φ) •
          (if F.k = 0 then
            gFormValue 0 (cliffRule F.W0).1 (fun _ => false) (cliffRule F.W0).2
          else
            gFormValue F.k (topRule (F.k % 2 = 1) F.topLetter)
              (fun i => if i = 1 then (zeroRule F.W0).1 else midRule (F.midLetter (i - 1)))
              (zeroRule F.W0).2) := by
  choose code valid using encode
  let lastRule := fun A : M => ((if (code A).1 then (2 : Fin 3) else 1), (code A).2)
  refine ⟨fun _ t => t, id, code, lastRule, ?_⟩
  intro F
  obtain ⟨z,hz,h⟩ := valid F.W0 F.W0_mem
  refine ⟨z.arg,?_⟩
  have he : Complex.exp (Complex.I * z.arg) = z := by
    rw [mul_comm]
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  rw [he,MAForm.value]
  cases hk : F.k with
  | zero =>
    rw [if_pos rfl,MAForm.partialValue,MAForm.letter,if_pos rfl]
    refine h.trans ?_
    cases hc : (code F.W0).1 <;>
      simp [lastRule,hc,gFormValue,v1Mat,opt,gateI,tailM]
  | succ i =>
    let g := fun j : ℕ => if j = 1 then (code F.W0).1 else F.midLetter (j-1)
    have H := through F (code F.W0) z h g (fun _ => rfl) i (by omega)
    rw [if_neg (by omega),MAForm.partialValue,MAForm.letter,if_neg (by omega),
      if_pos hk.symm,mul_assoc,H,Matrix.mul_smul]
    change z • (topLetterMat F.topLetter * (frame (i+1) * blocks g (i+1) *
      tailM (code F.W0).2)) = z • (v1Mat (i+1) F.topLetter * blocks g (i+1) *
      tailM (code F.W0).2)
    rw [← mul_assoc,← mul_assoc,topStep]
