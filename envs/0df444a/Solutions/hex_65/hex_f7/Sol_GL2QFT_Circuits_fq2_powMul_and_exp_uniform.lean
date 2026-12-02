-- Prove2me | solution 1 for GL2QFT.Circuits.fq2_powMul_and_exp_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T12:58:24.480755+00:00
-- url     : https://prove2.me/submissions/ef8a1f9c-8710-473a-b79a-f827320839f0

import Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram
import Theorems.hex_12.hex_37.Thm_GL2QFT_Circuits_quadraticPowerProgram_correct
import Theorems.hex_2f.hex_c6.Thm_GL2QFT_Circuits_quadraticPowerProgram_uniform
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.QuadraticPowerProgram
namespace QuadraticPowerReductionRL

lemma eval_coords (D : FieldData) (z : D.Fq2) : eval D (coords D z)=z := (quadraticPowerProgram_correct D).1 z
lemma coords_eval (D : FieldData) (p : Pair D) : coords D (eval D p)=p := (quadraticPowerProgram_correct D).2.1 p
lemma pairCode_eval (D : FieldData) (p : Pair D) : pairCode D p=fq2Code D (eval D p) :=
  (quadraticPowerProgram_correct D).2.2.1 p
lemma pm_correct (D : FieldData) (x : PMNative D) : pm D (pmCoords D x)=pmOutCoords D (pmNative D x) :=
  (quadraticPowerProgram_correct D).2.2.2.1 x
lemma es_correct (D : FieldData) (x : ESNative D) : es D (esCoords D x)=esCoords D (esNative D x) :=
  (quadraticPowerProgram_correct D).2.2.2.2 x

def pmLift (D : FieldData) (p : PMInput D) : PMNative D := (eval D p.1,p.2)
def esLift (D : FieldData) (p : ESInput D) : ESNative D := (eval D p.1,p.2)
def pmOutLift (D : FieldData) (p : PMInput D×Pair D) : PMNative D×D.Fq2 := (pmLift D p.1,eval D p.2)

lemma pm_left (D : FieldData) (x : PMNative D) : pmLift D (pmCoords D x)=x := by
  simp [pmLift,pmCoords,eval_coords]
lemma pm_right (D : FieldData) (p : PMInput D) : pmCoords D (pmLift D p)=p := by
  simp [pmLift,pmCoords,coords_eval]
lemma es_left (D : FieldData) (x : ESNative D) : esLift D (esCoords D x)=x := by
  simp [esLift,esCoords,eval_coords]
lemma es_right (D : FieldData) (p : ESInput D) : esCoords D (esLift D p)=p := by
  simp [esLift,esCoords,coords_eval]
lemma out_left (D : FieldData) (x : PMNative D×D.Fq2) : pmOutLift D (pmOutCoords D x)=x := by
  simp [pmOutLift,pmOutCoords,pm_left,eval_coords]
lemma out_right (D : FieldData) (p : PMInput D×Pair D) : pmOutCoords D (pmOutLift D p)=p := by
  simp [pmOutLift,pmOutCoords,pm_right,coords_eval]

lemma pm_inj (D : FieldData) : Function.Injective (pmCoords D) := by
  intro x y h
  have he:=congrArg (pmLift D) h
  simpa only [pm_left] using he
lemma es_inj (D : FieldData) : Function.Injective (esCoords D) := by
  intro x y h
  have he:=congrArg (esLift D) h
  simpa only [es_left] using he
lemma out_inj (D : FieldData) : Function.Injective (pmOutCoords D) := by
  intro x y h
  have he:=congrArg (pmOutLift D) h
  simpa only [out_left] using he
lemma es_surj (D : FieldData) : Function.Surjective (esCoords D) := fun p=>⟨esLift D p,es_right D p⟩
lemma out_surj (D : FieldData) : Function.Surjective (pmOutCoords D) := fun p=>⟨pmOutLift D p,out_right D p⟩

lemma pm_in_code (D : FieldData) (x : PMNative D) :
    pmInCode D (pmCoords D x)=appendCode (fq2Code D)
      (appendCode (zmodCode D.labW (D.q^2-1)) (zmodCode D.labW (D.q^2-1))) x := by
  rcases x with ⟨z,e⟩
  simp only [pmInCode,pmCoords,appendCode]
  rw [pairCode_eval,eval_coords]

lemma pm_out_code (D : FieldData) (y : PMNative D×D.Fq2) :
    pmOutCode D (pmOutCoords D y)=appendCode
      (appendCode (fq2Code D) (appendCode (zmodCode D.labW (D.q^2-1)) (zmodCode D.labW (D.q^2-1))))
      (fq2Code D) y := by
  rcases y with ⟨x,z⟩
  simp only [pmOutCode,pmOutCoords,appendCode]
  rw [pm_in_code,pairCode_eval,eval_coords]
  rfl

lemma es_code (D : FieldData) (x : ESNative D) :
    esCode D (esCoords D x)=appendCode (fq2Code D) (zmodCode D.labW (D.q^2-1)) x := by
  rcases x with ⟨z,e⟩
  simp only [esCode,esCoords,appendCode]
  rw [pairCode_eval,eval_coords]

lemma perm_relabel {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq B] [DecidableEq E] (i : A→C) (j : B→E) (f : A→B) (g : C→E)
    (hj : Function.Injective j) (hf : ∀ x,g (i x)=j (f x)) :
    (permMat g).submatrix j i=permMat f := by
  ext y x
  simp only [Matrix.submatrix_apply,permMat,Matrix.of_apply,hf,hj.eq_iff]

lemma codes_on_P {P : FieldData→Prop} {X Y : FieldData→Type}
    [∀ D,Fintype (X D)] [∀ D,Fintype (Y D)] {wi wo : FieldData→ℕ}
    {ci ci' : ∀ D,X D→Qubits (wi D)} {co co' : ∀ D,Y D→Qubits (wo D)}
    {M : ∀ D,Matrix (Y D) (X D) ℂ} (h : UniformlyImplementsOn P ci co M)
    (hi : ∀ D,P D→ci D=ci' D) (ho : ∀ D,P D→co D=co' D) : UniformlyImplementsOn P ci' co' M := by
  obtain ⟨ws,cs,f,c,hf,hp,hl,ha⟩:=h
  refine ⟨ws,cs,f,c,hf,hp,hl,?_⟩
  intro D hD k
  have h:=ha D hD k
  rw [hi D hD,ho D hD] at h
  exact h

end QuadraticPowerReductionRL
open QuadraticPowerReductionRL

theorem solution :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fq2Code D)
        (appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1))))
      (fun D => appendCode
        (appendCode (fq2Code D)
          (appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1))))
        (fq2Code D))
      (fun D => permMat fun p : D.Fq2 × (D.Lab2 × D.Lab2) => (p, D.h ^ p.2.1.val * p.1 ^ p.2.2.val)) ∧
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (fq2Code D) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => appendCode (fq2Code D) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => permMat fun p : D.Fq2 × D.Lab2 => (p.1 - D.h ^ p.2.val, p.2)) := by
  obtain ⟨hp,he⟩:=quadraticPowerProgram_uniform
  constructor
  · have hr:=uniformlyImplementsOn_restrict pmCoords pmOutCoords hp (fun D _=>pm_inj D) (fun D _=>out_inj D) (by
      intro D _ x y hy
      obtain ⟨y',rfl⟩:=out_surj D y
      exact False.elim (hy y' rfl))
    have hm:=uniformlyImplementsOn_eq (Φ':=fun D=>permMat (pmNative D)) hr (by
      intro D _
      exact perm_relabel (pmCoords D) (pmOutCoords D) (pmNative D) (pm D) (out_inj D) (pm_correct D))
    exact codes_on_P hm (fun D _=>funext (pm_in_code D)) (fun D _=>funext (pm_out_code D))
  · have hr:=uniformlyImplementsOn_restrict esCoords esCoords he (fun D _=>es_inj D) (fun D _=>es_inj D) (by
      intro D _ x y hy
      obtain ⟨y',rfl⟩:=es_surj D y
      exact False.elim (hy y' rfl))
    have hm:=uniformlyImplementsOn_eq (Φ':=fun D=>permMat (esNative D)) hr (by
      intro D _
      exact perm_relabel (esCoords D) (esCoords D) (esNative D) (es D) (es_inj D) (es_correct D))
    exact codes_on_P hm (fun D _=>funext (es_code D)) (fun D _=>funext (es_code D))
