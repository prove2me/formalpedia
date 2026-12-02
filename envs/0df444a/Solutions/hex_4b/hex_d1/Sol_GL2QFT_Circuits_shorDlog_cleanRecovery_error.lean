-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_cleanRecovery_error
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T14:44:41.286764+00:00
-- url     : https://prove2.me/submissions/d6662285-50ad-4790-9f8f-d98b13b093d6

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves


set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace ShorCleanSemanticsRL

variable {A K X : Type} [Fintype A] [Fintype K] [Fintype X]


lemma norm_sq_fiber (v : EuclideanSpace ℂ (A×K)) : ‖v‖^2=∑ a,‖fiber v a‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,fiber,WithLp.ofLp_toLp]

lemma fiber_lift (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (A×K)) (a : A) : fiber (liftUnitary u v) a=u (fiber v a) := by
  rfl

lemma lift_norm (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K) (v : EuclideanSpace ℂ (A×K)) :
    ‖liftUnitary u v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_fiber,fiber_lift,u.norm_map]

lemma lift_sub (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K) (v w : EuclideanSpace ℂ (A×K)) :
    liftUnitary u (v-w)=liftUnitary u v-liftUnitary u w := by
  have hf : ∀ a,fiber (v-w) a=fiber v a-fiber w a := fun _=>rfl
  apply WithLp.ofLp_injective
  funext p
  simp only [liftUnitary,WithLp.ofLp_toLp,hf,map_sub,PiLp.sub_apply]

lemma fiber_slot (a b : A) (v : EuclideanSpace ℂ K) : fiber (slot b v) a=if a=b then v else 0 := by
  by_cases h : a=b <;> apply WithLp.ofLp_injective <;> funext k <;> simp [fiber,slot,h]

lemma lift_slot (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K) (a : A) (v : EuclideanSpace ℂ K) :
    liftUnitary u (slot a v)=slot a (u v) := by
  apply WithLp.ofLp_injective
  funext p
  change u (fiber (slot a v) p.1) p.2=(if p.1=a then (u v) p.2 else 0)
  rw [fiber_slot]
  by_cases h : p.1=a <;> simp [h]

lemma graph_error_sq (read : K→A) (a : A) (v : EuclideanSpace ℂ K) :
    ‖graph read v-slot a v‖^2=2*badMass read a v := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm,badMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : read k=a
  · simp [graph,slot,badMass,h]
  · have hh : ∀ b : A,‖(if b=read k then v k else 0)-(if b=a then v k else 0)‖^2=
        (if b=read k then ‖v k‖^2 else 0)+(if b=a then ‖v k‖^2 else 0) := by
      intro b
      by_cases h1 : b=read k <;> by_cases h2 : b=a <;> simp_all
    simp only [graph,slot,PiLp.sub_apply,WithLp.ofLp_toLp]
    simp_rw [hh]
    simp [badMass,h,Finset.sum_add_distrib,two_mul]

lemma clean_error_sq (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K)
    (read : K→A) (i : K) (a : A) :
    ‖clean u read i-slot a (basis i)‖^2=2*badMass read a (u (basis i)) := by
  have htarget : liftUnitary u.symm (slot a (u (basis i)))=slot a (basis i) := by rw [lift_slot,u.symm_apply_apply]
  rw [clean,←htarget,←lift_sub,lift_norm,graph_error_sq]

lemma clean_error_bound (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K)
    (read : K→A) (i : K) (a : A) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : 2*badMass read a (u (basis i)) ≤ ε^2) :
    ‖clean u read i-slot a (basis i)‖ ≤ ε := by
  have h := clean_error_sq u read i a
  nlinarith [norm_nonneg (clean u read i-slot a (basis i))]

-- Keeping a coherent reference register prevents dimension-dependent loss.


lemma controlled_norm_sq (ψ : EuclideanSpace ℂ X) (v : X→EuclideanSpace ℂ K) :
    ‖controlled ψ v‖^2=∑ x,‖ψ x‖^2*‖v x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,controlled,WithLp.ofLp_toLp,norm_mul,mul_pow,Finset.mul_sum]

lemma controlled_sub (ψ : EuclideanSpace ℂ X) (v w : X→EuclideanSpace ℂ K) :
    controlled ψ (fun x=>v x-w x)=controlled ψ v-controlled ψ w := by
  apply WithLp.ofLp_injective
  funext p
  simp [controlled,mul_sub]

lemma controlled_bound (ψ : EuclideanSpace ℂ X) (v : X→EuclideanSpace ℂ K)
    (ε : ℝ) (hε : 0 ≤ ε) (hv : ∀ x,‖v x‖ ≤ ε) : ‖controlled ψ v‖ ≤ ε*‖ψ‖ := by
  have hsq : ‖controlled ψ v‖^2 ≤ (ε*‖ψ‖)^2 := by
    rw [controlled_norm_sq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [mul_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv x) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (controlled ψ v),norm_nonneg ψ,mul_nonneg hε (norm_nonneg ψ)]

lemma coherent_clean_error (u : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K)
    (read : K→A) (i : X→K) (f : X→A) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : ∀ x,2*badMass read (f x) (u (basis (i x))) ≤ ε^2) (ψ : EuclideanSpace ℂ X) :
    ‖controlled ψ (fun x=>clean u read (i x))-controlled ψ (fun x=>slot (f x) (basis (i x)))‖ ≤ ε*‖ψ‖ := by
  rw [←controlled_sub]
  exact controlled_bound ψ _ ε hε (fun x=>clean_error_bound u read (i x) (f x) ε hε (hbad x))

end ShorCleanSemanticsRL

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open ShorCleanSemanticsRL
namespace ShorCleanCodesRL

variable {T R X : Type} [Fintype T] [Fintype R] [Fintype X]


lemma push_at (e : T→R) (he : Function.Injective e) (v : EuclideanSpace ℂ T) (t : T) :
    push e v (e t)=v t := by simp [push,he.eq_iff]
lemma push_out (e : T→R) (v : EuclideanSpace ℂ T) (r : R) (hr : r∉Finset.univ.image e) :
    push e v r=0 := by
  have hn : ∀ t,e t≠r := by intro t ht; exact hr (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)
  simp [push,hn]

lemma push_norm (e : T→R) (he : Function.Injective e) (v : EuclideanSpace ℂ T) : ‖push e v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  calc
    (∑ r : R,‖push e v r‖^2) = (∑ r ∈ Finset.univ.image e, ‖push e v r‖^2) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r hr hr'
      rw [push_out e v r hr',norm_zero,zero_pow (by decide : 2≠0)]
    _ =∑ t : T,‖push e v (e t)‖^2 := Finset.sum_image (fun _ _ _ _ h=>he h)
    _ =_ := by simp only [push_at e he]

lemma push_sub (e : T→R) (v w : EuclideanSpace ℂ T) : push e (v-w)=push e v-push e w := by
  apply WithLp.ofLp_injective
  funext r
  simp only [push,WithLp.ofLp_toLp,PiLp.sub_apply]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> simp

lemma push_controlled_slot {A K : Type} [Fintype A] [Fintype K]
    (e : X×(A×K)→R) (ψ : EuclideanSpace ℂ X) (f : X→A) (i : X→K) :
    push e (ShorCleanSemanticsRL.controlled ψ (fun x=>slot (f x) (basis (i x))))=
      push (fun x=>e (x,f x,i x)) ψ := by
  apply WithLp.ofLp_injective
  funext r
  simp only [push,ShorCleanSemanticsRL.controlled,slot,basis,ket,EuclideanSpace.single_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro x hx
  have hh : ∀ a : A,∀ k : K,
      (if e (x,a,k)=r then if a=f x then if k=i x then ψ x else 0 else 0 else 0)=
      (if a=f x then if k=i x then if e (x,a,k)=r then ψ x else 0 else 0 else 0) := by
    intro a k
    split_ifs <;> rfl
  simp_rw [hh]
  simp

-- Preserve the input reference, copy the answer, and clear the copied input word.


lemma append_left_inj {m n : ℕ} {a a' : Qubits m} {b b' : Qubits n}
    (h : Fin.append a b=Fin.append a' b') : a=a' := by
  funext i
  have hh := congrFun h (Fin.castAdd n i)
  simpa only [Fin.append_left] using hh
lemma append_right_inj {m n : ℕ} {a a' : Qubits m} {b b' : Qubits n}
    (h : Fin.append a b=Fin.append a' b') : b=b' := by
  funext i
  have hh := congrFun h (Fin.natAdd m i)
  simpa only [Fin.append_right] using hh

lemma nativeCode_inj {m W w : ℕ} (cx : X→Qubits m) (hcx : Function.Injective cx) :
    Function.Injective (nativeCode (W:=W) (w:=w) cx) := by
  rintro ⟨x,a,k⟩ ⟨x',a',k'⟩ h
  have hxx := hcx (append_left_inj h)
  change x=x' at hxx
  subst x'
  have htail := append_right_inj h
  have haa := append_left_inj htail
  have hkk := append_right_inj htail
  have hks : k=k' := by
    funext j
    have hh := congrFun hkk j
    exact Bool.xor_left_inj.mp hh
  exact Prod.ext rfl (Prod.ext haa hks)

lemma nativeCode_ideal {m W w : ℕ} (cx : X→Qubits m) (x : X) (a : Qubits W) :
    nativeCode cx (x,a,padTo w (cx x))=padTo (m+(W+w)) (appendCode cx id (x,a)) := by
  have hz : (fun j : Fin w=>xor (padTo w (cx x) j) (padTo w (cx x) j))=(fun _=>false) := by
    funext j; simp
  rw [nativeCode,hz]
  funext j
  refine Fin.addCases (fun jm=>?_) (fun jt=>?_) j
  · have hh : jm.val < m+W := by omega
    simp only [padTo,Fin.coe_castAdd,dif_pos hh,appendCode,id_eq,Fin.append_left]
    change cx x jm=Fin.append (cx x) a (Fin.castAdd W jm)
    exact (Fin.append_left _ _ _).symm
  · refine Fin.addCases (fun ja=>?_) (fun jw=>?_) jt
    · have hh : m+ja.val < m+W := by omega
      simp only [padTo,Fin.coe_natAdd,Fin.coe_castAdd,dif_pos hh,appendCode,id_eq,Fin.append_right,Fin.append_left]
      change a ja=Fin.append (cx x) a (Fin.natAdd m ja)
      exact (Fin.append_right _ _ _).symm
    · simp [padTo,Fin.append_right,show ¬m+(W+jw.val) < m+W by omega]

lemma native_clean_error {m W w : ℕ} (cx : X→Qubits m) (hcx : Function.Injective cx)
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w)) (hw : W ≤ w)
    (f : X→Qubits W) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : ∀ x,2*badMass (readOut hw) (f x) (u (basis (padTo w (cx x)))) ≤ ε^2)
    (ψ : EuclideanSpace ℂ X) :
    ‖push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ (fun x=>clean u (readOut hw) (padTo w (cx x))))-
      embedVec (fun x=>padTo (m+(W+w)) (appendCode cx id (x,f x))) ψ‖ ≤ ε*‖ψ‖ := by
  have hout : push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ (fun x=>slot (f x) (basis (padTo w (cx x)))))=
      embedVec (fun x=>padTo (m+(W+w)) (appendCode cx id (x,f x))) ψ := by
    rw [push_controlled_slot]
    simp only [nativeCode_ideal,push,embedVec]
  rw [←hout,←push_sub,push_norm _ (nativeCode_inj cx hcx)]
  exact coherent_clean_error u (readOut hw) (fun x=>padTo w (cx x)) f ε hε hbad ψ

end ShorCleanCodesRL
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem solution
    {X : Type} [Fintype X] {m W w : ℕ} (cx : X→Qubits m) (hcx : Function.Injective cx)
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w)) (hw : W ≤ w)
    (f : X→Qubits W) (ε : ℝ) (hε : 0 ≤ ε)
    (hbad : ∀ x,2*badMass (readOut hw) (f x) (u (basis (padTo w (cx x)))) ≤ ε^2)
    (ψ : EuclideanSpace ℂ X) :
    ‖push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ (fun x=>clean u (readOut hw) (padTo w (cx x))))-
      embedVec (fun x=>padTo (m+(W+w)) (appendCode cx id (x,f x))) ψ‖ ≤ ε*‖ψ‖ := by
  exact ShorCleanCodesRL.native_clean_error cx hcx u hw f ε hε hbad ψ
