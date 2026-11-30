-- Prove2me | solution 1 for OmittedAffineFiber.sharp_parity_bias
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:32:46.042238+00:00
-- url     : https://prove2.me/submissions/125ad8a1-d032-4a4c-815c-365404efe7da

import Definitions.hex_7f.hex_df.Def_B66P0505

open OmittedAffineFiber

section
variable {X Q : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Q] [Fintype Q]

private theorem obstruction (f : X →+ Q) (hf : Function.Surjective f) (a : Q) (p : X → ℝ)
    (hp : admissible f a p) (hq : 1 < Fintype.card Q) :
    ∃ χ : AddChar X ℂ, χ ≠ 0 ∧ 1/((Fintype.card Q:ℝ)-1) ≤ ‖bias p χ‖ := by
  classical
  let C := AddChar Q ℂ
  let term (ψ : C) := ψ (-a) * bias p (ψ.compAddMonoidHom f)
  have total : (∑ ψ : C, term ψ) = 0 := by
    have exp (ψ : C) : term ψ = ∑ x, (p x : ℂ)*ψ (f x-a) := by
      unfold term bias; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [sub_eq_add_neg,AddChar.map_add_eq_mul]; simp only [AddChar.compAddMonoidHom_apply]; ring
    simp_rw [exp]; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro x _
    rw [←Finset.mul_sum,AddChar.sum_apply_eq_ite]; by_cases h : f x=a
    · simp [hp.2.2 x h]
    · simp [sub_ne_zero.mpr h]
  have zero : term 0 = 1 := by
    have h : (∑ x, (p x : ℂ)) = 1 := by exact_mod_cast hp.2.1
    change ((0 : AddChar Q ℂ) (-a)) * ∑ x, (p x : ℂ) * (0 : AddChar Q ℂ) (f x) = 1
    simpa using h
  let S := (Finset.univ : Finset C).erase 0
  have val : (∑ ψ ∈ S, term ψ) = -1 := by
    have h := Finset.sum_erase_add (s:=(Finset.univ : Finset C)) term (Finset.mem_univ 0)
    change (∑ ψ ∈ S, term ψ) + term 0 = ∑ ψ, term ψ at h
    rw [total,zero] at h; linear_combination h
  have sz : S.card = Fintype.card Q - 1 := by simp [S,C]
  have cardR : (S.card:ℝ) = (Fintype.card Q:ℝ)-1 := by rw [sz,Nat.cast_sub (by omega),Nat.cast_one]
  have sp : 0 < S.card := by omega
  have qp : 0 < (Fintype.card Q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq)
  by_contra! no
  have small (ψ : C) (h : ψ ∈ S) : ‖term ψ‖ < 1/((Fintype.card Q:ℝ)-1) := by
    have nz : ψ ≠ 0 := (Finset.mem_erase.mp h).1
    have pull : ψ.compAddMonoidHom f ≠ 0 := by
      intro hh; apply nz; apply AddChar.compAddMonoidHom_injective_left f hf
      exact hh.trans (show (0:AddChar X ℂ) = (0:AddChar Q ℂ).compAddMonoidHom f by ext; simp)
    have nrm : ‖ψ (-a)‖ = 1 := AddChar.norm_apply (ψ : AddChar Q ℂ) (-a)
    simpa only [term,norm_mul,nrm,one_mul] using no _ pull
  have strict := Finset.sum_lt_sum (fun i hi => (small i hi).le)
    (show ∃ j ∈ S, ‖term j‖ < 1 / ((Fintype.card Q:ℝ)-1) from
      (Finset.card_pos.mp sp).elim (fun j hj => ⟨j,hj,small j hj⟩))
  have one : (∑ _ψ ∈ S, 1 / ((Fintype.card Q:ℝ)-1)) = 1 := by simp [cardR,qp.ne']
  rw [one] at strict
  have h := norm_sum_le S term; rw [val] at h; simpa using (lt_of_le_of_lt h strict)

private theorem equalityCase (f : X →+ Q) (hf : Function.Surjective f) (a : Q) (hq : 1 < Fintype.card Q) :
    admissible f a (uniform f a) ∧ ∀ χ : AddChar X ℂ, χ ≠ 0 → ‖bias (uniform f a) χ‖ ≤ 1/((Fintype.card Q:ℝ)-1) := by
  classical
  let S := fiber f a
  have fsize (v : Q) : (fiber f v).card = Fintype.card f.ker := by
    let e : ↥(fiber f v) ≃ ↥(f ⁻¹' {v}) := Equiv.subtypeEquivRight (fun x => by simp [fiber])
    simpa using Fintype.card_congr (e.trans (AddMonoidHom.fiberEquivKerOfSurjective hf v))
  have total : Fintype.card X = Fintype.card Q * S.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f:=f) (s:=Finset.univ) (t:=Finset.univ) (fun x _ => Finset.mem_univ (f x))
    change Fintype.card X = ∑ v, (fiber f v).card at h
    simpa [fsize,S] using h
  have positive : 0 < S.card := by rw [fsize]; exact Fintype.card_pos
  have csize : ((Sᶜ.card):ℝ) = ((Fintype.card Q:ℝ)-1)*S.card := by
    have all : Sᶜ.card + S.card = Fintype.card X := by simp
    have h : (Sᶜ.card:ℝ) + S.card = (Fintype.card Q:ℝ)*S.card := by exact_mod_cast all.trans total
    linarith
  have qp : 0 < (Fintype.card Q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hq)
  have cp : (0:ℝ)<Sᶜ.card := by rw [csize]; exact mul_pos qp (by exact_mod_cast positive)
  constructor
  · refine ⟨fun x => ?_,?_,?_⟩
    · unfold uniform; split_ifs <;> positivity
    · change (∑ x : X, if x ∈ Sᶜ then ((Sᶜ.card:ℝ))⁻¹ else 0) = 1
      rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ cp.ne']
    · intro x hx; simp [uniform,fiber,hx]
  · intro χ ne
    have htotal := (AddChar.sum_eq_zero_iff_ne_zero (ψ:=χ)).2 ne
    have eq : (∑ x ∈ Sᶜ, χ x) = -(∑ x ∈ S, χ x) := by
      have h := Finset.sum_add_sum_compl S (fun x => χ x); rw [htotal] at h; linear_combination h
    have upper : ‖∑ x ∈ Sᶜ, χ x‖ ≤ (S.card:ℝ) := by
      rw [eq,norm_neg]; simpa [AddChar.norm_apply] using norm_sum_le S (fun x => χ x)
    have simpBias : bias (uniform f a) χ = (∑ x ∈ Sᶜ, χ x)/(Sᶜ.card:ℂ) := by
      unfold bias
      change (∑ x : X, ((if x ∈ Sᶜ then ((Sᶜ.card:ℝ))⁻¹ else 0 : ℝ) : ℂ)*χ x) = _
      simp only [apply_ite,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      rw [←Finset.mul_sum]; ring
    rw [simpBias,norm_div,Complex.norm_natCast]
    apply (div_le_div_iff₀ cp qp).2
    rw [one_mul,csize]; simpa [mul_comm] using mul_le_mul_of_nonneg_right upper qp.le
end

theorem solution {X : Type} [AddCommGroup X] [Fintype X] [Module (ZMod 2) X]
    (c : Nat) (hc : 0<c) (f : X →ₗ[ZMod 2] (Fin c → ZMod 2)) (hf : Function.Surjective f) (a : Fin c → ZMod 2) :
    (∀ p : X → ℝ, OmittedAffineFiber.admissible f.toAddMonoidHom a p →
      ∃ χ : AddChar X ℂ, χ ≠ 0 ∧ 1/((2:ℝ)^c-1) ≤ ‖OmittedAffineFiber.bias p χ‖) ∧
    OmittedAffineFiber.admissible f.toAddMonoidHom a (OmittedAffineFiber.uniform f.toAddMonoidHom a) ∧
      ∀ χ : AddChar X ℂ, χ ≠ 0 → ‖OmittedAffineFiber.bias (OmittedAffineFiber.uniform f.toAddMonoidHom a) χ‖ ≤ 1/((2:ℝ)^c-1) := by
  have card : Fintype.card (Fin c → ZMod 2) = 2^c := by simp [ZMod.card]
  have greater : 1 < Fintype.card (Fin c → ZMod 2) := by rw [card]; exact Nat.one_lt_pow hc.ne' (by decide)
  have cast : (Fintype.card (Fin c → ZMod 2):ℝ) = 2^c := by exact_mod_cast card
  refine ⟨fun p hp => ?_,?_⟩
  · simpa only [cast] using obstruction f.toAddMonoidHom hf a p hp greater
  · simpa only [cast] using equalityCase f.toAddMonoidHom hf a greater
