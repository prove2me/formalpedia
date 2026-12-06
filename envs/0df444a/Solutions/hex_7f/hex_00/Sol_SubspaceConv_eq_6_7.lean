-- Prove2me | solution 1 for SubspaceConv.eq_6_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:43:04.50527+00:00
-- url     : https://prove2.me/submissions/c5a6a855-0891-406b-ace0-1279bfe539ad

import Mathlib
import Definitions.hex_ed.hex_30.Def_SubspaceConv_annih
import Definitions.hex_71.hex_55.Def_SubspaceConv_fourier

namespace SubspaceConv

namespace E67

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

theorem eval_mk (B : Submodule F (Fin d → F)) (lam : annih B) (x : Fin d → F) :
    annihEval lam (Submodule.Quotient.mk x) = dotProduct lam.1 x := by
  simp [annihEval, dotProductEquiv_apply_apply]

/-- The annihilator as a submodule. -/
noncomputable def Asub (B : Submodule F (Fin d → F)) : Submodule F (Fin d → F) :=
  B.dualAnnihilator.comap (dotProductEquiv F (Fin d)).toLinearMap

theorem mem_Asub (B : Submodule F (Fin d → F)) (lam : Fin d → F) :
    lam ∈ Asub B ↔ ∀ b ∈ B, dotProduct lam b = 0 := by
  unfold Asub
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  simp [dotProductEquiv_apply_apply]

theorem finrank_Asub (B : Submodule F (Fin d → F)) :
    Module.finrank F (Asub B) = d - Module.finrank F B := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  rw [Module.finrank_fin_fun] at h1
  have h2 : Module.finrank F (Asub B) = Module.finrank F B.dualAnnihilator := by
    unfold Asub
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  omega

theorem card_annih (B : Submodule F (Fin d → F)) :
    Fintype.card (annih B) = Fintype.card F ^ (d - Module.finrank F B) := by
  have e : annih B ≃ Asub B := Equiv.subtypeEquivRight (fun lam => (mem_Asub B lam).symm)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F),
    finrank_Asub, Nat.card_eq_fintype_card]

theorem card_quot (B : Submodule F (Fin d → F)) :
    Nat.card ((Fin d → F) ⧸ B) = Fintype.card F ^ (d - Module.finrank F B) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have := Submodule.finrank_quotient_add_finrank B
  rw [Module.finrank_fin_fun] at this
  congr 1; omega

theorem separate (B : Submodule F (Fin d → F)) (z : Fin d → F) (hz : z ∉ B) :
    ∃ lam : annih B, dotProduct lam.1 z ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hz
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := B), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  set lam := (dotProductEquiv F (Fin d)).symm φ
  have hl : dotProductEquiv F (Fin d) lam = φ := LinearEquiv.apply_symm_apply _ _
  have hann : ∀ b ∈ B, dotProduct lam b = 0 := by
    intro b hb
    rw [← dotProductEquiv_apply_apply, hl]; exact hφ b hb
  have := hc ⟨lam, hann⟩
  rw [← hl, dotProductEquiv_apply_apply]; exact this

open Classical in
theorem char_sum {S : Type*} [CommRing S]
    (ψ : F → S) (hψ0 : ψ 0 = 1) (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψsum : ∑ t : F, ψ t = 0) (qinv : S) (hq : (Fintype.card F : S) * qinv = 1)
    (B : Submodule F (Fin d → F)) (z : Fin d → F) :
    ∑ lam : annih B, ψ (dotProduct lam.1 z) =
      if z ∈ B then ((Fintype.card F ^ (d - Module.finrank F B) : ℕ) : S) else 0 := by
  by_cases hz : z ∈ B
  · rw [if_pos hz]
    have : ∀ lam : annih B, ψ (dotProduct lam.1 z) = 1 := fun lam => by rw [lam.2 z hz, hψ0]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_annih]
  · rw [if_neg hz]
    obtain ⟨lam0, ha⟩ := separate B z hz
    set a := dotProduct lam0.1 z
    set Sm := ∑ lam : annih B, ψ (dotProduct lam.1 z)
    have hshift : ∀ t : F, Sm = ∑ lam : annih B, ψ (dotProduct lam.1 z) * ψ (t * a) := by
      intro t
      let sh : annih B ≃ annih B :=
        { toFun := fun lam => ⟨lam.1 + t • lam0.1, fun b hb => by
            rw [add_dotProduct, smul_dotProduct, lam.2 b hb, lam0.2 b hb]; simp⟩
          invFun := fun lam => ⟨lam.1 - t • lam0.1, fun b hb => by
            rw [sub_dotProduct, smul_dotProduct, lam.2 b hb, lam0.2 b hb]; simp⟩
          left_inv := fun lam => by ext1; simp
          right_inv := fun lam => by ext1; simp }
      refine (Fintype.sum_equiv sh.symm _ _ (fun lam => ?_))
      show ψ (dotProduct lam.1 z) = ψ (dotProduct (lam.1 - t • lam0.1) z) * ψ (t * a)
      rw [← hψadd, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_add_cancel]
    have hta : ∑ t : F, ψ (t * a) = 0 := by
      rw [← hψsum]
      exact Fintype.sum_bijective (fun t => t * a) (mulRight_bijective₀ a ha) _ _ (fun _ => rfl)
    have hqS : (Fintype.card F : S) * Sm = 0 := by
      have : ∑ t : F, Sm = (Fintype.card F : S) * Sm := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← this]
      calc ∑ t : F, Sm = ∑ t : F, ∑ lam : annih B, ψ (dotProduct lam.1 z) * ψ (t * a) :=
            Finset.sum_congr rfl (fun t _ => hshift t)
        _ = ∑ lam : annih B, ψ (dotProduct lam.1 z) * ∑ t : F, ψ (t * a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun lam _ => ?_)
            rw [Finset.mul_sum]
        _ = 0 := by simp [hta]
    calc Sm = ((Fintype.card F : S) * qinv) * Sm := by rw [hq, one_mul]
      _ = qinv * ((Fintype.card F : S) * Sm) := by ring
      _ = 0 := by rw [hqS, mul_zero]

end E67

end SubspaceConv

open Classical SubspaceConv SubspaceConv.E67 in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] {S : Type*} [CommRing S]
    (ψ : F → S) (hψ0 : ψ 0 = 1) (hψadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψsum : ∑ t : F, ψ t = 0) (qinv : S) (hq : (Fintype.card F : S) * qinv = 1)
    (d : ℕ) (B : Submodule F (Fin d → F)) :
    (∀ (lam : annih B) (x : Fin d → F),
      annihEval lam (Submodule.Quotient.mk x) = dotProduct lam.1 x) ∧
    Fintype.card (annih B) = Fintype.card F ^ (d - Module.finrank F B) ∧
    Nat.card ((Fin d → F) ⧸ B) = Fintype.card F ^ (d - Module.finrank F B) ∧
    (∀ z : Fin d → F, ∑ lam : annih B, ψ (dotProduct lam.1 z) =
      if z ∈ B then ((Fintype.card F ^ (d - Module.finrank F B) : ℕ) : S) else 0) ∧
    (∀ h : (Fin d → F) ⧸ B → S, ifourier ψ qinv (fourier ψ h) = h) := by
  refine ⟨eval_mk B, card_annih B, card_quot B,
    char_sum ψ hψ0 hψadd hψsum qinv hq B, fun h => ?_⟩
  classical
  set m := d - Module.finrank F B
  have hneg : ∀ a b : F, ψ a * ψ (-b) = ψ (a - b) := by
    intro a b; rw [← hψadd, sub_eq_add_neg]
  have hcq : ∀ e : (Fin d → F) ⧸ B, ∑ lam : annih B, ψ (annihEval lam e) =
      if e = 0 then ((Fintype.card F ^ m : ℕ) : S) else 0 := by
    intro e
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective B e
    simp only [eval_mk]
    rw [char_sum ψ hψ0 hψadd hψsum qinv hq B z, Submodule.Quotient.mk_eq_zero]
  funext c
  unfold ifourier SubspaceConv.fourier
  have e1 : ∀ lam : annih B, (∑ c' : (Fin d → F) ⧸ B, h c' * ψ (annihEval lam c')) *
      ψ (-(annihEval lam c)) = ∑ c' : (Fin d → F) ⧸ B, h c' * ψ (annihEval lam (c' - c)) := by
    intro lam
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    rw [mul_assoc, hneg, map_sub]
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ c' : (Fin d → F) ⧸ B, ∑ lam : annih B, h c' * ψ (annihEval lam (c' - c)) =
      if c' = c then h c * ((Fintype.card F ^ m : ℕ) : S) else 0 := by
    intro c'
    rw [← Finset.mul_sum, hcq, sub_eq_zero]
    by_cases hc : c' = c
    · rw [if_pos hc, if_pos hc, hc]
    · rw [if_neg hc, if_neg hc, mul_zero]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm (h c), ← mul_assoc, Nat.cast_pow, ← mul_pow, mul_comm qinv, hq, one_pow, one_mul]

#print axioms solution
