-- Prove2me | solution 1 for UpperTheory.V.Cu.IrrKey.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:33:35.244098+00:00
-- url     : https://prove2.me/submissions/7ad7211d-c54a-4ada-8a4d-93f3aceca6b6

import Mathlib
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey
import Theorems.hex_a0.hex_3d.Thm_UpperTheory_V_Cu_IrrKey_tnP_on
import Theorems.hex_13.hex_05.Thm_UpperTheory_V_Cu_IrrKey_tnM_on
import Theorems.hex_91.hex_78.Thm_UpperTheory_V_Cu_IrrKey_tnP_off
import Theorems.hex_8b.hex_be.Thm_UpperTheory_V_Cu_IrrKey_tnM_off
import Theorems.hex_c5.hex_b5.Thm_UpperTheory_V_Cu_IrrKey_Qp_tn
import Theorems.hex_c9.hex_62.Thm_UpperTheory_V_Cu_IrrKey_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.IrrKey
variable {K : Type} [Field K]
namespace UpperTheory.V.Cu.IrrKey
theorem _root_.solution {ι : Type} (h2 : (2 : K) ≠ 0) (On : Set ι) (A B : ι → Matrix (Fin 2) (Fin 2) K)
    (hon : ∀ i ∈ On, B i 1 1 = B i 0 0 ∧ B i 1 0 = B i 0 1)
    (hkp : ∀ i ∈ On, B i 0 0 + B i 0 1 ≠ 0) (hkm : ∀ i ∈ On, B i 0 0 - B i 0 1 ≠ 0)
    (hirr : ∀ V : Submodule K (Fin 2 → K), (∀ i ∈ On, ∀ v ∈ V, A i *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (t : ι) (hoff : B t 1 1 = -B t 0 0 ∧ B t 1 0 = -B t 0 1) (hBt : (B t).det ≠ 0) (hAt : (A t).det ≠ 0)
    (u : ι) (hu : u ∈ On) (hAu : (A u).det ≠ 0)
    (hne : (B u 0 0 + B u 0 1) ^ 2 ≠ (B u 0 0 - B u 0 1) ^ 2)
    (W : Submodule K (Fin 4 → K)) (hW : ∀ i, (i ∈ On ∨ i = t) → ∀ v ∈ W, tn (A i) (B i) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have hdec : ∀ v : Fin 4 → K, Pm *ᵥ (Qp *ᵥ v) + Mm *ᵥ (Qm *ᵥ v) = v := dec h2
  have aP : ∀ i ∈ On, ∀ x, tn (A i) (B i) *ᵥ (Pm *ᵥ x) = (B i 0 0 + B i 0 1) • (Pm *ᵥ (A i *ᵥ x)) :=
    fun i hi x => tnP_on (A i) (B i) (hon i hi) x
  have aM : ∀ i ∈ On, ∀ x, tn (A i) (B i) *ᵥ (Mm *ᵥ x) = (B i 0 0 - B i 0 1) • (Mm *ᵥ (A i *ᵥ x)) :=
    fun i hi x => tnM_on (A i) (B i) (hon i hi) x
  have aPt : ∀ x, tn (A t) (B t) *ᵥ (Pm *ᵥ x) = (B t 0 0 + B t 0 1) • (Mm *ᵥ (A t *ᵥ x)) :=
    fun x => tnP_off (A t) (B t) hoff x
  have aMt : ∀ x, tn (A t) (B t) *ᵥ (Mm *ᵥ x) = (B t 0 0 - B t 0 1) • (Pm *ᵥ (A t *ᵥ x)) :=
    fun x => tnM_off (A t) (B t) hoff x
  have hdetBt : (B t).det = -((B t 0 0 + B t 0 1) * (B t 0 0 - B t 0 1)) := by
    rw [Matrix.det_fin_two, hoff.1, hoff.2]; ring
  have kpt : B t 0 0 + B t 0 1 ≠ 0 := fun h => hBt (by rw [hdetBt, h, zero_mul, neg_zero])
  have kmt : B t 0 0 - B t 0 1 ≠ 0 := fun h => hBt (by rw [hdetBt, h, mul_zero, neg_zero])
  have surjt : ∀ y, ∃ x, A t *ᵥ x = y := fun y =>
    ⟨(A t)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hAt), one_mulVec]⟩
  have unsc : ∀ (c : K) (w : Fin 4 → K), c ≠ 0 → c • w ∈ W → w ∈ W := fun c w hc h => by
    have := W.smul_mem c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hP := hirr (W.comap (Matrix.mulVecLin Pm)) (by
    intro i hi v hv
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    have := hW i (Or.inl hi) _ hv
    rw [aP i hi] at this
    exact unsc _ _ (hkp i hi) this)
  have hM := hirr (W.comap (Matrix.mulVecLin Mm)) (by
    intro i hi v hv
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    have := hW i (Or.inl hi) _ hv
    rw [aM i hi] at this
    exact unsc _ _ (hkm i hi) this)
  have hI := hirr (W.map (Matrix.mulVecLin Qp)) (by
    intro i hi x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.mem_map.2 ⟨(B i 0 0 + B i 0 1)⁻¹ • (tn (A i) (B i) *ᵥ v), W.smul_mem _ (hW i (Or.inl hi) v hv), ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [mulVec_smul, Qp_tn (A i) (B i) (hon i hi), smul_smul, inv_mul_cancel₀ (hkp i hi), one_smul])
  have memP : W.comap (Matrix.mulVecLin Pm) = ⊤ → ∀ x, Pm *ᵥ x ∈ W := fun h x => by
    have : x ∈ W.comap (Matrix.mulVecLin Pm) := h ▸ Submodule.mem_top
    simpa using this
  have memM : W.comap (Matrix.mulVecLin Mm) = ⊤ → ∀ x, Mm *ᵥ x ∈ W := fun h x => by
    have : x ∈ W.comap (Matrix.mulVecLin Mm) := h ▸ Submodule.mem_top
    simpa using this
  rcases hP with hP | hP
  swap
  · right
    rw [eq_top_iff]
    intro v _
    rw [← hdec v]
    refine W.add_mem (memP hP _) ?_
    obtain ⟨x, hx⟩ := surjt (Qm *ᵥ v)
    have h1 := hW t (Or.inr rfl) _ (memP hP x)
    rw [aPt, hx] at h1
    exact unsc _ _ kpt h1
  rcases hM with hM | hM
  swap
  · right
    rw [eq_top_iff]
    intro v _
    rw [← hdec v]
    refine W.add_mem ?_ (memM hM _)
    obtain ⟨x, hx⟩ := surjt (Qp *ᵥ v)
    have h1 := hW t (Or.inr rfl) _ (memM hM x)
    rw [aMt, hx] at h1
    exact unsc _ _ kmt h1
  have inj : ∀ x, Pm *ᵥ x ∈ W → x = 0 := fun x hx => by
    have : x ∈ W.comap (Matrix.mulVecLin Pm) := by simpa using hx
    rw [hP] at this
    simpa using this
  have injM : ∀ y, Mm *ᵥ y ∈ W → y = 0 := fun y hy => by
    have : y ∈ W.comap (Matrix.mulVecLin Mm) := by simpa using hy
    rw [hM] at this
    simpa using this
  rcases hI with hI | hI
  · left
    rw [eq_bot_iff]
    intro v hv
    have h1 : Qp *ᵥ v = 0 := by
      have : Qp *ᵥ v ∈ W.map (Matrix.mulVecLin Qp) := Submodule.mem_map_of_mem hv
      rw [hI] at this
      simpa using this
    have h3 : Mm *ᵥ (Qm *ᵥ v) ∈ W := by
      have e := hdec v
      rw [h1, mulVec_zero, zero_add] at e
      rw [e]
      exact hv
    have h4 := injM _ h3
    rw [Submodule.mem_bot, ← hdec v, h1, h4, mulVec_zero, mulVec_zero, add_zero]
  · exfalso
    have hex : ∀ j : Fin 2, ∃ w ∈ W, Qp *ᵥ w = Pi.single j 1 := fun j => by
      have : (Pi.single j (1 : K) : Fin 2 → K) ∈ W.map (Matrix.mulVecLin Qp) := hI ▸ Submodule.mem_top
      obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 this
      exact ⟨w, hw, e⟩
    choose w hwW hwQ using hex
    let Wt : Matrix (Fin 4) (Fin 2) K := Matrix.of fun a j => w j a
    have hWt : ∀ x, Wt *ᵥ x ∈ W := fun x => by
      have e : Wt *ᵥ x = x 0 • w 0 + x 1 • w 1 := by
        ext a
        simp [Wt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      rw [e]
      exact W.add_mem (W.smul_mem _ (hwW 0)) (W.smul_mem _ (hwW 1))
    have hQW : ∀ x, Qp *ᵥ (Wt *ᵥ x) = x := fun x => by
      have e : Wt *ᵥ x = x 0 • w 0 + x 1 • w 1 := by
        ext a
        simp [Wt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      rw [e, mulVec_add, mulVec_smul, mulVec_smul, hwQ, hwQ]
      ext k
      fin_cases k <;> simp
    have hG : ∀ x, Pm *ᵥ x + Mm *ᵥ (Qm *ᵥ (Wt *ᵥ x)) ∈ W := fun x => by
      have e := hdec (Wt *ᵥ x)
      rw [hQW] at e
      rw [e]
      exact hWt x
    have huniq : ∀ x y, Pm *ᵥ x + Mm *ᵥ y ∈ W → y = Qm *ᵥ (Wt *ᵥ x) := fun x y h => by
      have h1 := W.sub_mem h (hG x)
      rw [add_sub_add_left_eq_sub, ← mulVec_sub] at h1
      exact sub_eq_zero.1 (injM _ h1)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin 2) (Fin 2) K, ∀ x, Φ *ᵥ x = Qm *ᵥ (Wt *ᵥ x) :=
      ⟨Qm * Wt, fun x => (Matrix.mulVec_mulVec x Qm Wt).symm⟩
    have hΦdet : Φ.det ≠ 0 := by
      intro hd
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
      rw [hΦ] at hv
      apply hv0
      apply inj
      have := hG v
      rwa [hv, mulVec_zero, add_zero] at this
    have hkp0 := hkp u hu
    have heq : ∀ x, ((B u 0 0 + B u 0 1)⁻¹ * (B u 0 0 - B u 0 1)) • (A u *ᵥ (Qm *ᵥ (Wt *ᵥ x))) =
        Qm *ᵥ (Wt *ᵥ (A u *ᵥ x)) := fun x => by
      have h1 := hW u (Or.inl hu) _ (hG x)
      rw [mulVec_add, aP u hu, aM u hu] at h1
      have h2 := W.smul_mem (B u 0 0 + B u 0 1)⁻¹ h1
      rw [smul_add, smul_smul, inv_mul_cancel₀ hkp0, one_smul, smul_smul, ← mulVec_smul] at h2
      exact (huniq _ _ h2)
    have hmat : ((B u 0 0 + B u 0 1)⁻¹ * (B u 0 0 - B u 0 1)) • (A u * Φ) = Φ * A u := by
      apply Matrix.toLin'.injective
      rw [map_smul, Matrix.toLin'_mul, Matrix.toLin'_mul]
      apply LinearMap.ext
      intro x
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
        Matrix.toLin'_apply, Matrix.toLin'_apply, hΦ, hΦ, heq]
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin] at hd
    have hc : ((B u 0 0 + B u 0 1)⁻¹ * (B u 0 0 - B u 0 1)) ^ 2 = 1 := by
      have hne0 : (A u).det * Φ.det ≠ 0 := mul_ne_zero hAu hΦdet
      refine mul_right_cancel₀ hne0 ?_
      rw [hd, one_mul, mul_comm]
    apply hne
    calc (B u 0 0 + B u 0 1) ^ 2 = (B u 0 0 + B u 0 1) ^ 2 * ((B u 0 0 + B u 0 1)⁻¹ * (B u 0 0 - B u 0 1)) ^ 2 := by
          rw [hc, mul_one]
    _ = (B u 0 0 - B u 0 1) ^ 2 := by
          rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hkp0), one_mul]
end UpperTheory.V.Cu.IrrKey
