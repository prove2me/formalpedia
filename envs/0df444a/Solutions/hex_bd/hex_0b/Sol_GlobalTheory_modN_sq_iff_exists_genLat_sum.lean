-- Prove2me | solution 1 for GlobalTheory.modN_sq_iff_exists_genLat_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:29.783571+00:00
-- url     : https://prove2.me/submissions/e5091eb9-b9fe-4cbd-8eb2-d71244676388

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModNSqIffExistsGenLatSum
import Theorems.hex_4e.hex_2f.Thm_GlobalTheory_exists_dualFamily_of_nsmul_integral
import Theorems.hex_60.hex_12.Thm_GlobalTheory_mem_stdLat_iff_integral
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (n : ℕ) (Λ : GenLat E n) (N : ℕ), Λ.Unimod → 0 < N → Ideal.span {(N : 𝓞 E)} • stdLat E n ≤ Λ.La → ∀ a : Fin n → Dw.La, (∀ (mu : Matrix (Fin n) (Fin n) E), (∀ v ∈ Λ.La, mu.mulVec v ∈ stdLat E n) → ∀ cm : Fin n → Fin n → 𝓞 E, (∀ i j, (cm i j : E) = (N : E) * mu i j) → ∀ i, Dw.ModN (N ^ 2) (∑ j, cm i j • a j)) ↔ ∃ (m : ℕ) (x : Fin m → Dw.La) (v : Fin m → Fin n → 𝓞 E), (∀ i, ∃ w ∈ Λ.La, ∀ b, (v i b : E) = (N : E) * w b) ∧ ∀ b, a b = ∑ i, v i b • x i := by
  classical
  intro E _ _ _ H Dw n Λ N hU hN hle a
  have hN' : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hNO : (N : 𝓞 E) ≠ 0 := by exact_mod_cast hN.ne'
  have inj : Function.Injective (fun x : 𝓞 E => (x : E)) := RingOfIntegers.coe_injective
  have he : ∀ b : Fin n, (Pi.single b (N : E) : Fin n → E) ∈ Λ.La := by
    intro b
    apply hle
    have h1 : (Pi.single b (1 : E) : Fin n → E) ∈ stdLat E n := by
      rw [mem_stdLat_iff_integral]
      intro c
      by_cases h : c = b
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩
    have h2 := Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (N : 𝓞 E)) h1
    convert h2 using 1
    funext c
    by_cases h : c = b
    · subst h; simp [Algebra.smul_def]
    · simp [Pi.single_eq_of_ne h]
  have hu : ∀ v ∈ Λ.La, ∀ b, ∃ u : 𝓞 E, (u : E) = (N : E) * v b := by
    intro v hv b
    obtain ⟨y, hy⟩ := (hU (Pi.single b (N : E))).1 (he b) v hv
    refine ⟨y, ?_⟩
    change algebraMap (𝓞 E) E y = _
    rw [hy, Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · simp
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun b => b.elim0⟩
    obtain ⟨m, w, lam, hw⟩ := exists_dualFamily_of_nsmul_integral Λ.La hN hu
    let e : Fin n → Λ.La := fun b => ⟨Pi.single b (N : E), he b⟩
    have hx : ∀ i, ∃ x : Dw.La, ∑ j, lam i (e j) • a j = (N ^ 2) • x := by
      intro i
      refine h (Matrix.of fun _ j => (lam i (e j) : E) / N) ?_ (fun _ j => lam i (e j)) ?_ ⟨0, hn⟩
      · intro v hv
        rw [mem_stdLat_iff_integral]
        intro b
        refine ⟨lam i ⟨v, hv⟩, ?_⟩
        choose u hu' using hu v hv
        have h1 : ((N : 𝓞 E) * N) • (⟨v, hv⟩ : Λ.La) = ∑ j, u j • e j := by
          apply Subtype.ext
          funext c
          simp only [e, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_eq_single c]
          · simp only [Pi.single_eq_same, Algebra.smul_def]
            change _ = (u c : E) * _
            rw [hu']; simp; ring
          · intro d _ hd
            simp [Pi.single_eq_of_ne hd.symm]
          · simp
        have h2 := congrArg (fun z => ((lam i z : 𝓞 E) : E)) h1
        simp only [map_smul, map_sum, smul_eq_mul] at h2
        push_cast at h2
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        apply mul_left_cancel₀ (mul_ne_zero hN' hN')
        rw [Finset.mul_sum]
        refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
        have := hu' j
        change (u j : E) * (lam i (e j) : E) = _
        rw [this]; field_simp
      · intro _ j
        simp only [Matrix.of_apply]; field_simp
    choose x hx using hx
    choose v hv using fun i => hu (w i) (w i).2
    refine ⟨m, x, v, fun i => ⟨w i, (w i).2, hv i⟩, fun b => ?_⟩
    have := Dw.proj
    have hd : ∀ j, ∑ i, v i b * lam i (e j) = if j = b then (N : 𝓞 E) ^ 2 else 0 := by
      intro j
      apply inj
      have h1 := congrFun (congrArg Subtype.val (hw (e j))) b
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def] at h1
      have h2 : (((∑ i, v i b * lam i (e j) : 𝓞 E)) : E) = (N : E) * (e j : Fin n → E) b := by
        rw [← h1, Finset.mul_sum]
        change algebraMap (𝓞 E) E _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        change (v i b : E) * _ = _
        rw [hv]; ring
      change (((∑ i, v i b * lam i (e j) : 𝓞 E)) : E) = _
      rw [h2]
      by_cases hj : j = b
      · subst hj; simp [e, sq]
      · simp [e, hj]
    apply smul_right_injective Dw.La (pow_ne_zero 2 hNO)
    have hx' : ∀ i, ((N : 𝓞 E) ^ 2) • x i = ∑ j, lam i (e j) • a j := by
      intro i
      rw [hx, ← Nat.cast_smul_eq_nsmul (𝓞 E), Nat.cast_pow]
    calc ((N : 𝓞 E) ^ 2) • a b = ∑ j, (∑ i, v i b * lam i (e j)) • a j := by
          simp [hd]
      _ = ∑ i, v i b • ∑ j, lam i (e j) • a j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ((N : 𝓞 E) ^ 2) • ∑ i, v i b • x i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hx', smul_comm]
  · rintro ⟨m, x, v, hv, ha⟩ mu hmu cm hcm i
    choose w hw hvw using hv
    choose y hy using fun k => (mem_stdLat_iff_integral _).1 (hmu (w k) (hw k)) i
    have hd : ∀ k, ∑ j, cm i j * v k j = (N : 𝓞 E) ^ 2 * y k := by
      intro k
      apply inj
      change algebraMap (𝓞 E) E _ = algebraMap (𝓞 E) E _
      rw [map_sum, map_mul]
      change _ = _ * (y k : E)
      rw [hy]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      change (cm i j : E) * (v k j : E) = _
      rw [hcm, hvw]; simp; ring
    refine ⟨∑ k, y k • x k, ?_⟩
    calc ∑ j, cm i j • a j = ∑ k, (∑ j, cm i j * v k j) • x k := by
          simp only [ha, Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = _ := by
          rw [← Nat.cast_smul_eq_nsmul (𝓞 E), Nat.cast_pow, Finset.smul_sum]
          simp only [hd, mul_smul]
end GlobalTheory
