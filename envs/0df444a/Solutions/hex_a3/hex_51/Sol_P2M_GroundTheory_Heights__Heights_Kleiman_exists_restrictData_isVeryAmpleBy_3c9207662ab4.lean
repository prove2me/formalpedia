-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_exists_restrictData_isVeryAmpleBy_3c9207662ab4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:45:04.979636+00:00
-- url     : https://prove2.me/submissions/183b67eb-7bf1-410e-b6e2-199d6dd350c9

import Mathlib
import Definitions.hex_17.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionBundle
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Theorems.hex_ba.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_zero_mem_ampleChart_441138514924
import Theorems.hex_57.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_lift_ampleChart_5b828ba027de
import Theorems.hex_b8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_lineBundle_redSys_d36e4b0ac46b
import Theorems.hex_76.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_redGood_fb99db1a608a
import Theorems.hex_11.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_mul_614d2e1fada9
import Theorems.hex_f1.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_one_d19ae30e21d8
import Theorems.hex_1e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_pow_1a166d5f2d71
import Theorems.hex_8b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locAt_sum_34773e96e245
import Theorems.hex_cd.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_locAt_48cfe111c0a0
import Theorems.hex_0d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_sub_of_isVeryAmpleBy_4e23af4f9328
import Theorems.hex_56.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ne_zero_of_redAt_div_388ce3c8bed3
import Theorems.hex_b7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redAt_eq_fa1134abb51b
import Theorems.hex_5d.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redAt_mem_ampleBase_2c1c57eb988c
import Theorems.hex_19.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redAt_mem_ampleChart_f9263a7747ab
import Theorems.hex_cf.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redSys_sub_eq_ebff74c5b356
import Theorems.hex_84.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_res_aeval_prod_X_04ef03c50aaa
import Theorems.hex_94.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_res_chartRing_sub_ampleChart_80ef58d2b323
import Theorems.hex_01.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_res_exists_pow_mul_mem_ampleRing_6d2cad07e10d
import Theorems.hex_7b.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_res_isHomogeneous_prod_X_644067f0ca89
import Theorems.hex_c3.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_restrictData_redSys_99a0dcef8017
import Theorems.hex_1c.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_subset_support_of_redAt_ne_zero_a576846f447b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (hsp : primeOf (S := k) x ≤ primeOf (S := k) y)
    (hxy : ∀ i, y i ≠ 0 → x i ≠ 0) (I₀ : Chart y) (Nb : LineBundle k x) {r : ℕ}
    (h : Fin (r + 1) → Ω) (hV : IsVeryAmpleBy Nb.toSubSystem h) :
    ∃ (Q' : LineBundle k y) (ρ : Ω → K'), RestrictData Nb.toSubSystem hxy Q'.toSubSystem ρ ∧
      IsVeryAmpleBy Q'.toSubSystem (ρ ∘ h) ∧ dimCl k y = dimCl k (ρ ∘ h) := by
  classical
  obtain ⟨l₀, hg0, hgl, hg⟩ := exists_redGood hsp hxy hV I₀
  obtain ⟨Q', hQ⟩ := exists_lineBundle_redSys hsp hxy hV hg0 hg (mem_sub_of_isVeryAmpleBy hV l₀)
  set g := h l₀ with hgdef
  set ρ : Ω → K' := fun q => redAt k x y (q / g) with hρ
  have hloc : ∀ {j : Fin (r + 1)} (_ : redAt k x y (h j / g) ≠ 0) {c : Ω},
      c ∈ ampleRing Nb.toSubSystem 1 (h j) →
        c ∈ locAt k x y ∧ redAt k x y c ∈ ampleBase (S := k) (ρ ∘ h) j := fun {j} hr {c} hc =>
    redAt_mem_ampleBase hsp hg0 hgl hr (hV.closed j (ne_zero_of_redAt_div hsp (hgl j) hr) hc)
  have hvery : IsVeryAmpleBy Q'.toSubSystem (ρ ∘ h) := by
    refine ⟨fun l => ?_, fun I => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · refine (Submodule.mem_iInf _).mpr fun I => ?_
      rw [Submodule.restrictScalars_mem, hQ]
      exact Submodule.subset_span ⟨h l, mem_sub_of_isVeryAmpleBy hV l _, rfl⟩
    · rw [hQ, redSys_sub_eq hsp hxy hV hg]; rfl
    ·
      have hσ := hgl j
      have hσr : redAt k x y (h j / g) ≠ 0 := hj
      obtain ⟨n, a', b', J, ha', hb', hsum, hbJ⟩ :=
        hV.affine j (ne_zero_of_redAt_div hsp hσ hσr)
      intro a ha
      have hE : ∀ kk, ∃ E : ℕ, redAt k x y (b' kk) ^ (E + 1) * a ∈ ampleBase (S := k) (ρ ∘ h) j := by
        intro kk
        by_cases hbr : redAt k x y (b' kk) = 0
        · refine ⟨0, ?_⟩
          rw [hbr, zero_pow (Nat.succ_ne_zero 0), zero_mul]; exact zero_mem _
        · have hbl := (hloc hσr (hb' kk)).1
          have hJ := subset_support_of_redAt_ne_zero hsp hxy hg hσ hσr I₀ hbl hbr (hbJ kk)
          let Jy : Chart y := ⟨(J kk).1, (J kk).2.1, hJ⟩
          obtain ⟨e, he, hea⟩ :=
            exists_lift_ampleChart hsp hxy hg Q' hQ hσ hσr Jy (Set.mem_iInter.mp ha Jy)
          have hel := (redAt_mem_ampleChart hsp hxy hg Q' hQ hσ hσr Jy he).1
          obtain ⟨E, hEm⟩ := res_exists_pow_mul_mem_ampleRing Nb (hb' kk) (hbJ kk) (J := J kk) he
          have hm := hloc hσr hEm
          rw [(locAt_mul hsp (locAt_pow hsp hbl E).1 hel).2, (locAt_pow hsp hbl E).2, hea] at hm
          refine ⟨E, ?_⟩
          have : redAt k x y (b' kk) ^ (E + 1) * a =
              redAt k x y (b' kk) * (redAt k x y (b' kk) ^ E * a) := by ring
          rw [this]
          exact mul_mem (hloc hσr (hb' kk)).2 hm.2
      choose E hE using hE
      let T := Finset.univ.sup E + 1
      let β : Fin n → ampleBase (S := k) (ρ ∘ h) j :=
        fun kk => ⟨redAt k x y (b' kk), (hloc hσr (hb' kk)).2⟩
      let α : Fin n → ampleBase (S := k) (ρ ∘ h) j :=
        fun kk => ⟨redAt k x y (a' kk), (hloc hσr (ha' kk)).2⟩
      have hsum' : ∑ kk, α kk * β kk = 1 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one]
        have h2 := (locAt_sum hsp Finset.univ (fun kk => a' kk * b' kk) fun kk _ =>
          (locAt_mul hsp (hloc hσr (ha' kk)).1 (hloc hσr (hb' kk)).1).1).2
        rw [hsum, (locAt_one hsp).2] at h2
        refine Eq.trans (Finset.sum_congr rfl fun kk _ => ?_) h2.symm
        rw [(locAt_mul hsp (hloc hσr (ha' kk)).1 (hloc hσr (hb' kk)).1).2]
        rfl
      have hspan : Ideal.span (Set.range β) = ⊤ := by
        rw [Ideal.eq_top_iff_one, ← hsum']
        exact Ideal.sum_mem _ fun kk _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨kk, rfl⟩)
      have hT := Ideal.span_pow_eq_top (Set.range β) hspan T
      let 𝔞 : Ideal (ampleBase (S := k) (ρ ∘ h) j) :=
        { carrier := {c | (c : K') * a ∈ ampleBase (S := k) (ρ ∘ h) j}
          add_mem' := fun {u v} hu hv => by
            simp only [Set.mem_ofPred_eq, AddMemClass.coe_add, add_mul] at hu hv ⊢
            exact add_mem hu hv
          zero_mem' := by
            simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, zero_mul]; exact zero_mem _
          smul_mem' := fun c u hu => by
            simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul, mul_assoc] at hu ⊢
            exact mul_mem c.2 hu }
      have hle : Ideal.span ((fun c => c ^ T) '' Set.range β) ≤ 𝔞 := by
        rw [Ideal.span_le]
        rintro _ ⟨_, ⟨kk, rfl⟩, rfl⟩
        show ((β kk ^ T : ampleBase (S := k) (ρ ∘ h) j) : K') * a ∈ ampleBase (S := k) (ρ ∘ h) j
        have hk : E kk + 1 ≤ T := Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ kk))
        rw [SubmonoidClass.coe_pow, ← Nat.sub_add_cancel hk, pow_add, mul_assoc]
        exact mul_mem (pow_mem (β kk).2 _) (hE kk)
      have h1 : (1 : ampleBase (S := k) (ρ ∘ h) j) ∈ 𝔞 := hle (by rw [hT]; exact Submodule.mem_top)
      have h1' : ((1 : ampleBase (S := k) (ρ ∘ h) j) : K') * a ∈ ampleBase (S := k) (ρ ∘ h) j := h1
      rwa [OneMemClass.coe_one, one_mul] at h1'
    ·
      have hσ := hgl j
      have hσr : redAt k x y (h j / g) ≠ 0 := hj
      obtain ⟨n, a', b', J, ha', hb', hsum, hbJ⟩ :=
        hV.affine j (ne_zero_of_redAt_div hsp hσ hσr)
      have hred : ∀ {c : Ω}, c ∈ ampleRing Nb.toSubSystem 1 (h j) →
          redAt k x y c ∈ ampleRing Q'.toSubSystem 1 ((ρ ∘ h) j) := fun hc =>
        Set.mem_iInter.mpr fun I => (redAt_mem_ampleChart hsp hxy hg Q' hQ hσ hσr I
          (Set.mem_iInter.mp hc (liftChart hxy I))).2
      have hsupp : ∀ kk, redAt k x y (b' kk) ≠ 0 → (J kk).1 ⊆ support y := fun kk hbr =>
        subset_support_of_redAt_ne_zero hsp hxy hg hσ hσr I₀ (hloc hσr (hb' kk)).1 hbr (hbJ kk)
      refine ⟨n, fun kk => redAt k x y (a' kk),
        fun kk => if redAt k x y (b' kk) = 0 then 0 else redAt k x y (b' kk),
        fun kk => if hb : redAt k x y (b' kk) = 0 then I₀ else ⟨(J kk).1, (J kk).2.1, hsupp kk hb⟩,
        fun kk => hred (ha' kk), fun kk => ?_, ?_, fun kk I => ?_⟩
      · dsimp only
        split_ifs with hb
        · exact Set.mem_iInter.mpr fun I => zero_mem_ampleChart
        · exact hred (hb' kk)
      · have h2 := (locAt_sum hsp Finset.univ (fun kk => a' kk * b' kk) fun kk _ =>
          (locAt_mul hsp (hloc hσr (ha' kk)).1 (hloc hσr (hb' kk)).1).1).2
        rw [hsum, (locAt_one hsp).2] at h2
        refine Eq.trans (Finset.sum_congr rfl fun kk _ => ?_) h2.symm
        rw [(locAt_mul hsp (hloc hσr (ha' kk)).1 (hloc hσr (hb' kk)).1).2]
        dsimp only
        split_ifs with hb
        · rw [hb, mul_zero]
        · rfl
      · dsimp only
        by_cases hb : redAt k x y (b' kk) = 0
        · rw [if_pos hb, dif_pos hb]
          exact ⟨1, by rw [pow_one, zero_mul]; exact zero_mem_ampleChart⟩
        · rw [if_neg hb, dif_neg hb]
          obtain ⟨e, he⟩ := hbJ kk (liftChart hxy I)
          have hbl := (hloc hσr (hb' kk)).1
          have hJ := hsupp kk hb
          have hf := (res_isHomogeneous_prod_X (S := k) I.1).pow (J kk).1.card
          have hs : ((∏ l ∈ (J kk).1, (X l : Poly k N)) ^ I.1.card).IsHomogeneous
              (I.1.card * (J kk).1.card) := by
            rw [mul_comm]; exact (res_isHomogeneous_prod_X (S := k) (J kk).1).pow I.1.card
          have hsy : aeval y ((∏ l ∈ (J kk).1, (X l : Poly k N)) ^ I.1.card) ≠ 0 := by
            rw [map_pow, res_aeval_prod_X]
            exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => (mem_support y).mp (hJ hi))
          have ht : xProd (liftChart hxy I) ^ (J kk).1.card / xProd (J kk) ^ (liftChart hxy I).1.card =
              aeval x ((∏ l ∈ I.1, (X l : Poly k N)) ^ (J kk).1.card) /
                aeval x ((∏ l ∈ (J kk).1, (X l : Poly k N)) ^ I.1.card) := by
            rw [map_pow, map_pow, res_aeval_prod_X, res_aeval_prod_X]; rfl
          obtain ⟨-, h2⟩ := redAt_mem_ampleChart hsp hxy hg Q' hQ hσ hσr I he
          rw [ht, (locAt_mul hsp (locAt_pow hsp hbl e).1 (mem_locAt hf hs hsy)).2,
            (locAt_pow hsp hbl e).2, redAt_eq hsp hf hs hsy, map_pow, map_pow, res_aeval_prod_X,
            res_aeval_prod_X] at h2
          exact ⟨e, h2⟩

  have hdim : funField (k := k) y = funField (k := k) (ρ ∘ h) := by
    obtain ⟨i₀, hi₀⟩ := I₀.2.1
    have hy₀ : y i₀ ≠ 0 := (mem_support y).mp (I₀.2.2 hi₀)
    have haeval : ∀ p : Poly k N, aeval (fun l => y l / y i₀) p ∈ funField (k := k) y := fun p =>
      MvPolynomial.induction_on (motive := fun p => aeval (fun l => y l / y i₀) p ∈ funField (k := k) y) p
        (fun c => by rw [aeval_C]; exact IntermediateField.algebraMap_mem _ c)
        (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
        (fun p l hp => by
          rw [map_mul, aeval_X]
          exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i₀, l, hy₀, rfl⟩))
    have hredF : ∀ {c : Ω}, c ∈ locAt k x y → redAt k x y c ∈ funField (k := k) y := by
      rintro _ ⟨f, s, e, hf, hs, hsy, rfl⟩
      rw [redAt_eq hsp hf hs hsy, ← div_div_div_cancel_right₀ (pow_ne_zero e hy₀),
        ← aeval_div_of_isHomogeneous hf i₀, ← aeval_div_of_isHomogeneous hs i₀]
      exact div_mem (haeval f) (haeval s)
    apply le_antisymm
    · have hg1' : redAt k x y (g / g) ≠ 0 := by
        rw [div_self hg0, (locAt_one hsp).2]; exact one_ne_zero
      obtain ⟨n, a', b', J, ha', hb', hsum, hbJ⟩ := hV.affine l₀ hg0
      have h2 := (locAt_sum hsp Finset.univ (fun kk => a' kk * b' kk) fun kk _ =>
          (locAt_mul hsp (hloc hg1' (ha' kk)).1 (hloc hg1' (hb' kk)).1).1).2
      rw [hsum, (locAt_one hsp).2] at h2
      have hne : ∑ kk, redAt k x y (a' kk * b' kk) ≠ 0 := by rw [← h2]; exact one_ne_zero
      obtain ⟨kk, -, hkk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [(locAt_mul hsp (hloc hg1' (ha' kk)).1 (hloc hg1' (hb' kk)).1).2] at hkk
      have hbr : redAt k x y (b' kk) ≠ 0 := right_ne_zero_of_mul hkk
      have hbl := (hloc hg1' (hb' kk)).1
      have hJ := subset_support_of_redAt_ne_zero hsp hxy hg (hgl l₀) hg1' I₀ hbl hbr (hbJ kk)
      obtain ⟨c, hc⟩ := (J kk).2.1
      have hyc : y c ≠ 0 := (mem_support y).mp (hJ hc)
      have hBF : ampleBase (S := k) (ρ ∘ h) l₀ ≤ (funField (k := k) (ρ ∘ h)).toSubalgebra := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨l, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨l₀, l, hg1', rfl⟩
      have hbF : redAt k x y (b' kk) ∈ funField (k := k) (ρ ∘ h) := hBF (hloc hg1' (hb' kk)).2
      have hratio : ∀ m, y m / y c ∈ funField (k := k) (ρ ∘ h) := by
        intro m
        have hmc : x m / x c ∈ chartRing k x (J kk) :=
          ⟨X m, X c, 1, X_mem_monos hc, isHomogeneous_X k m, isHomogeneous_X k c, by simp⟩
        obtain ⟨E, hE⟩ := res_exists_pow_mul_mem_ampleRing Nb (hb' kk) (hbJ kk)
          (res_chartRing_sub_ampleChart hmc)
        have hm := hloc hg1' hE
        have hsy : aeval y (X c : Poly k N) ≠ 0 := by rw [aeval_X]; exact hyc
        have hmcl : x m / x c ∈ locAt k x y := by
          have := mem_locAt (x := x) (isHomogeneous_X k m) (isHomogeneous_X k c) hsy
          simpa only [aeval_X] using this
        have hmcr : redAt k x y (x m / x c) = y m / y c := by
          have := redAt_eq hsp (isHomogeneous_X k m) (isHomogeneous_X k c) hsy
          simpa only [aeval_X] using this
        rw [(locAt_mul hsp (locAt_pow hsp hbl E).1 hmcl).2, (locAt_pow hsp hbl E).2, hmcr] at hm
        have hF := hBF hm.2
        have hbE : redAt k x y (b' kk) ^ E ≠ 0 := pow_ne_zero _ hbr
        have : y m / y c = (redAt k x y (b' kk) ^ E * (y m / y c)) / redAt k x y (b' kk) ^ E := by
          field_simp
        rw [this]
        exact div_mem hF (pow_mem hbF E)
      rw [funField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, i', hi, rfl⟩
      rw [← div_div_div_cancel_right₀ hyc (y i') (y i)]
      exact div_mem (hratio i') (hratio i)
    · rw [funField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, i', -, rfl⟩
      exact div_mem (hredF (hgl i')) (hredF (hgl i))
  refine ⟨Q', ρ, restrictData_redSys hsp hxy hg Q' hQ, hvery, ?_⟩
  rw [dimCl, dimCl, hdim]
end GroundTheory.Heights₂.Heights.Kleiman
