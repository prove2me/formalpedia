-- Prove2me | solution 1 for KalaiVempala.Lazy.grid_point_uniform
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:49:16.564945+00:00
-- url     : https://prove2.me/submissions/9d0867fb-8c92-4e51-8233-db10757e0270

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_06.hex_0b.Def_KalaiVempala_Lazy_Setting

set_option autoImplicit false
open MeasureTheory OracleRO.ApproxFPL

namespace KalaiVempala.Lazy.GPU

noncomputable def gg (ε x : ℝ) (p : ℝ) : ℝ := p + (⌈ε * (x - p)⌉ : ℝ) / ε

lemma gg_meas (ε x : ℝ) : Measurable (gg ε x) := by
  unfold gg
  have h1 : Measurable fun p : ℝ => ⌈ε * (x - p)⌉ :=
    Int.measurable_ceil.comp (by fun_prop)
  have : Measurable fun p : ℝ => (⌈ε * (x - p)⌉ : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp h1
  fun_prop

lemma gg_period (ε x p : ℝ) (hε : 0 < ε) (m : ℤ) :
    gg ε x (m • ε⁻¹ + p) = gg ε x p := by
  unfold gg
  have h : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have : ε * (x - (m • ε⁻¹ + p)) = ε * (x - p) + ((-m : ℤ) : ℝ) := by
    simp only [zsmul_eq_mul]; push_cast; linear_combination (-(m:ℝ)) * h
  rw [this, Int.ceil_add_intCast]
  simp only [zsmul_eq_mul]; push_cast; ring

lemma gg_Ico (ε x p : ℝ) (hε : 0 < ε) (hp : p ∈ Set.Ico x (x + ε⁻¹)) : gg ε x p = p := by
  unfold gg
  have h : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have : ⌈ε * (x - p)⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    obtain ⟨h1, h2⟩ := hp
    constructor
    · push_cast; nlinarith
    · push_cast; nlinarith
  rw [this]; simp

lemma oneD (ε x : ℝ) (hε : 0 < ε) :
    (volume.restrict (Set.Icc 0 ε⁻¹)).map (gg ε x)
      = (volume.restrict (Set.Icc 0 ε⁻¹)).map (fun p => x + p) := by
  have hc : 0 < ε⁻¹ := inv_pos.2 hε
  have hm1 := gg_meas ε x
  have hm2 : Measurable fun p : ℝ => x + p := measurable_const_add x
  ext A hA
  rw [Measure.map_apply hm1 hA, Measure.map_apply hm2 hA,
    Measure.restrict_apply (hm1 hA), Measure.restrict_apply (hm2 hA)]
  have hR : (fun p : ℝ => x + p) ⁻¹' A ∩ Set.Icc 0 ε⁻¹
      = (fun p : ℝ => x + p) ⁻¹' (A ∩ Set.Icc x (x + ε⁻¹)) := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  rw [hR, measure_preimage_add]
  have hdom : ∀ y : ℝ, IsAddFundamentalDomain (AddSubgroup.zmultiples ε⁻¹) (Set.Ioc y (y + ε⁻¹)) volume :=
    fun y => isAddFundamentalDomain_Ioc hc y
  have : VAddInvariantMeasure (AddSubgroup.zmultiples ε⁻¹) ℝ (volume : Measure ℝ) :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have hinv : ∀ g : AddSubgroup.zmultiples ε⁻¹, (fun p : ℝ => g +ᵥ p) ⁻¹' (gg ε x ⁻¹' A) = gg ε x ⁻¹' A := by
    intro g
    obtain ⟨g, m, rfl⟩ := g
    ext p
    simp only [Set.mem_preimage]
    show gg ε x (m • ε⁻¹ + p) ∈ A ↔ _
    rw [gg_period ε x p hε m]
  have h1 := (hdom 0).measure_set_eq (hdom x) (hm1 hA) hinv
  have e1 : ((gg ε x ⁻¹' A) ∩ Set.Icc 0 ε⁻¹ : Set ℝ) =ᵐ[volume] ((gg ε x ⁻¹' A) ∩ Set.Ioc 0 (0 + ε⁻¹) : Set ℝ) := by
    refine ae_eq_set_inter (ae_eq_refl _) ?_
    rw [zero_add]; exact (Ioc_ae_eq_Icc).symm
  have e2 : ((gg ε x ⁻¹' A) ∩ Set.Ioc x (x + ε⁻¹) : Set ℝ) =ᵐ[volume] (A ∩ Set.Icc x (x + ε⁻¹) : Set ℝ) := by
    have a1 : ((gg ε x ⁻¹' A) ∩ Set.Ioc x (x + ε⁻¹) : Set ℝ) =ᵐ[volume] ((gg ε x ⁻¹' A) ∩ Set.Ico x (x + ε⁻¹) : Set ℝ) :=
      ae_eq_set_inter (ae_eq_refl _) (Ico_ae_eq_Ioc.symm)
    have a2 : ((gg ε x ⁻¹' A) ∩ Set.Ico x (x + ε⁻¹) : Set ℝ) = A ∩ Set.Ico x (x + ε⁻¹) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩; rw [gg_Ico ε x p hε h2] at h1; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; rw [gg_Ico ε x p hε h2]; exact ⟨h1, h2⟩
    have a3 : (A ∩ Set.Ico x (x + ε⁻¹) : Set ℝ) =ᵐ[volume] (A ∩ Set.Icc x (x + ε⁻¹) : Set ℝ) :=
      ae_eq_set_inter (ae_eq_refl _) (Ico_ae_eq_Icc)
    exact a1.trans (a2 ▸ a3)
  rw [measure_congr e1, h1, measure_congr e2]

lemma main_unnorm {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) :
    (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹))).map (fllGridPoint ε x)
      = (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹))).map (fun p => x + p) := by
  have hI : Set.Icc (0 : Fin n → ℝ) (fun _ => ε⁻¹) = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ε⁻¹) := by
    rw [Set.pi_univ_Icc]; rfl
  rw [hI, volume_pi, Measure.restrict_pi_pi]
  have e1 : fllGridPoint ε x = fun (p : Fin n → ℝ) i => gg ε (x i) (p i) := rfl
  have e2 : (fun p : Fin n → ℝ => x + p) = fun (p : Fin n → ℝ) i => (fun q : ℝ => x i + q) (p i) := rfl
  rw [e1, e2, Measure.pi_map_pi (fun i => (gg_meas ε (x i)).aemeasurable),
    Measure.pi_map_pi (fun i => (measurable_const_add (x i)).aemeasurable)]
  congr 1
  funext i
  exact oneD ε (x i) hε

theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) :
    (perturbLaw n ε).map (fllGridPoint ε x) = (perturbLaw n ε).map (fun p => x + p) := by
  unfold perturbLaw ProbabilityTheory.cond
  rw [Measure.map_smul, Measure.map_smul, main_unnorm ε hε x]

end KalaiVempala.Lazy.GPU

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) :
    (OracleRO.ApproxFPL.perturbLaw n ε).map (KalaiVempala.Lazy.fllGridPoint ε x)
      = (OracleRO.ApproxFPL.perturbLaw n ε).map (fun p => x + p) :=
  KalaiVempala.Lazy.GPU.main ε hε x
