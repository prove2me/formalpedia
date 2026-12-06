-- Prove2me | solution 1 for GlobalTheory.HWL.Coord.exists_gamma_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:40:11.418059+00:00
-- url     : https://prove2.me/submissions/215e8c4a-9336-477c-9c9f-8e7c649c5ddd

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_HWL_Coord_Lg_eq_zero_iff
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_HWL_Coord_Lg_inv
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_HWL_Coord_exists_coord
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_HWL_Coord_le_v_iff
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_HWL_Coord_norm_Lg
import Theorems.hex_b1.hex_1b.Thm_GlobalTheory_HWL_Coord_norm_Lg_le_of_max
import Theorems.hex_21.hex_61.Thm_GlobalTheory_HWL_Coord_norm_le_of_v_le
import Theorems.hex_99.hex_26.Thm_GlobalTheory_HWL_Coord_v_eq_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
set_option maxHeartbeats 1600000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ Γ : GamS P K s LL, (∃ lam : ↥Γ.GKs →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ (g : ↥(GK K)) = 1) ∧ (∀ g, lam g = Multiplicative.ofAdd 1 ↔ Γ.resΓ (g : ↥(GK K)) = Γ.gam) ∧ (∃ g, lam g = Multiplicative.ofAdd 1) ∧ IsClosed (Γ.GKs : Set ↥(GK K))) ∧ ∃ lam : ↥(GK K) →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ g ∈ Γ.DelF) ∧ (∀ g, Γ.resΓ g = Γ.gamK → lam g = Multiplicative.ofAdd 1) := by
  intro l hl P K s LL hg Γ
  obtain ⟨hs1, hs2, hK, -⟩ := hg
  obtain ⟨χ₀, hχ₀, hc₀, hon⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
  let χ : ↥(GK K) →* ℤ_[l]ˣ := χ₀.comp (GK K).subtype
  have hc : Continuous χ := hc₀.comp continuous_subtype_val
  have hPD : ∀ g, ((P.PD K).χ g : ℚ_[l]) = ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by
    rw [P.PD_χ]; exact (hχ₀ _).symm
  have hres : ∀ g, algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ (Γ.resΓ g) : ↥(OL LL)) =
      algebraMap ℚ_[l] ↥LL.1 ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by rw [Γ.χΓ_res, hPD]
  have hker : ∀ g, Γ.resΓ g = 1 ↔ χ g = 1 := by
    intro g
    constructor
    · intro h
      have := hres g
      rw [h, Γ.χΓ.map_one, Units.val_one, RingHom.map_one, eq_comm,
        map_eq_one_iff _ (algebraMap ℚ_[l] ↥LL.1).injective] at this
      exact Units.ext (Subtype.ext this)
    · intro h
      have := hres g
      rw [h, Units.val_one, PadicInt.coe_one, RingHom.map_one] at this
      refine Γ.χΓ_inj (Eq.trans ?_ Γ.χΓ.map_one.symm)
      exact Units.ext (Subtype.ext this)
  have heq : ∀ g g', Γ.resΓ g = Γ.resΓ g' ↔ χ g = χ g' := by
    intro g g'
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker, map_mul, map_inv, mul_inv_eq_one]
  have hs : ((s : ℕ) : WithTop ℚ) = (((s : ℤ) : ℚ) : WithTop ℚ) := by simp
  have hmem : ∀ g, g ∈ Γ.GKs ↔ ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ)) := by
    intro g
    rw [Γ.GKs_def, hPD, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, le_v_iff]
    rfl
  obtain ⟨g₀, hg₀⟩ := Γ.resΓ_onto Γ.gam
  have hn₀ : ‖(χ g₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) := by
    have := Γ.gam_gen
    rw [← hg₀, hres, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, v_eq_iff] at this
    exact this
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  have hL₀ : large₂ (χ g₀) ≠ 0 := by
    rw [← norm_pos_iff, norm_Lg hs1 hs2 _ hn₀.le, hn₀]
    positivity
  have hz : ∀ g ∈ Γ.GKs, large₂ (χ g) = 0 ↔ Γ.resΓ g = 1 := by
    intro g hg
    rw [hker, ← norm_eq_zero, norm_Lg hs1 hs2 _ ((hmem g).1 hg), norm_eq_zero, sub_eq_zero,
      Units.val_eq_one]
  have hm₀ : g₀ ∈ Γ.GKs := (hmem g₀).2 hn₀.le
  have hΔ : ∀ g, Γ.resΓ g ∈ Γ.DelF ↔ ∃ k : ℕ, 0 < k ∧ χ g ^ k = 1 := by
    intro g
    simp only [Γ.DelF_def, ← map_pow, hker]
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, h1, h2, h3⟩ := exists_coord (χ.comp Γ.GKs.subtype) (hc.comp continuous_subtype_val)
      ⟨g₀, hm₀⟩ hL₀ (fun g => by
        change ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₀)‖
        rw [norm_Lg hs1 hs2 _ hn₀.le, hn₀, norm_Lg hs1 hs2 _ ((hmem g).1 g.2)]
        exact (hmem g).1 g.2)
    refine ⟨lam, h1, fun g => (h2 g).trans (hz g g.2), fun g => (h3 g).trans ?_,
      ⟨⟨g₀, hm₀⟩, (h3 _).2 rfl⟩, ?_⟩
    · change large₂ (χ g) = large₂ (χ g₀) ↔ _
      have := hz _ (Γ.GKs.mul_mem g.2 (Γ.GKs.inv_mem hm₀))
      rwa [map_mul, map_inv, Lg_mul, Lg_inv, map_mul, map_inv, mul_inv_eq_one, hg₀,
        ← sub_eq_add_neg, sub_eq_zero] at this
    · have e : (Γ.GKs : Set ↥(GK K)) = {g | ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ))} :=
        Set.ext hmem
      rw [e]
      exact isClosed_le (((Units.continuous_val (M := ℤ_[l])).comp hc).sub continuous_const).norm
        continuous_const
  · obtain ⟨g₁, hg₁⟩ := Γ.resΓ_onto Γ.gamK
    have hcard : Γ.DelF.card = Nat.card (CommGroup.torsion Γ.Gam) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Γ.DelF_def, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    have hle : ∀ g, ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₁)‖ := by
      intro g
      refine norm_Lg_le_of_max (S := χ.range) (s := s) (d := Γ.DelF.card) ?_ ?_ ?_ ⟨g₁, rfl⟩ ?_
        ⟨g, rfl⟩
      · intro u hu
        obtain ⟨g, hg, h⟩ := hon K s hK u hu
        exact ⟨⟨g, hg⟩, h⟩
      · exact Finset.card_ne_zero_of_mem ((Γ.DelF_def 1).2 ⟨1, one_pos, one_pow _⟩)
      · rintro _ ⟨g, rfl⟩ hz
        have h1 := (Γ.DelF_def _).1 ((hΔ g).2 hz)
        rw [← isOfFinOrder_iff_pow_eq_one, ← CommGroup.mem_torsion] at h1
        rw [← map_pow, ← hker, map_pow, hcard]
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h1⟩ : CommGroup.torsion Γ.Gam)))
      · rintro _ ⟨g, rfl⟩
        have := Γ.gamK_gen (Γ.resΓ g)
        rw [← hg₁, map_pow, map_pow, hres, hres, ← map_pow, ← map_pow,
          ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, ← map_sub] at this
        exact norm_le_of_v_le P LL this
    have hL₁ : large₂ (χ g₁) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hL₀).trans_le (hle g₀))
    obtain ⟨lam, h1, h2, h3⟩ := exists_coord χ hc g₁ hL₁ hle
    refine ⟨lam, h1, fun g => ?_, fun g hg => ?_⟩
    · rw [h2, hΔ, Lg_eq_zero_iff]
    · rw [h3, (heq g g₁).1 (hg.trans hg₁.symm)]
