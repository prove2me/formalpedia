-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThickAct.exists_act_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:37:27.773341+00:00
-- url     : https://prove2.me/submissions/a6a1a252-913a-4d89-bf99-8d142191b98b

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
import Definitions.hex_35.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickeningStatement
import Definitions.hex_20.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsActOfHom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_67.hex_07.Thm_GlobalTheory_CompanionTheory_ThickHom_isNilpotent_of_mem
import Theorems.hex_23.hex_c5.Thm_GlobalTheory_LogCris_CupModel_isNilpotent_of_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThickAct
namespace GlobalTheory.CompanionTheory.ThickAct
theorem _root_.solution {b : Base} {L : b.Fun} (q : b.Rˣ) (hq : (q : b.R) - 1 ∈ b.I) (D : Thick L)
    {R : Type} [CommRing R] {d : ℕ} (τ : Fin d → Rˣ) (t : Fin d → D.B)
    (g : ∀ T : Thick L, R →+* T.B ⧸ T.J)
    (hcl : ∀ (T : Thick L) (c : D ⟶ T) (k : Fin d), Ideal.Quotient.mk T.J (c.φ (t k)) = g T (τ k))
    (hex : ∀ (T : Thick L) (u : Fin d → T.B), (∀ k, Ideal.Quotient.mk T.J (u k) = g T (τ k)) →
      ∃! c : D ⟶ T, ∀ k, c.φ (t k) = u k) :
    ∃ A : Act (𝟭 _) (thU L q hq) d D, ∀ (T : Thick L) (a : Fin d → (thU L q hq).U T) (c : D ⟶ T) (k : Fin d),
      (A.act a c).φ (t k) = ((a k).1 : T.B) * c.φ (t k) := by
  classical
  have hunit : ∀ (T : Thick L) (x : T.B), IsUnit (Ideal.Quotient.mk T.J x) → IsUnit x := by
    intro T x hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : x * y' - 1 ∈ T.J := by
      rw [← Ideal.Quotient.eq, map_mul, map_one]
      exact hy
    have h1 : IsUnit (1 + (x * y' - 1)) := (GlobalTheory.LogCris.CupModel.isNilpotent_of_mem T hm).isUnit_one_add
    rw [add_sub_cancel] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hker : ∀ (T : Thick L) (x : (thU L q hq).U T), Ideal.Quotient.mk T.J ((x.1 : T.Bˣ) : T.B) = 1 :=
    fun T x => congrArg Units.val (MonoidHom.mem_ker.1 x.2)
  have hlift : ∀ (T : Thick L) (a : Fin d → (thU L q hq).U T) (c : D ⟶ T) (k : Fin d),
      Ideal.Quotient.mk T.J (((a k).1 : T.B) * c.φ (t k)) = g T (τ k) := by
    intro T a c k
    rw [map_mul, hker, one_mul, hcl]
  have hu : ∀ (T : Thick L) (c₁ c₂ : D ⟶ T), (∀ k, c₁.φ (t k) = c₂.φ (t k)) → c₁ = c₂ := by
    intro T c₁ c₂ h
    obtain ⟨c, _, hc⟩ := hex T (fun k => c₂.φ (t k)) (fun k => hcl T c₂ k)
    exact (hc c₁ h).trans (hc c₂ fun _ => rfl).symm
  choose act hact using fun (T : Thick L) (a : Fin d → (thU L q hq).U T) (c : D ⟶ T) =>
    (hex T _ (hlift T a c)).exists
  have hw : ∀ (T : Thick L) (e : D ⟶ T) (k : Fin d), IsUnit (e.φ (t k)) := fun T e k =>
    hunit T _ (by rw [hcl]; exact (τ k).isUnit.map (g T))
  refine ⟨⟨@fun T a c => act T a c, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T c
    show act T 1 c = c
    apply hu
    intro k
    rw [hact]
    simp
  · intro T a b c
    show act T (a * b) c = act T a (act T b c)
    apply hu
    intro k
    rw [hact, hact, hact]
    exact mul_assoc (((a k).1 : T.Bˣ) : T.B) (((b k).1 : T.Bˣ) : T.B) (c.φ (t k))
  · intro T T' a c φ
    show act T a c ≫ φ = act T' (fun k => (thU L q hq).map φ (a k)) (c ≫ φ)
    apply hu
    intro k
    rw [hact]
    change φ.φ ((act T a c).φ (t k)) = _
    rw [hact, map_mul]
    rfl
  · intro T
    show Nonempty (D ⟶ T)
    choose u hu' using fun k => Ideal.Quotient.mk_surjective (I := T.J) (g T (τ k))
    exact ⟨(hex T u hu').exists.choose⟩
  · intro T
    show ∀ c c' : D ⟶ T, ∃! a, act T a c = c'
    intro c c'
    let a : Fin d → (thU L q hq).U T := fun k =>
      ⟨(hw T c' k).unit * ((hw T c k).unit)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        have e : Units.map (Ideal.Quotient.mk T.J).toMonoidHom (hw T c' k).unit =
            Units.map (Ideal.Quotient.mk T.J).toMonoidHom (hw T c k).unit := by
          apply Units.ext
          simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hcl]
        rw [e, mul_inv_cancel]⟩
    refine ⟨a, ?_, ?_⟩
    · apply hu
      intro k
      rw [hact]
      change (((hw T c' k).unit * ((hw T c k).unit)⁻¹ : T.Bˣ) : T.B) * c.φ (t k) = c'.φ (t k)
      rw [Units.val_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, IsUnit.unit_spec]
    · intro a' ha'
      funext k
      apply Subtype.ext
      apply Units.ext
      have h := congrArg (fun e : D ⟶ T => e.φ (t k)) ha'
      simp only [hact] at h
      change ((a' k).1 : T.B) = (((hw T c' k).unit * ((hw T c k).unit)⁻¹ : T.Bˣ) : T.B)
      rw [Units.val_mul, IsUnit.unit_spec (hw T c' k), ← h, mul_assoc, IsUnit.mul_val_inv, mul_one]
  · intro T a c k
    exact hact T a c k
end GlobalTheory.CompanionTheory.ThickAct
