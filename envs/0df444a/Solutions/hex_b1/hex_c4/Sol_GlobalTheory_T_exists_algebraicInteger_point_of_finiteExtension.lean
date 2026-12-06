-- Prove2me | solution 1 for GlobalTheory.T.exists_algebraicInteger_point_of_finiteExtension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:02:17.829899+00:00
-- url     : https://prove2.me/submissions/47e6b4c3-aad6-40e4-acc3-d913c523f41d

import Mathlib
import Definitions.hex_75.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicIntegerPointOfFiniteExtension
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_1a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrReadingInCpOfFiniteResidueStatement
import Definitions.hex_9b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicIntegerPointOfFiniteExtensionStatement
import Theorems.hex_89.hex_0a.Thm_Formalism_L2_Pj_LocFldPf_exists_e
import Theorems.hex_39.hex_0b.Thm_Formalism_L2_Pj_LocFldPf_finite_res
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_93.hex_c6.Thm_GlobalTheory_GeoTie_NumPt_exists_vV_map
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_GeoTie_PtC_exists_of_reading
import Theorems.hex_6b.hex_25.Thm_GlobalTheory_Reg_evR_eq_map_of_test_point
import Theorems.hex_b3.hex_df.Thm_GlobalTheory_T_exists_cdvrReadingInCp_of_finiteResidue
import Theorems.hex_9b.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_trans
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
section Field
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (φ : F →+* ℂ_[p])
end Field
end GlobalTheory.GeoTie
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
section Field
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (φ : F →+* ℂ_[p])
end Field
end GlobalTheory.GeoTie
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
section Field
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (φ : F →+* ℂ_[p])
end Field
end GlobalTheory.GeoTie
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoTie.NumPt
section Main
open LocFldPf HeightOneSpectrum
theorem exists_ptC_of_finExt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] (φ : c.F →+* ℂ_[p]), IntAll Xo c →
    ∀ (L : Type) [Field L] [Algebra c.F L] [FiniteDimensional c.F L] (σ : L →+* ℂ_[p]),
      (∀ a, σ (algebraMap c.F L a) = φ a) → ∀ (y : FrPt Xo c L) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ),
      ∃ (z : PtC Xo c φ) (u : ℂ_[p]), u ≠ 0 ∧ ∀ f ∈ sec Xo c a n, valC z.1 f = u * σ (evR Xo c f y) := by
  intro E _ _ _ H Dw l Xo c p _ φ hIA L _ _ _ σ hσ y a n
  haveI : NumberField c.F := { to_charZero := inferInstance, to_finiteDimensional := c.fin }
  haveI : NumberField L := NumberField.of_module_finite c.F L
  have hL : GlobalTheory.Reg.EvLaws Xo c := (GlobalTheory.Reg.evLaws_genFr_nonempty_comp E H Dw l Xo c).1

  let w : HeightOneSpectrum (𝓞 L) := placeAt σ
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  haveI : CharZero (adicCompletionIntegers L w) :=
    charZero_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective (𝓞 L) (adicCompletionIntegers L w))
  obtain ⟨e1, he1, h1⟩ := exists_e (L := L) w
  let T : CDVR := { V := adicCompletionIntegers L w, cpl := isAdicComplete w }
  let ι : L →+* T.Fr := kMap w
  have hOσ : OverLa (placeAt σ) T.V ι e1 := by
    refine ⟨he1, fun x => ?_⟩
    show vV (adicCompletionIntegers L w) (kMap w x) = _
    simp only [vV, vLa]
    rw [h1, WithZero.log_pow]
    push_cast
    ring
  have hFin : T.FinRes := finite_res w

  have hlies : w.asIdeal.LiesOver (placeAt φ).asIdeal := ⟨by
    ext b
    rw [Ideal.mem_comap, mem_placeAt, mem_placeAt]
    show _ ↔ ‖σ ((algebraMap (𝓞 c.F) (𝓞 L) b : 𝓞 L) : L)‖ < 1
    rw [show ((algebraMap (𝓞 c.F) (𝓞 L) b : 𝓞 L) : L) = algebraMap c.F L (b : c.F) from rfl, hσ]⟩
  let io : c.F →+* T.Fr := ι.comp (algebraMap c.F L)
  have he2 : (placeAt φ).asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal (placeAt φ).ne_bot
  have hO : OverLa (placeAt φ) T.V io ((placeAt φ).asIdeal.ramificationIdx' w.asIdeal * e1) := by
    refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero he2) he1, fun b => ?_⟩
    show vV (adicCompletionIntegers L w) (kMap w (algebraMap c.F L b)) = _
    simp only [vV, vLa]
    rw [h1, ← valuation_liesOver L (placeAt φ) w b, ← pow_mul, WithZero.log_pow]
    push_cast
    simp

  letI : Algebra c.F T.Fr := io.toAlgebra
  let ιA : L →ₐ[c.F] T.Fr := { ι with commutes' := fun _ => rfl }
  obtain ⟨yT, hyT⟩ := hL.bc L T.Fr ιA y

  obtain ⟨T', io', e', y', hO', hy'alg, φ', zz, t, hint, hmap, hbor⟩ := hIA (placeAt φ) T io _ hO hFin yT
  letI : Algebra c.F T'.Fr := io'.toAlgebra

  let ψ : T.Fr →+* T'.Fr := (φ' : T.Fr →+* T'.Fr)
  obtain ⟨r, hr⟩ := exists_vV_map (V := T.V) (V' := T'.V) ψ hint
  have hψio : ∀ b : c.F, ψ (io b) = io' b := fun b => φ'.commutes b
  have hp0 : vLa (placeAt φ) (p : c.F) ≠ 0 := by
    have hlt : (placeAt φ).valuation c.F (p : c.F) < 1 := by
      rw [show (p : c.F) = algebraMap (𝓞 c.F) c.F ((p : ℕ) : 𝓞 c.F) by simp,
        HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact natCast_mem_placeAt φ
    have hne : (placeAt φ).valuation c.F (p : c.F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    intro h0
    have : WithZero.log ((placeAt φ).valuation c.F (p : c.F)) = 0 := by
      simp only [vLa] at h0; omega
    have h2 := WithZero.exp_log hne
    rw [this, WithZero.exp_zero] at h2
    exact hlt.ne h2.symm
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      have h3 := hO'.2 (p : c.F)
      rw [← hψio, hr, h0] at h3
      simp only [Nat.cast_zero, zero_mul] at h3
      have : (e' : ℤ) ≠ 0 := by exact_mod_cast hO'.1.ne'
      exact (mul_ne_zero this hp0) h3.symm
    · exact h0
  have hOσ' : OverLa (placeAt σ) T'.V (ψ.comp ι) (r * e1) := hOσ.bc ψ hrpos hr

  obtain ⟨k', hk'⟩ := GlobalTheory.T.exists_cdvrReadingInCp_of_finiteResidue p L σ T' (ψ.comp ι) (r * e1) hOσ' hy'alg
  have hk : IsReading φ T' io' k' := by
    refine ⟨fun b => ?_, hk'.int⟩
    rw [← hψio, ← hσ b]
    exact hk'.comp (algebraMap c.F L b)

  obtain ⟨z₀, hz₀⟩ := PtC.exists_of_reading hk y' hy'alg
  refine ⟨z₀, k' (wchar (ex Dw a n) t), ?_, fun f hf => ?_⟩
  · rw [map_ne_zero]
    simp [wchar, Finset.prod_ne_zero_iff]
  · rw [hz₀ a n f hf]
    obtain ⟨q, χ, y₀, hy₀⟩ := hL.test L y
    have e1' : evR Xo c f y = χ (f q y₀) := GlobalTheory.Reg.evR_eq_map_of_test_point hL hf q χ y₀ y hy₀
    have e2 : evR Xo c f zz = (φ'.comp (ιA.comp χ)) (f q y₀) :=
      GlobalTheory.Reg.evR_eq_map_of_test_point hL hf q _ y₀ zz
        (ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_trans _ φ' (ReciprocityTheory.ChartRestriction.G.PullbackSections.frMap_trans χ ιA hy₀ hyT) hmap)
    have e3 : evI y' f = wchar (ex Dw a n) t * evR Xo c f zz :=
      hL.wt a n f hf T'.Fr t zz y'.1 (hL.test _ _) (hL.test _ _) hbor
    rw [e3, map_mul, e2, e1']
    congr 1
    exact hk'.comp (χ (f q y₀))
end Main
end GlobalTheory.GeoTie.NumPt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] (φ : c.F →+* ℂ_[p]), IntAll Xo c → ∀ (L : Type) [Field L] [Algebra c.F L] [FiniteDimensional c.F L] (σ : L →+* ℂ_[p]), (∀ a, σ (algebraMap c.F L a) = φ a) → ∀ (y : FrPt Xo c L) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∃ (z : PtC Xo c φ) (u : ℂ_[p]), u ≠ 0 ∧ ∀ f ∈ sec Xo c a n, valC z.1 f = u * σ (evR Xo c f y) := by
  first | exact @GlobalTheory.GeoTie.NumPt.exists_ptC_of_finExt | exact GlobalTheory.GeoTie.NumPt.exists_ptC_of_finExt | (intros; apply GlobalTheory.GeoTie.NumPt.exists_ptC_of_finExt <;> assumption)
