-- Prove2me | solution 1 for GlobalTheory.ValUnit.unitOff_val
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:02:55.855639+00:00
-- url     : https://prove2.me/submissions/90f39185-82e6-4913-9d59-c77e0488ba26

import Mathlib
import Definitions.hex_99.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CentralInvolutionRing
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_HeckeProduct_productRule
import Theorems.hex_5a.hex_c3.Thm_GlobalTheory_ValUnit_exists_pow_eq_span
import Theorems.hex_51.hex_89.Thm_GlobalTheory_ValUnit_exists_pow_sub_one
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_ValUnit_unitOff_div_norm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_inv_lemma {q : ℕ} {u : ℂ} (hu : UnitOff q u) : UnitOff q u⁻¹ := by
  unfold UnitOff at hu ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  exact ⟨inv_ne_zero hu0, m, hu2, by rwa [inv_inv]⟩
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem isIntegral_natCast_lemma (q : ℕ) : IsIntegral ℤ (q : ℂ) := by
  have h := (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (q : ℤ)))
  simpa using h
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_of_pow_lemma {q : ℕ} {u : ℂ} {N : ℕ} (hN : 0 < N) (hu : UnitOff q (u ^ N)) :
    UnitOff q u := by
  unfold UnitOff at hu ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hu0' : u ≠ 0 := fun h => hu0 (by rw [h, zero_pow (Nat.succ_ne_zero N')])
  refine ⟨hu0', m, ?_, ?_⟩
  · apply IsIntegral.of_pow (Nat.succ_pos N')
    have e : ((q : ℂ) ^ m * u) ^ (N' + 1) = (q : ℂ) ^ (m * N') * ((q : ℂ) ^ m * u ^ (N' + 1)) := by ring
    rw [e]
    exact ((isIntegral_natCast_lemma q).pow _).mul hu1
  · apply IsIntegral.of_pow (Nat.succ_pos N')
    have e : ((q : ℂ) ^ m * u⁻¹) ^ (N' + 1) =
        (q : ℂ) ^ (m * N') * ((q : ℂ) ^ m * (u ^ (N' + 1))⁻¹) := by
      rw [← inv_pow]
      ring
    rw [e]
    exact ((isIntegral_natCast_lemma q).pow _).mul hu2
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_mul_lemma {q : ℕ} {u w : ℂ} (hu : UnitOff q u) (hw : UnitOff q w) :
    UnitOff q (u * w) := by
  unfold UnitOff at hu hw ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  obtain ⟨hw0, n, hw1, hw2⟩ := hw
  refine ⟨mul_ne_zero hu0 hw0, m + n, ?_, ?_⟩
  · have e : (q : ℂ) ^ (m + n) * (u * w) = ((q : ℂ) ^ m * u) * ((q : ℂ) ^ n * w) := by ring
    rw [e]
    exact hu1.mul hw1
  · have e : (q : ℂ) ^ (m + n) * (u * w)⁻¹ = ((q : ℂ) ^ m * u⁻¹) * ((q : ℂ) ^ n * w⁻¹) := by
      rw [mul_inv]
      ring
    rw [e]
    exact hu2.mul hw2
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_one_lemma {q : ℕ} : UnitOff q 1 := by
  unfold UnitOff
  refine ⟨one_ne_zero, 0, ?_, ?_⟩
  · rw [pow_zero, mul_one]
    exact isIntegral_one
  · rw [pow_zero, inv_one, mul_one]
    exact isIntegral_one
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_prod_lemma {q : ℕ} {I : Type} (s : Finset I) (f : I → ℂ)
    (hf : ∀ i ∈ s, UnitOff q (f i)) : UnitOff q (∏ i ∈ s, f i) :=
  Finset.prod_induction f (UnitOff q) (fun _ _ => unitOff_mul_lemma) unitOff_one_lemma hf
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_val_lemma {L : Type} [Field L] [NumberField L] (φ : L →+* ℂ) (b c : 𝓞 L) (q N : ℕ)
    (hb : b ≠ 0) (hc : c * b = (q : 𝓞 L) ^ N) : UnitOff q (φ (algebraMap (𝓞 L) L b)) := by
  have hφb : φ (algebraMap (𝓞 L) L b) ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ φ.injective, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 L) L)]
    exact hb
  have hint : ∀ x : 𝓞 L, IsIntegral ℤ (φ (algebraMap (𝓞 L) L x)) := fun x =>
    map_isIntegral_int φ (RingOfIntegers.isIntegral_coe x)
  have hrel : φ (algebraMap (𝓞 L) L c) * φ (algebraMap (𝓞 L) L b) = (q : ℂ) ^ N := by
    rw [← map_mul, ← map_mul, hc, map_pow, map_pow, map_natCast, map_natCast]
  unfold UnitOff
  refine ⟨hφb, N, ((isIntegral_natCast_lemma q).pow N).mul (hint b), ?_⟩
  rw [← hrel, mul_assoc, mul_inv_cancel₀ hφb, mul_one]
  exact hint c
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_zpow_lemma {q : ℕ} {u : ℂ} (hu : UnitOff q u) (k : ℤ) : UnitOff q (u ^ k) := by
  have hpow : ∀ n : ℕ, UnitOff q (u ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact unitOff_one_lemma
    | succ n ih => rw [pow_succ]; exact unitOff_mul_lemma ih hu
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n
  | negSucc n => rw [zpow_negSucc]; exact unitOff_inv_lemma (hpow _)
end GlobalTheory.ValUnit
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) (I : Type) [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (q : ℕ), χ.HasInf φ n → {w | ¬ χ.UnrAt w}.Finite → (∀ w, χ.TameAt w) → χ.UnrAt v → (q : 𝓞 L) ∈ v.asIdeal → GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing.UnitOff q ((χ.val v : ℂˣ) : ℂ) := by
  intro L _ _ χ I _ φ n v q hinf hfin htame hunr hq
  classical
  obtain ⟨S, hSmem⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ w, w ∈ S ↔ ¬ χ.UnrAt w :=
    ⟨hfin.toFinset, fun w => by simp⟩
  have hS : ∀ w, w ∉ S → χ.UnrAt w := fun w hw => by
    by_contra hc
    exact hw ((hSmem w).2 hc)
  have hvS : v ∉ S := fun hv => (hSmem v).1 hv hunr
  obtain ⟨h, a, hh, ha0, hspan⟩ := exists_pow_eq_span v
  have hav : ∀ w : HeightOneSpectrum (𝓞 L), a ∈ w.asIdeal → w = v := by
    intro w haw
    have h1 : v.asIdeal ^ h ≤ w.asIdeal := by
      rw [hspan, Ideal.span_singleton_le_iff_mem]
      exact haw
    have h2 : v.asIdeal ≤ w.asIdeal := fun x hx =>
      w.isPrime.mem_of_pow_mem h (h1 (Ideal.pow_mem_pow hx h))
    exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2)).symm
  have haS : ∀ w ∈ S, a ∉ w.asIdeal := fun w hw haw => hvS (hav w haw ▸ hw)
  obtain ⟨M, hM, hMS⟩ := exists_pow_sub_one S a haS
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 L, b = a ^ M := ⟨_, rfl⟩
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact pow_ne_zero _ ha0
  have hbL : algebraMap (𝓞 L) L b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 L) L)]
    exact hb0
  obtain ⟨k, hkL⟩ : ∃ k : Lˣ, (k : L) = algebraMap (𝓞 L) L b := ⟨Units.mk0 _ hbL, rfl⟩
  have hbw : ∀ w : HeightOneSpectrum (𝓞 L), w ≠ v → b ∉ w.asIdeal := fun w hw hbw' =>
    hw (hav w (w.isPrime.mem_of_pow_mem M (hb ▸ hbw')))
  have hord : ∀ w : HeightOneSpectrum (𝓞 L), w ≠ v → ordF w k = 0 := by
    intro w hw
    unfold ordF
    rw [hkL, (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).2 (hbw w hw)]
    simp
  have hbv : b ∈ v.asIdeal := by
    have hav' : a ∈ v.asIdeal := by
      have h3 : a ∈ v.asIdeal ^ h := by
        rw [hspan]
        exact Ideal.mem_span_singleton_self a
      exact Ideal.pow_le_self hh.ne' h3
    rw [hb]
    exact Ideal.pow_mem_of_mem _ hav' _ hM
  have hordv : 0 < ordF v k := by
    unfold ordF
    rw [hkL]
    have hlt : v.valuation L (algebraMap (𝓞 L) L b) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem (v := v) (K := L) b).2 hbv
    have hne : v.valuation L (algebraMap (𝓞 L) L b) ≠ 0 := (Valuation.ne_zero_iff _).2 hbL
    have hlog : WithZero.log (v.valuation L (algebraMap (𝓞 L) L b)) < 0 := by
      rw [WithZero.log_lt_iff_lt_exp hne]
      simpa using hlt
    omega
  have hfp : (∏ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : w ∉ S), χ.val w ^ ordF w k) =
      χ.val v ^ ordF v k := by
    rw [finprod_eq_single _ v (fun w hw => by simp only [hord w hw, zpow_zero, finprod_one]),
      finprod_eq_if, if_pos hvS]
  have e1 : ∀ (w : HeightOneSpectrum (𝓞 L)) (x : L),
      Valued.v (algebraMap L (w.adicCompletion L) x) = w.valuation L x := fun w x =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) x
  have hloc : ∏ w ∈ S, χ.locK w k = 1 := by
    apply Finset.prod_eq_one
    intro w hw
    have hwv : w ≠ v := fun e => hvS (e ▸ hw)
    have hunit : Valued.v ((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) = 1 := by
      have e2 : ((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) =
          algebraMap L _ (algebraMap (𝓞 L) L b) := by
        rw [← hkL]
        rfl
      rw [e2, e1, HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)]
      exact hbw w hwv
    have hsub : Valued.v (((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) - 1) ≤
        WithZero.exp (-((1 : ℕ) : ℤ)) := by
      have e3 : ((atFin w k : (w.adicCompletion L)ˣ) : w.adicCompletion L) - 1 =
          algebraMap L _ (algebraMap (𝓞 L) L (b - 1)) := by
        rw [map_sub, map_one, map_sub, map_one, ← hkL]
        rfl
      rw [e3, e1, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, pow_one, hb]
      exact hMS w hw
    exact htame w (atFin w k) hunit hsub
  have hPR : χ.inf k * (∏ w ∈ S, χ.locK w k) *
      (∏ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : w ∉ S), χ.val w ^ ordF w k) = 1 := by
    first
      | exact GlobalTheory.HeckeProduct.productRule χ S hS k
      | exact hecke_product_rule L χ S hS k
      | exact PI.HeckeProdW.productRule χ S hS k
      | exact GlobalTheory.TypeValues.productRule χ S hS k
      | exact GlobalTheory.HeckeProduct.hchar_productRule L χ S hS k
  rw [hfp, hloc, mul_one] at hPR
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ordF v k = N := ⟨(ordF v k).toNat, (Int.toNat_of_nonneg hordv.le).symm⟩
  have hNpos : 0 < N := by omega
  rw [hN, zpow_natCast] at hPR
  have hPR2 := eq_inv_of_mul_eq_one_right hPR
  have hValPow : ((χ.val v : ℂˣ) : ℂ) ^ N = ((χ.inf k : ℂˣ) : ℂ)⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, hPR2, Units.val_inv_eq_inv_val]
  have hqb : (q : 𝓞 L) ^ (h * M) ∈ Ideal.span {b} := by
    have e4 : Ideal.span {b} = v.asIdeal ^ (h * M) := by
      rw [hb, ← Ideal.span_singleton_pow, ← hspan, pow_mul]
    rw [e4]
    exact Ideal.pow_mem_pow hq _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hqb
  apply unitOff_of_pow_lemma hNpos
  rw [hValPow]
  apply unitOff_inv_lemma
  rw [hinf k]
  refine unitOff_prod_lemma Finset.univ _ (fun i _ => ?_)
  apply unitOff_zpow_lemma
  apply unitOff_div_norm
  rw [hkL]
  exact unitOff_val_lemma (φ i) b c q (h * M) hb0 hc
