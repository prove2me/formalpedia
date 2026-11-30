-- Prove2me | solution 1 for GlobalTheory.ResidueCharacterDense.prod_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:05:55.391249+00:00
-- url     : https://prove2.me/submissions/5737db36-95be-445b-8d43-6cc90beec3e8

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_92.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceIsNonarchimedeanLocalFieldSingleBlock
import Theorems.hex_14.hex_e0.Thm_GlobalTheory_ResidueCharacterDense_isOpen_ball
import Theorems.hex_45.hex_08.Thm_GlobalTheory_ResidueCharacterDense_tendsto_pow_zero
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_ResidueCharacterDense_exists_int_of_norm_le
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_ResidueCharacterDense_transport
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_ResidueCharacterDense_resChar_eq_iff
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_ResidueCharacterDense_t2Space_isNonarchimedeanLocalField_singleBlock
import Theorems.hex_c9.hex_29.Thm_GlobalTheory_ResidueCharacterDense_sum_local_trace
import Theorems.hex_21.hex_65.Thm_GlobalTheory_ResidueCharacterDense_psi_eq
import Theorems.hex_0c.hex_a8.Thm_GlobalTheory_ResidueCharacterDense_exp_int
import Theorems.hex_c6.hex_aa.Thm_GlobalTheory_ResidueCharacterDense_exists_mul_pow_int
import Theorems.hex_25.hex_71.Thm_GlobalTheory_ResidueCharacterDense_psi_eq_one
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ResidueCharacterDense
open Formalism.MainNotions.S.Loc
namespace GlobalTheory.ResidueCharacterDense
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hE : Module.finrank F E = 2) {sig : E →ₐ[F] E}
    (A : (p : HeightOneSpectrum (𝓞 F)) → LocAt F E sig p) {l : ℕ} (hl : l.Prime) (y : E)
    (hy : IsIntegral ℤ y) (k : ℕ) :
    Set.Finite (Function.mulSupport fun p : HeightOneSpectrum (𝓞 F) =>
      (A p).psiE ((A p).ιE (y / (l : E) ^ k))) ∧
    ∏ᶠ p : HeightOneSpectrum (𝓞 F), (A p).psiE ((A p).ιE (y / (l : E) ^ k)) =
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ E (y / (l : E) ^ k) : ℚ) : ℂ)) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have hl0 : (l : 𝓞 F) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hfin : {p : HeightOneSpectrum (𝓞 F) | resChar p = l}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(l : 𝓞 F)}) (by simpa using hl0)).subset ?_
    intro p hp
    rw [Set.mem_setOf_eq, Ideal.dvd_span_singleton]
    exact (resChar_eq_iff p (A p).ellPrime.out hl).mp hp
  have hsupp : (Function.mulSupport fun p : HeightOneSpectrum (𝓞 F) =>
      (A p).psiE ((A p).ιE (y / (l : E) ^ k))) ⊆ {p | resChar p = l} := by
    intro p hp
    by_contra h
    exact hp (psi_eq_one hE (A p) hl h y hy k)
  refine ⟨hfin.subset hsupp, ?_⟩
  let S : Type := {p : HeightOneSpectrum (𝓞 F) | resChar p = l}
  letI : Fintype S := hfin.fintype
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simpa using hsupp),
    Finset.prod_subtype (F := (inferInstance : Fintype S)) hfin.toFinset
      (p := fun p => p ∈ {p : HeightOneSpectrum (𝓞 F) | resChar p = l}) (by simp)]
  set x := y / (l : E) ^ k with hx
  have hres : ∀ s : S, resChar s.1 = l := fun s => s.2
  have hF : ∀ p : HeightOneSpectrum (𝓞 F), Fact (resChar p).Prime := fun p => (A p).ellPrime
  choose alg hc hf ht using fun s : S =>
    transport (resChar s.1) l (hres s) (A s.1).Fp (A s.1).qlCont (A s.1).qlFin
  choose a ha hb hψ using fun s : S => psi_eq hE (A s.1) x
  choose n hn using ha
  simp_rw [ht] at hb
  have hlf : ∀ s : S, IsNonarchimedeanLocalField (A s.1).Fp := fun s => (A s.1).lf
  have : ∀ s : S, T2Space (A s.1).Fp := fun s => t2Space_isNonarchimedeanLocalField_singleBlock _
  have : ∀ s : S, CharZero (A s.1).Fp := fun s => (A s.1).char0
  have : ∀ s : S, ContinuousSMul ℚ_[l] (A s.1).Fp := fun s =>
    continuousSMul_of_algebraMap _ _ (hc s)
  have hsum := sum_local_trace (l := l) (S := S) Subtype.val Subtype.val_injective
    (fun I hI hlI => ⟨⟨⟨I, hI, fun h => hl0 (by simpa [h] using hlI)⟩,
      (resChar_eq_iff _ (hF _).out hl).mpr hlI⟩, rfl⟩)
    (fun s => (A s.1).Fp) (fun s => (A s.1).ιF) (fun s => {z | valuation _ z < 1})
    (fun s => (A s.1).dense) (fun s => isOpen_ball _)
    (fun s z => by
      have h := (A s.1).val 1 z
      rw [Valuation.Compatible.vle_iff_le (v := valuation _)] at h
      simp only [map_one] at h
      rw [Set.mem_setOf_eq, ← not_le, ← not_le, h])
    (fun s z hz => tendsto_pow_zero _ z hz) (Algebra.trace F E x)
  rw [Algebra.trace_trace] at hsum
  have hnorm : ‖((Algebra.trace ℚ E x - ∑ s, a s : ℚ) : ℚ_[l])‖ ≤ 1 := by
    push_cast
    rw [← hsum, ← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => hb s
  let N := k + ∑ s, n s
  choose m hm using fun s : S => exists_mul_pow_int (a s) l (n s) (by rw [hn s, hres s]) N
    ((Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans
      (Nat.le_add_left _ _))
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) hy)
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have e1 : Algebra.trace ℚ E x = ((l : ℚ) ^ k)⁻¹ * r := by
    have : x = ((l : ℚ) ^ k)⁻¹ • y := by
      rw [hx, Algebra.smul_def]; simp [div_eq_inv_mul]
    rw [this, map_smul, ← hr]; simp
  obtain ⟨c, hc⟩ := exists_int_of_norm_le _ N (r * l ^ (∑ s, n s) - ∑ s, m s) (by
    rw [sub_mul, Finset.sum_mul, e1]
    simp_rw [hm]
    push_cast
    simp only [N, pow_add]
    field_simp) hnorm
  have e2 : Algebra.trace ℚ E x = ∑ s, a s + c := by linear_combination hc
  rw [e2, Rat.cast_add, mul_add, Complex.exp_add, exp_int, mul_one, Rat.cast_sum, Finset.mul_sum,
    Complex.exp_sum]
  exact Finset.prod_congr rfl fun s _ => hψ s
end GlobalTheory.ResidueCharacterDense
