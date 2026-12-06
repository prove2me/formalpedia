-- Prove2me | solution 1 for GlobalTheory.UnfoldLaw.xiAt_law
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:19:22.665894+00:00
-- url     : https://prove2.me/submissions/c9827c3f-49ad-495f-a16a-be2e149cf64c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_57.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
import Definitions.hex_0b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VectorsLinearMapsBoundedDenominatorsAtPrime
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariant
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceUnramifiedPlace
import Definitions.hex_51.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceFlat
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Theorems.hex_8f.hex_71.Thm_GlobalTheory_T_phi_invariance_ramified_place_flat
import Theorems.hex_57.hex_59.Thm_GlobalTheory_T_phi_invariance_ramified_place_sharp
import Theorems.hex_83.hex_2b.Thm_GlobalTheory_T_phi_invariance_unramified_place
import Theorems.hex_02.hex_d2.Thm_GlobalTheory_T_prime_conditions_selected_set
import Theorems.hex_c8.hex_bb.Thm_GlobalTheory_UnfoldLaw_chArg_depth
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_UnfoldLaw_det_first_parabolic_eq_det_block
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_UnfoldLaw_jat_le
import Theorems.hex_96.hex_00.Thm_GlobalTheory_UnfoldLaw_movedHom_bdd
import Theorems.hex_60.hex_00.Thm_GlobalTheory_UnfoldLaw_phiAt_mod
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_UnfoldLaw_unfold_law
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.UnfoldLaw
theorem solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v, Pr.T v ∈ S) → L.Ok Ch sel mu cst G m2 → ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) (r : AutY X R (i + 1)) (g : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1))), r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) P.1) (L.h (i + 1) be P) → (∀ x, r (Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) (g x)) → ∀ x, XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (g.toLinearMap ∘ₗ x) * muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) = chiInv Ch sel mu cst (i + 1) P (L.h (i + 1) be P) r * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  intro X Pr R Ch sel S mu cst L G m2 hX hPr hsel hg hT hL i hi al be P r g hr hrg x
  have hm := hL.hm
  obtain ⟨hp, hu⟩ := (GlobalTheory.T.prime_conditions_selected_set Ch sel mu cst hX hPr hsel hg hT).1 P
  set h' := L.h i al P with hh'
  set h := L.h (i + 1) be P with hh
  have hk : h⁻¹ * r * h ∈ Jat (Pr := Pr) (R := R) cst.sharp (i + 1) P.1 := by
    have := hr.2
    simpa [Subgroup.mem_comap] using this
  have hdet : LinearEquiv.det (h⁻¹ * r * h) = LinearEquiv.det g := by
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, det_first_parabolic_eq_det_block hr.1.1 hrg]
  have hlaw : ∀ y, PhiAt Ch mu cst.sharp i P.1 ((h⁻¹ * r * h).toLinearMap ∘ₗ y) *
      muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
        lamRow Ch mu cst.sharp (i + 1) P.1 (h⁻¹ * r * h).toLinearMap * PhiAt Ch mu cst.sharp i P.1 y := by
    rw [← hdet]
    by_cases hP : P.1 ∈ Pr.vGs
    · rcases Bool.eq_false_or_eq_true cst.sharp with hs | hs
      · exact GlobalTheory.T.phi_invariance_ramified_place_sharp Ch sel mu cst _ i P (by omega) hp hu hP hs _ hk
      · exact GlobalTheory.T.phi_invariance_ramified_place_flat Ch sel mu cst _ i P (by omega) hp hu hP hs _ hk
    · exact GlobalTheory.T.phi_invariance_unramified_place Ch sel mu cst _ i P (by omega) hp hu hP _ hk
  obtain ⟨m, hb, hb'⟩ : ∃ m : ℕ,
      (∀ z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h,
        IntHom P.1 ((qOf P.1 : X.E) ^ m • z)) ∧ ∀ z, IntHom P.1 z → (qOf P.1 : X.E) ^ m • z ∈
          movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h :=
    movedHom_bdd _ _ h' h
  obtain ⟨hs, hinv⟩ := phiAt_mod Ch mu cst.sharp (i := i) (by omega) P.1
  have hmove : ∀ y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)),
      h.symm.toLinearMap ∘ₗ (r.toLinearMap ∘ₗ y) ∘ₗ h'.toLinearMap =
        (h⁻¹ * r * h).toLinearMap ∘ₗ (h.symm.toLinearMap ∘ₗ y ∘ₗ h'.toLinearMap) := fun y => LinearMap.ext fun v => by
    change h.symm (r _) = h.symm (r (h (h.symm _)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have key := unfold_law (K := X.K) (P := P.1) ⟨hp, hu⟩ (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1))
    (by unfold cOf; omega) (by unfold cOf; omega) (hL.cst_ok.D_pos P) ⟨hL.cst_ok.psi_add P, hL.cst_ok.psi_int P⟩
    (movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h)
    (fun z hz v hv => by
      rw [LinearMap.smul_apply, map_smul, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (hz v hv) _)
    hb hb' (chArg_depth hL hi al be P) (Psi := omPhi Ch sel mu cst i P h' h)
    (fun y hy => hs _ (right_ne_zero_of_mul hy))
    (fun y z hz => by
      unfold omPhi Loc.om
      rw [← hinv (h.symm.toLinearMap ∘ₗ y ∘ₗ h'.toLinearMap) (h.symm.toLinearMap ∘ₗ z ∘ₗ h'.toLinearMap) hz,
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul])
    hr.1 hrg
    (fun z => forall₂_congr fun v _ => by
      have := jat_le _ _ _ hk (h.symm (z (h' v)))
      rw [← this]
      exact (LinearMap.congr_fun (hmove z) v) ▸ Iff.rfl)
    (a := muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E))
    (b := lamRow Ch mu cst.sharp (i + 1) P.1 (h⁻¹ * r * h).toLinearMap)
    (fun y => by
      unfold omPhi Loc.om
      rw [hmove, mul_assoc, hlaw]
      ring)
    (A := cst.A + m) (B := cst.B + (m + cst.D P)) (by omega) (by omega) (((qOf P.1 : X.K) ^ (cst.B + (m + cst.D P)))⁻¹) x
  have hd := hL.deep (cst.A + m) (cst.B + (m + cst.D P)) (by omega) (by omega) i hi al be P
  unfold XiAt chiInv
  rw [← hd, mul_assoc, mul_left_comm (_ * _)]
  exact congrArg _ key
