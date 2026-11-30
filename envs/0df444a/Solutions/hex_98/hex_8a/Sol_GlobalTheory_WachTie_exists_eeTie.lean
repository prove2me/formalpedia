-- Prove2me | solution 1 for GlobalTheory.WachTie.exists_eeTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:20.975669+00:00
-- url     : https://prove2.me/submissions/0fd3269a-3d52-4cb9-9d98-929151759cc5

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueAlgHomOfPadicLocalization
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_85.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordInjectiveRangeMem
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixGamma
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearMatrixComm
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Theorems.hex_9b.hex_95.Thm_GlobalTheory_WachTie_isAdicComplete_pi
import Theorems.hex_cf.hex_d7.Thm_GlobalTheory_WachTie_sum_DelF_mul
import Theorems.hex_a5.hex_a9.Thm_GlobalTheory_completed_localisation_invariants
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_existsUnique_algHom_of_padic_localization
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr
open GlobalTheory GlobalTheory.WachTie
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ}
namespace GlobalTheory.WachTie
theorem _root_.solution [IsDomain O] [CharZero O] [NeZero n] (hp : PD.p = l) (R : Fr l O)
    (j : O⟦X⟧ →ₐ[O] O⟦X⟧) (h : FrTie W R j) (hc : IsUnit (W.DelF.card : O)) :
    ∃ jE, EETie W R j jE := by
  subst hp
  obtain ⟨hinj, hr, hφ, hγ, -, -, hX, -⟩ := h
  have hs0 : R.s ≠ 0 := fun h0 => by
    have h1 := R.es
    have := R.prime.two_le
    rw [h0] at h1; omega
  let ι : LetA O n →ₐ[O] (ZMod n → R.EE) := AlgHom.pi fun i =>
    (IsScalarTower.toAlgHom O O⟦X⟧ R.EE).comp (Pi.evalAlgHom O (fun _ : ZMod n => O⟦X⟧) i)
  let ι' : LetA O n →ₐ[O] W.EE := IsScalarTower.toAlgHom O _ _
  have hι : IsUnit (ι letπ) := Pi.isUnit_iff.2 fun _ => R.EE_X
  have hf : IsUnit (ι' (letγ j letπ)) := by
    obtain ⟨w, hw⟩ := hX.symm
    have : (letγ j letπ : LetA O n) = letπ ^ R.s * fun _ => (w : O⟦X⟧) := funext fun _ => hw.symm
    rw [this, map_mul, map_pow]
    exact (W.EE_π.pow _).mul (IsUnit.map _ (Pi.isUnit_iff.2 fun _ => w.isUnit))
  haveI := R.EE_complete
  have hcomp := isAdicComplete_pi (ι := ZMod n) (E := R.EE) PD.p
  have hdense : ∀ (y : ZMod n → R.EE) (k : ℕ), ∃ (a : LetA O n) (m : ℕ),
      (PD.p : ZMod n → R.EE) ^ k ∣ y * ι (letπ ^ m) - ι a := by
    intro y k
    choose a m ham using fun i => R.EE_dense (y i) k
    refine ⟨fun i => a i * X ^ (Finset.univ.sup m - m i), Finset.univ.sup m, ?_⟩
    rw [pi_dvd_iff]
    intro i
    have h1 := (ham i).mul_right (algebraMap O⟦X⟧ R.EE (X ^ (Finset.univ.sup m - m i)))
    rw [sub_mul, mul_assoc, ← map_mul, ← map_mul, ← pow_add,
      Nat.add_sub_cancel' (Finset.le_sup (f := m) (Finset.mem_univ i))] at h1
    exact h1
  have hsat : ∀ (a : LetA O n) (k : ℕ), (PD.p : ZMod n → R.EE) ^ k ∣ ι a → (PD.p : LetA O n) ^ k ∣ a := by
    intro a k h
    rw [pi_dvd_iff] at h ⊢
    exact fun i => R.EE_sat (a i) k (h i)
  have up := fun (f : LetA O n →ₐ[O] W.EE) (hf : IsUnit (f letπ)) =>
    GlobalTheory.existsUnique_algHom_of_padic_localization PD.p letπ ι f hι hf W.EE_complete hdense hsat
  obtain ⟨jE, hjE, -⟩ := up (ι'.comp (letγ j)) hf
  have hjsat : ∀ (a : O⟦X⟧) (k : ℕ), (PD.p : O⟦X⟧) ^ k ∣ j a → (PD.p : O⟦X⟧) ^ k ∣ a := by
    rintro a k ⟨c, hc⟩
    have h0 : (PD.p : O⟦X⟧) ^ k ≠ 0 := pow_ne_zero _ (by
      rw [← map_natCast (C : O →+* O⟦X⟧), Ne, map_eq_zero_iff _ C_injective]
      exact Nat.cast_ne_zero.2 R.prime.ne_zero)
    obtain ⟨c', rfl⟩ := (hr c).2 fun δ hδ => by
      have h1 := (hr (j a)).1 ⟨a, rfl⟩ δ hδ
      rw [hc, map_mul, map_pow, map_natCast] at h1
      exact mul_left_cancel₀ h0 h1
    exact ⟨c', hinj (by rw [map_mul, map_pow, map_natCast, hc])⟩
  obtain ⟨e1, e2⟩ := GlobalTheory.completed_localisation_invariants PD.p letπ letπ ι ι' (letγ j) jE W.DelF W.γA (fun g => W.γE g) hjE
    (fun d a => W.γE_ext d a) hι hcomp W.EE_complete hdense
    (fun y k => by
      obtain ⟨a, m, h⟩ := W.EE_dense y k
      exact ⟨a, m, Ideal.mem_span_singleton.1 h⟩)
    (fun a k h => W.EE_sat a k (Ideal.mem_span_singleton.2 h))
    (fun a k h => by
      rw [pi_dvd_iff] at h ⊢
      exact fun i => hjsat (a i) k (h i))
    (by
      rw [pi_dvd_iff]
      exact fun _ => (dvd_pow_self X hs0).trans hX.symm.dvd)
    hc
    (fun a' => by
      constructor
      · rintro ⟨a, rfl⟩ d hd
        exact funext fun i => (hr _).1 ⟨a i, rfl⟩ d hd
      · intro h
        choose a ha using fun i => (hr (a' i)).2 fun d hd => congrFun (h d hd) i
        exact ⟨a, funext ha⟩)
    (fun a' d hd => by
      rw [map_sum, ← sum_DelF_mul W (fun δ => W.γA δ a') d hd]
      refine Finset.sum_congr rfl fun δ _ => funext fun i => ?_
      change W.γ₀ d (W.γ₀ δ (a' i)) = W.γ₀ (d * δ) (a' i)
      rw [map_mul]; rfl)
  refine ⟨jE, hjE, e1, e2, fun x => ?_, fun x => ?_⟩
  · let sh : (ZMod n → R.EE) →ₐ[O] (ZMod n → R.EE) := AlgHom.pi fun i =>
      R.φE.comp (Pi.evalAlgHom O (fun _ : ZMod n => R.EE) (i - 1))
    have := (up (W.φE.comp (ι'.comp (letγ j))) (hf.map W.φE)).unique (y₁ := jE.comp sh)
      (y₂ := W.φE.comp jE) (fun a => by
        have h1 : sh (ι a) = ι (letφ R.φ a) := funext fun i => R.φE_ext _
        have h2 : letγ j (letφ R.φ a) = letφ W.φ₀ (letγ j a) := funext fun i => hφ _
        rw [AlgHom.comp_apply, h1, hjE, AlgHom.comp_apply, h2]
        exact (W.φE_ext _).symm) (fun a => by rw [AlgHom.comp_apply, hjE]; rfl)
    exact DFunLike.congr_fun this x
  · let sh : (ZMod n → R.EE) →ₐ[O] (ZMod n → R.EE) := AlgHom.pi fun i =>
      R.γE.comp (Pi.evalAlgHom O (fun _ : ZMod n => R.EE) i)
    have := (up ((W.γE W.gam).comp (ι'.comp (letγ j))) (hf.map (W.γE W.gam))).unique
      (y₁ := jE.comp sh) (y₂ := (W.γE W.gam).comp jE) (fun a => by
        have h1 : sh (ι a) = ι (letγ R.γ a) := funext fun i => R.γE_ext _
        have h2 : letγ j (letγ R.γ a) = letγ (W.γ₀ W.gam) (letγ j a) := funext fun i => hγ _
        rw [AlgHom.comp_apply, h1, hjE, AlgHom.comp_apply, h2]
        exact (W.γE_ext _ _).symm) (fun a => by rw [AlgHom.comp_apply, hjE]; rfl)
    exact DFunLike.congr_fun this x
end GlobalTheory.WachTie
