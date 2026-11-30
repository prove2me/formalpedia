-- Prove2me | solution 1 for GlobalTheory.SumDatum.hasDatum_of_isSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:59.108757+00:00
-- url     : https://prove2.me/submissions/fbd237e2-22cf-459f-825d-479c3accfb2b

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
import Theorems.hex_19.hex_d8.Thm_GlobalTheory_SumDatum_appendEquiv_apply
import Theorems.hex_18.hex_a0.Thm_GlobalTheory_SumDatum_comp_append
import Theorems.hex_a8.hex_ac.Thm_GlobalTheory_SumDatum_exists_tateSplit
import Theorems.hex_52.hex_69.Thm_GlobalTheory_SumDatum_exists_lieSplit
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_SumDatum_exists_omegaDualSplit
import Theorems.hex_41.hex_7b.Thm_GlobalTheory_SumDatum_exists_filSplit
import Theorems.hex_50.hex_0c.Thm_GlobalTheory_SumDatum_exists_quotSplit
import Theorems.hex_ed.hex_06.Thm_GlobalTheory_SumDatum_bQuot_symm
import Theorems.hex_44.hex_18.Thm_GlobalTheory_SumDatum_pairingO_append
import Theorems.hex_89.hex_42.Thm_GlobalTheory_SumDatum_integrallyClosed_of_integers
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_PDivGroup_finrank_tate
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_PDivGroup_hodgeTate_tateMap
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_1d.hex_40.Thm_GlobalTheory_T_exists_ainfSandwichDatum_blockSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
namespace GlobalTheory.SumDatum
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C]
    [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ G G₁ G₂ : PDivGroup p O,
      IsSum G G₁ G₂ → HasDatum hε G₁ → HasDatum hε G₂ → HasDatum hε G := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε G G₁ G₂ ⟨i₁, i₂, q₁, q₂, h₁, h₂, h₁₂, h₂₁, h⟩
    ⟨D₁, e₁, fil₁, lie₁, hal₁, hb₁⟩ ⟨D₂, e₂, fil₂, lie₂, hal₂, hb₂⟩
  haveI := integrallyClosed_of_integers hv
  obtain ⟨D, hal, hbb⟩ := GlobalTheory.T.exists_ainfSandwichDatum_blockSum p C v O hv ε hε _ _ D₁ D₂
  obtain ⟨T, hT, hTs⟩ := exists_tateSplit i₁ i₂ q₁ q₂ h₁ h₂ h₁₂ h₂₁ h
  obtain ⟨L, hL⟩ := exists_lieSplit i₁ i₂ q₁ q₂ h₁ h₂ h₁₂ h₂₁ h
  obtain ⟨W, hW⟩ := exists_omegaDualSplit i₁ i₂ q₁ q₂ h₁ h₂ h₁₂ h₂₁ h
  obtain ⟨F, hF⟩ := exists_filSplit hbb
  obtain ⟨Q, hQ⟩ := exists_quotSplit hbb
  let e : G.Tate ≃ₗ[ℤ_[p]] (Fin (G₁.height + G₂.height) → ℤ_[p]) :=
    T ≪≫ₗ e₁.prodCongr e₂ ≪≫ₗ appendEquiv ℤ_[p] _ _
  have he : ∀ t, e t = Fin.append (e₁ (tateMap G G₁ O q₁ t)) (e₂ (tateMap G G₂ O q₂ t)) :=
    fun t => by simp [e, hT, appendEquiv_apply]
  have hes : ∀ a b, e.symm (Fin.append a b) = tateMap G₁ G O i₁ (e₁.symm a) +
      tateMap G₂ G O i₂ (e₂.symm b) := fun a b => by
    have : (appendEquiv ℤ_[p] G₁.height G₂.height).symm (Fin.append a b) = (a, b) :=
      (appendEquiv ℤ_[p] G₁.height G₂.height).symm_apply_apply (a, b)
    simp [e, this, hTs]
  have hh : G.height = G₁.height + G₂.height := by
    rw [← G.finrank_tate C, e.finrank_eq, Module.finrank_fin_fun]
  have key : ∃ (D : Datum ε (G₁.height + G₂.height) ℤ_[p])
      (e : G.Tate ≃ₗ[ℤ_[p]] (Fin (G₁.height + G₂.height) → ℤ_[p]))
      (fil : G.dual.omega ≃ₗ[O] D.Fil)
      (lie : ((Fin (G₁.height + G₂.height) → O) ⧸ D.Fil) ≃ₗ[O] G.Lie),
      (∀ t, D.al (toO e t) = (fil (hodgeTate G t) : Fin (G₁.height + G₂.height) → O)) ∧
        ∀ (x : G.Lie) (χ : G.dual.Tate), pairingO hε e (bQuot D (lie.symm x)) χ = x (dlog G χ) := by
    refine ⟨D, e, W ≪≫ₗ fil₁.prodCongr fil₂ ≪≫ₗ F.symm, Q ≪≫ₗ lie₁.prodCongr lie₂ ≪≫ₗ L.symm,
      fun t => ?_, fun x χ => ?_⟩
    · have ht : toO e t = Fin.append (toO e₁ (tateMap G G₁ O q₁ t))
          (toO e₂ (tateMap G G₂ O q₂ t)) := by
        show (fun i => padicToO p O (e t i)) = _
        rw [he]
        exact comp_append _ _ _
      rw [ht, hal, hal₁, hal₂, hodgeTate_tateMap, hodgeTate_tateMap]
      show _ = ((F.symm ((fil₁.prodCongr fil₂) (W (hodgeTate G t))) : D.Fil) :
        Fin (G₁.height + G₂.height) → O)
      rw [hW, LinearEquiv.prodCongr_apply, hF]
    · have hx : (Q ≪≫ₗ lie₁.prodCongr lie₂ ≪≫ₗ L.symm).symm x =
          Q.symm (lie₁.symm (lieMap G G₁ q₁ x), lie₂.symm (lieMap G G₂ q₂ x)) := by
        simp [hL]
      rw [hx, bQuot_symm hbb Q hQ, pairingO_append hε i₁ i₂ e e₁ e₂ hes, hb₁, hb₂,
        lieMap_apply, lieMap_apply, dlog_tateMap, dlog_tateMap, ← map_add]
      have hw := LinearMap.congr_fun (congrArg (omegaMap G G) h) (dlog G χ)
      rw [map_add, omegaMap_comp, omegaMap_comp, omegaMap_id] at hw
      exact congrArg x hw
  unfold HasDatum
  rw [hh]
  exact key
end GlobalTheory.SumDatum
