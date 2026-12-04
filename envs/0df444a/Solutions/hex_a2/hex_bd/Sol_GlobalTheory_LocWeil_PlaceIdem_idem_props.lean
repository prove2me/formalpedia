-- Prove2me | solution 1 for GlobalTheory.LocWeil.PlaceIdem.idem_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:11.876885+00:00
-- url     : https://prove2.me/submissions/657b2503-d19b-445c-9555-df5b72ca7678

import Mathlib
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
import Theorems.hex_93.hex_80.Thm_GlobalTheory_LocWeil_PlaceIdem_evalV_single_same
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_LocWeil_PlaceIdem_evalV_single_ne
import Theorems.hex_50.hex_ec.Thm_GlobalTheory_LocWeil_PlaceIdem_eFin_mul_eFin
import Theorems.hex_bf.hex_da.Thm_GlobalTheory_LocWeil_PlaceIdem_eFin_mul_eInf
import Theorems.hex_c3.hex_be.Thm_GlobalTheory_LocWeil_PlaceIdem_eInf_mul_eInf
import Theorems.hex_7b.hex_18.Thm_GlobalTheory_LocWeil_PlaceIdem_eq_zero_of_idem
import Theorems.hex_3b.hex_00.Thm_GlobalTheory_LocWeil_PlaceIdem_tensor_eq_zero
import Theorems.hex_85.hex_a6.Thm_GlobalTheory_LocWeil_PlaceIdem_sum_single_one
import Theorems.hex_3d.hex_d0.Thm_GlobalTheory_LocWeil_PlaceIdem_ext_eInf
import Theorems.hex_c6.hex_bc.Thm_GlobalTheory_LocWeil_PlaceIdem_plc_bijective
import Theorems.hex_70.hex_0a.Thm_GlobalTheory_LocWeil_PlaceIdem_idem_inl
import Theorems.hex_a6.hex_1c.Thm_GlobalTheory_LocWeil_PlaceIdem_idem_inr
import Theorems.hex_67.hex_95.Thm_GlobalTheory_LocWeil_PlaceIdem_infPart_algebraMap
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_LocWeil_PlaceIdem_finPart_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_84.Thm_GlobalTheory_InfAdeleCM_hom_tmul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LocWeil
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocWeil GlobalTheory.LocWeil.PlaceIdem
namespace GlobalTheory.LocWeil.PlaceIdem
theorem _root_.solution : ∀ D : D7, (∀ v v' : Pl D, v ≠ v' → idem D v * idem D v' = 0) ∧ (∀ θ : InfF D, IsInfFam θ → ∀ τ τ', θ τ' (infPart D (idem D (.inr τ))) = if τ' = τ then 1 else 0) ∧ (∀ τ, finPart D (idem D (.inr τ)) = 0) ∧ infPart D (∑ τ, idem D (.inr τ)) = 1 ∧ (∀ v : FinF D, ∃ a, IsPlaceIdem D v a ∧ idem D (.inl v) = algebraMap (AF D.host.F) (AE D) a) ∧ ∀ x : AE D, (∀ v, idem D v * x = 0) → x = 0 := by
  intro D
  have hb := plc_bijective D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | τ) (v' | τ') h
    · rw [idem_inl, idem_inl, ← RingHom.map_mul, eFin_mul_eFin _ fun e => h (congrArg _ e), RingHom.map_zero]
    · rw [idem_inl, idem_inr, ← RingHom.map_mul, eFin_mul_eInf, RingHom.map_zero]
    · rw [idem_inr, idem_inl, ← RingHom.map_mul, mul_comm, eFin_mul_eInf, RingHom.map_zero]
    · rw [idem_inr, idem_inr, ← RingHom.map_mul, eInf_mul_eInf _ fun e => h (congrArg _ (hb.1 e)), RingHom.map_zero]
  · intro θ hθ τ τ'
    haveI := D.sp.cm.totReal
    have h := GlobalTheory.InfAdeleCM.hom_tmul (tauE D τ') (θ τ') (hθ τ').1 (hθ τ').2
      (fstA D.host.F (eInf D.host.F (plc D τ))) 1
    rw [RingHom.map_one, mul_one, ext_eInf] at h
    rw [idem_inr, infPart_algebraMap]
    refine h.trans ?_
    exact if_congr (hb.1.eq_iff (a := τ') (b := τ)) rfl rfl
  · intro τ
    rw [idem_inr, finPart_algebraMap]
    exact TensorProduct.zero_tmul _ _
  · have h : (∑ τ, idem D (.inr τ)) =
        algebraMap (AF D.host.F) (AE D) (∑ v : InfinitePlace D.host.F, eInf D.host.F v) := by
      rw [← hb.sum_comp, map_sum (algebraMap (AF D.host.F) (AE D))]
      rfl
    rw [h, infPart_algebraMap, map_sum (fstA D.host.F), sum_single_one]
    rfl
  · intro v
    exact ⟨eFin D.host.F v, ⟨singleV D.host.F v 1, rfl, evalV_single_same _ v, fun v' h => evalV_single_ne _ h⟩, rfl⟩
  · intro x hx
    refine tensor_eq_zero (Sum.elim (eFin D.host.F) fun τ => eInf D.host.F (plc D τ)) (fun a ha => ?_) x ?_
    · refine eq_zero_of_idem _ a (fun v => ha (.inl v)) fun w => ?_
      obtain ⟨τ, rfl⟩ := hb.2 w
      exact ha (.inr τ)
    · rintro (v | τ)
      · exact hx (.inl v)
      · exact hx (.inr τ)
end GlobalTheory.LocWeil.PlaceIdem
