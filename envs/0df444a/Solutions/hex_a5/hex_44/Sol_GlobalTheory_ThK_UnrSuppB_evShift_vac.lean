-- Prove2me | solution 1 for GlobalTheory.ThK.UnrSuppB.evShift_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:47.684349+00:00
-- url     : https://prove2.me/submissions/cb186817-b702-42e8-bd07-825de873f14e

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_63.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealMemStatement
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealNotMemStatement
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Theorems.hex_b4.hex_b8.Thm_GlobalTheory_ThK_UnrSuppB_hTens_self_zero
import Theorems.hex_59.hex_20.Thm_GlobalTheory_ThK_UnrSuppB_schr_comm_vac
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_4a.hex_ed.Thm_GlobalTheory_SchrSBFin_schr_mem_SB
import Theorems.hex_96.hex_f7.Thm_GlobalTheory_SchrSB_schr_mem_SB
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_df.hex_9b.Thm_GlobalTheory_T_schrodinger_local_ideal_mem
import Theorems.hex_e8.hex_be.Thm_GlobalTheory_T_schrodinger_local_ideal_not_mem
import Theorems.hex_1d.hex_8f.Thm_GlobalTheory_ThK_EvLocInv_ev_schr_of_mem
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_ThK_locOp_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
open scoped GlobalTheory.VacAny
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnrSuppB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.UnrSuppB
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {a b : ℕ} (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), B.IsGood σ → G.IsGood B → G₁.IsGood B → CfgB B G G₁ H H' →
    ∀ e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b), IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (ei' : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev' : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
      ei' ≠ 0 →
      (∀ v, ev' v (G.M'.vac v) = G₁.M'.vac v ∧
        (SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v)).map (ev' v) = SB (Fin b × Fin (a + b) → Fv F v)) →
      (∀ (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (φ : ∀ v : Pl F, (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ),
        (∀ v, φ v ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v)) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) →
        e' (pure f φ) = pure (ei' f) fun v => ev' v (φ v)) →
      ∀ (v : Pl F) (l : (AE F E)ˣ), l ∈ idelesAt E (evFin F v) →
        ev' v (locOp v (G.M'.co.rho B.ψ (partFin v (shiftB σ H H' l))) (G.M'.vac v)) =
          if compFin F E v (l : AE F E) ∈ locId v (H.𝔟⁻¹ * conjI σ H'.𝔟) then G₁.M'.vac v else 0 := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hB hG hG₁ hC e' he' ei' ev' hei hev hpure v l hl
  have hψ : Continuous B.ψ := hB.std.1
  have hvac : G.M'.vac v ∈ SB _ := (hG.hM'.vac v).1
  rw [(locOp_rho G.M'.co hψ v (shiftB σ H H' l) hvac).2]
  split_ifs with hin
  · rw [GlobalTheory.T.schrodinger_local_ideal_mem σ B G G₁ H H' hB hG hC v l hl hin, (hev v).1]
  · obtain ⟨γ, hγv, ⟨z, hz⟩, hγL, hne⟩ := GlobalTheory.T.schrodinger_local_ideal_not_mem σ B G G₁ H H' hB hG hC v l hl hin
    have hsb : schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo G.M'.co v (shiftB σ H H' l)) (G.M'.vac v) ∈ SB _ :=
      GlobalTheory.SchrSB.schr_mem_SB B.ψ hψ v _ _ hvac
    have h1 := GlobalTheory.ThK.EvLocInv.ev_schr_of_mem B G.M' G₁.M' H.ι H'.ι (isoB H H') e' he' hψ hG.hM' hG₁.hM' ei' ev' hei
      hev hpure v γ (Or.inl ⟨z, hz⟩) hγv _ hsb
    have h00 : hTens (cA σ) (incM F G.V'.J) (incM F G.W.J) γ γ = 0 := by
      rw [hz]; exact hTens_self_zero _ _ hC.hH.xx z
    rw [schr_comm_vac G.M' B.ψ v (hG.hM'.vac v) γ hγv hγL h00, map_smul] at h1
    have h2 : (GlobalTheory.LatVac.psiAt B.ψ v (evFin F v (symp (cA σ) (-1) (incM F G.V'.J) (incM F G.W.J) γ (shiftB σ H H' l))) - 1) •
        ev' v (schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo G.M'.co v (shiftB σ H H' l)) (G.M'.vac v)) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
end GlobalTheory.ThK.UnrSuppB
