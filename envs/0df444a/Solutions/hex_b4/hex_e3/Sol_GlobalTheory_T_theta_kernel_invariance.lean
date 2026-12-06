-- Prove2me | solution 1 for GlobalTheory.T.theta_kernel_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:17.437+00:00
-- url     : https://prove2.me/submissions/afaa2630-d2ac-4755-9df9-b72a3ccb5df1

import Mathlib
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvariance
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Theorems.hex_cf.hex_07.Thm_GlobalTheory_Per_FJDat_theta_eq
import Theorems.hex_93.hex_30.Thm_GlobalTheory_Per_ThetaAut_actHom_tPt
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_Per_ThetaAut_exists_heis
import Theorems.hex_ed.hex_8d.Thm_GlobalTheory_Per_ThetaAut_heis_at_zero
import Theorems.hex_c5.hex_f6.Thm_GlobalTheory_Per_ThetaAut_isThetaFun_jacOp
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_Per_jacOp_mul
import Theorems.hex_6f.hex_83.Thm_GlobalTheory_Per_resEta_line
import Theorems.hex_e0.hex_3c.Thm_GlobalTheory_Per_resEta_pow
import Theorems.hex_9f.hex_3c.Thm_GlobalTheory_T_theta_unipotent_action_cocycle
import Theorems.hex_51.hex_89.Thm_GlobalTheory_T_theta_unipotent_conjugation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
namespace GlobalTheory.Per.ThetaAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
theorem theta_aut : ∀ (D : D7) (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), 1 < A.rank → ∀ (Φ : X.Sch L A) (g : GA D A), ∀ n ∈ d.N, (∀ γ ∈ d.N, γ ∈ GQ B → d.theta Wl.ψ (omZ Wl L A Φ) (γ * n) g = d.theta Wl.ψ (omZ Wl L A Φ) n g) ∧ ∀ γ ∈ GQ A, ∀ δ, EmbRel B A ι δ γ → d.theta Wl.ψ (omZ Wl L A Φ) (δ * n * δ⁻¹) (γ * g) = d.theta Wl.ψ (omZ Wl L A Φ) n g := by
  intro D X T Wl L A B ι d hA1 Φ g n hn
  have hL : L.rank = 1 := d.line.rank_one
  have hlt : L.rank < A.rank := hL ▸ hA1
  obtain ⟨hrat, -, -, hconj⟩ := GlobalTheory.T.theta_unipotent_conjugation D L A B ι d
  refine ⟨fun γ hγ hq => ?_, fun γ hγ δ hδ => ?_⟩
  · obtain ⟨ha, ht, -⟩ := GlobalTheory.T.theta_unipotent_action_cocycle D L A B ι d γ hγ n hn
    have h1 := ((hrat Wl.ψ Wl.ψ_std.1).1 γ hq).2 _
      (isThetaFun_jacOp Wl hlt.ne d.c (d.aCo n) (d.tCo n) (Wl.om L A X.etaT⁻¹ (X.etaT ^ A.rank) (1, g) Φ))
    unfold FJDat.theta FJDat.jac at *
    rw [ha, ht, ← jacOp_mul Wl.ψ hlt.le]
    exact h1
  · obtain ⟨-, ha, ht, -⟩ := hconj δ γ hδ n hn
    rw [d.theta_eq, d.theta_eq, ha, ht, ← actHom_tPt hlt.le]
    congr 1
    obtain ⟨Φ', h⟩ := exists_heis Wl hlt.ne (tPt L A d.c (d.aCo n)) (Wl.om L A X.etaT⁻¹ (X.etaT ^ A.rank) (1, g) Φ)
    have h1 := Wl.om_heis L A _ _ hlt.ne (resEta_line T hL) (resEta_pow T _) 1 γ _ _ _ h
    have h2 := Wl.om_aut L A _ _ hlt.ne (resEta_line T hL) (resEta_pow T _) 1 (one_mem _) γ hγ Φ'
    rw [h1, h, heis_at_zero, heis_at_zero, ← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul] at h2
    exact h2
end GlobalTheory.Per.ThetaAut
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), 1 < A.rank → ∀ (Φ : X.Sch L A) (g : GA D A), ∀ n ∈ d.N, (∀ γ ∈ d.N, γ ∈ GQ B → d.theta Wl.ψ (omZ Wl L A Φ) (γ * n) g = d.theta Wl.ψ (omZ Wl L A Φ) n g) ∧ ∀ γ ∈ GQ A, ∀ δ, EmbRel B A ι δ γ → d.theta Wl.ψ (omZ Wl L A Φ) (δ * n * δ⁻¹) (γ * g) = d.theta Wl.ψ (omZ Wl L A Φ) n g := by
  first | exact @GlobalTheory.Per.ThetaAut.theta_aut | exact GlobalTheory.Per.ThetaAut.theta_aut | (intros; apply GlobalTheory.Per.ThetaAut.theta_aut <;> assumption)
