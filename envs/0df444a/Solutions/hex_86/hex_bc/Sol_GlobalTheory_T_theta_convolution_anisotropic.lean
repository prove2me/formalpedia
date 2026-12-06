-- Prove2me | solution 1 for GlobalTheory.T.theta_convolution_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:34:28.121514+00:00
-- url     : https://prove2.me/submissions/05b81044-b98b-4a22-b180-09a98b1591eb

import Mathlib
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrabilityStatement
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_BesselConvDefinite_measure_fundamentalDomain_lt_top
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_8e.hex_98.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact
import Theorems.hex_1d.hex_f3.Thm_GlobalTheory_Mem_UnipCocompact_radicals_cocompact
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_Mem_UnitaryEmb_exists_embHom
import Theorems.hex_4a.hex_c7.Thm_GlobalTheory_Per_FJConv_continuous_theta
import Theorems.hex_28.hex_07.Thm_GlobalTheory_Per_FJConv_iterated_integrableOn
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
namespace GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.BesselCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
namespace GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.BesselCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
namespace GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.BesselCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
namespace GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.BesselCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
namespace GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace FJDat
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : FJDat L A B ι)
theorem isIsoSub : IsIsoSub B d.eM := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg i => ?_, ?_⟩
  · have h0 : ∑ l, g l • d.e l = 0 := by
      apply B.frame.repr.injective
      refine Finsupp.ext fun k => ?_
      simpa [eMat] using congrFun hg k
    have h1 := congrArg (B.hT (d.f i)) h0
    have ef : ∀ l, B.hT (d.f i) (d.e l) = if l = i then 1 else 0 := fun l => d.ef l i
    simpa [map_sum, ef] using h1
  · funext i j
    rw [BesselCompare.cT_mul]
    exact d.ee j i
end FJDat
end GlobalTheory.Per
end
end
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
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.theta_kernel_invariance : ∀ (D : D7) (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), 1 < A.rank → ∀ (Φ : X.Sch L A) (g : GA D A), ∀ n ∈ d.N, (∀ γ ∈ d.N, γ ∈ GQ B → d.theta Wl.ψ (omZ Wl L A Φ) (γ * n) g = d.theta Wl.ψ (omZ Wl L A Φ) n g) ∧ ∀ γ ∈ GQ A, ∀ δ, EmbRel B A ι δ γ → d.theta Wl.ψ (omZ Wl L A Φ) (δ * n * δ⁻¹) (γ * g) = d.theta Wl.ψ (omZ Wl L A Φ) n g := by
  first | exact @GlobalTheory.Per.ThetaAut.theta_aut | exact GlobalTheory.Per.ThetaAut.theta_aut | (intros; apply GlobalTheory.Per.ThetaAut.theta_aut <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Per.FJConv
theorem conv_of_isAniso : ∀ (D : D7) (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), 1 < A.rank → IsAniso A → ∀ μ 𝓕, μ.IsHaarMeasure → IsFundamentalDomain (GQ A) 𝓕 μ → ∀ ν 𝓝, IsUnitN B d.eM ν 𝓝 → ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) → ∀ (Φ : X.Sch L A) φ F, IsAutFun A φ → IsAutFun B F → d.Conv Wl.ψ (omZ Wl L A Φ) μ 𝓕 ν 𝓝 s φ F := by
  intro D X T Wl L A B ι d hr hA μ 𝓕 hμ h𝓕 ν 𝓝 hν s hs Φ φ F hφ hF
  have hψ : IsCharAF D.host.F Wl.ψ := Wl.ψ_std.1
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.Mem.AnisoQuotient.exists_compact D A hA
  obtain ⟨K', hK', hcov'⟩ := (GlobalTheory.Mem.UnipCocompact.radicals_cocompact D B _ _ d.isIsoSub).1
  obtain ⟨s₀, hcont, hrel, hQ⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι d.isom
  obtain rfl : s = s₀ := funext fun h => (hrel h _).1 (hs h)
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D A
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  have hfin : μ 𝓕 < ⊤ := GlobalTheory.BesselConvDefinite.measure_fundamentalDomain_lt_top (GQ A) hK hcov μ h𝓕
  obtain ⟨hchr, -, -, hconj⟩ := GlobalTheory.T.theta_unipotent_conjugation D L A B ι d
  have haut := GlobalTheory.T.theta_kernel_invariance D X T Wl L A B ι d hr Φ
  have hv : Continuous fun q : GA D A × d.N => (q.2 : GA D B) := continuous_subtype_val.comp continuous_snd
  have hP : Continuous fun q : GA D A × d.N => d.perFun Wl.ψ (omZ Wl L A Φ) s₀ φ F q.1 q.2 :=
    (((hφ.cont.comp continuous_fst).star.mul (hF.cont.comp (hv.mul (hcont.comp continuous_fst)))).mul
      ((continuous_theta Wl d hr hψ.1 Φ).comp (continuous_fst.prodMk hv))).mul ((hchr _ hψ).2.comp hv).star
  obtain ⟨M, hM⟩ := (hK.prod hK').exists_bound_of_continuousOn hP.continuousOn
  refine iterated_integrableOn hfin.ne (by rw [hν.2.2]; exact ENNReal.one_ne_top) hP (M := M) fun g n => ?_
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hcov g
  have hn : s₀ γ⁻¹ * n * (s₀ γ⁻¹)⁻¹ ∈ d.N := (hconj _ _ ((hrel _ _).2 rfl) n n.2).1
  obtain ⟨γ', hγ', k', hk', e⟩ := hcov' ⟨_, hn⟩
  have e' : s₀ γ⁻¹ * n * (s₀ γ⁻¹)⁻¹ = (γ' : GA D B) * k' := congrArg Subtype.val e
  have e1 : (n : GA D B) = s₀ γ * (γ' * k') * (s₀ γ)⁻¹ := by
    rw [← e']; simp only [map_inv, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have e2 : (n : GA D B) * s₀ (γ * k) = s₀ γ * (γ' * (k' * s₀ k)) := by
    rw [e1]; simp only [map_mul, mul_assoc, inv_mul_cancel_left]
  have e3 : d.theta Wl.ψ (omZ Wl L A Φ) n (γ * k) = d.theta Wl.ψ (omZ Wl L A Φ) k' k := by
    rw [e1, (haut k _ (mul_mem γ'.2 k'.2)).2 γ hγ _ ((hrel _ _).2 rfl), (haut k _ k'.2).1 _ γ'.2 hγ']
  have hc : ∀ x, ‖d.chr Wl.ψ x‖ = 1 := fun x => hψ.2.1 _
  refine le_trans (le_of_eq ?_) (hM (k, k') ⟨hk, hk'⟩)
  simp only [FJDat.perFun, norm_mul, norm_star, hc]
  rw [e2, e3, hφ.left γ hγ, hF.left _ (hQ γ hγ), hF.left (γ' : GA D B) hγ']
end GlobalTheory.Per.FJConv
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
theorem solution : ∀ (D : D7) (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι), 1 < A.rank → IsAniso A → ∀ μ 𝓕, μ.IsHaarMeasure → IsFundamentalDomain (GQ A) 𝓕 μ → ∀ ν 𝓝, IsUnitN B d.eM ν 𝓝 → ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) → ∀ (Φ : X.Sch L A) φ F, IsAutFun A φ → IsAutFun B F → d.Conv Wl.ψ (omZ Wl L A Φ) μ 𝓕 ν 𝓝 s φ F := by
  first | exact @GlobalTheory.Per.FJConv.conv_of_isAniso | exact GlobalTheory.Per.FJConv.conv_of_isAniso | (intros; apply GlobalTheory.Per.FJConv.conv_of_isAniso <;> assumption)
