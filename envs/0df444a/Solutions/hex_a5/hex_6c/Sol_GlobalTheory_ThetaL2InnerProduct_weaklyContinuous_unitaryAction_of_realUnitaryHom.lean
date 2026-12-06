-- Prove2me | solution 1 for GlobalTheory.ThetaL2InnerProduct.weaklyContinuous_unitaryAction_of_realUnitaryHom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:26:08.220807+00:00
-- url     : https://prove2.me/submissions/4afadae6-43de-46c4-b3ea-b19d09ad0769

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_42.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceGroupsActUnitarilyWeaklyOnTheta
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_Size_ipO_add_left
import Theorems.hex_4d.hex_2b.Thm_GlobalTheory_Size_ipO_conj
import Theorems.hex_bb.hex_b7.Thm_GlobalTheory_Size_ipO_om
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_Size_ipO_self
import Theorems.hex_58.hex_88.Thm_GlobalTheory_Size_ipO_self_eq_zero_iff
import Theorems.hex_47.hex_37.Thm_GlobalTheory_Size_ipO_smul_left
import Theorems.hex_a9.hex_09.Thm_GlobalTheory_Size_sqNormIntegralFundamentalDomain_eq_l2Norm_sq
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_ThetaJointCont_continuous_om_oriented
import Theorems.hex_b5.hex_fc.Thm_GlobalTheory_ThetaL2InnerProduct_continuousOn_ip
import Theorems.hex_02.hex_18.Thm_GlobalTheory_ThetaL2InnerProduct_ipTh_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ThetaL2InnerProduct
open GlobalTheory.OrientedHeis GlobalTheory.Size Filter
open scoped Topology
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
theorem solution (hω : IsWeilDatumO ψ S T χS χT ω) (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) {n : ℕ} {ι : Type} (G : Mn n) (γ : Mn n → GA D S × GA D T)
    (h1 : γ 1 = 1) (hmul : ∀ g ∈ Formalism.QuantumDeterminants.UH G, ∀ g' ∈ Formalism.QuantumDeterminants.UH G, γ (g * g') = γ g * γ g')
    (hc : ContinuousOn γ (Formalism.QuantumDeterminants.UH G)) (pt : MvPolynomial ι ℂ →ₗ[ℂ] (WO S T → ℂ))
    (hpt : ∀ P, IsThetaFunO ψ S T (pt P))
    (hd : ∀ X : Mn n, Xᴴ * G + G * X = 0 → ∀ P, ∃ F', DerAll ψ ω (fun t => γ (NormedSpace.exp (t • X))) (pt P) F') :
    L2UnitaryRepresentationData G (fun g F => ω (γ g) F) pt (ipTh μ 𝓕) (thetaSpace ψ S T) := by
  exact {
    mem := hpt
    pt_lin := fun z P Q => by rw [map_add, map_smul]
    ip_lin := fun z F hF F' hF' E hE => by
      rw [ipTh_eq, ipTh_eq, ipTh_eq, ipO_add_left hω.std hμ h𝓕 (theta_smul z hF) hF' hE, ipO_smul_left]
    ip_symm := fun F _ E _ => by rw [ipTh_eq, ipTh_eq, ipO_conj]
    ip_pos := fun F hF hne => by
      have hc : Continuous F := by
        have h1 : Continuous fun w : WO S T => ω 1 F w :=
          (GlobalTheory.ThetaJointCont.continuous_om_oriented hω hF).comp
            (by fun_prop : Continuous fun w : WO S T => ((1 : GA D S × GA D T), w))
        simpa only [map_one, Module.End.one_apply] using h1
      have h0 : GlobalTheory.Ker.ipO μ 𝓕 F F ≠ 0 := fun h => hne ((ipO_self_eq_zero_iff hω.std hμ h𝓕 hF).1 h)
      rw [ipO_self, sqNormIntegralFundamentalDomain_eq_l2Norm_sq μ 𝓕 hc] at h0
      rw [ipTh_eq, ipO_self, sqNormIntegralFundamentalDomain_eq_l2Norm_sq μ 𝓕 hc, Complex.ofReal_re]
      exact lt_of_le_of_ne (sq_nonneg _) (fun h => h0 (by rw [← h]; simp))
    stable := fun g _ F hF => hω.om_pres _ F hF
    lin := fun g _ z F _ F' _ => by simp only [map_add, map_smul]
    one := fun F _ => by
      show ω (γ 1) F = F
      rw [h1, map_one]
      rfl
    mul := fun g hg g' hg' F _ => by
      show ω (γ (g * g')) F = ω (γ g) (ω (γ g') F)
      rw [hmul g hg g' hg', map_mul]
      rfl
    unit := fun g _ F hF E hE => by
      show ipTh μ 𝓕 (ω (γ g) F) (ω (γ g) E) = ipTh μ 𝓕 F E
      rw [ipTh_eq, ipTh_eq, ipO_om hω hμ h𝓕 hF hE]
    cont := fun F hF E hE => by
      haveI : FirstCountableTopology (Mn n) :=
        inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
      exact continuousOn_ip hω hμ h𝓕 hc hF hE
    der := fun X hX P P' hPP' E hE => by
      obtain ⟨F', hF'1, hF'2⟩ := hd X hX P
      have heq : F' = pt P' := by
        funext z
        have hz := hF'1 1 z
        simp only [one_mul, map_one, Module.End.one_apply] at hz
        exact hz.unique (hPP' z)
      have hder := hF'2 μ 𝓕 hμ h𝓕 E hE
      rw [heq] at hder
      exact hder }
