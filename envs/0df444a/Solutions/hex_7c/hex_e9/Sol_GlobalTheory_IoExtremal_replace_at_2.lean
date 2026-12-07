-- Prove2me | solution 2 for GlobalTheory.IoExtremal.replace_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:04.644+00:00
-- url     : https://prove2.me/submissions/00e6daaa-9708-45b3-97a6-174b5694fd0b

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImageStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslatesStatement
import Definitions.hex_da.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStableStatement
import Definitions.hex_57.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuumStatement
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitutStatement
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhatStatement
import Definitions.hex_5f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLiftStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_IoExtremal_delta_weights
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_e6.hex_8e.Thm_GlobalTheory_T_exists_extremalUnitVector_same_highestImage
import Theorems.hex_52.hex_42.Thm_GlobalTheory_T_lowestKType_smoothVectors_isKStable
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IoExtremal
variable {D : D7}
open Classical
namespace GlobalTheory.IoExtremal
theorem _root_.solution {V W : HSp D} {S' : D.what₂.Tau → SPar} {θ : InfFam D} (M : DSModel W S') {c : CoefA V}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ)}
    (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) {io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D W.rank V.rank}
    (hio : IsIoW θ M c ω pt (delta p q ap am) io) (hinj : Function.Injective pt) (τ : D.what₂.Tau)
    (hε : ∀ a, M.ε τ a = decide ((a : ℕ) < p τ)) (χ : Matrix (Fin W.rank) (Fin W.rank) ℂ → ℂ) (κ : Fin W.rank → ℝ)
    (hχ : ∀ t : Fin W.rank → ℝ, χ (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) =
      Complex.exp (((∑ a, κ a * t a : ℝ) : ℂ) * Complex.I))
    (hom : ∀ k ∈ Formalism.REAL.Kset (M.ε τ), ∀ P, ω (1, atTau θ W τ ((M.fr τ)⁻¹ * k * M.fr τ)) (pt P) =
      pt (χ k • sub (Function.update (fun _ => 1) τ (tw (M.ε τ) k)) P))
    (v : ∀ ρ, lowT M ρ) (w : c.W) (hv : ‖((v τ : M.sm τ) : M.H τ)‖ = 1)
    (h : io (PiTensorProduct.tprod ℂ v) w = delta p q ap am) :
    ∃ u : lowT M τ, ‖((u : M.sm τ) : M.H τ)‖ = 1 ∧
      IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (extWt M τ) ((u : M.sm τ) : M.H τ) ∧
      io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w = delta p q ap am := by
  let ι : lowT M τ →ₗ[ℂ] M.H τ := (M.sm τ).subtype ∘ₗ (lowT M τ).subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  let φ₀ : lowT M τ →ₗ[ℂ] PolF D W.rank V.rank := io.flip w ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap v τ
  have h0 : ∀ u, φ₀ u = io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w := fun _ => rfl
  obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hφ : ∀ u, (φ₀ ∘ₗ r) (ι u) = φ₀ u := fun u => congrArg φ₀ (LinearMap.congr_fun hr u)
  have hL : ∀ x ∈ lowKSub (M.ε τ) (M.lam τ) (M.σ τ) ⊓ M.sm τ, ∃ u, ι u = x := fun x hx => ⟨⟨⟨x, hx.2⟩, hx.1⟩, rfl⟩
  have hd : (φ₀ ∘ₗ r) (ι (v τ)) = delta p q ap am := by rw [hφ, h0, Function.update_eq_self, h]
  let π : Matrix (Fin W.rank) (Fin W.rank) ℂ → PolF D W.rank V.rank →ₗ[ℂ] PolF D W.rank V.rank := fun k =>
    χ k • (sub (Function.update (fun _ => 1) τ (tw (M.ε τ) k))).toLinearMap
  obtain ⟨μ, h1, h2⟩ := delta_weights (n := V.rank) p q ap am τ hε χ κ hχ π fun _ _ => rfl
  rw [← hd] at h1 h2
  obtain ⟨x, hx, x1, x2, x3⟩ := GlobalTheory.T.exists_extremalUnitVector_same_highestImage _ _ _ (M.ε τ) (M.lam τ) μ (M.σ τ) π _ (φ₀ ∘ₗ r) (ι (v τ)) (M.ds τ).2.2.1
    inf_le_left (GlobalTheory.T.lowestKType_smoothVectors_isKStable D W S' M τ) (fun k hk x hx => by
      obtain ⟨u', hu'⟩ := hL _ (GlobalTheory.T.lowestKType_smoothVectors_isKStable D W S' M τ k hk x hx)
      obtain ⟨u, rfl⟩ := hL x hx
      rw [← hu', hφ, hφ]
      apply hinj
      have e := hio.2.1 τ k hk (Function.update v τ u) u' (by rw [Function.update_self]; exact hu') w
      rw [Function.update_idem, hom k hk] at e
      exact e.symm) ⟨(v τ).2, (v τ).1.2⟩ hv h1 h2
  obtain ⟨u, rfl⟩ := hL x hx
  exact ⟨u, x1, x2, by rw [← h0, ← hφ, x3, hd]⟩
end GlobalTheory.IoExtremal
