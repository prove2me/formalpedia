-- Prove2me | solution 1 for GlobalTheory.PosOne.exists_fj_of_exUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:53.465797+00:00
-- url     : https://prove2.me/submissions/1392012d-faa9-48ba-a336-b12e2b02c7f6

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulOfSupport
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenbergStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegralStatement
import Definitions.hex_e5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearPositionMiddleVertexStatement
import Definitions.hex_7a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearIsQuotIntTIntStatement
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_4d.hex_32.Thm_GlobalTheory_RootEx_ExchangeSupport_exchange_support
import Theorems.hex_69.hex_28.Thm_GlobalTheory_RootEx_FourierJacobi_sb_int
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_ac.hex_f1.Thm_GlobalTheory_RootEx_Supp_Bd_mul
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_77.hex_14.Thm_GlobalTheory_T_schwartzFourierTransformPi_surjective_schwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PosOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable {P A : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.PosOne
theorem _root_.solution {ρ : ℕ} (h1 : 1 ≤ ρ) (h2 : ρ < c) {ψ : AddChar k Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {ν : Measure k} (hν : IsSelfDual ψ ν)
    {σ : Representation ℂ (GL (n ⊕ Fin c) k) A} (hσ : IsSmoothRep σ)
    {b B : P →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hb : ∀ φ, IsNEquiv ψ ρ σ (b φ)) (hB : ∀ φ, IsNEquiv ψ (ρ + 1) σ (B φ))
    (hBb : ∀ φ v, B φ v = exUp ν ρ σ (b φ) v) :
    ∃ fj : P →ₗ[ℂ] A →ₗ[ℂ] SB (n → k) →ₗ[ℂ] ℂ, Represents ψ ν ρ σ fj B ∧
      ∀ φ v (Φ₀ : SB (n → k)), fj φ v Φ₀ =
        ∫ u, GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage.hat ψ ν Φ₀.1 u * b φ (σ (rowE c ρ u) v) ∂(Measure.pi fun _ => ν) := by
  have := hν.1
  have := GlobalTheory.SplitWeil.secondCountable k
  have := GlobalTheory.SplitWeil.t2Space k
  have hS := GlobalTheory.RootEx.ExchangeSupport.exchange_support k n c ρ h1 h2 ψ hψ hψ1 ν A σ hσ
  have hI : ∀ φ v (Φ₀ : SB (n → k)),
      Integrable (fun β => Φ₀.1 β * B φ (σ (colE c (ρ + 1) β) v)) (Measure.pi fun _ => ν) := by
    intro φ v Φ₀
    have s := ((hS (B φ) v).2 (hB φ)).1
    exact GlobalTheory.RootEx.FourierJacobi.sb_int ⟨Φ₀.2.1.mul s.1, Φ₀.2.2.mul_right⟩
  let f : P → A → SB (n → k) → ℂ := fun φ v Φ₀ =>
    ∫ β, Φ₀.1 β * B φ (σ (colE c (ρ + 1) β) v) ∂(Measure.pi fun _ => ν)
  have fadd1 : ∀ φ φ' v Φ₀, f (φ + φ') v Φ₀ = f φ v Φ₀ + f φ' v Φ₀ := by
    intro φ φ' v Φ₀
    simp only [f, map_add, LinearMap.add_apply, mul_add]
    exact integral_add (hI φ v Φ₀) (hI φ' v Φ₀)
  have fsmul1 : ∀ (z : ℂ) φ v Φ₀, f (z • φ) v Φ₀ = z • f φ v Φ₀ := by
    intro z φ v Φ₀
    simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext β; ring
  have fadd2 : ∀ φ v v' Φ₀, f φ (v + v') Φ₀ = f φ v Φ₀ + f φ v' Φ₀ := by
    intro φ v v' Φ₀
    simp only [f, map_add, mul_add]
    exact integral_add (hI φ v Φ₀) (hI φ v' Φ₀)
  have fsmul2 : ∀ (z : ℂ) φ v Φ₀, f φ (z • v) Φ₀ = z • f φ v Φ₀ := by
    intro z φ v Φ₀
    simp only [f, map_smul, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext β; ring
  have fadd3 : ∀ φ v Φ₀ Φ₀', f φ v (Φ₀ + Φ₀') = f φ v Φ₀ + f φ v Φ₀' := by
    intro φ v Φ₀ Φ₀'
    simp only [f, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hI φ v Φ₀) (hI φ v Φ₀')
  have fsmul3 : ∀ (z : ℂ) φ v Φ₀, f φ v (z • Φ₀) = z • f φ v Φ₀ := by
    intro z φ v Φ₀
    simp only [f, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext β; ring
  let fj : P →ₗ[ℂ] A →ₗ[ℂ] SB (n → k) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => LinearMap.mk₂ ℂ (f φ) (fadd2 φ) (fun z v Φ₀ => fsmul2 z φ v Φ₀) (fadd3 φ)
        (fun z v Φ₀ => fsmul3 z φ v Φ₀)
      map_add' := fun φ φ' => by ext v Φ₀; exact fadd1 φ φ' v Φ₀
      map_smul' := fun z φ => by ext v Φ₀; exact fsmul1 z φ v Φ₀ }
  have fj_apply : ∀ φ v Φ₀, fj φ v Φ₀ = f φ v Φ₀ := fun _ _ _ => rfl
  refine ⟨fj, ⟨hB, fun φ v Φ₀ => ⟨hI φ v Φ₀, fj_apply φ v Φ₀⟩⟩, fun φ v Φ₀ => ?_⟩
  obtain ⟨s1, -, s3⟩ := (hS (b φ) v).1 (hb φ)
  have hh := (GlobalTheory.T.schwartzFourierTransformPi_surjective_schwartzBruhat k n ψ hψ hψ1 ν hν).1 Φ₀
  rw [fj_apply]
  simp only [f, hBb, s3, GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage.hat, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr 1; funext u; congr 1; funext β; ring
  · have := ((GlobalTheory.RootEx.FourierJacobi.sb_int (ν := ν) Φ₀.2).mul_prod
        (GlobalTheory.RootEx.FourierJacobi.sb_int (ν := ν) s1)).bdd_mul (c := 1)
      (f := fun z : (n → k) × (n → k) => (ψ (z.2 ⬝ᵥ z.1) : ℂ))
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z => (Circle.norm_coe _).le)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
end GlobalTheory.PosOne
