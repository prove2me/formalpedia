-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WzHeis.wz_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:58:12.187653+00:00
-- url     : https://prove2.me/submissions/613425a2-765b-496e-85b6-623972cc11ab

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
import Theorems.hex_64.hex_cb.Thm_GlobalTheory_CompanionTheory_WzHeis_conj_chz
import Theorems.hex_39.hex_db.Thm_GlobalTheory_CompanionTheory_WzHeis_nzx_comm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_CompanionTheory_WzHeis_law_q
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_8a.hex_d4.Thm_GlobalTheory_HaarLatticeScale_step
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_b1.hex_90.Thm_GlobalTheory_SatakeWeyl_Neg_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_TowerResNonzero_lattice_ratMx
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_Cj_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WzHeis
variable {D : D7} {n ρ p : ℕ}
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {hn : ρ + p = n} (M : Maps D hn)
namespace GlobalTheory.CompanionTheory.WzHeis
theorem _root_.solution : ∀ (D : D7) (n ρ p : ℕ) (hn : ρ + p = n) (M : Maps D hn) (m : Meas D ρ p) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ →
  ∀ (b₀ : HermE D ρ) (χ : (AE D)ˣ →* Circle) (z : ℂ) (f : G D n → ℂ), IsLaw χ z f → ∀ (g₁ : G D p) (b : Mx D p p),
  mat g₁ = blk4 1 b 0 1 → ∀ (z₀ : hermA D ρ) (x₀ : Mx D ρ p) (x : G D n),
    Wz M m ψ b₀ f (M.nzx z₀ x₀ * M.emb g₁ * x) = chz ψ b₀ z₀ * Wz M m ψ b₀ f x := by
  intro D n ρ p hn M m ψ hψ b₀ χ z f hf g₁ b hg z₀ x₀ x
  obtain ⟨i1, i2, i3, i4, -, -⟩ := GlobalTheory.TowerResNonzero.lattice_ratMx D ρ ρ
  haveI : BorelSpace (Mx D ρ ρ) := ⟨rfl⟩
  haveI : BorelSpace (hermA D ρ) := Subtype.borelSpace _
  haveI : SecondCountableTopology (hermA D ρ) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨hlam, -, -⟩ := m.hz
  have step : ∀ ζ : hermA D ρ, f (M.w * M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁ * x)) =
      f (M.w * M.nzx (ζ + z₀) 0 * x) := by
    intro ζ
    have e : M.w * M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁ * x) =
        M.w * (M.nzx 0 x₀ * M.emb g₁) * M.w⁻¹ * (M.w * M.nzx (ζ + z₀) 0 * x) := by
      have h := nzx_comm M g₁ b hg x₀ ζ z₀
      calc M.w * M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁ * x)
          = M.w * (M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁)) * x := by group
        _ = M.w * ((M.nzx 0 x₀ * M.emb g₁) * M.nzx (ζ + z₀) 0) * x := by rw [h]
        _ = _ := by group
    rw [e, law_q M χ z f hf g₁ b hg x₀]
  unfold Wz
  calc ∫ ζ, f (M.w * M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁ * x)) * conj (chz ψ b₀ ζ) ∂m.lz
      = ∫ ζ, (fun y => chz ψ b₀ z₀ * (f (M.w * M.nzx y 0 * x) * conj (chz ψ b₀ y))) (ζ + z₀) ∂m.lz := by
        refine integral_congr_ae (.of_forall fun ζ => ?_)
        show f (M.w * M.nzx ζ 0 * (M.nzx z₀ x₀ * M.emb g₁ * x)) * conj (chz ψ b₀ ζ) =
          chz ψ b₀ z₀ * (f (M.w * M.nzx (ζ + z₀) 0 * x) * conj (chz ψ b₀ (ζ + z₀)))
        rw [step, conj_chz ψ hψ b₀ ζ z₀]
        ring
    _ = ∫ y, chz ψ b₀ z₀ * (f (M.w * M.nzx y 0 * x) * conj (chz ψ b₀ y)) ∂m.lz :=
        integral_add_right_eq_self (μ := m.lz) (fun y => chz ψ b₀ z₀ * (f (M.w * M.nzx y 0 * x) * conj (chz ψ b₀ y))) z₀
    _ = _ := integral_const_mul _ _
end GlobalTheory.CompanionTheory.WzHeis
