-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HCCusp.GenEig.quad_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:24:24.020536+00:00
-- url     : https://prove2.me/submissions/5f07352f-b90f-4e43-a1db-9445bad590ff

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_b5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CasimirAnnihilatedCuspFormsFiniteDimensional
import Theorems.hex_3d.hex_19.Thm_GlobalTheory_CompanionTheory_HCCusp_GenEig_symm_of_skew
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_5e.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_quad
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_quad
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_65.hex_26.Thm_GlobalTheory_EisCont_Smooth_MatSmooth_der
import Theorems.hex_76.hex_94.Thm_GlobalTheory_T_derivative_skew_adjoint_cusp_forms
import Theorems.hex_64.hex_f3.Thm_PI_UnitaryGroupMassFormula_LSC_DeterminantMonotonicity_quad
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.GenEig
open GlobalTheory.Cusp GlobalTheory.Mem.AutSpace GlobalTheory.SmoothForms
variable {D : D7} {θ : GlobalTheory.Mem.Th.InfF D} {V : HSp D}
namespace GlobalTheory.CompanionTheory.HCCusp.GenEig
theorem _root_.solution (μ : Measure (GA D V)) [μ.IsHaarMeasure] (hθ : IsInfFam θ) {τ : D.what₂.Tau} {n₁ n₂ : ℕ}
    {X : Fin n₁ → Matrix (Fin V.rank) (Fin V.rank) ℂ} {Y : Fin n₂ → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : ∀ a, X a ∈ lieAt V τ) (hY : ∀ b, Y b ∈ lieAt V τ) (φ ψ : Mc θ V) :
    ⟪io μ hθ (quad hθ hX hY φ), io μ hθ ψ⟫_ℂ = ⟪io μ hθ φ, io μ hθ (quad hθ hX hY ψ)⟫_ℂ :=
  symm_of_skew (io μ hθ) (fun a => der hθ τ (hX a)) (fun b => der hθ τ (hY b))
    (fun a x y => GlobalTheory.T.derivative_skew_adjoint_cusp_forms D θ hθ V μ τ _ (hX a) x y) (fun b x y => GlobalTheory.T.derivative_skew_adjoint_cusp_forms D θ hθ V μ τ _ (hY b) x y) φ ψ
end GlobalTheory.CompanionTheory.HCCusp.GenEig
