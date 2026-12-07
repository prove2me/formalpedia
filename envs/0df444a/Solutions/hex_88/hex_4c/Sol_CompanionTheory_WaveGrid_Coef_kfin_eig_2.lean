-- Prove2me | solution 2 for CompanionTheory.WaveGrid.Coef.kfin_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:22.787873+00:00
-- url     : https://prove2.me/submissions/e984160a-8aaf-4ca0-9a58-2c53d58fcd15

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_a5.hex_08.Thm_CompanionTheory_WaveGrid_Coef_kfin_wsp
import Theorems.hex_cb.hex_2c.Thm_CompanionTheory_LimBd_Main_wsp_eig
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_19.hex_92.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_CV
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_a8.hex_b5.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep CompanionTheory.LimBd.Main
open scoped InnerProductSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {μ : Fin (2 * r + k + 1) → ℝ} {f : B.Mat k r → (Wq →L[ℂ] Wp)}
namespace CompanionTheory.WaveGrid.Coef
theorem _root_.solution (hK : PI.KFinSmooth) (hS : CoefSmooth) (hE : CoefEig) (hf : KFinDSCoef ε μ f) (Y : ℂ) :
    ∀ g ∈ B.GV k r, Q.CV k r Y f g = Formalism.QuantumDeterminants.capP (fun s => (μ s : ℂ)) Y • f g := by
  obtain ⟨F, hF, he⟩ := kfin_wsp hf
  intro g hg
  rw [← he g hg, ← wsp_eig hK hS hE Y hF g hg]
  exact (Dx1.LZ.good_CV (k := k) (r := r) (E := Wq →L[ℂ] Wp) Y).loc f F (fun y hy => (he y hy.1.1).symm) g
    (Dx1.LZ.glev0 hg)
end CompanionTheory.WaveGrid.Coef
