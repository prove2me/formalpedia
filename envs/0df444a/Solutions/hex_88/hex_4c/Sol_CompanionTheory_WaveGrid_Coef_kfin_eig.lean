-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Coef.kfin_eig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:52.549137+00:00
-- url     : https://prove2.me/submissions/111edf79-e823-406b-a2a1-30bd3bc515c0

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_cb.hex_2c.Thm_CompanionTheory_LimBd_Main_wsp_eig
import Theorems.hex_a5.hex_08.Thm_CompanionTheory_WaveGrid_Coef_kfin_wsp
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_19.hex_92.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_CV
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
theorem solution (hK : PI.KFinSmooth) (hS : CoefSmooth) (hE : CoefEig) (hf : KFinDSCoef ε μ f) (Y : ℂ) :
    ∀ g ∈ B.GV k r, Q.CV k r Y f g = Formalism.QuantumDeterminants.capP (fun s => (μ s : ℂ)) Y • f g := by
  obtain ⟨F, hF, he⟩ := kfin_wsp hf
  intro g hg
  rw [← he g hg, ← wsp_eig hK hS hE Y hF g hg]
  exact (Dx1.LZ.good_CV (k := k) (r := r) (E := Wq →L[ℂ] Wp) Y).loc f F (fun y hy => (he y hy.1.1).symm) g
    (Dx1.LZ.glev0 hg)
