-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.e3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:11:28.294495+00:00
-- url     : https://prove2.me/submissions/20b4c21a-71eb-4ebc-9b91-d4ea63586dfa

import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Theorems.hex_76.hex_70.Thm_Formalism_L2_PairingIndexBounds_Eq_Iop_smulF
import Theorems.hex_5c.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Eq_S1
import Theorems.hex_33.hex_fa.Thm_Formalism_L2_PairingIndexBounds_Eq_admissible_of_integral_conj_le
import Theorems.hex_97.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Eq_iopSelf
import Theorems.hex_43.hex_46.Thm_Formalism_L2_PairingIndexBounds_Eq_mvTh
import Theorems.hex_e8.hex_40.Thm_Formalism_L2_PairingIndexBounds_Eq_sd0
import Theorems.hex_d1.hex_9a.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_mem_ThSp_of__ab18779107e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hP : PullIop D B.tor) (hSq : SqP D B.tor) (hTR : Tr0R D B.tor) (hSm : SmulSD D) (hL : B.LatAll)
    (hJ : J2 B) {N N' : ℕ} (hN : Even N) (hN' : Even N') (h0 : B.ThZeroMem N N') :
    letI := D.host.cmStar
    ∀ (γ' : Matrix.unitaryGroup (Fin N') D.host.E) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L → SD D L' →
    TaylorLogMetric.pull D B.tor (1 : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) (B.thMoved N N' L L') =
      (∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ (γ' : Matrix (Fin N') (Fin N') D.host.E).det) ^ (N / 2) •
        B.thMoved N N' L (SDLat.smulLat (γ' : Matrix (Fin N') (Fin N') D.host.E) L') := by
  letI := D.host.cmStar
  intro γ' L L' hLs h1
  have e1 : ((1 : Matrix.unitaryGroup (Fin N) D.host.E) : Matrix (Fin N) (Fin N) D.host.E) = 1 := rfl
  have hγL' := hSm N' L' γ' h1
  have hγ0 := hSm N' (StandardLatticesGL3.stdL D N') γ' (sd0 N')
  have hΦ := mvTh B hL (admissible_of_integral_conj_le hN hN' (sd0 N) (sd0 N')) (admissible_of_integral_conj_le hN hN' (sd0 N) h1) h0
  have p1 := (hP N N' (StandardLatticesGL3.stdL D N) L L' L' 1 γ' hN hN' (sd0 N) hLs h1 h1 _ (mem_ThSp_of' _ _ _ _ hΦ)).2
  have p2 := (hP N N' (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') L' 1 γ' hN hN' (sd0 N) (sd0 N) (sd0 N') h1
    (B.thZero N N') (mem_ThSp_of' _ _ _ _ h0)).2
  rw [e1, Formalism.BasicNotions.Examples₂.smulLat_one, Formalism.BasicNotions.Examples₂.smulLat_one] at p1
  rw [e1, Formalism.BasicNotions.Examples₂.smulLat_one] at p2
  have j := hJ N N' γ' hN hN'

  have hself : ∀ M : Submodule (𝓞 D.host.E) (Fin N' → D.host.E), B.thMoved N N' (StandardLatticesGL3.stdL D N) M =
      TaylorLogMetric.Iop D B.tor (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N')) (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) M)
        (B.thZero N N') := by
    intro M
    show TaylorLogMetric.Iop D B.tor _ _ (TaylorLogMetric.Iop D B.tor _ _ (B.thZero N N')) = _
    rw [iopSelf D B.tor N N' _ _ (mem_ThSp_of' _ _ _ _ h0)]
  have t := hTR N N' _ _ hN hN' hγ0 hγL' _ (mem_ThSp_of' _ _ _ _ h0)
  rw [S1 hSq hL hN hN' h0 hLs h1, p1, p2, j, hself, Iop_smulF, Iop_smulF, t, S1 hSq hL hN hN' h0 hLs hγL']
end Formalism.L2.PairingIndexBounds.Eq
