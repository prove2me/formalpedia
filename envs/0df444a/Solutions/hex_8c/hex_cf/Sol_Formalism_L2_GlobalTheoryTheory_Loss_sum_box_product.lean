-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.sum_box_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:51.348161+00:00
-- url     : https://prove2.me/submissions/959b442b-c176-4a32-8178-bb1b16c9c9f8

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_fe.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Marg_box_marg
import Theorems.hex_1d.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_boxLoc_ne
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (K : G.Consts) (hWA : D.host.TT.Nonempty → (G.winA D L.sc).Nonempty)
    (hWB : D.host.TT.Nonempty → (G.winB D K L.sc).Nonempty) (p : ℕ) (t0 : G.HH D)
    (F : (Fin (addOrderOf (G.hP D p)) → ℤ) → (Fin (addOrderOf (G.hP D p)) → ℤ) → ℝ) :
    ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc), F (G.wPos D p t0 a) (G.wPos D p t0 b) =
      ((G.box D (G.winA D L.sc)).card : ℝ) * ((G.box D (G.winB D K L.sc)).card : ℝ) *
        G.meanLoc D K L.sc _ (G.topsPos D p t0) F := by
  obtain ⟨cA, hA, hAc⟩ := Marg.box_marg p t0 (G.winA D L.sc)
  obtain ⟨cB, hB, hBc⟩ := Marg.box_marg p t0 (G.winB D K L.sc)
  have h1 : ∀ a ∈ G.box D (G.winA D L.sc),
      ∑ b ∈ G.box D (G.winB D K L.sc), F (G.wPos D p t0 a) (G.wPos D p t0 b) =
      cB * ∑ b' ∈ G.boxLoc _ (G.topsPos D p t0) (G.winB D K L.sc), F (G.wPos D p t0 a) b' :=
    fun a _ => hB (F (G.wPos D p t0 a))
  rw [Finset.sum_congr rfl h1,
    hA (fun a' => cB * ∑ b' ∈ G.boxLoc _ (G.topsPos D p t0) (G.winB D K L.sc), F a' b'), ← Finset.mul_sum]
  unfold G.meanLoc
  rw [hAc, hBc]
  have hSA : ((G.boxLoc _ (G.topsPos D p t0) (G.winA D L.sc)).card : ℝ) ≠ 0 := by
    have := (pf_boxLoc_ne p t0 _ hWA).card_pos
    exact_mod_cast this.ne'
  have hSB : ((G.boxLoc _ (G.topsPos D p t0) (G.winB D K L.sc)).card : ℝ) ≠ 0 := by
    have := (pf_boxLoc_ne p t0 _ hWB).card_pos
    exact_mod_cast this.ne'
  field_simp
end Formalism.L2.GlobalTheoryTheory.Loss
