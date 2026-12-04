-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_class_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:43.897225+00:00
-- url     : https://prove2.me/submissions/7d8d6cca-737f-4968-9bdc-42cb654e1da0

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_21.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_KSub_eq
import Theorems.hex_54.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isOpen_SFin
import Theorems.hex_7a.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_stab_finite
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_3d.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measure_fd_toReal
import Theorems.hex_a0.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_measure_KSub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (n : ℕ) (hT : VolTie D) (hG : GenusMassAt D n) (hF : ClassFinAt D n)
    (hM : ClassMassAt D n) : volumeAtLevelZero D n := by
  intro W hW hsig hrk
  obtain ⟨⟨μ, hμ⟩, hall⟩ := hT W W.rank 0 hW hsig
  obtain ⟨⟨𝓕, h𝓕⟩, hF'⟩ := hall μ hμ
  obtain ⟨θ, hθ⟩ := hμ.2.1
  obtain ⟨A, hA⟩ := (hμ.2.2 θ hθ).1
  have hK : KSub D W W.rank 0 θ A = StabFin.SFin D.sp.cm.sig W.gram (L0c D W) :=
    SetLike.coe_injective (StabFin.KSub_eq D W hW hsig θ hθ A hA)
  obtain ⟨m, g, hcov, hdisj⟩ := hF W hW hsig hrk
  have hsum := hM W hW hsig hrk m g hcov hdisj
  have := Unfold.borelHA D.sp.cm.sig W.gram
  haveI := hμ.1
  haveI := Unfold.measurableMulHA D.sp.cm.sig W.gram
  haveI : Countable (GamA D W) := Unfold.countableGamma D.sp.cm.sig W.gram
  have hmeas := measure_KSub D W W.rank μ hμ θ hθ A hA
  rw [hK] at hmeas
  have hKm : MeasurableSet (StabFin.SFin D.sp.cm.sig W.gram (L0c D W) :
      Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) := (StabFin.isOpen_SFin W D.sp.cm.sig).measurableSet
  have hfin : ∀ i, (Unfold.stab (GamA D W) (StabFin.SFin D.sp.cm.sig W.gram (L0c D W)) (g i)).Finite :=
    fun i => StabFin.stab_finite W D.sp.cm.sig (fun _ => rfl) (fun τ => D.sp.cm.cmUnram.2.1 τ) hW hsig _
      (fun k hk y hy => (hk y).mp hy) (g i)
  have e := Unfold.measure_fd_toReal μ hKm hmeas g hcov hdisj hfin h𝓕
  rw [hF' 𝓕 h𝓕, ENNReal.toReal_ofReal (D.vol_pos W).le] at e
  rw [e, hsum, hG W hW hsig hrk]
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
