-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.nonempty_sPack_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:32.198643+00:00
-- url     : https://prove2.me/submissions/e77c9aea-a9da-494b-97ed-bd2e07e7b975

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SRe
theorem _root_.solution {D : D7} (F : ∀ u, Forms0 D u) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (hC : Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc) (s1 : Formalism.L2.SG.SplitPrimeNormLemmas.LatExists D) (s2 : Formalism.L2.SG.SplitPrimeNormLemmas.PsiExists D)
    (s3 : Formalism.L2.SG.SplitPrimeNormLemmas.RefExists D) (s4 : Formalism.L2.SG.SplitPrimeNormLemmas.XuExists D) (s5 : Formalism.L2.SG.SplitPrimeNormLemmas.BunExists D)
    (s6 : Formalism.L2.SG.SplitPrimeNormLemmas.PiExists D) (s7 : Formalism.L2.SG.SplitPrimeNormLemmas.MuExists D) (s8 : GlobalTheory.St.WBlkExists D)
    (s9 : Formalism.L2.SG.SplitPrimeNormLemmas.MExists D) (s10 : GlobalTheory.St.RescaleStep3 D) (tw : GlobalTheory.St.WittExists D) (t0 : GlobalTheory.St.GenusMatch D F)
    (t3 : GlobalTheory.St.LevelConj D F) (t4 : GlobalTheory.St.HcExists D F) (t5 : GlobalTheory.St.JExists D F)
    (hY : ∀ X : HidaSetting D, Nonempty (Formalism.L2.SG.Full.Full X))
    (hF : ∀ (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X), FinX Y) (hD : GlobalTheory.St.ColDictCore D)
    (hN : ∀ (X : HidaSetting D) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word), Formalism.L2.SG.ColsDim.StabTriv (iotaF X u) (Ku X u hK))
    (hg : ∀ X : HidaSetting D, Nonempty (GoodOp X)) : Nonempty (SPack D F) := by
  let A := Formalism.L2.SG.InstExistsPf.instanceOfRecord D
  obtain ⟨L⟩ := s1
  obtain ⟨P⟩ := s2 A
  obtain ⟨Rf⟩ := s3 A L
  obtain ⟨Xu⟩ := s4 A L Rf
  obtain ⟨Bu⟩ := s5 hC hG A L P Rf
  obtain ⟨Pi⟩ := s6 A L
  obtain ⟨Mu⟩ := s7 A L
  obtain ⟨Wb⟩ := s8 hG A L P Rf Bu Pi Mu
  obtain ⟨Mb, hb, hM⟩ := s9 A L P Rf Xu Bu Pi Mu Wb
  obtain ⟨mg, hg', mw, hw, hM', ψ, hψ, hstd, hCm, hL⟩ := s10 (Formalism.L2.SG.SplitPrimeNormLemmas.mk A L P Rf Xu Bu Pi Mu Wb Mb) hb hM
  let X : HidaSetting D :=
    Formalism.L2.SG.SettingExistsMeasured.withMeas (Formalism.L2.SG.SplitPrimeNormLemmas.mk A L P Rf Xu Bu Pi Mu Wb Mb) mg hg' mw hw
  obtain ⟨Y⟩ := hY X
  obtain ⟨G⟩ := hg X
  have ht : ∀ u, ∃ Tr : Transport X u (F u), LevelMatch X Tr Y.hK := by
    intro u
    obtain ⟨wt, hw⟩ := tw X u
    obtain ⟨ιA, hι⟩ : ∃ ιA, GlobalTheory.St.IsAdeleIso X ιA := ⟨RingEquiv.refl _, fun _ => rfl, fun _ => Iff.rfl⟩
    obtain ⟨g0, hg0⟩ := t0 X u wt ιA hw hι
    obtain ⟨h0, hL, hKm⟩ := t3 X Y.hK u wt ιA g0 hw hι hg0
    choose hcf hcr using t4 X u wt ιA h0 hw hι
    obtain ⟨J, hJ1, hJ2, hJ3⟩ := t5 X u wt hw
    exact ⟨⟨wt, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ιA, hι.1, hι.2, h0, hcf, hcr, J, hJ1, hJ2, hJ3⟩, hL, hKm⟩
  choose tr hlev using ht
  have hd := fun u => hD X u (F u) (tr u) Y.hK (hlev u) (hN X Y.hK u)
  exact ⟨⟨X, hb, Y, hF X Y, ψ, hM', hψ, hstd, hCm, hL, tr, fun u => (hd u).2.1, fun u => (hd u).2.2.1, hlev,
    fun u => (hd u).2.2.2 _ _ _ (Y.colReps u), rfl, G, fun _ => HEq.rfl⟩⟩
end GlobalTheory.Mem.SRe
