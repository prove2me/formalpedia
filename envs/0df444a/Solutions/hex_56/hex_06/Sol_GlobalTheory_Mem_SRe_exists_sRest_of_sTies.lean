-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.exists_sRest_of_sTies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:28.908687+00:00
-- url     : https://prove2.me/submissions/5534cb81-b4e5-44c4-9e6e-2af11d15029a

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_ac.hex_3b.Thm_PI_UnitaryGroupMassFormula_PhConvProj_SelfAdj_inner_map_map
import Theorems.hex_fc.hex_a0.Thm_PI_WeylForKWork_DimensionInduction_into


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
theorem _root_.solution {D : D7} (F : ∀ u, Forms0 D u) (T : Formalism.L2.SG.SpectralTiesReal.STies D) (hF : FinX T.Y)
    (tr : ∀ u, Transport T.X u (F u)) (into : ∀ u, ColDictInto T.X (tr u) T.Y.hK) (bij : ∀ u, ColDictBij T.X (tr u) T.Y.hK)
    (lev : ∀ u, LevelMatch T.X (tr u) T.Y.hK)
    (colPin : ∀ (u : D.what₂.Word) (x : D.s.Cu u),
      colDict T.X (tr u) T.Y.hK (into u) (bij u) ((T.hI hF).eCu u x) = D.s_Cu u x)
    (inst : T.X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (pin : ∀ x : T.X.B.I.E, HEq (T.X.ιE x) x)
    (G : GoodOp T.X) (rowTie : RowDictTie T.X G (T.hI hF).eHH)
    (locTied : Formalism.L2.SG.Pf.LocCP.LocTied D) : ∃ (P : SPack D F) (S : SRest P), S.toSTies = T := by
  obtain ⟨j, hj⟩ := rowTie
  have isom : ∀ u, ColDictIsom T.X (tr u) T.Y.hK (T.Y.cs u) (hF.shInj u) := by
    intro u a b
    obtain ⟨x, rfl⟩ := ((T.hI hF).eCu u).surjective a
    obtain ⟨y, rfl⟩ := ((T.hI hF).eCu u).surjective b
    have hx := congrArg Subtype.val (colPin u x)
    have hy := congrArg Subtype.val (colPin u y)
    have h := D.s_Cu_isom u x y
    rw [← hx, ← hy] at h
    exact (((T.hI hF).eCu u).inner_map_map x y).trans h
  exact ⟨⟨T.X, T.hb, T.Y, hF, T.ψ, T.measTie, T.ψ_char, T.ψ_std, T.measCompat, T.locCompat, tr, into, bij, lev, isom, inst, G, pin⟩,
    ⟨T.hI hF, T.autTie, colPin, j, hj, locTied⟩, rfl⟩
end GlobalTheory.Mem.SRe
