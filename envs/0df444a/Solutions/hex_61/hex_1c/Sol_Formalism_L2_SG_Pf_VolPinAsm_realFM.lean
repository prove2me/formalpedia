-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.realFM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:46:21.841926+00:00
-- url     : https://prove2.me/submissions/b9a4dc2f-f1df-4873-8b74-08b2ae1f3b24

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Theorems.hex_9e.hex_70.Thm_Formalism_L2_SG_Pf_VolPinAsm_efr_eq
import Theorems.hex_14.hex_61.Thm_Formalism_L2_SG_Pf_Level_rvHom_apply
import Theorems.hex_f0.hex_7c.Thm_Formalism_L2_SG_Pf_Level_rv_smul
import Theorems.hex_aa.hex_10.Thm_Formalism_L2_SG_Pf_Vanish2_rvHom_apply
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_6d.hex_bc.Thm_P2M_Formalism_L2_SG_NormCut_crd_smul__43e598ed7e8d
import Theorems.hex_5d.hex_6e.Thm_P2M_Formalism_L2_SG_NormCut_crd_sum__df02b9439d64


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {u' : D.what₂.Word} {x : X.B.I.GA} {ρ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x ρ)
    {K : MatR D} (hK : FM (X.Fu u').fvec ρ K) (v : InfinitePlace X.B.I.F) :
    FM (efr X u' v) (fun y => Formalism.MainNotions.S.uMat (x.1 v) *ᵥ y) (K.map (phiV X v)) := by
  obtain ⟨M, -, h1, -, h3⟩ := hx
  intro b
  show Formalism.MainNotions.S.uMat (x.1 v) *ᵥ efr X u' v b = _
  rw [efr_eq, h1 v, Formalism.L2.SG.Pf.Level.rv_mulVec, ← h3, hK b, Formalism.L2.SG.NormCut.crd_sum' X]
  rw [← Formalism.L2.SG.Pf.Level.rvHom_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Formalism.L2.SG.NormCut.crd_smul' X, Formalism.L2.SG.Pf.Level.rv_smul, Formalism.L2.SG.Pf.Level.rvHom_apply, ← efr_eq]
  rfl
end Formalism.L2.SG.Pf.VolPinAsm
