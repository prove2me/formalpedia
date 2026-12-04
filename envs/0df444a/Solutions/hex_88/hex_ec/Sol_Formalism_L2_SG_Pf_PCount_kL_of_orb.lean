-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.kL_of_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:36.401055+00:00
-- url     : https://prove2.me/submissions/cc8276c2-9c41-441d-861e-7e8a73c60d08

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_a4.hex_b4.Thm_Formalism_L2_SG_Pf_PCount_mem_kkOrb_self
import Theorems.hex_dd.hex_96.Thm_Formalism_L2_SG_Pf_PCount_clsOf_orb
import Theorems.hex_eb.hex_28.Thm_Formalism_L2_SG_Pf_PCount_repL_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)} {P₂ : MatP D p}
    (hcls : IsLCls M δ T T' p w (kkOrb M p P₂)) (τ : Option ((M p).Cls D.R.rS)) :
    kL M δ T T' p w τ (kkOrb M p P₂) = (nIsoO M p τ (clsOf (M p) (P₂ + cornE p (cornerSh δ T T' p w))) : ℂ) := by
  unfold kL
  rw [if_pos hcls]
  obtain ⟨-, hO⟩ := repL_spec hcls
  generalize repL M δ T T' p w (kkOrb M p P₂) = Y at hO ⊢
  have hm1 : Y ∈ kkOrb M p P₂ := by rw [hO]; exact mem_kkOrb_self p Y
  have hm2 : P₂ ∈ kkOrb M p Y := by rw [← hO]; exact mem_kkOrb_self p P₂
  obtain ⟨l, ρ, hl, hρ, e1⟩ := hm1
  obtain ⟨l', ρ', hl', hρ', e2⟩ := hm2
  have hth : thL M δ T T' p w Y = clsOf (M p) (P₂ + cornE p (cornerSh δ T T' p w)) := clsOf_orb hl hρ hl' hρ' e1 e2 _
  rw [hth]
end Formalism.L2.SG.Pf.PCount
