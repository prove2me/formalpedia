-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.hL_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:04.863478+00:00
-- url     : https://prove2.me/submissions/d351af72-3131-42ee-9655-b1c19094bcab

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_94.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefCut
import Theorems.hex_a3.hex_78.Thm_P2M_Formalism_L2_SG_Pf_Coef_repL_spec__7e55158d007d
import Theorems.hex_95.hex_ae.Thm_Formalism_L2_SG_Pf_Coef_wtL_congr
import Theorems.hex_a4.hex_b4.Thm_Formalism_L2_SG_Pf_PCount_mem_kkOrb_self
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)} {Y : MatP D p}
    (hPC : PhCls M δ) (hOK : (M p).OK) (hY : IntP M p Y) (hO : InOrbP δ T T' p w Y) :
    hL M δ T T' p w (kkOrb M p Y) = phL M δ T T' p w Y * (wtL M δ T T' p w Y : ℂ) := by
  have hcls : IsLCls M δ T T' p w (kkOrb M p Y) := ⟨Y, hY, hO, rfl⟩
  obtain ⟨-, hrO, hrE⟩ := repL_spec' hcls
  unfold hL
  rw [if_pos hcls]
  generalize repL M δ T T' p w (kkOrb M p Y) = R at hrO hrE ⊢
  have hmem : R ∈ kkOrb M p Y := by
    rw [hrE]; exact PCount.mem_kkOrb_self p R
  rw [hPC T T' p w Y R hOK hY hO hrO hmem, wtL_congr hrE.symm]
end Formalism.L2.SG.Pf.Coef
