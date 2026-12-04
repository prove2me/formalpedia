-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.normExpSat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:13.50816+00:00
-- url     : https://prove2.me/submissions/87f4c80a-c508-400f-973a-0ea022ac6f1f

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_1a.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCore
import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormAsm
import Definitions.hex_e2.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCut
import Theorems.hex_2f.hex_96.Thm_Formalism_L2_SG_NormCut_normExpansionOn_tOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
variable (F0 F0')
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (hHS : HSBlocks) (hGam : GamProdSum) (hPsi : PsiNatEquiv)
    (hAbs : (tOf F0 F0' TR cs cs' FdN FdN').AbsConv)
    (hChi : ChiNIndep F0 F0' cs cs') (sc : cs.Cl → Iof TR) (sc' : cs'.Cl → Iof TR)
    (hPh : ColPhase F0 F0' TR cs cs' sc sc') (A : {Λ // Λ ∈ what₂} → Set (Iof TR))
    (A' : {Λ' // Λ' ∈ rows'} → Set (Iof TR)) (hF : ColFree F0 TR cs A sc) (hF' : ColFree F0' TR cs' A' sc')
    (hSg : SatGram F0 F0' TR cs cs' FdN FdN' (tOf F0 F0' TR cs cs' FdN FdN').genSet A A')
    (hSn : SatGram F0 F0' TR cs cs' FdN FdN' (tOf F0 F0' TR cs cs' FdN FdN').ngSet A A') :
    NormExpSat F0 F0' TR cs cs' FdN FdN' := by
  unfold NormExpSat
  exact ⟨normExpansionOn_tOf (hHS := hHS) (hGam := hGam) (hPsi := hPsi) (hAbs := hAbs) (hChi := hChi) (hPh := hPh)
      (hF := hF) (hF' := hF') (hSat := hSg),
    normExpansionOn_tOf (hHS := hHS) (hGam := hGam) (hPsi := hPsi) (hAbs := hAbs) (hChi := hChi) (hPh := hPh)
      (hF := hF) (hF' := hF') (hSat := hSn)⟩
end Formalism.L2.SG.NormCut
