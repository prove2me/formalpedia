-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.cutMI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:27:25.264332+00:00
-- url     : https://prove2.me/submissions/222e8785-6340-4a4c-b0aa-c2083683e93f

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_83.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Theorems.hex_88.hex_6d.Thm_Formalism_IndefR_Cx_CxData_btVanish_of
import Theorems.hex_7d.hex_21.Thm_Formalism_IndefR_Cx_CxData_zetaOK_of
import Theorems.hex_4a.hex_cb.Thm_Formalism_IndefR_Cx_CxData_matrix_identity_of_hypotheses
import Theorems.hex_95.hex_30.Thm_Formalism_IndefR_Cx_CxData_isometric_periods_of_hypotheses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH)
    (hW : (fc X.zs).Df1.WF) (hpos : X.H4pos) (h2 : X.H2 cr true) (hr : X.RATmu cr true) (hJ : X.JIsoR cv)
    (hRL : X.RatLev cr cv true) (hDn : X.DnLev cv true) (hUp : X.UpLev cv true) (hC : X.CoordinatesInGoodPart cr cv true)
    (hE : X.EVTie cr cv eV) (hS : X.SEEIso sEE) (hM : X.MIstar eV sEE) :
    X.BtVanish (fc := fc) ∧ ∃ ζ : (fc X.zs).Dc.Mem → Bs.Tup → K, X.MatrixIdentityOffBase cr ζ ∧ X.ZetaOK ζ ∧
      (X.colOf cr (X.colDef (fun u t => (ζ u t)⁻¹) sEE)).L1e := by
  obtain ⟨d, hU, hI, hA⟩ := hM
  exact ⟨X.btVanish_of cr cv hJ hRL hDn hUp hC hE hU hI, X.zetaOf d,
    X.matrix_identity_of_hypotheses cr cv hW h2 hr hJ hRL hDn hUp hC hE hU hI, X.zetaOK_of hU,
    X.isometric_periods_of_hypotheses cr cv hW hpos h2 hJ hRL hDn hUp hC hE hS hU hI hA _⟩
end Formalism.IndefR.Cx.CxData
