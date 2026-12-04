-- Prove2me | solution 1 for Formalism.L2.SG.JoinSI.admissible_of_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:24.514394+00:00
-- url     : https://prove2.me/submissions/eddda024-314a-4b63-a998-228b8a847f62

import Mathlib
import Definitions.hex_15.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KerSideCut
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_21.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SpOfRwRange
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_c5.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSI
import Theorems.hex_dd.hex_c0.Thm_Formalism_L2_SG_JoinSI_kerJoinS_of_joinAt
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_1a.hex_42.Thm_Formalism_L2_SG_KerJoinS_besselId_of_joins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.KerJoinS Formalism.L2.SG.KerSideCut Formalism.IndefR.Cx Formalism.L2.Indef
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.JoinSI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : HidaSetting D} {G : GoodOp X} {Y : Formalism.L2.SG.Full.Full X} {j : FinX Y → (D.what₂.EE ≃ₗᵢ[ℂ] EEC X G)}
  {Fm : ∀ u, Formalism.L2.Forms.Forms0 D u} {Tr : ∀ u, Transport X u (Fm u)}
  {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {P : CxData A} {fc : DefSub A → DefFace Bs}
  {eV : ∀ t, (Fin ((fc P.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : P.EE →ₗ⋆[ℂ] (fc P.zs).Sp.HH}
  {s : Bool} {σ : K →+* ℂ}
namespace Formalism.L2.SG.JoinSI
theorem _root_.solution (hM : P.MIstar eV sEE) (J : JoinAt X G Y j Tr P fc eV sEE s σ) (hF : FinX Y)
    (I : SIso D.s (Formalism.L2.SG.PackageTie2.sOf hF))
    (hRow : ∀ F, I.eHH (D.sEE F) = conjHH X G (j hF F)) (hCol : ColJoinS hF I Tr) (hB : Formalism.BasicNotions.Rows.BuDefQ D.what₂)
    (hon : (D.what₂.V0 D.what₂.mu0).map (D.what₂.iota D.what₂.mu0) = ⊤) : Formalism.MainNotions.LocalQuadraticParts.adm13 D :=
  besselId_of_joins hF I Tr G (j hF) hRow hCol (kerJoinS_of_joinAt hM J hF) hB hon
end Formalism.L2.SG.JoinSI
