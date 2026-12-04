-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.Link.stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:31.473507+00:00
-- url     : https://prove2.me/submissions/7aab7099-73b2-446d-984e-ea6c0392565d

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
import Theorems.hex_03.hex_3b.Thm_Formalism_DivisionValues_StepBAux_supp_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_03.Thm_GlobalTheory_FinAdIdent_stab_part
import Theorems.hex_33.hex_59.Thm_GlobalTheory_FinAdIdent_stab_pred
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_HeckeTrans_supp_conj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
open GlobalTheory.FinAdIdent.Link
variable {V V' : HSp D} {M : ℕ} {φ : GfC V ≃* GfC V'}
  {J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)}
  {J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)} (h : Link V V' M φ J J')
include h
namespace GlobalTheory.FinAdIdent.Link
theorem _root_.solution {f : Af D.host.F ⊗[D.host.F] D.host.E} (hf : Good M f) (g : GfC V)
    (hs : f • (finMat D.sp.cm.sig V.gram (g : GA D V) - 1) = finMat D.sp.cm.sig V.gram (g : GA D V) - 1) :
    (∀ y, y ∈ Formalism.L2.NTheta.LamHat V ↔ (finMat D.sp.cm.sig V.gram (g : GA D V)).mulVec y ∈ Formalism.L2.NTheta.LamHat V) ↔
    ∀ y, y ∈ Formalism.L2.NTheta.LamHat V' ↔
      (finMat D.sp.cm.sig V'.gram (φ g : GA D V')).mulVec y ∈ Formalism.L2.NTheta.LamHat V' := by
  have h1' : J * J' = 1 := h.h1
  have hc : finMat D.sp.cm.sig V'.gram (φ g : GA D V') * J = J * finMat D.sp.cm.sig V.gram (g : GA D V) := h.hc g
  rw [stab_part (h.loc f hf) hs, stab_part (h.loc' f hf) (GlobalTheory.HeckeTrans.supp_conj h1' hc hs)]
  exact stab_pred (p := fun y => f • y ∈ Formalism.L2.NTheta.LamHat V) (p' := fun y => f • y ∈ Formalism.L2.NTheta.LamHat V')
    h1' hc (h.lat f hf)
end GlobalTheory.FinAdIdent.Link
