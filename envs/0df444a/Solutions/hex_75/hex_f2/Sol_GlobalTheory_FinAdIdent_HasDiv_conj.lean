-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.HasDiv.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:32:39.863363+00:00
-- url     : https://prove2.me/submissions/82031b74-36d2-49d3-9ebc-fef45172c04e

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_HeckeTrans_conj_eq
import Theorems.hex_18.hex_06.Thm_GlobalTheory_HeckeTrans_lat_inv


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
variable {R : Type} [CommRing R] {m n : ℕ} {J : Matrix (Fin m) (Fin n) R} {J' : Matrix (Fin n) (Fin m) R}
  {M : Matrix (Fin n) (Fin n) R} {M' : Matrix (Fin m) (Fin m) R}
namespace GlobalTheory.FinAdIdent
namespace HasDiv
theorem _root_.solution (h : n = m) {f : R} (hf : f * f = f) (h1 : J * J' = 1) (hc : M' * J = J * M)
    {L : AddSubgroup (Fin n → R)} {L' : AddSubgroup (Fin m → R)} (hL : ∀ y, f • y ∈ L ↔ f • J.mulVec y ∈ L')
    (loc : ∀ y ∈ L, f • y ∈ L) (loc' : ∀ y ∈ L', f • y ∈ L') {I : AddSubgroup R} {w : ℕ → R} (H : HasDiv f I w L M) :
    HasDiv f I w L' M' := by
  subst h
  obtain ⟨B, a, b, c, d⟩ := H
  refine ⟨J * B, fun z hz => ?_, fun y hy => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← hL]
    exact a z hz
  · obtain ⟨z, hz, e⟩ := b _ ((GlobalTheory.HeckeTrans.lat_inv h1 hL y).1 (loc' y hy))
    refine ⟨z, hz, ?_⟩
    have := congrArg J.mulVec e
    rwa [smul_smul, hf, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1,
      Matrix.one_mulVec] at this
  · obtain ⟨z, hz, e⟩ := c _ ((GlobalTheory.HeckeTrans.lat_inv h1 hL y).1 (loc' y hy))
    refine ⟨z, hz, ?_⟩
    rw [Matrix.mulVec_smul, smul_smul, hf] at e
    have := congrArg J.mulVec e
    rwa [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← GlobalTheory.HeckeTrans.conj_eq h1 hc] at this
  · obtain ⟨y, hy, e⟩ := d z hz
    refine ⟨f • J.mulVec y, (hL y).1 (loc y hy), ?_⟩
    have := congrArg J.mulVec e
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    rw [Matrix.mulVec_smul, smul_smul, hf, Matrix.mulVec_mulVec, hc, this]
end HasDiv
end GlobalTheory.FinAdIdent
