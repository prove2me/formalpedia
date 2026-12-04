-- Prove2me | solution 1 for GlobalTheory.AtTypeClosed.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:25.851005+00:00
-- url     : https://prove2.me/submissions/0a94a0c6-6662-4915-9705-4aba8ef02b21

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Theorems.hex_00.hex_de.Thm_Formalism_L2_Col_ciFinite
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.AtTypeClosed
theorem _root_.solution (hPr : Pr.Ok) {i : Fin 2} {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) (a : (ZMod (Pr.g i))ˣ) :
    ∃ x : (𝓞 X.E ⧸ w.asIdeal)ˣ, (x : 𝓞 X.E ⧸ w.asIdeal) = (((a : ZMod (Pr.g i)).val : ℕ) : 𝓞 X.E ⧸ w.asIdeal) := by
  have hp := hPr.g_prime i
  haveI : NeZero (Pr.g i) := ⟨hp.ne_zero⟩
  have hq : qOf w = Pr.g i := ciQOf_eq hPr hw
  haveI : Finite (𝓞 X.E ⧸ w.asIdeal) := ciFinite (by rw [hq]; exact hp.ne_zero)
  haveI : Fintype (𝓞 X.E ⧸ w.asIdeal) := Fintype.ofFinite _
  let e : ZMod (Pr.g i) ≃+* (𝓞 X.E ⧸ w.asIdeal) :=
    ZMod.ringEquivOfPrime _ hp (by rw [← Nat.card_eq_fintype_card, ciCard, hq])
  refine ⟨Units.map (e : ZMod (Pr.g i) →* (𝓞 X.E ⧸ w.asIdeal)) a, ?_⟩
  change e (a : ZMod (Pr.g i)) = _
  rw [← map_natCast e, ZMod.natCast_zmod_val]
end GlobalTheory.AtTypeClosed
