-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.K1gen_resV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:17.164847+00:00
-- url     : https://prove2.me/submissions/0765e1ba-32fe-4612-abb5-cb10eb4131fb

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_15.hex_21.Thm_Formalism_L2_KerInert_Loc_resV_coeff
import Theorems.hex_e9.hex_6d.Thm_Formalism_L2_KerInert_Loc_resV_mul
import Theorems.hex_49.hex_cb.Thm_Formalism_L2_KerInert_Loc_resV_neg
import Theorems.hex_3f.hex_3f.Thm_Formalism_L2_KerInert_Loc_resV_map
import Theorems.hex_13.hex_54.Thm_Formalism_L2_KerInert_Loc_resV_negX
import Theorems.hex_8b.hex_23.Thm_Formalism_L2_KerInert_Loc_resV_inParamK
import Theorems.hex_8d.hex_16.Thm_Formalism_L2_KerInert_Loc_resV_expS
import Theorems.hex_20.hex_86.Thm_Formalism_L2_KerInert_Loc_simeq_resV
import Theorems.hex_a6.hex_0c.Thm_Formalism_L2_KerInert_Loc_resV_beSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] {K1 : Type} [Field K1] [Algebra (K0 p) K1] {R1 : Subring K1}
    {be : MvPowerSeries (Fin 2) (K0 p)} {g : κ → ι} (hg : Function.Injective g) {Th : MvPowerSeries (ι ⊕ ι) K1}
    (h : ExtensionGeneratorCondition p K1 R1 be Th) : ExtensionGeneratorCondition p K1 R1 be (resV (Sum.map g g) Th) := by
  have hgg : Function.Injective (Sum.map g g) := Sum.map_injective.mpr ⟨hg, hg⟩
  rw [ExtensionGeneratorCondition] at h ⊢
  obtain ⟨Ph, U, hTh, hU, hneg, hbe, hPh⟩ := h
  refine ⟨resV (Sum.map g g) Ph, resV (Sum.map g g) U, ?_, ?_, ?_, hbe, ?_⟩
  · rw [hTh, resV_mul hgg, resV_map, resV_expS hgg, resV_neg]
  · rw [← resV_inParamK hgg K1 U]
    rw [IntR] at hU ⊢
    intro n
    rw [resV_coeff]
    exact hU _
  · rw [← resV_negX hgg]
    exact simeq_resV hgg hneg
  · rw [← resV_beSum hg hbe]
    exact simeq_resV hgg hPh
end Formalism.L2.KerInert.Loc
