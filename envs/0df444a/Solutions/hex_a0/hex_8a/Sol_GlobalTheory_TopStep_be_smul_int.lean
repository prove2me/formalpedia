-- Prove2me | solution 1 for GlobalTheory.TopStep.be_smul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:59:59.542678+00:00
-- url     : https://prove2.me/submissions/c7b01a2f-b514-464d-a8c4-fafe206dd3b2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TopStep_smul_mem_locP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.TopStep
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (w : SG) {a : E} (ha : IntAt w.1 a) {x : Sp E n} (hx : x ∈ d.at w.1) :
    d.be w (a • x) = redP w.1 a • d.be w x := by
  obtain ⟨r, s, hs, h⟩ := id ha
  have h1 := hd.be_smul w s _ (smul_mem_locP ha hx)
  have h2 := hd.be_smul w r _ hx
  have e : s • a • x = r • x := by
    rw [← algebraMap_smul E s, ← algebraMap_smul E r, smul_smul, h]
  rw [e, h2, ← reduction_spec w.1 hs h, mul_smul] at h1
  funext i
  exact (mul_left_cancel₀ (mk_ne_zero hs) (congrFun h1 i)).symm
end GlobalTheory.TopStep
