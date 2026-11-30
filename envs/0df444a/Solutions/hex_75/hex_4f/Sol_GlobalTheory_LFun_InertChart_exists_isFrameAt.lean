-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.exists_isFrameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:59.511129+00:00
-- url     : https://prove2.me/submissions/6a339ea4-5578-40ca-9a71-701934d2d202

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff
import Theorems.hex_43.hex_44.Thm_GlobalTheory_LFun_InertChart_mem_latLoc_iff
import Theorems.hex_15.hex_df.Thm_GlobalTheory_LFun_InertChart_comp_mulVec
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_LFun_InertChart_exists_comp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_7d.hex_95.Thm_GlobalTheory_AdelicU_Frames_exists_rational_frame
import Theorems.hex_60.hex_88.Thm_GlobalTheory_AdelicU_Frames_frame_of_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution (hw : IsInertAt F E v w) (hL : L.FG) (hL' : Submodule.span E (L : Set (Fin n → E)) = ⊤) :
    ∃ a, IsFrameAt w L a := by
  have : Submodule.IsLattice E L := ⟨hL, hL'⟩
  have h := (under_eq_iff hw w).2 rfl
  obtain ⟨b, h1, h2⟩ := Frames.exists_rational_frame L v
  refine ⟨bc (toCompl h) (bc (inclR (Fv F v)) b), fun z => ?_⟩
  obtain ⟨y, rfl⟩ := exists_comp h z
  rw [← comp_mulVec, ← mem_latLoc_iff hw, ← Frames.frame_of_rational b h1 h2]
  exact forall_congr' fun i => (mem_intLoc_iff hw h _).symm
end GlobalTheory.LFun.InertChart
