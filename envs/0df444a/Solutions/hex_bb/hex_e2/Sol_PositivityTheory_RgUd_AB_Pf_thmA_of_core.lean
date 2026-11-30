-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.thmA_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:47:07.419535+00:00
-- url     : https://prove2.me/submissions/a713fd3f-4ac4-440d-99ad-decde51fbe2a

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_d4.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_MemSBIffSupportedIn
import Theorems.hex_7e.hex_d6.Thm_PositivityTheory_RgUd_AB_Pf_cutL_apply
import Theorems.hex_0c.hex_a1.Thm_PositivityTheory_RgUd_AB_Pf_mem_SB_iff_supportedIn
import Theorems.hex_19.hex_ce.Thm_PositivityTheory_RgUd_AB_Pf_cutL_mem
import Theorems.hex_ec.hex_21.Thm_PositivityTheory_RgUd_AB_Pf_cutL_cj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2b.hex_e5.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_exists_clopen_local
import Theorems.hex_a6.hex_5e.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_extZ_mem
import Theorems.hex_76.hex_bf.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_extZ_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitWeil GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution : CoreX k → ThmT k → ThmA k := by
  intro hC hT n Λ hP p f hf
  classical
  have hf' : IsLocallyConstant f ∧ HasCompactSupport f := hf.1
  let φ : SB (GL (Fin (n + 1)) k) := ⟨f, hf'⟩
  let ψ : SB (Mx k n) := ⟨PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ φ, PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ_mem φ⟩
  have hdet : Continuous fun x : GL (Fin (n + 1)) k => (x.val).det :=
    (continuous_id.matrix_det).comp Units.continuous_val
  obtain ⟨U, hU, hCU, h0⟩ := PositivityTheory.PfBern.cocyclesToWachVectorsExponent.exists_clopen_local
    ((fun x : GL (Fin (n + 1)) k => (x.val).det) '' tsupport f)
    (hf'.2.isCompact.image hdet)
    (by
      rintro ⟨x, -, hx⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero hx)
  have hfeq : cutL U ψ.1 = f := by
    funext x
    rw [cutL_apply]
    split_ifs with h
    · exact PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ_val φ x
    · symm
      by_contra hne
      exact h (hCU ⟨x, subset_tsupport _ hne, rfl⟩)
  let Λ' : (Mx k n → ℂ) →ₗ[ℂ] ℂ := Λ ∘ₗ cutL U
  have hPX : PInvX Λ' := by
    intro q hq g hg
    show Λ (cutL U (g ∘ cj q)) = Λ (cutL U g)
    rw [cutL_cj]
    exact hP q hq _ ((mem_SB_iff_supportedIn _).mp (cutL_mem U hU h0 hg))
  have hGX := hC hT n Λ' hPX p ψ.1 ψ.2
  have e1 : (fun g => f (p * g * p⁻¹)) = cutL U (ψ.1 ∘ cj p) := by
    rw [cutL_cj, hfeq]
  have e2 : Λ (cutL U (ψ.1 ∘ cj p)) = Λ (cutL U ψ.1) := hGX
  rw [e1, e2, hfeq]
end PositivityTheory.RgUd.AB.Pf
