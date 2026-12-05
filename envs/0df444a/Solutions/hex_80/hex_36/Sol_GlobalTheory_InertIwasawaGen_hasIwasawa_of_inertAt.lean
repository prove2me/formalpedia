-- Prove2me | solution 1 for GlobalTheory.InertIwasawaGen.hasIwasawa_of_inertAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:47:53.059482+00:00
-- url     : https://prove2.me/submissions/260d0b54-3d35-4885-bf0b-2c30ed456ba1

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlace
import Theorems.hex_c2.hex_18.Thm_GlobalTheory_InertIwasawaGen_exists_trace_one_loc
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_6b.hex_87.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc
import Theorems.hex_28.hex_bc.Thm_GlobalTheory_Doubling_isUnit_det_JR
import Theorems.hex_cd.hex_44.Thm_GlobalTheory_Doubling_latLoc_sumLat
import Theorems.hex_db.hex_9f.Thm_GlobalTheory_Doubling_sigR_invol
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_85.hex_30.Thm_GlobalTheory_InertIwasawa_exists_stab
import Theorems.hex_fd.hex_c0.Thm_GlobalTheory_InertIwasawa_hasFrames_of_equiv
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawaGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.LFun GlobalTheory.InertIwasawa
namespace GlobalTheory.InertIwasawaGen
theorem _root_.solution {σ : E →ₐ[F] E} (hC : IsCMExt F E σ) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
    (hQ : Q = dblGram finSumFinEquiv J) {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w)
    (hL : IsSelfDualAt σ J L v) : HasIwasawa σ Q (KFin σ Q L v) := fun g => by
  have h := (InertChart.under_eq_iff hw w).2 rfl
  obtain ⟨τ, hτO, hτ⟩ := exists_trace_one_loc hC hw
  obtain ⟨a, ha⟩ := Frames.exists_isLatticeFrame (F := F) L
  have eQ : JR (F := F) (Fv F v) Q = dblGram finSumFinEquiv (JR (Fv F v) J) := hQ ▸ JR_dblGram _ J
  obtain ⟨k, h1, h2, h3⟩ := exists_stab finSumFinEquiv (intLoc F E v)
    (hasFrames_of_equiv _ (w.adicCompletionIntegers E) (InertChart.complEquiv hw h) (InertChart.mem_intLoc_iff hw h))
    (σ := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv F v) σ) (fun _ => sigR_mem_intLoc σ) (sigR_invol (InertChart.conj_conj hC))
    hτO hτ
    (J := JR (Fv F v) J) (by ext i j; exact congrArg (fun x => (1 : Fv F v) ⊗ₜ[F] x) (hJ.1 i j))
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_JR hJ.2)) (Λ := latLoc F L v)
    (fun y => Submodule.ext_iff.1 hL y) (ha v) (g := matHom _ σ Q g) (eQ ▸ g.2)
  let κ : GLoc σ Q v := ⟨k, (eQ ▸ h1 : k ∈ Formalism.UG.UJ _ (JR (Fv F v) Q))⟩
  have hκ : κ ∈ KFin σ Q L v := by
    change k ∈ Formalism.UG.stabGL _
    rwa [latLoc_sumLat]
  exact ⟨⟨g * κ, h3⟩, κ⁻¹, inv_mem hκ, (mul_inv_cancel_right g κ).symm⟩
end GlobalTheory.InertIwasawaGen
