-- Prove2me | solution 2 for GlobalTheory.St.G.FrameClose.transported_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:49:18.852765+00:00
-- url     : https://prove2.me/submissions/ab7eabfc-5411-4ecd-b83e-9bf78150cc59

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Theorems.hex_1e.hex_3b.Thm_GlobalTheory_St_G_FrameClose_hA_unitary
import Theorems.hex_37.hex_82.Thm_GlobalTheory_St_G_FrameClose_fmat_mul_inv
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_St_G_FrameClose_hA_move
import Theorems.hex_f0.hex_c8.Thm_GlobalTheory_St_G_FrameClose_den_of_inAt
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_St_G_FrameClose_inAt_pair
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrameClose
variable {D : D7}
namespace GlobalTheory.St.G.FrameClose
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) {β : VA X.B.I} (hβ : β ∈ X.B.I.Lf)
    (hz : ZMod' X.B.I X.B.g (Formalism.L2.SG.HidaSetting.hA X.B.I X.z0 β))
    (he : ∀ a, ZMod' X.B.I X.B.g (Formalism.L2.SG.HidaSetting.hA X.B.I (X.e0 a) β))
    (hf : ∀ a, ZMod' X.B.I X.B.g (Formalism.L2.SG.HidaSetting.hA X.B.I (X.f0 a) β))
    (c : ℕ) (p : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] VA X.B.I)
    (H : ∀ y ∈ X.B.I.Lf, (∀ a, InAt X.B.I X.B.g X.B.g
        (Formalism.L2.SG.HidaSetting.hA X.B.I (Formalism.L2.SG.HidaSetting.incl X.B.I (X.eR a)) y • Formalism.L2.SG.HidaSetting.incl X.B.I (X.fR a)) ∧
        InAt X.B.I X.B.g X.B.g
        (Formalism.L2.SG.HidaSetting.hA X.B.I (Formalism.L2.SG.HidaSetting.incl X.B.I (X.fR a)) y • Formalism.L2.SG.HidaSetting.incl X.B.I (X.eR a))) →
      InAt X.B.I X.B.g X.B.g
        (Formalism.L2.SG.HidaSetting.hA X.B.I (Formalism.L2.SG.HidaSetting.incl X.B.I (X.zR u)) y • Formalism.L2.SG.HidaSetting.incl X.B.I (X.zR u)) →
      (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p y - y ∈ Formalism.L2.SG.HidaSetting.mL X.B.I X.B.g) :
    (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • p (X.B.I.fmat (X.xu u) *ᵥ β) - X.B.I.fmat (X.xu u) *ᵥ β ∈
      Formalism.L2.SG.HidaSetting.mL X.B.I X.B.g := by
  obtain ⟨hef, hz0, -⟩ := X.vectorsInLattice
  refine H _ ((X.xu_K u β).1 hβ) (fun a => ⟨?_, ?_⟩) ?_
  · have hfix : X.B.I.fmat (X.xu u) *ᵥ Formalism.L2.SG.HidaSetting.incl X.B.I (X.eR a) =
        Formalism.L2.SG.HidaSetting.incl X.B.I (X.eR a) := (X.xu_fix u a).1
    have hu := hA_unitary (X.xu u) (Formalism.L2.SG.HidaSetting.incl X.B.I (X.eR a)) β
    rw [hfix] at hu
    rw [hu]
    exact inAt_pair hβ (X.basisApprox a).1 (he a) (den_of_inAt (hef a).2 (X.basisApprox a).2)
  · have hfix : X.B.I.fmat (X.xu u) *ᵥ Formalism.L2.SG.HidaSetting.incl X.B.I (X.fR a) =
        Formalism.L2.SG.HidaSetting.incl X.B.I (X.fR a) := (X.xu_fix u a).2
    have hu := hA_unitary (X.xu u) (Formalism.L2.SG.HidaSetting.incl X.B.I (X.fR a)) β
    rw [hfix] at hu
    rw [hu]
    exact inAt_pair hβ (X.basisApprox a).2 (hf a) (den_of_inAt (hef a).1 (X.basisApprox a).1)
  · rw [hA_move]
    obtain ⟨c', hc', hm⟩ := X.xu_z u
    have hv : InAt X.B.I X.B.g X.B.g
        (X.z0 - X.B.I.fmat (X.xu u)⁻¹ *ᵥ Formalism.L2.SG.HidaSetting.incl X.B.I (X.zR u)) := by
      refine ⟨c', hc', ?_⟩
      rw [← neg_sub, smul_neg]
      exact neg_mem hm
    refine inAt_pair hβ hv hz ?_
    obtain ⟨d, hd, hdm⟩ := den_of_inAt hz0 hv
    refine ⟨d, hd, ?_⟩
    have h := (X.xu_K u _).1 hdm
    rwa [mulVec_smul, mulVec_mulVec, fmat_mul_inv, one_mulVec] at h
end GlobalTheory.St.G.FrameClose
