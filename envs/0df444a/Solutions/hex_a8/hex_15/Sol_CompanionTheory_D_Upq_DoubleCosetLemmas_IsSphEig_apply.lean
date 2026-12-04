-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:56.369927+00:00
-- url     : https://prove2.me/submissions/6f323009-c53f-4dde-8838-a61ed55d6253

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_19.hex_f1.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemHecke
import Theorems.hex_15.hex_b1.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_dosetInd_mem_hecke
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_85.hex_4f.Thm_GlobalTheory_ChainOnto_SatHeckeChar_heckeVec_eq_smul_of_isSatVecGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {c : ℕ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace IsSphEig
theorem _root_.solution {B : Multiset ℂˣ} {m : GL (Fin c) (Cv v)} {lam : ℂ} (h : IsSphEig v B m lam)
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin c) (Cv v)) V} {x : V}
    (hx : IsSatVecGL v ρ x B) : heckeVec ρ (KGL v c) (dosetInd ℂ (KGL v c) m) x = lam • x := by
  obtain ⟨z, hz⟩ := GlobalTheory.ChainOnto.SatHeckeChar.heckeVec_eq_smul_of_isSatVecGL K v c B _
    (dosetInd_mem_hecke (KGL v c) m)
  obtain ⟨V₀, _, _, ρ₀, x₀, h₀, h₁⟩ := h
  rw [hz V ρ x hx, smul_left_injective ℂ h₀.1 ((hz V₀ ρ₀ x₀ h₀).symm.trans h₁)]
end IsSphEig
end CompanionTheory.D.Upq.DoubleCosetLemmas
