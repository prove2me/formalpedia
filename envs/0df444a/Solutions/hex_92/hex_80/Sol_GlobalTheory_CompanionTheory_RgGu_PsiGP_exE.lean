-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgGu.PsiGP.exE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:17:34.530384+00:00
-- url     : https://prove2.me/submissions/78680003-6523-456a-a121-6afdefd1f173

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoFunSmooth
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuousStatement
import Definitions.hex_68.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosedStatement
import Definitions.hex_07.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolicStatement
import Definitions.hex_a0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormulaStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentStatement
import Definitions.hex_a7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjectiveStatement
import Definitions.hex_9e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernelStatement
import Definitions.hex_1a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiGpCommutationHolds
import Theorems.hex_9b.hex_cb.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_cMap_surjective
import Theorems.hex_f4.hex_ff.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_parab_mul_KO
import Theorems.hex_f4.hex_80.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_hcomp
import Theorems.hex_5b.hex_52.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_mkZ_surjective
import Theorems.hex_64.hex_5d.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_hck
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_isOpen_dpow_ker
import Theorems.hex_ad.hex_a0.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_isSmooth_sig
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_3f.hex_79.Thm_GlobalTheory_CompanionTheory_BZMirFun_continuous_levi
import Theorems.hex_34.hex_68.Thm_GlobalTheory_CompanionTheory_BZMirFun_continuous_mirProj
import Theorems.hex_6e.hex_98.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_compactOpen
import Theorems.hex_ef.hex_d8.Thm_GlobalTheory_CompanionTheory_CIndCoinv_coinv_equiv
import Theorems.hex_a3.hex_67.Thm_GlobalTheory_T_compact_induction_twisted_kernel
import Theorems.hex_2e.hex_ae.Thm_GlobalTheory_T_isClosed_mirabolicParabolic
import Theorems.hex_05.hex_42.Thm_GlobalTheory_T_mem_mirabolicParabolic_iff_parabolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu GlobalTheory.CompanionTheory.RgGu.PsiGP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m j : ℕ} (ρ : GRep k m) (τ : MRep k j)
namespace GlobalTheory.CompanionTheory.RgGu.PsiGP
theorem _root_.solution (hρ : IsSmooth ρ.ρ) (hτ : IsSmooth τ.ρ) :
    ∃ E : (cIndSpace (MirabolicParabolic k m j) (sig ρ τ) ⧸ twKer (cInd (MirabolicParabolic k m j) (sig ρ τ)) (MirUin k (m + j)) 1) ≃ₗ[ℂ]
        smoothPart (ind (parab k (eMJ m j)) (sigP ρ τ)),
      ∀ (f : cIndSpace (MirabolicParabolic k m j) (sig ρ τ)) (x : GL (Fin (m + j)) k), (E (Submodule.Quotient.mk f)).1.1 x =
        ((dpow (m + j) (-1 / 2) x : ℂˣ) : ℂ) • cc ρ τ (f.1.1.1 (levi k (m + j) x)) := by
  have hPK := parab_mul_KO (k := k) (eMJ m j)
  have hker : ∀ g, mirabolicProjection k (m + j) g = 1 ↔ g ∈ MirUin k (m + j) := fun g =>
    ⟨GlobalTheory.CompanionTheory.BZMirAdj.mem_of_mirProj_eq_one k _ g, GlobalTheory.CompanionTheory.BZMirAdj.mirProj_eq_one_of_mem k _ g⟩
  have hUH : MirUin k (m + j) ≤ MirabolicParabolic k m j := fun g hg => by
    refine (GlobalTheory.T.mem_mirabolicParabolic_iff_parabolic k m j g).2 ?_
    rw [GlobalTheory.CompanionTheory.BZMirAdj.mirProj_eq_one_of_mem k _ g hg]
    exact one_mem _
  have hN : (MirUin k (m + j)).Normal := by
    have : MirUin k (m + j) = (mirabolicProjection k (m + j)).ker := by
      ext g
      rw [MonoidHom.mem_ker, hker]
    rw [this]
    infer_instance
  exact GlobalTheory.CompanionTheory.CIndCoinv.coinv_equiv (MirabolicParabolic k m j) (MirUin k (m + j)) (parab k (eMJ m j)) (levi k (m + j))
    (mirabolicProjection k (m + j)) (GlobalTheory.T.isClosed_mirabolicParabolic k m j) (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k (m + j))
    (GlobalTheory.CompanionTheory.BZMirFun.continuous_levi k (m + j)) (GlobalTheory.CompanionTheory.BZMirFun.continuous_mirProj k (m + j))
    (GlobalTheory.CompanionTheory.BZMirAdj.mirProj_levi k (m + j)) hker hUH (fun g hg => (GlobalTheory.T.mem_mirabolicParabolic_iff_parabolic k m j g).1 hg)
    (fun p hp => levi_mem_HGP p hp) (GlobalTheory.SplitWeil.KO k (Fin (m + j))) GlobalTheory.SplitFlip.isCompact_KO hPK
    (dpow (m + j) (-1 / 2)) (isOpen_dpow_ker _ _) (sig ρ τ) (isSmooth_sig ρ τ hρ hτ) (sigP ρ τ)
    (cc ρ τ) (cMap_surjective _ _ (mkZ_surjective τ)) (hck ρ τ) (hcomp ρ τ)
    (GlobalTheory.T.compact_induction_twisted_kernel _ _ hUH (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k (m + j)) _ (isSmooth_sig ρ τ hρ hτ))
end GlobalTheory.CompanionTheory.RgGu.PsiGP
