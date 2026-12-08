-- Prove2me | solution 1 for GlobalTheory.EisMaxCompare.iwasawa_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:48.268793+00:00
-- url     : https://prove2.me/submissions/0b7674e6-a7c9-447e-833c-8c6b892df2eb

import Mathlib
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedean
import Definitions.hex_2d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelic
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlace
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_AdelicU_existsUnique_splitPrime_eq
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_10.hex_ec.Thm_GlobalTheory_Core_Rk_IwFlagSplit_exists_flag_basis
import Theorems.hex_0b.hex_ca.Thm_GlobalTheory_Core_Rk_IwFlagSplit_iwasawa_of_triangular
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_58.hex_07.Thm_GlobalTheory_HeckeParts_exists_loc
import Theorems.hex_33.hex_02.Thm_GlobalTheory_InertIwasawaLoc_exists_loc
import Theorems.hex_98.hex_0d.Thm_GlobalTheory_IwSplitFrame_exists_compl
import Theorems.hex_62.hex_8b.Thm_GlobalTheory_IwSplitFrame_keeps_of_split
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_LFun_InertChart_isSplit_or_isInertAt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_07.hex_db.Thm_GlobalTheory_exists_integer_add_conj_eq_one_of_formallyUnramified
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Doubling Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField GlobalTheory.EisLine GlobalTheory.Eis
  IsDedekindDomain TensorProduct
open Formalism.UG (cT UJ bc IsInertAt)
open GlobalTheory GlobalTheory.EisMaxCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.EisMaxCompare
theorem _root_.solution {σ : E →ₐ[F] E} (hc : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {n j : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {C C' : Matrix (Fin n) (Fin j) E}
    (hCC : cT (σ : E →+* E) C * J * C = 0) (hCC' : cT (σ : E →+* E) C * J * C' = 1)
    (hC'C : cT (σ : E →+* E) C' * J * C = 1) (hC'C' : cT (σ : E →+* E) C' * J * C' = 0)
    {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F))
    (hL : IsSelfDualAt σ J L v) (y : GLoc σ J v) :
    ∃ q : GLoc σ J v, ∃ k ∈ stabLoc σ J L v, Keeps (Fv F v) C q ∧ y = q * k := by
  have hram : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.ramificationIdx (𝓞 F) = 1 := fun P =>
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  rcases LFun.InertChart.isSplit_or_isInertAt (F := F) (E := E) (v := v) (fun P _ => hram P) with hs | ⟨w, hw⟩
  · obtain ⟨P, Q, hPQ, hP, hQ⟩ := hs
    obtain ⟨τ, -, -⟩ := existsUnique_splitPrime_eq (v := v) hc hPQ (HeightOneSpectrum.ext hP)
      (HeightOneSpectrum.ext hQ)
    obtain ⟨k, i, q, hn, hsum⟩ := IwSplitFrame.exists_compl C C' _ _ hC'C hC'C' hCC hCC'
    let ε : Fin n ≃ (Fin j ⊕ Fin k) ⊕ Fin j :=
      (finCongr hn).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
    obtain ⟨B, lv, hB⟩ := Core.Rk.IwFlagSplit.exists_flag_basis τ hJ ε hsum hCC'
    obtain ⟨q, k, hq, hk, hy⟩ := Core.Rk.IwFlagSplit.iwasawa_of_triangular hc hJ τ L hL
      (IwSplitFrame.keepGrp (C.map (inclR (Fv F v)))) B lv (fun g hg => by
        obtain ⟨⟨a, ha⟩, a', ha'⟩ := hB g hg
        exact IwSplitFrame.keeps_of_split hc τ g hC'C ha ha') y
    obtain ⟨β, hβ⟩ := hq
    exact ⟨q, k, hk, ⟨β.val, hβ⟩, hy⟩
  · obtain ⟨c, hc1⟩ := exists_integer_add_conj_eq_one_of_formallyUnramified F E σ hc inferInstance
    obtain ⟨q, k, hk, hy, β, hβ⟩ := InertIwasawaLoc.exists_loc hc hc1 hJ hw (fun P _ => hram P) hL hC'C hCC y
    exact ⟨q, k, hk, ⟨β.val, hβ⟩, hy⟩
end GlobalTheory.EisMaxCompare
