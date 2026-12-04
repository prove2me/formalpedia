-- Prove2me | solution 1 for GlobalTheory.UAut.IsConstTermOn.eq_constTermOn_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:29.50877+00:00
-- url     : https://prove2.me/submissions/1e9e9f33-8939-4b25-be23-9bc274bef643

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_Cusp_constTermOn_eq_of_measure_eq_one
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ca.hex_a7.Thm_GlobalTheory_UAut_cocompact_unipFlag
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_UAut_unipFlag_le_parFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.AutomorphicL2Unitary (LeftInv MemL2Quotient stdDom isFundamentalDomain_stdDom)
open GlobalTheory.Cusp (Cocompact constTermOn)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {r : ℕ} {H H' K K' N : Subgroup (GAd σ J)} {φ c c' : GAd σ J → ℂ} {C : Matrix (Fin n) (Fin r) E}
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hC : IsIsoCols σ J C)
include h hJ hC
namespace GlobalTheory.UAut
namespace IsConstTermOn
theorem _root_.solution {d : Fin r → ℕ} (hc : IsConstTermOn σ J (unipFlag σ J C d) φ c)
    (hφ : LeftInv (ratPts σ J ⊓ parFlag σ J C d) φ) [LocallyCompactSpace (unipFlag σ J C d)] :
    Cocompact (ratPts σ J ⊓ parFlag σ J C d) (unipFlag σ J C d) ∧
      c = constTermOn (ratPts σ J ⊓ parFlag σ J C d) (unipFlag σ J C d) φ := by
  have hco := cocompact_unipFlag hJ (sigma_sigma h) hC d
  have e : (ratPts σ J ⊓ parFlag σ J C d).subgroupOf (unipFlag σ J C d) = (ratPts σ J).subgroupOf (unipFlag σ J C d) :=
    Subgroup.ext fun u => and_iff_left (unipFlag_le_parFlag hJ (sigma_sigma h) hC d u.2)
  obtain ⟨μ, 𝓕, h1, h2, h3⟩ := exists_mass_one hco
  refine ⟨by rw [Cocompact, e]; exact hco, funext fun g => (hc μ 𝓕 h1 h2 h3 g).trans ?_⟩
  exact (GlobalTheory.Cusp.constTermOn_eq_of_measure_eq_one (e ▸ h2) h3 hφ g).symm
end IsConstTermOn
end GlobalTheory.UAut
