-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.IndexFormula.delta_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:57.803889+00:00
-- url     : https://prove2.me/submissions/ebe115a5-20bb-42c5-b333-4ccc0a710af5

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_3d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumCompBoundedFibresLeStatement
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaEqLatticeIndexStatement
import Definitions.hex_87.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamIsLatticeStatement
import Definitions.hex_9e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeQuotientTorsionNonzeroStatement
import Definitions.hex_cd.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPowStatement
import Definitions.hex_90.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeOfDualPairingStatement
import Definitions.hex_20.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBoundStatement
import Definitions.hex_da.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorNormQuadraticExtensionStatement
import Definitions.hex_dd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPrincipalElementNormBoundStatement
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeNormCmAbsNormStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmConjugationPropertiesStatement
import Definitions.hex_43.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlockMatrixMultiplicative
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_relIndex_split
import Theorems.hex_7a.hex_2a.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_map_proj_intVec
import Theorems.hex_0b.hex_b7.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_intVec_le_lam
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_map_proj_lam
import Theorems.hex_cf.hex_5a.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_relIndex_lam_sup
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_comap_lastInc_intVec
import Theorems.hex_56.hex_91.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_IndexFormula_map_lastInc_lastFib
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_80.hex_cf.Thm_GlobalTheory_T_delta_eq_lattice_index
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.IndexFormula
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField E]
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.IndexFormula
theorem _root_.solution (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (m : ℕ) (c : Matrix (Fin m) (Fin m) E) (u : Fin m → E) (d : E) :
    delta (blk σ c u d) = delta c * Ideal.absNorm (tor c u) * idx E (lastFib (blk σ c u d)) := by
  have hC := (GlobalTheory.T.delta_eq_lattice_index E (m + 1) (blk σ c u d)).2
  have hc := (GlobalTheory.T.delta_eq_lattice_index E m c).2
  have hsplit := relIndex_split (proj E m).toAddMonoidHom (intVec E (m + 1)).toAddSubgroup
    (lam (blk σ c u d)).toAddSubgroup (intVec_le_lam (blk σ c u d))
  have hA : (intVec E (m + 1)).toAddSubgroup.map (proj E m).toAddMonoidHom
      = (intVec E m).toAddSubgroup := by
    rw [← map_proj_intVec m]; rfl
  have hB : (lam (blk σ c u d)).toAddSubgroup.map (proj E m).toAddMonoidHom
      = (lam c ⊔ Submodule.span (𝓞 E) {u}).toAddSubgroup := by
    rw [← map_proj_lam σ c u d]; rfl
  have hmul := AddSubgroup.relIndex_mul_relIndex (intVec E m).toAddSubgroup
    (lam c).toAddSubgroup (lam c ⊔ Submodule.span (𝓞 E) {u}).toAddSubgroup
    (intVec_le_lam c) (fun x hx => Submodule.mem_sup_left hx)
  have hfib : (intVec E (m + 1)).toAddSubgroup.relIndex
      ((lam (blk σ c u d)).toAddSubgroup ⊓ (proj E m).toAddMonoidHom.ker)
      = idx E (lastFib (blk σ c u d)) := by
    rw [← map_lastInc_lastFib, ← AddSubgroup.relIndex_comap, comap_lastInc_intVec]
    rfl
  rw [hC, hc, hsplit, hA, hB, hfib, ← hmul, relIndex_lam_sup]
end GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.IndexFormula
