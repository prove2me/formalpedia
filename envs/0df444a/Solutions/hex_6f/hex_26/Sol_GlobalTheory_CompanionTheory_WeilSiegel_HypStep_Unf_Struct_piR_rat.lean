-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.piR_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:02:42.389113+00:00
-- url     : https://prove2.me/submissions/a5161b62-728d-42e9-873f-df77dc37d1ed

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_3b.hex_9d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_col
import Theorems.hex_a1.hex_56.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_incl_one_entry
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_exists_ratH
import Theorems.hex_47.hex_fc.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_mat_ratH
import Theorems.hex_c0.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_mem_HFinIn_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution (hinj : Function.Injective (inclR (F := F) (E := E) R)) {p : stabilizer₂ R σ J}
    (hp : p ∈ ratP R σ J) : piR R σ J p ∈ HFinIn R σ J := by
  obtain ⟨g, hg⟩ := exists_ratH R σ (hypOne J) p.1 hp
  have hm : matP R σ J p = ((g : GL (Fin (M + 2)) E) : Matrix (Fin (M + 2)) (Fin (M + 2)) E).map (inclR R) := by
    change ((HA.mat R σ (hypOne J) p.1 : GL _ _) : Matrix (Fin (M + 2)) (Fin (M + 2)) (R ⊗[F] E)) = _
    rw [hg, mat_ratH]
    rfl
  have hc : ColE ((g : GL (Fin (M + 2)) E) : Matrix (Fin (M + 2)) (Fin (M + 2)) E) := by
    intro i
    apply hinj
    have h := toMatrix_col R σ J p i
    rw [hm] at h
    rw [incl_one_entry]
    exact h
  have hS : (g : GL (Fin (M + 2)) E) ∈ stabG (σ : E →+* E) J := ⟨g.2, hc⟩
  refine (mem_HFinIn_iff R σ J _).2 ⟨piG _ _ ⟨_, hS⟩, piG_mem _, Units.ext ?_⟩
  change (blk ((g : GL (Fin (M + 2)) E) : Matrix (Fin (M + 2)) (Fin (M + 2)) E)).map (inclR R) = blk (matP R σ J p)
  rw [hm]
  rfl
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
