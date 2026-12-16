-- Prove2me | solution 2 for GlobalTheory.ThK.ThetaChain.strictMono_preimage
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:17:50.848915+00:00
-- url     : https://prove2.me/submissions/fedfeba5-e428-46be-bc5f-2cf57caa95a5

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineWStatement
import Definitions.hex_8f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineVStatement
import Definitions.hex_2f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariantStatement
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivativeStatement
import Definitions.hex_ae.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaImaginaryVanish
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ThetaChain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (P : Submodule ℂ U)
    (T : P →ₗ[ℂ] V) {m : ℕ} (N : Fin m → Submodule ℂ V) (hN : StrictMono N) (hle : ∀ i, N i ≤ LinearMap.range T) :
    StrictMono fun i => ((N i).comap T).map P.subtype := by
  intro i j hij
  have hi := hN hij
  apply Submodule.map_strictMono_of_injective P.injective_subtype
  refine lt_of_le_of_ne (Submodule.comap_mono hi.le) ?_
  intro heq
  apply hi.ne
  rw [← Submodule.map_comap_eq_of_le (hle i), ← Submodule.map_comap_eq_of_le (hle j), heq]
