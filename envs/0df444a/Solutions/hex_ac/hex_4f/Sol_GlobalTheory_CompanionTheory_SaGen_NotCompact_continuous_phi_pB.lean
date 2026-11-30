-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NotCompact.continuous_phi_pB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:18:57.379139+00:00
-- url     : https://prove2.me/submissions/046543cb-03ba-4166-9533-9ac891822400

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_24.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPair
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_continuous_cd
import Theorems.hex_b6.hex_9d.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_pB_eq_sum
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_det_qr
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_hform_incV
import Theorems.hex_77.hex_97.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_iB_mul_one_tmul
import Theorems.hex_b4.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_qr_mulVec
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_sigR_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NotCompact
open GlobalTheory.CompanionTheory.SaGen.LiftPlane (det_qr qr_mulVec iB_mul_one_tmul sigR_incl hform_incV)
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [NontriviallyNormedField K] [Algebra F K]
namespace GlobalTheory.CompanionTheory.SaGen.NotCompact
theorem _root_.solution (P : PlaceMap F K) (B : Module.Basis (Fin 2) F E) (ψ : E →ₗ[F] F) (w : K ⊗[F] E) :
    Continuous fun x : AF F ⊗[F] E => phi K ψ (w * pB P x) := by
  have h : (fun x : AF F ⊗[F] E => phi K ψ (w * pB P x)) =
      fun x => ∑ i, P.proj (cd (B.coord i) x) * phi K ψ (w * inclR K (B i)) := by
    funext x
    rw [pB_eq_sum P B, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  rw [h]
  exact continuous_finset_sum _ fun i _ =>
    (P.cont_proj.comp (continuous_cd (B.coord i))).mul continuous_const
end GlobalTheory.CompanionTheory.SaGen.NotCompact
