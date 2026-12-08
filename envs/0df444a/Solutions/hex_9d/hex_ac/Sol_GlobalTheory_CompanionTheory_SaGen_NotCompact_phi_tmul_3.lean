-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SaGen.NotCompact.phi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:59:25.996951+00:00
-- url     : https://prove2.me/submissions/26bf71d0-f32b-4fcf-b662-ec5d369ea82c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_24.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPair
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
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
theorem solution (ψ : E →ₗ[F] F) (k : K) (e : E) : phi K ψ (k ⊗ₜ[F] e) = ψ e • k := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold phi; first | rfl | ring | abel | norm_num | simp_all | grind)
