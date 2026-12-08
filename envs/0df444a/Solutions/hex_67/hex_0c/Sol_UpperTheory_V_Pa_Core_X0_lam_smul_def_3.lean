-- Prove2me | solution 3 for UpperTheory.V.Pa.Core.X0.lam_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:24.860109+00:00
-- url     : https://prove2.me/submissions/74de1523-1f06-42a0-ac5d-ea582016d8bc

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_0a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularIffIsQuasiRegularSeqOfIsLocalRing
import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Core
attribute [instance] PMod.ring PMod.alg PMod.add PMod.mod
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)
variable {n : ℕ} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {r : Resid G0.frame O n}
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] {u : Pair r B} {J : Ideal B} {D : ℕ} (A : TWAut u J Unit D T)
attribute [instance] RRObj.ring RRObj.alg RRObj.co
variable {Λ A} (W : RRObj Λ A)
variable {W} (m : RMaps W)
theorem solution (a : abelian₂ O Unit D) (x : X0 m) : a • x = algebraMap B (Spo A) (A.b.lam a) • x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold algebraMap; try unfold Spo; try unfold A.b.lam; first | rfl | simp_all | ring | omega | grind | aesop)
