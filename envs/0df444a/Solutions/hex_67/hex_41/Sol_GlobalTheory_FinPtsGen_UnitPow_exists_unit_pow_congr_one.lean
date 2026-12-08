-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.UnitPow.exists_unit_pow_congr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:26.58198+00:00
-- url     : https://prove2.me/submissions/f2c8f2c3-a7ae-4244-bca5-d6a586b80b02

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_0a.hex_36.Thm_GlobalTheory_FinPtsGen_UnitPow_exists_pow_sub_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_IwaPlace_FreeAt_intAE_dense
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen GlobalTheory.FinPtsGen.UnitPow
namespace GlobalTheory.FinPtsGen.UnitPow
theorem _root_.solution : ∀ {D : D7} (t s : Af D.host.F ⊗[D.host.F] D.host.E), t ∈ intAE D → s ∈ intAE D → (1 + t) * (1 + s) = 1 →
    ∀ M : ℕ, 0 < M → ∃ m : ℕ, 0 < m ∧ ∃ r ∈ intAE D, (1 + t) ^ m - 1 = (M : Af D.host.F ⊗[D.host.F] D.host.E) * r := by
  intro D t s ht hs hts M hM
  have hone : (1 : Af D.host.F ⊗[D.host.F] D.host.E) ∈ intAE D :=
    AddSubgroup.subset_closure ⟨1, fun w => by rw [map_one]; exact one_mem _, 1, rfl⟩
  let O : Subring (Af D.host.F ⊗[D.host.F] D.host.E) :=
    { carrier := intAE D
      mul_mem' := fun ha hb => GlobalTheory.FinPl.FrameLat.mul_mem_intAE ha hb
      one_mem' := hone
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      neg_mem' := fun ha => neg_mem ha }
  let ι : 𝓞 D.host.E →+* Af D.host.F ⊗[D.host.F] D.host.E :=
    (Algebra.TensorProduct.includeRight (R := D.host.F) (A := Af D.host.F) (B := D.host.E)).toRingHom.comp
      (algebraMap (𝓞 D.host.E) D.host.E)
  have hι : ∀ u, ι u = (1 : Af D.host.F) ⊗ₜ[D.host.F] (u : D.host.E) := fun _ => rfl
  have : Finite (𝓞 D.host.E ⧸ Ideal.span {(M : 𝓞 D.host.E)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hM.ne')
  refine exists_pow_sub_one ι O M (fun u => ?_) (fun z hz => ?_) (1 + t) (1 + s) (add_mem hone ht) (add_mem hone hs) hts
  · exact AddSubgroup.subset_closure ⟨1, fun w => by rw [map_one]; exact one_mem _, u, hι u⟩
  · obtain ⟨u, w, hw, e⟩ := GlobalTheory.IwaPlace.FreeAt.intAE_dense M hM hz
    exact ⟨u, w, hw, by rw [hι, ← nsmul_eq_mul]; exact e⟩
end GlobalTheory.FinPtsGen.UnitPow
