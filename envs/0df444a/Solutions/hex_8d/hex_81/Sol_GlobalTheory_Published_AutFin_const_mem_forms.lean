-- Prove2me | solution 1 for GlobalTheory.Published.AutFin.const_mem_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:50.498259+00:00
-- url     : https://prove2.me/submissions/19261f82-3fe7-4276-ac92-70a16827faef

import Mathlib
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Theorems.hex_d0.hex_98.Thm_Formalism_L2_Theta_RderC_const
import Theorems.hex_68.hex_a7.Thm_Formalism_L2_Theta_foldr_const
import Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published.AutFin
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
namespace GlobalTheory.Published.AutFin
theorem _root_.solution (U : Subgroup (GA D V)) (ε : D.what₂.Tau → Fin V.rank → Bool)
    (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (a : ℂ) :
    (fun _ => a) ∈ forms θ V U ε fr (fun τ => Representation.trivial ℂ (Formalism.REAL.KG (ε τ)) ℂ) (fun _ _ => 0) := by
  refine ⟨isAutFunSm_const θ V a, fun _ _ _ _ => rfl, fun τ x => Submodule.subset_span ⟨LinearMap.id, a, rfl⟩,
    fun τ k => ?_⟩
  rw [zero_smul, gelf]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [List.ofFn_succ, List.foldr_cons]
  obtain ⟨b, hb⟩ := foldr_const V (List.ofFn fun i : Fin k =>
    RderC θ V τ (Matrix.single (idx i.succ) (idx (i.succ + 1)) 1)) (fun f hf c₀ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      exact ⟨0, RderC_const θ V τ _ c₀⟩) a
  rw [hb, RderC_const]
  rfl
end GlobalTheory.Published.AutFin
