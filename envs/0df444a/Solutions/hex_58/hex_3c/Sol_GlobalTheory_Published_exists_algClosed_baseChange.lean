-- Prove2me | solution 1 for GlobalTheory.Published.exists_algClosed_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:46.207669+00:00
-- url     : https://prove2.me/submissions/80d3ec5b-3bd3-4dc7-a292-b9d5c50c77f0

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Theorems.hex_40.hex_6f.Thm_GlobalTheory_Published_dim_le_of_isIntegralHom
import Theorems.hex_99.hex_6a.Thm_GlobalTheory_FieldChangeInter_hdim_pull
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_FieldChangeInter_interNum_pull
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_IsAmpleLB_pull_of_isAffineHom
import Theorems.hex_10.hex_50.Thm_GlobalTheory_PosBaseChange_isNef_pull
import Theorems.hex_d7.hex_c0.Thm_GlobalTheory_PosBaseChange_isProjOver_of_isPullback
import Theorems.hex_ee.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution {k : Type} [Field k] {X : Scheme.{0}} [a : Algebra k Γ(X, ⊤)]
    (hp : IsProjOver (strHom k X)) :
    ∃ (X' : Scheme.{0}) (_ : Algebra (AlgebraicClosure k) Γ(X', ⊤)) (π : X' ⟶ X),
      IsProjOver (strHom (AlgebraicClosure k) X') ∧
      topologicalKrullDim X' = topologicalKrullDim X ∧
      (∀ L : LB X, IsNef k L → IsNef (AlgebraicClosure k) (L.pull π)) ∧
      (∀ L : LB X, L.IsLB → lbH0 (AlgebraicClosure k) (L.pull π) = lbH0 k L) ∧
      ∀ (d : ℕ) (L : Fin d → LB X), (∀ i, (L i).IsLB) →
        interNum (AlgebraicClosure k) (structureModule X') (fun i => (L i).pull π) =
          interNum k (structureModule X) L := by
  obtain ⟨f, rfl⟩ : ∃ f : X ⟶ Sp k, a = algebraΓOfHom f :=
    ⟨strHom k X, Algebra.algebra_ext _ _ (algebraMap_eq_strHom k X)⟩
  letI := algebraΓOfHom f
  rw [strHom_eq (f := f) fun _ => rfl] at hp
  have H := IsPullback.of_hasPullback f (spMap (algebraMap k (AlgebraicClosure k)))
  set π := pullback.fst f (spMap (algebraMap k (AlgebraicClosure k)))
  set f' := pullback.snd f (spMap (algebraMap k (AlgebraicClosure k)))
  letI := algebraΓOfHom f'
  obtain ⟨hpr, A, hA⟩ := (isProjOver_iff_isProper_and_exists_isAmpleLB f).1 hp
  have : IsIntegralHom (spMap (algebraMap k (AlgebraicClosure k))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom π := MorphismProperty.of_isPullback (P := @IsIntegralHom) H.flip this
  have : IsProper (strHom k X) := by rwa [strHom_eq (f := f) fun _ => rfl]
  refine ⟨_, algebraΓOfHom f', π, ?_, ?_, fun L h => ?_, fun L hL => ?_, fun d L hL => ?_⟩
  · rw [strHom_eq (f := f') fun _ => rfl]
    exact PosBaseChange.isProjOver_of_isPullback H hp
  · exact (dim_le_of_isIntegralHom π).antisymm
      (PosBaseChange.dim_le_of_isClosedMap π.isClosedMap (PosBaseChange.surjective_proj H))
  · exact PosBaseChange.isNef_pull h hA (hA.pull_of_isAffineHom π) π π.isClosedMap
  · exact FieldChangeInter.hdim_pull H hL 0
  · exact FieldChangeInter.interNum_pull H hL
end GlobalTheory.Published
