-- Prove2me | solution 1 for GlobalTheory.EigTie.bijOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:15:40.031479+00:00
-- url     : https://prove2.me/submissions/597ebe7c-54e6-4fa2-829a-314819969825

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_EigTie_IsEigSys_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y} {i : X.Tw} {j : ℕ} {b : Bool}
namespace GlobalTheory.EigTie
theorem _root_.solution : Set.BijOn (sysOf (X := X) (i := i)) Set.univ (eigSet Y i) ↔
    (∀ s s' : X.Sig i, X.jS i s = X.jS i s' → X.side i s = X.side i s' →
      (∀ k P, HkIdx i k P → X.hEig i s k P = X.hEig i s' k P) → s = s') ∧
    (∀ s : X.Sig i, IsEigSys Y i (X.jS i s) (X.side i s) (sigEv s)) ∧
    ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b ev, IsEigSys Y i j b ev →
      ∃ s : X.Sig i, X.jS i s = j ∧ X.side i s = b ∧ ∀ k P, HkIdx i k P → sigEv s k P = ev k P := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s s' e1 e2 e3 => h2 trivial trivial ?_, fun s => ?_, fun j hj b ev h => ?_⟩
    · exact Prod.ext e1 (Prod.ext e2 (funext fun p => congrArg (algebraMap _ _) (e3 _ _ p.2)))
    · obtain ⟨-, ev, h, e⟩ := h1 (Set.mem_univ s)
      exact IsEigSys.congr h fun k P hk => (congrFun e ⟨(k, P), hk⟩).symm
    · obtain ⟨s, -, e⟩ := h3 (show (j, b, fun p : HkSet X i => ev p.1.1 p.1.2) ∈ eigSet Y i from ⟨hj, ev, h, rfl⟩)
      exact ⟨s, congrArg Prod.fst e, congrArg (fun t => t.2.1) e,
        fun k P hk => congrFun (congrArg (fun t => t.2.2) e) ⟨(k, P), hk⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s _ => ⟨Finset.mem_Icc.2 (X.jS_range i s), _, h2 s, rfl⟩, fun s _ s' _ e => ?_, ?_⟩
    · exact h1 s s' (congrArg Prod.fst e) (congrArg (fun t => t.2.1) e) fun k P hk =>
        IsFractionRing.injective (X.O i) (FractionRing (X.O i)) (congrFun (congrArg (fun t => t.2.2) e) ⟨(k, P), hk⟩)
    · rintro ⟨j, b, f⟩ ⟨hj, ev, h, e⟩
      obtain ⟨s, e1, e2, e3⟩ := h3 j hj b ev h
      exact ⟨s, trivial, Prod.ext e1 (Prod.ext e2 ((funext fun p => e3 _ _ p.2).trans e.symm))⟩
end GlobalTheory.EigTie
