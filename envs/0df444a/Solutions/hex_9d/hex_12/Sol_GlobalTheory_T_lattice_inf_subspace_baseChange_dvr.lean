-- Prove2me | solution 1 for GlobalTheory.T.lattice_inf_subspace_baseChange_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:03.334393+00:00
-- url     : https://prove2.me/submissions/4cb4dc31-2cdb-449d-8399-65f8ccf7adec

import Mathlib
import Definitions.hex_7a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeInfSubspaceBaseChangeDvr
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_39.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeInfSubspaceBaseChangeDvrStatement
import Theorems.hex_c6.hex_0c.Thm_GlobalTheory_LatticeInterBaseChange_span_inf_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : K →+* FractionRing O) (V V' : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V] [AddCommGroup V'] [Module (FractionRing O) V'] [Module O V'] [IsScalarTower O (FractionRing O) V'] (iV : V →ₛₗ[e] V') (ι : Type) (b : Basis ι K V), LinearIndependent (FractionRing O) (fun a => iV (b a)) → (∀ a : 𝓞 K, e (a : K) ∈ (algebraMap O (FractionRing O)).range) → ∀ (A : Submodule (𝓞 K) V) (U : Submodule K V), Submodule.span O (iV '' ((A ⊓ U.restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V)) = Submodule.span O (iV '' (A : Set V)) ⊓ (Submodule.span (FractionRing O) (iV '' (U : Set V))).restrictScalars O := by
  first | exact @GlobalTheory.LatticeInterBaseChange.span_inf_baseChange | exact GlobalTheory.LatticeInterBaseChange.span_inf_baseChange | (intros; apply GlobalTheory.LatticeInterBaseChange.span_inf_baseChange <;> assumption)
end _root_.GlobalTheory.T
