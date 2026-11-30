-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.mapH_selAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:19:36.249869+00:00
-- url     : https://prove2.me/submissions/546969cd-53eb-4998-aa36-85fccb1d8f8a

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_a6.hex_9c.Thm_GlobalTheory_SelmerFlat_mapH_res
import Theorems.hex_48.hex_2c.Thm_GlobalTheory_SelmerFlat_mapH_ur
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [CommRing O'] {A A' : Type} [AddCommGroup A] [Module O A]
  [AddCommGroup A'] [Module O' A']
  [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
open Formalism.GaloisCohomology
namespace GlobalTheory.SelmerFlat
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] {ρ : Representation O (G F Ω) A} {ρ' : Representation O' (G F Ω) A'}
    (φ : A →+ A') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m)) (P : Places F Ω) (l : ℕ)
    (T : Set (HeightOneSpectrum (𝓞 F)))
    (L : ∀ v, Submodule O (H1 (ρ.comp (Dec (F := F) (P.1 v)).subtype)))
    (L' : ∀ v, Submodule O' (H1 (ρ'.comp (Dec (F := F) (P.1 v)).subtype)))
    (hL : ∀ v, ∀ x ∈ L v,
      mapH (ρ := ρ.comp (Dec (F := F) (P.1 v)).subtype) (ρ' := ρ'.comp (Dec (F := F) (P.1 v)).subtype)
        φ (fun g m => hφ g.1 m) x ∈ L' v) (x : H1 ρ) (hx : x ∈ SelAll ρ P (bkCond ρ P l T L)) :
    mapH φ hφ x ∈ SelAll ρ' P (bkCond ρ' P l T L') := by
  refine (mem_Sel _ _ _ _ _).2 fun v => ?_
  have := (mem_Sel ρ (fun v => (Dec (F := F) (P.1 v)).subtype) (fun _ => continuous_subtype_val) _ x).1 hx v
  have e := mapH_res φ hφ (Dec (F := F) (P.1 v)).subtype continuous_subtype_val x
  refine e.symm ▸ ?_
  unfold bkCond at this ⊢
  split_ifs at this ⊢ with h1 h2
  · exact hL v _ this
  · trivial
  · exact mapH_ur _ _ _ this
end GlobalTheory.SelmerFlat
