-- Prove2me | solution 1 for GlobalTheory.TrFinite.finite_ratEmb_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:18.582193+00:00
-- url     : https://prove2.me/submissions/62396a27-c740-4f76-ab57-e020fe442fb1

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Theorems.hex_26.hex_36.Thm_GlobalTheory_AdelicU_range_ratEmb
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_AdelicU_ratEmb_injective
import Theorems.hex_49.hex_b4.Thm_GlobalTheory_RationalDiscrete_discreteTopology_HFinIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.TrFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
theorem solution {K : Set (GAd σ J)} (hK : IsCompact K) : {γ : GRat σ J | ratEmb σ J γ ∈ K}.Finite := by
  haveI : DiscreteTopology (ratPts σ J) := GlobalTheory.RationalDiscrete.discreteTopology_HFinIn σ J
  have hcl : IsClosed (ratPts σ J : Set (GAd σ J)) := Subgroup.isClosed_of_discrete
  have hfin : ((Subtype.val : ratPts σ J → GAd σ J) ⁻¹' K).Finite :=
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK).finite_of_discrete
  let g : GRat σ J → ratPts σ J := fun γ => ⟨ratEmb σ J γ, range_ratEmb σ J ▸ ⟨γ, rfl⟩⟩
  have hg : Function.Injective g := fun a b h => ratEmb_injective σ J (congrArg Subtype.val h)
  exact Set.Finite.preimage (f := g) hg.injOn hfin
