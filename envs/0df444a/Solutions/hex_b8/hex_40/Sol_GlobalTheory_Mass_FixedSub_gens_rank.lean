-- Prove2me | solution 1 for GlobalTheory.Mass.FixedSub.gens_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:49:56.242341+00:00
-- url     : https://prove2.me/submissions/16347e1a-b9b2-487c-ba29-d10b29f26769

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_6b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibresStatement
import Definitions.hex_51.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassProdEqMulStatement
import Definitions.hex_a1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditiveStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodulaStatement
import Definitions.hex_89.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCountStatement
import Definitions.hex_10.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProdStatement
import Definitions.hex_20.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveHermitianSublatticeDiscriminantGeneratoStatement
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardHermitianLatticesGluedSubspaceComplementStatement
import Definitions.hex_9d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassSubspaceCyclicDiscriminantLe
import Theorems.hex_9b.hex_ea.Thm_GlobalTheory_Mass_FixedSub_pd_nondeg
import Theorems.hex_55.hex_d9.Thm_GlobalTheory_Mass_FixedSub_star_int
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_ac.hex_a5.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_dual
import Theorems.hex_0f.hex_02.Thm_GlobalTheory_T_hermitianLatticeDiscriminantOrder_ne_zero_unimodular
import Theorems.hex_cf.hex_c0.Thm_GlobalTheory_T_lattice_quotient_gens_and_intermediate_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.FixedSub
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.FixedSub
theorem _root_.solution [FiniteDimensional K V] (hK : IsCMUnram K) (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hs : h.IsSymm) (hp : PD h) (L : Submodule (𝓞 K) V) (hL : IsIntLat h L) :
    ∃ t : Finset V, t.card ≤ Module.finrank K V ∧
      dual h L = L ⊔ Submodule.span (𝓞 K) (t : Set V) := by
  have hnd := pd_nondeg h hp
  have h0 := (GlobalTheory.T.hermitianLatticeDiscriminantOrder_ne_zero_unimodular K V h hK hs hnd L hL).1
  have hle : L ≤ dual h L := fun x hx => (isomAct_mem_dual h L x).2 fun y hy => hL.2 y hy x hx
  exact (GlobalTheory.T.lattice_quotient_gens_and_intermediate_count K V L (dual h L) hle h0).1
    (dualLattice (𝓞 K) K V h hs hnd star_int L hL.1).1.fg
end GlobalTheory.Mass.FixedSub
