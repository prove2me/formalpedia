-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.cup_congr2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:16:57.733932+00:00
-- url     : https://prove2.me/submissions/fa5d3252-fbdc-44ed-ac8b-4133a0a6608a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_ae.hex_c1.Thm_GlobalTheory_CompanionTheory_TdDualD_lq_mk
import Theorems.hex_31.hex_9b.Thm_GlobalTheory_CompanionTheory_TdDualD_liftQ_eq
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_CompanionTheory_TdDualD_liftD_mk
import Theorems.hex_c6.hex_77.Thm_GlobalTheory_CompanionTheory_TdDualD_jr_mk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
namespace GlobalTheory.CompanionTheory.TdDualD
theorem _root_.solution {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O}
    (hϖ : algebraMap O LL ϖ ≠ 0) {r : ℕ}
    (d : G → ↥L.T ⧸ Ip L ϖ r) (c' : G → ↥L'.T ⧸ Ip L' ϖ r) (x : G × G) :
    ∃ a : O, cupQ L L' P ϖ r d c' x -
      cupLD L' P (fun g => (lq L _ (d g) : V)) (fun g => jr L' hϖ r (c' g)) x =
        algebraMap O LL a := by
  set u : ↥L'.T := lq L' _ (c' x.2) with hu
  set w : V' := liftD L' (jr L' hϖ r (c' x.2)) with hw
  have hmem : ((algebraMap O LL ϖ)⁻¹ ^ r) • (u : V') - w ∈ L'.T := by
    rw [← Submodule.Quotient.eq]
    rw [hw, liftD_mk, ← jr_mk L' hϖ, hu, lq_mk]
  obtain ⟨a, ha⟩ := hP _ (lq L _ (d x.1)).2 _ (L'.stable x.1 _ hmem)
  refine ⟨a, ?_⟩
  unfold cupQ cupLD
  rw [← ha, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, liftQ_eq, liftQ_eq]
end GlobalTheory.CompanionTheory.TdDualD
