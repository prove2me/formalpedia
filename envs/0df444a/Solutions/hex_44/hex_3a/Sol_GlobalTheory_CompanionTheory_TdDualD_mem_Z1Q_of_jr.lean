-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.mem_Z1Q_of_jr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:56:36.065135+00:00
-- url     : https://prove2.me/submissions/f18e8424-c407-4525-9f56-c6bc6822e6cd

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
import Theorems.hex_38.hex_50.Thm_GlobalTheory_CompanionTheory_TdDualD_jr_inj
import Theorems.hex_52.hex_eb.Thm_GlobalTheory_CompanionTheory_TdDualD_jr_act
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
theorem _root_.solution (L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ') {ϖ : O} (hϖ : algebraMap O LL ϖ ≠ 0)
    (r : ℕ) (b : G → ↥L'.T ⧸ Ip L' ϖ r) (hb : (fun g => jr L' hϖ r (b g)) ∈ divisibleCocycles L') :
    b ∈ quotientCocycles L' _ (Ip_stable L' ϖ r) := by
  refine ⟨IsLocallyConstant.desc b (jr L' hϖ r) hb.1 (jr_inj L' hϖ r), fun g h => ?_⟩
  apply jr_inj L' hϖ r
  rw [map_add, jr_act]
  exact hb.2 g h
end GlobalTheory.CompanionTheory.TdDualD
