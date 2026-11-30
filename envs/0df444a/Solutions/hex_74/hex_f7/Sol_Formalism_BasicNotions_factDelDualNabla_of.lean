-- Prove2me | solution 1 for Formalism.BasicNotions.factDelDualNabla_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:06:12.06588+00:00
-- url     : https://prove2.me/submissions/403dcc5c-7b28-4f8d-a470-5fd2af1bd5fb

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
open MvPolynomial
namespace Formalism.BasicNotions
theorem _root_.solution (h : Formalism.GradedWeylDivisibility.WeylEqDualNabla) : FactDelDualNabla := by
  intro N lam f hf
  have hN := factNatW N lam
  have hE := h N N le_rfl lam.natW hN.1
  have hne : extremal ℚ N lam ≠ 0 := Formalism.GradedWeylDivisibility.hwNe ℚ N N le_rfl lam.natW
  have hpos : Formalism.GradedWeylDivisibility.fockQ (extremal ℚ N lam) (extremal ℚ N lam) ≠ 0 :=
    ((Formalism.GradedWeylDivisibility.fockQPos _ _ (extremal ℚ N lam)).2 hne).ne'
  have hmem : (∃ f₀ ∈ delSq ℤ N lam, map (Int.castRingHom ℚ) f₀ = f) ↔
      f ∈ (Formalism.GradedWeylDivisibility.weyl ℤ N N le_rfl lam.natW).map (Formalism.GradedWeylDivisibility.intQ N N) := by
    rw [Submodule.mem_map]; rfl
  rw [hmem, hE]
  constructor
  · intro hz
    refine ⟨hf, ?_⟩
    rintro Q ⟨g, hg, rfl⟩
    obtain ⟨z, hz'⟩ := hz g hg
    refine ⟨z, ?_⟩
    unfold normFockQ at hz'
    rw [div_eq_iff hpos] at hz'
    exact hz'
  · rintro ⟨-, hQ⟩ g hg
    obtain ⟨z, hz⟩ := hQ _ (Submodule.mem_map_of_mem hg)
    refine ⟨z, ?_⟩
    unfold normFockQ
    rw [div_eq_iff hpos]
    exact hz
end Formalism.BasicNotions
