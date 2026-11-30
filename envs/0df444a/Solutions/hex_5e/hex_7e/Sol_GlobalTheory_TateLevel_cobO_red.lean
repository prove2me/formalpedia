-- Prove2me | solution 1 for GlobalTheory.TateLevel.cobO_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:09:24.357944+00:00
-- url     : https://prove2.me/submissions/5006c1a6-422c-4f0b-b8db-231d67262efc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Definitions.hex_b7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
import Theorems.hex_ac.hex_a4.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cobO_congr
import Theorems.hex_6d.hex_42.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
open Formalism.MainNotions.BlochKatoDuality.Br
namespace GlobalTheory.TateLevel
theorem _root_.solution [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
    (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' m)
    (I : Submodule O ↥LA.T) (I' : Submodule O ↥LA'.T) (s : LL)
    (hsI : ∀ t ∈ I, ∀ y ∈ LA'.T, s * m (t : A.V) y ∈ L1.T)
    (d : ↥(latticeCocycles LA)) (c' : G → ↥LA'.T ⧸ I')
    (h1 : CobO PD L1 (fun x => s * m (Formalism.MainNotions.LocalSituation.liftQ LA I (redT LA I d x.1))
      (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' I' (c' x.2))))) :
    CobO PD L1 (cupLD LA' m (d : G → A.V) (fun g => (Submodule.Quotient.mk
      (s • Formalism.MainNotions.LocalSituation.liftQ LA' I' (c' g)) : A'.V ⧸ LA'.T))) := by
  refine (cobO_congr PD L1 _ _ fun x => ?_).1 h1
  obtain ⟨g, k⟩ := x
  have hw : Formalism.MainNotions.LocalSituation.liftQ LA' I' (c' k) ∈ LA'.T :=
    (Submodule.Quotient.mk_surjective I' (c' k)).choose.2
  rw [cup_lift PD hd L1 hL1 _ _ g k (d.2.2 g (Set.mem_univ g))
    (s • Formalism.MainNotions.LocalSituation.liftQ LA' I' (c' k)) rfl]
  rw [map_smul, map_smul, smul_eq_mul, Submodule.Quotient.eq, ← mul_sub, ← LinearMap.sub_apply,
    ← map_sub]
  have e0 := (Submodule.Quotient.mk_surjective I (redT LA I d g)).choose_spec
  have e1 := (Submodule.Quotient.eq I).1 (e0.trans
    (rfl : redT LA I d g = Submodule.Quotient.mk (evT LA g d)))
  have h2 := hsI _ e1 _ (LA'.stable g _ hw)
  rw [Submodule.coe_sub] at h2
  exact h2
end GlobalTheory.TateLevel
