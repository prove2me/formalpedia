-- Prove2me | solution 1 for GlobalTheory.TateLevel.exists_level_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:35:42.224607+00:00
-- url     : https://prove2.me/submissions/14e3f439-cd17-4bb5-8598-61f20a422738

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
import Theorems.hex_90.hex_89.Thm_GlobalTheory_TateLevel_zq_eq
import Theorems.hex_30.hex_30.Thm_GlobalTheory_TateLevel_cup_coboundary_left_mem_B2
import Theorems.hex_2c.hex_62.Thm_GlobalTheory_TateLevel_cup_coboundary_right_mem_B2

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
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (I : Submodule O ↥LA.T) (I' : Submodule O ↥LA'.T) (s : LL)
    (hsI : ∀ t ∈ I, ∀ y ∈ LA'.T, s * m (t : A.V) y ∈ L1.T)
    (hsI' : ∀ x ∈ LA.T, ∀ t ∈ I', s * m x (t : A'.V) ∈ L1.T)
    (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hm : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = ((cycLL PD LL g : LLˣ) : LL) * m x y)
    (hlc' : ∀ y, IsLocallyConstant fun g => actQ LA' I' hI' g y)
include hsI hsI' hm hlc'
namespace GlobalTheory.TateLevel
theorem _root_.solution {S : Submodule O LL}
    (e : ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T)) ≃ₗ[O] (LL ⧸ S)) :
    ∃ β : QuotientCohomology LA' I' hI' →ₗ[O] QuotientCohomology LA I hI →ₗ[O] (LL ⧸ S),
      ∀ (c : ↥(quotientCocycles LA I hI)) (c' : ↥(quotientCocycles LA' I' hI')),
        β (Submodule.Quotient.mk c') (Submodule.Quotient.mk c) = 0 ↔
          CobO PD L1 (fun x => s * m (Formalism.MainNotions.LocalSituation.liftQ LA I ((c : G → ↥LA.T ⧸ I) x.1))
            (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' I' ((c' : G → ↥LA'.T ⧸ I') x.2)))) := by
  refine ⟨(LinearMap.liftQ₂ _ _ (cupH2Level m L1 I I' s hsI hsI' hI hI' hm hlc') ?_ ?_).compr₂
    e.toLinearMap, fun c c' => ?_⟩
  · intro c' hc'
    refine LinearMap.mem_ker.2 (LinearMap.ext fun c => ?_)
    show (Submodule.Quotient.mk _ : ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact cup_coboundary_right_mem_B2 m L1 I I' s hsI hsI' hI hI' hm hlc' c.2 hc'
  · intro c hc
    refine LinearMap.mem_ker.2 (LinearMap.ext fun c' => ?_)
    show (Submodule.Quotient.mk _ : ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact cup_coboundary_left_mem_B2 m L1 I I' s hsI hsI' hI hI' hm hc c'.2
  · show e (Submodule.Quotient.mk ⟨zq m L1 I I' s hsI hsI' hI' c.1 c'.1, _⟩) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    show zq m L1 I I' s hsI hsI' hI' c.1 c'.1 ∈ ReciprocityTheory.Def.B2 (repD L1) ⊤ ↔ _
    unfold CobO
    rw [funext (zq_eq m L1 I I' s hsI hsI' hI' c.1 c'.1)]
end GlobalTheory.TateLevel
